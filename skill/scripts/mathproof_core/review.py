"""Local handoff evidence shared by scheduling and proof-obligation review."""

from collections import Counter
import json

from . import gate, statement
from .events import valid_receipt
from .ledger import ArtifactCorrupt


def completed_contexts(events, claim):
    """Index events by the next completed run, never by a free-text auditor label.

    An agent writes its evidence before the runner appends the receipt. Reusing a
    context id, or borrowing a prior receipt after a run, cannot label an audit.
    """
    receipts = [e for e in events if e["kind"] == "agent_run"]
    if not all(valid_receipt(e) for e in receipts):
        return {}
    counts = Counter(e["data"]["context_id"] for e in receipts)
    by_seq = {}
    pending = []
    for e in events:
        if e["claim"] != claim:
            continue
        if e["kind"] != "agent_run":
            pending.append(e)
            continue
        run = e["data"]
        ctx = run["context_id"]
        if (counts[ctx] == 1 and run["outcome"] == "completed"
                and e["actor"] == {"context_id": ctx, "role": "runner", "kind": "runner"}):
            for item in pending:
                if item["actor"]["context_id"] == ctx:
                    by_seq[item["seq"]] = e
        pending.clear()
    return by_seq


def checked_pair(ledger, events, claim, status, *, through=None):
    """Check an unsigned handoff at a receipt or at the tip.

    Reused contexts, disputes and cancelled passes invalidate even earlier evidence.
    """
    axes = status["axes"]
    if (status["headline"] not in ("kernel-passed-local", "judged-unreviewed")
            or not status.get("formal_statement") or status["blocked"]
            or axes["fidelity"]["class"] == "unfaithful" or axes["computational"]["candidates"]
            or axes["assumptions"]["state"] in ("unmatched", "audit-failed")):
        return None
    items = [e for e in events if e["claim"] == claim]
    observed = items if through is None else [e for e in items if e["seq"] <= through]
    latest = {e["kind"]: e for e in observed}
    if not all(k in latest for k in ("statement_frozen", "check", "informal_proof", "informal_audit")):
        return None
    frozen, check = latest["statement_frozen"], latest["check"]
    proof, audit = latest["informal_proof"], latest["informal_audit"]
    c, a = check["data"], audit["data"]
    if (c["result"] != "pass" or c["polarity"] == "step" or check["actor"]["role"] != "gate"
            or not frozen["seq"] < check["seq"] < proof["seq"] < audit["seq"]
            or a["result"] != "no-flaw" or proof["data"]["artifact"] != a["proof_hash"]
            or any(type(d.get("check_seq")) is not int or d["check_seq"] != check["seq"]
                   for d in (proof["data"], a))):
        return None
    for e in observed:
        if e["seq"] > check["seq"] and e["kind"] not in ("agent_run", "informal_proof", "informal_audit"):
            return None
    for e in items:
        data = e["data"]
        if (e["kind"] == "informal_audit" and data["result"] == "flaw"
                and (data["proof_hash"] == a["proof_hash"] or data.get("check_seq") == check["seq"])):
            return None
        if (e["kind"] == "check" and data["result"] == "fail"
                and all(data[k] == c[k] for k in ("artifact", "polarity", "target_decl"))):
            return None
    contexts = completed_contexts(events, claim)
    proposer, challenger = contexts.get(proof["seq"]), contexts.get(audit["seq"])
    if (not proposer or not challenger or contexts.get(check["seq"]) != proposer
            or proposer["data"]["role"] != "prover" or challenger["data"]["role"] != "challenger"
            or proposer["seq"] >= audit["seq"] or challenger != observed[-1]):
        return None
    try:
        record = statement.load(ledger, claim)
        if (not record or frozen["data"]["artifact"] != status["formal_statement"].get("artifact")
                or statement.target(record, c["polarity"]) != c["target_decl"]
                or not ledger.get_artifact(c["artifact"]).startswith(statement.solution_prefix(record, c["polarity"]))):
            return None
        report = json.loads(ledger.get_artifact(c["report_hash"]))
        if (not isinstance(report, dict) or report.get("request") !=
                {"target_decl": c["target_decl"], "polarity": c["polarity"]}
                or gate.outcome(report, c["target_decl"])[0] != "pass"
                or c.get("type") != gate._target(report, c["target_decl"]).get("type")):
            return None
        digests = [a["proof_hash"]]
        for run in (proposer, challenger):
            digests.extend([run["data"]["prompt_hash"], run["data"]["transcript_ref"]])
        if not all(ledger.get_artifact(digest).strip() for digest in digests):
            return None
    except (OSError, KeyError, TypeError, ValueError, AttributeError, RecursionError,
            ArtifactCorrupt, statement.StatementError, gate.EnvironmentFailure):
        return None
    return {"check_seq": check["seq"], "audit_seq": audit["seq"], "statement": frozen["data"]["artifact"],
            "proof": c["artifact"], "informal_proof": a["proof_hash"], "polarity": c["polarity"]}
