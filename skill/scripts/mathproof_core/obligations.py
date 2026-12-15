"""Proof obligations are local work items. They confer no authority on a claim."""

from .events import patch_errors, validate_event
from .ledger import Ledger
from .review import checked_pair, completed_contexts
from .status import derive_status


def findings(events, claim):
    """Anchor each patch to the statement and proof as they stood at the finding."""
    items = []
    statement_hash = None
    proofs = {}
    for e in events:
        if not isinstance(e, dict) or e.get("claim") != claim or validate_event(e):
            continue
        kind, data = e["kind"], e["data"]
        if kind == "claim_created":
            statement_hash = Ledger.event_hash(e)
        elif kind == "statement_frozen":
            statement_hash = data["artifact"]
        elif kind == "informal_proof":
            proofs[data["artifact"]] = e
        elif kind in ("informal_audit", "note") and "proof_obligation_patches" in data:
            digest = Ledger.event_hash(e)
            proof = data["proof_hash"] if kind == "informal_audit" else None
            source = proofs.get(proof)
            check = source["data"].get("check_seq") if source else None
            anchor = {"claim": claim, "finding_seq": e["seq"], "statement_hash": statement_hash,
                      "proof_hash": proof, "check_seq": check}
            if proof and (not source or data.get("check_seq", check) != check
                          or (check is not None and (type(check) is not int or not 0 <= check < source["seq"]))):
                anchor["problem"] = "The audit and the original proof do not agree on the evidence."
            for i, patch in enumerate(data["proof_obligation_patches"], 1):
                items.append({**patch, **anchor, "id": f"{digest}:{i}"})
    return items


def describe(patch):
    return (f"Obligation {patch['id']} at {patch['location']} — {patch['obligation']} "
            f"Repair hint: {patch['repair_hint']} Next action: {patch['next_action']}"
            + (f" {patch['problem']}" if "problem" in patch else ""))


def _references_match(events, claim, items, audit):
    """Reject the whole list if any reference is unknown, stale or for another target."""
    ids = set(audit["resolves"])
    selected = [p for p in items if p["id"] in ids]
    if len(selected) != len(ids):
        return False
    mine = [e for e in events if e["claim"] == claim]
    checks = {e["seq"]: e["data"] for e in mine if e["kind"] == "check"}
    current = checks.get(audit["check_seq"])
    if not current or current["result"] != "pass" or current["polarity"] == "step":
        return False
    # A finding before formalization belongs to the original, immutable claim.
    anchors = {Ledger.event_hash(e) for e in mine if e["kind"] == "claim_created"}
    frozen = [e["data"]["artifact"] for e in mine if e["kind"] == "statement_frozen"]
    if not frozen:
        return False
    anchors.add(frozen[0])
    for p in selected:
        if "problem" in p or p["statement_hash"] not in anchors or p["finding_seq"] >= audit["check_seq"]:
            return False
        if p["check_seq"] is not None:
            original = checks.get(p["check_seq"])
            if not original or any(original[k] != current[k] for k in ("polarity", "target_decl")):
                return False
    return True


def validate_submission(events, kind, claim, data):
    """Catch recording mistakes before appending. Only a later runner receipt can close a patch."""
    errors = patch_errors(kind, claim, data)
    if errors:
        raise ValueError(errors[0])
    if kind == "informal_audit" and data.get("result") == "flaw" and "proof_obligation_patches" not in data:
        raise ValueError("record the gap in proof_obligation_patches")
    if "proof_obligation_patches" not in data and "resolves" not in data:
        return
    proofs = [e["data"] for e in events if e["claim"] == claim and e["kind"] == "informal_proof"]
    if kind == "note":
        if proofs:
            raise ValueError("a proof exists; record a flaw against its proof_hash")
        return
    if not proofs or proofs[-1]["artifact"] != data.get("proof_hash"):
        raise ValueError("proof_hash must identify this claim's latest informal proof")
    if data.get("check_seq") != proofs[-1].get("check_seq"):
        raise ValueError("use the proof's check_seq")
    if "check_seq" in data and not any(e["kind"] == "check" and e["claim"] == claim
                                      and e["seq"] == data["check_seq"] for e in events):
        raise ValueError("check_seq must identify an existing check of this claim")
    if "resolves" in data and not _references_match(events, claim, findings(events, claim), data):
        raise ValueError("resolves needs earlier findings and a new passing check of the same target")


def open_patches(ledger, events, claim, *, items=None):
    """Replay explicit resolutions at their own receipts, even across stops and later revisions."""
    if items is None:
        items = findings(events, claim)
    if not items or not ledger.verify().ok:
        return items
    contexts = completed_contexts(events, claim)
    resolved = set()
    for event in events:
        if event["claim"] != claim or event["kind"] != "informal_audit" or "resolves" not in event["data"]:
            continue
        receipt = contexts.get(event["seq"])
        if not receipt or not _references_match(events, claim, items, event["data"]):
            continue
        end = receipt["seq"]
        status = derive_status(events[:end + 1], claim, {})
        pair = checked_pair(ledger, events, claim, status, through=end)
        if pair and pair["audit_seq"] == event["seq"]:
            resolved.update(event["data"]["resolves"])
    return [p for p in items if p["id"] not in resolved]


def handoff(ledger, events, claim, status):
    """An incomplete or wrongly attributed review cannot finish the loop."""
    candidate = checked_pair(ledger, events, claim, status)
    if candidate is not None:
        if not ledger.verify().ok:
            return None
        audit = events[candidate["audit_seq"]]["data"]
        if "resolves" in audit and not _references_match(events, claim, findings(events, claim), audit):
            return None
    return candidate
