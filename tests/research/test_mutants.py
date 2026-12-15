"""S8.1.T2: deliberately broken copies of the trusted code must make the tests fail.

Each mutant is applied to a temporary copy of skill/scripts, and the tests run against that copy.
A surviving mutant means the tests would not notice that bug. A mutant whose text no longer matches
fails this test, so the list cannot go stale unnoticed.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from _paths import ROOT

HERE = Path(__file__).resolve().parent
SUITES = ["test_status", "test_fidelity", "test_ledger", "test_events", "test_gate_logic", "test_report", "test_replay_stub",
          "test_authority", "test_binding", "test_attestation", "test_status_exhaustive", "test_review_packet",
          "test_research_library", "test_vacuity", "test_assumption_match", "test_cost_audit",
          "test_symbol_ledger", "test_scheduler_stub", "test_scheduler_edges", "test_loop_handoff",
          "test_obligation_patches", "test_failed_routes", "test_route_cli"]

MUTANTS = {
    "status.py": [
        # S1.2.T2 table mutant
        ('    elif rejected:\n        headline = "judge-rejected"', '    elif False:\n        headline = "judge-rejected"'),
        # S1.2.T2 table mutant
        ('    if {"claim", "negation"} <= polarities:', '    if False:'),
        # S1.2.T2 table mutant
        ('    elif kernel == "passed-local":', '    elif kernel == "passed-local" or computational["runs"]:'),
        # S1.2.T2 table mutant
        ('        headline = "unresolved"', '        headline = "refuted-certified"'),
        # S1.2.T2 table mutant
        ('        if not statement_signed:\n            missing.append("statement signature")\n        if not fidelity["signed"]:\n            missing.append("fidelity signature")\n        missing += _NOT_YET', '        if not fidelity["signed"]:\n            missing.append("fidelity signature")'),
        # S1.2.T2 table mutant
        ('if e["kind"] == "retraction" and e["seq"] in signed}', 'if e["kind"] == "retraction"}'),
        # S1.2.T2 table mutant
        ('        if (seq, entry) not in events:\n            continue\n', ''),
        # S1.2.T2 table mutant
        ('        if not isinstance(entry, dict) or entry.get("claim") != claim:', '        if not isinstance(entry, dict):'),
        ("return (data[\"result\"] == \"pass\" and event[\"seq\"] not in rejected_seqs", "return (data[\"result\"] == \"pass\""),
        ("                and not any(e[\"kind\"] == \"check\" and e[\"data\"][\"result\"] == \"pass\" and e[\"data\"][\"polarity\"] == opposite", "                and not any(False"),
        ('return data["class"] == "faithful"', "return True"),
        ('return data["result"] == "no-flaw"', "return True"),
        ('        return not data.get("violations")', "        return True"),
        ("    return False\n\n\ndef _signed", "    return True\n\n\ndef _signed"),
        ('and e["data"]["result"] == "flaw" for e in usable)', 'and False for e in usable)'),
        ('kinds.get(seq) == {(judgment_kind.get(entry.get("judgment")), entry.get("target_event"))}):', 'judgment_kind.get(entry.get("judgment")) in {k for k, _ in kinds.get(seq, ())}):'),
        ("statement_signed = first_seq in signed", "statement_signed = True"),
        ('if not isinstance(entry, dict) or entry.get("claim") != claim:', "if not isinstance(entry, dict):"),
        ('retracted = {e["data"]["target_event"] for e in usable if e["kind"] == "retraction" and e["seq"] in signed}',
         'retracted = {e["data"]["target_event"] for e in usable if e["kind"] == "retraction"}'),
        ('signed_audits = [e["data"] for e in audits if e["seq"] in signed]', 'signed_audits = [e["data"] for e in audits]'),
        ('return ("rejected" if any(a["result"] == "flaw" for a in signed_audits) else "signed-audited"), warnings', 'return "signed-audited", warnings'),
        ('{id(e["data"]) for e in fidelity_events if e["seq"] in signed})', '{id(e["data"]) for e in fidelity_events})'),
        ("        if not fidelity[\"signed\"]:\n", "        if False:\n"),
        ("    signed_accepted = {target: [j for j in js if id(j) in signed] for target, js in accepted.items()}",
         "    signed_accepted = {target: list(js) for target, js in accepted.items()}"),
        ('if {"claim", "negation"} <= polarities:', "if False:"),
        ('proper = [c for c in passing if c["polarity"] != "step"]', "proper = list(passing)"),
        ('and key(c) not in failed]', "]"),
        ('provenance = "self-declared" if worst["judge"] in ("signed-human", "none") else worst["judge"]', 'provenance = worst["judge"]'),
        ("worst = min(combined,", "worst = max(combined,"),
        ("if target not in polarities:\n            continue", "if False:\n            continue"),
        ('if cls == "instance" and "negation" not in polarities[target]:', "if False:"),
        ('if not any(judgment["direction"] == _NEEDED_DIRECTION[p] for p in polarities[target]):', "if False:"),
        ('if cls != "unfaithful":', "if True:"),
        ("if validate_event(event):", "if False:"),
        ('event.get("claim") != claim or ', ""),
        ('not is_status_bearing(str(event.get("kind")))', "False"),
        ('return "VALID", "LEAN-CHECKED"', 'return "VALID", "LEAN-FAILED"'),
        ('return "UNVERIFIED", f"KERNEL-PASSED (local;', 'return "VALID", f"KERNEL-PASSED (local;'),
        ('return (HUMAN_AUDITED if signed_audit else "INCOMPLETE"), not_checked', 'return "VALID", not_checked'),
        ('elif budget_stopped:\n        headline = "unresolved"\n    elif abandoned:\n        headline = "abandoned"',
         'elif abandoned:\n        headline = "abandoned"\n    elif budget_stopped:\n        headline = "unresolved"'),
        ('e["data"]["proof_hash"] in proofs', "True"),
        ('elif kernel == "passed-local":', 'elif kernel == "passed-local" or kernel == "failed":'),
        ("if not combined or (not unfaithful and set(accepted) != set(polarities)):", "if not combined:"),
        ('if any(j["class"] == "unfaithful" for j in judgments):', "if False:"),
        ("if failed & claimed_pass:", "if False:"),
        ('if "claim" in {c["polarity"] for c in passing} and (computational["candidates"] or of_kind("certificate")):', "if False:"),
        ("if len(created) > 1:", "if False:"),
        ('"checker_version": env.get("checker_version")', '"checker_version": None'),
        ('"artifacts": sorted({r["code_hash"] for r in runs})', '"artifacts": []'),
        ('any(c["polarity"] == "step" for c in passing), bool(checks), warnings', 'any(c["polarity"] == "step" for c in passing), False, warnings'),
        ('"scope": worst.get("scope_note") or None, "signed": False}', '"scope": None, "signed": False}'),
        ('"signed": False}, warnings', '"signed": worst["judge"] == "signed-human"}, warnings'),
        ('search = "budget-stopped" if budget_stopped else "abandoned" if abandoned else "active"',
         'search = "abandoned" if abandoned else "budget-stopped" if budget_stopped else "active"'),
        # S2.1.T7: the authoritative judge's results
        ("return accepted - rejected, rejected", "return accepted, rejected"),
        # The claim check in _judged has no mutant: matching the seq of this claim's own event implies it.
        ("if (seq, entry) not in events:", "if False:"),
        ("if isinstance(seq, bool) or not isinstance(seq, int):", "if False:"),
        ("if not isinstance(challenge, str) or not _HEX64.fullmatch(challenge):", "if False:"),
        ('if result.get("result") == "pass":', 'if result.get("result") in ("pass", "error"):'),
        ('elif result.get("result") == "fail":', "elif False:"),
        ("if not all(isinstance(part, str) for part in entry):", "if False:"),
        ("    elif rejected:\n        headline = \"judge-rejected\"\n", ""),
        ('        headline = "judged-unreviewed"', '        headline = "established"'),
        ('            missing.append("vacuity witness")', "            pass"),
        ('if "claim" in judged_polarities and vacuity["state"] not in ("witnessed", "waived"):',
         'if vacuity["state"] not in ("witnessed", "waived"):'),
        # S2.4.T1.1 vacuity mutants
        ('and data.get("result") == "pass"', 'and data.get("result") in ("pass", "fail")'),
        ('and data["statement"] == statement}', '}'),
        ('    elif any(e["seq"] in signed for e in waivers):', '    elif waivers:'),
        ('        blocked.append("vacuous hypotheses")', "        pass"),
        ('            blocked.append("unfaithful")', "            pass"),
        ('    if rejected:\n        kernel = "judge-rejected"', '    if False:\n        kernel = "judge-rejected"'),
        # S2.4.T1.3 cost-audit mutants
        ('and e["seq"] > assumption["seq"]', ''),
        ('            if not waived or data["standing"] == "proposed":', '            if not waived:'),
        ('or any(axes[axis]["result"] != "pass" for axis in ("consistency", "non-circularity"))', 'or False'),
        ('    waived = any(e["seq"] in signed for e in waivers)', '    waived = bool(waivers)'),
        ('        if assumptions["state"] == "audit-failed":\n            blocked.append("assumption fails cost audit")\n', ''),
        ('_NOT_YET = ("challenge", "dependency check")', '_NOT_YET = ()'),
        ('else "conditional" if citations or proposed else "all-matched"', 'else "conditional" if citations else "all-matched"'),
        # S2.4.T1.4 symbol-ledger mutants
        ('            if len(entries) < 2:', '            if len(entries) < 1:'),
        ('kind = "shadowed" if {e["scope"] for e in entries} == {"hypotheses", "proof"} else "reused"', 'kind = "reused"'),
        ('            warnings.append(f"symbol {symbol} is {kind} in the audit of {text}")\n', ''),
        ('"definitions": [e["definition"] for e in entries]}', '"definitions": [entries[0]["definition"]]}'),
        # S2.4.T1.2 assumption-matching mutants
        ('citation = binder["binder"] == "instance" and binder["local_head"]', 'citation = binder["binder"] == "instance"'),
        ('\n                   and match.get("type") == binder["type"]]', ']'),
        ('                or "negation" in judged_polarities and assumptions["state"] == "conditional"):', "                ):"),
        ('        if assumptions["state"] == "unknown":\n            missing.append("binder enumeration")\n', ""),
        ('citation = ", ".join(assumptions["citations"] + assumptions["proposed"] + within) if assumptions["citations"] else None',
         'citation = ", ".join(assumptions["citations"]) or None'),
        ('            headline = "conditional"', '            headline = "established"'),
    ],
    "failed_routes.py": [
        ('if known:', 'if False:'),
        ('for k in ("target", "polarity", "environment")', 'for k in ("polarity", "environment")'),
        ('for k in ("target", "polarity", "environment")', 'for k in ("target", "environment")'),
        ('for k in ("target", "polarity", "environment")', 'for k in ("target", "polarity")'),
        ('pending.append(content.decode())', 'pass'),
        ('for kind in ("goals", "errors"):', 'for kind in ("errors",):'),
        ('for kind in ("goals", "errors"):', 'for kind in ("goals",):'),
        ('if previous:', 'if False:'),
        ('if artifact == data.get("artifact") or', 'if True or'),
        ('or any(s.get("fragment") == artifact for s in steps)', ''),
        ('if not (report["errors"] or report["goals"]):\n            return _result', 'if not report["errors"]:\n            return _result'),
        ('if stopped or probes >= max_probes or', 'if probes >= max_probes or'),
        ('if stopped or probes >= max_probes or', 'if stopped or'),
        ('timeout = min(timeout, wall - usage["seconds_used"])', 'pass'),
        ('budget.refuse_if_exhausted(ledger)', 'pass'),
        ('if identity != _identity(', 'if False and identity != _identity('),
        ('if (digest, stored, mode) !=', 'if False and (digest, stored, mode) !='),
        ('and e["data"].get("target") == target]', ']'),
    ],
    "route_reduce.py": [
        ('or detail != expected', ''),
        ('(found["line"], found["column"]) != (len(fragment.splitlines()), 2)', 'False'),
        ('if (detail != message or', 'if (False or'),
        ('or found["line"] != trial.index(row) + 1', ''),
        ('or [g["goal"] for g in fresh["goals"]] != [g["goal"] for g in report["goals"]]', ''),
    ],
    "scheduler.py": [
        ('if prior:', 'if False:'),
        ('if challenge and routes and', 'if False and'),
        ('**({"failed_routes": routes} if routes else {}),\n                                              **', '**'),
        ('if headline in ("established", "established(partial)", "conditional"):', 'if headline in ("established",):'),
        ('and runs[-1]["outcome"] == "completed")', ')'),
        ('if snapshot["exhausted"]:\n            reason = f"budget exhausted: {snapshot[\'exhausted\']}"\n            break\n        try:', 'if False:\n            break\n        try:'),
        ('        elif receipt and receipt["data"]["role"] == "challenger":', '        elif True:'),
        ('        if auditor == author:', '        if False:'),
        ('    if outcome == "stopped":', '    if True:'),
        ('step = policy.next_step(deepcopy({', 'step = policy.next_step(({'),
        ('    if initial["budget"] is None:', '    if False:'),
        ('"headline": final["headline"]', '"headline": headline'),
        ('only_claim=claim, env=env', 'only_claim=None, env=env'),
        ('        if wall is not None:', '        if False:'),
        ('if events != ledger.read():', 'if False:'),
        ('    if pending:', '    if False:'),
        ('if candidate:', 'if False:'),
        ('        if headline == "refuted-certified":', '        if False:'),
    ],
    "review.py": [
        ('or report.get("request") !=\n                {"target_decl": c["target_decl"], "polarity": c["polarity"]}', ''),
        ('and run["outcome"] == "completed"', ''),
        ('or proof["data"]["artifact"] != a["proof_hash"]', ''),
        ('or d["check_seq"] != check["seq"]', ''),
        ('or not ledger.get_artifact(c["artifact"]).startswith(statement.solution_prefix(record, c["polarity"]))', ''),
        ('if not all(ledger.get_artifact(digest).strip() for digest in digests):', 'if False:'),
        ('if e["seq"] <= through]', 'if True]'),
    ],
    "obligations.py": [
        ('or data.get("check_seq", check) != check', ''),
        ('if "problem" in p or p["statement_hash"] not in anchors', 'if p["statement_hash"] not in anchors'),
        ('digest = Ledger.event_hash(e)', 'digest = "0" * 64'),
        ('if len(selected) != len(ids):', 'if False:'),
        ('or any(original[k] != current[k] for k in ("polarity", "target_decl"))', ''),
        ('if pair and pair["audit_seq"] == event["seq"]:', 'if True:'),
        ('resolved.update(event["data"]["resolves"])', 'resolved = set(event["data"]["resolves"])'),
        ('if p["id"] not in resolved]', 'if not resolved]'),
        ('if not proofs or proofs[-1]["artifact"] != data.get("proof_hash"):', 'if False:'),
    ],
    "ledger.py": [
        ('if event["prev"] != expected_prev:', "if False:"),
        ('if event["seq"] != index:', "if False:"),
        ('if event.get("hash") != self.event_hash(event):', "if False:"),
        ("if _canonical(event) != raw_line:", "if False:"),
        ("if self.artifact_hash(content) != digest:", "if False:"),
        ("fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)", "pass"),
        ("            if tail:\n                raise TornTail", "            if False:\n                raise TornTail"),
        ('if kind == "claim_created" and any(', "if False and any("),
        ("if target.exists() and self.artifact_hash(target.read_bytes()) == digest:", "if target.exists():"),
    ],
    "events.py": [
        ('and set(p) == _PATCH_FIELDS', ''),
        ('or len(set(ids)) != len(ids)', ''),
        ('or data.get("result") != "no-flaw"', ''),
        # S2.4.T1.4 symbol-ledger validation
        ('and _is_one_of(entry["scope"], {"hypotheses", "proof"})', ''),
        ('all(isinstance(entry[name], str) and entry[name]\n', 'all(isinstance(entry[name], str)\n'),
        ("_HEX64_RE.fullmatch(prev)", "_HEX64_RE.match(prev)"),
        ("not _CLAIM_RE.fullmatch(claim)", "not _CLAIM_RE.match(claim)"),
        ("if not _storable(event):", "if False:"),
        ('if "status" in data:', 'if "status" in data and kind != "bridge":'),
        ('and type(b.get("prop")) is bool', 'and isinstance(b.get("prop"), int)'),
    ],
    "gate.py": [
        ('if declaration.get("name") == decl:', 'if str(declaration.get("name")).endswith(decl):'),
        ('if target.get("kind") != "theorem":', "if False:"),
        ('report.get("environment_error") or ', ""),
        ('bad = sorted(set(target.get("axioms", [])) - ALLOWED_AXIOMS)', "bad = []"),
        ('s.get("status") == "timeout"', "False"),
        ('report["request"] = {"target_decl": decl, "polarity": polarity}', 'report["request"] = {"target_decl": decl, "polarity": "claim"}'),
        ('text = text.replace(json.dumps(directory, ensure_ascii=False)[1:-1], "<check>")', "pass"),
        ("any(_ENVIRONMENT_PROBLEM.search(str(r)) for r in reasons)", "False"),
        ('"type_explicit": d.get("type_explicit"), ', ""),
        ('"statement_uses": d.get("statement_uses")', '"statement_uses": None'),
        ('"statement_context": report.get("statement_context")}', '"statement_context": None}'),
        ('"environment": {key: report.get(key) for key in ("toolchain", "mathlib_rev", "pinned", "environment_error")},', ""),
        ('return ("pass" if report.get("status") == "PASS" and not reasons else "fail"), reasons', 'return "pass", reasons'),
    ],
    "replay.py": [
        ('if kind == "failed_route":', 'if False:'),
        ('"agent_run": ("prompt_hash", "transcript_ref")', '"agent_run": ()'),
        ('if event_data.get("result") != result:', "if False:"),
        ("if not same:", "if False:"),
        ('if stored.get("request") != {"target_decl": decl, "polarity": event_data.get("polarity")}:', "if False:"),
        ('if event_data.get("type") != target.get("type"):', "if False:"),
        ('if event_data.get("axioms") != sorted(target.get("axioms", [])):', "if False:"),
        ('if event_data.get("tier") != "local":', "if False:"),
        ('if event_data.get("problems") != summarize(reasons):', "if False:"),
        ('if not isinstance(pins, dict) or pins.get(key) != fresh.get(key):', "if False:"),
        ('if stored.get("checker") != fresh.get("checker") or not isinstance(pins, dict) or pins.get("checker") != fresh.get("checker"):', "if False:"),
        ("for error in chain.errors:", "for error in []:"),
        ('key = (data["artifact"], data["target_decl"], str(chosen))', 'key = (data["target_decl"], str(chosen))'),
        ('"informal_proof": ("artifact",), ', ""),
        ('"informal_audit": ("proof_hash",),', ""),
        ('"experiment": ("code_hash",), ', ""),
        ('"fidelity": ("statement_hash",),', ""),
        ("if claim not in with_statement:", "if False:"),
        ('environment_errors.append({"claim": claim, "seq": seq, "detail": str(error)})', "pass"),
    ],
    "judge.py": [
        ('            and entry["name"] and "/" not in entry["name"] and entry["name"] not in (".", "..")]', '            ]'),
        ('    return ["env", f"LEAN_PATH={search}", *cmd[2:]]', "    return cmd"),
        ('"--unshare-all", "--die-with-parent",', '"--die-with-parent",'),
        ("    shutil.rmtree(scratch)\n", "    pass\n"),
        ('binds += [arg for source, target in read_only for arg in ("--ro-bind", str(source), str(target))]',
         'binds += [arg for source, target in read_only for arg in ("--bind", str(source), str(target))]'),
        ("and isinstance(definitions, dict) and set(definitions) == set(names)", "and isinstance(definitions, dict)"),
        ("return isinstance(value, str) and len(value) <= 20000", "return True"),
        ('elif result != "error" and job["claim"] in bound:', "elif False:"),
        ('if checked["rc"] != 0 or (record is not None and not _binding_ok(binding)):', 'if checked["rc"] != 0:'),
        ('if result != "error" and _binding_ok(case.get("binding")):', 'if case.get("binding"):'),
        ('if record is not None and data["target_decl"] != statements.target(record, polarity):', "if False:"),
        ('table[claim] = {"claim": digest, "negation": digest}',
         'table.setdefault(claim, {"claim": digest, "negation": digest})'),
        ("        table.pop(claim, None)\n", "        pass\n"),
        ("if Ledger.artifact_hash(content) != digest:", "if False:"),
        ('return posixpath.normpath(str(raw).replace("\\\\", "/"))', "return str(raw)"),
        ('"ledger_genesis": planned["ledger_genesis"],', ""),
        ('if polarity not in ("claim", "negation"):\n            continue', "if False:\n            continue"),
        ("if not _DECL.fullmatch(data[\"target_decl\"]):", "if False:"),
        ("if challenge is None:", "if False:"),
        ('key = (event["claim"], data["artifact"]', 'key = (data["artifact"]'),
        ("jobs.setdefault(key, {", "jobs.setdefault(len(jobs), {"),
        ('if control["rc"] != 0:', "if False:"),
        ('    if rc == 0:\n        return "pass"', '    if rc == 0 or rc == "timeout":\n        return "pass"'),
        ('if isinstance(rc, int) and not isinstance(rc, bool):\n        return "fail"', 'if False:\n        return "fail"'),
        ("if result.errors:\n        raise JudgeError", "if False:\n        raise JudgeError"),
        ('"theorem_names": [target]', '"theorem_names": []'),
        ('solution = ledger.get_artifact(job["artifact"])', 'solution = challenge'),
        ("return events[-1][\"seq\"], Ledger.event_hash(events[-1])", "return events[-1][\"seq\"], Ledger.event_hash(events[0])"),
        ("env = {key: os.environ[key] for key in _ENV_KEEP if key in os.environ} | _ENV_SET", "env = dict(os.environ)"),
        ("            os.killpg(proc.pid, signal.SIGKILL)", "            pass"),
        ("root.mkdir(parents=True, exist_ok=False)", "root.mkdir(parents=True, exist_ok=True)"),
        ("not 0 <= index < len(jobs):", "not 0 <= index:"),
        ("except (ValueError, RecursionError, OSError) as error:", "except (ValueError, OSError) as error:"),
        ("elif any(case.get(field) != job[field] for field in _JOB_FIELDS):", "elif False:"),
        ('elif case.get("result") not in ("pass", "fail", "error"):', "elif False:"),
        ("except (OSError, ValueError, RecursionError):\n        return None", "except (OSError, ValueError):\n        return None"),
        ("case = _read_case(Path(cases_dir), index)", "case = _read_case(Path(cases_dir), 0)"),
        ("        if not stat.S_ISDIR(directory.lstat().st_mode):\n            return None", "        pass"),
        ("if entries != [path] or not stat.S_ISREG(path.lstat().st_mode):", "if not path.exists():"),
        ("if entries != [path] or not stat.S_ISREG(path.lstat().st_mode):", "if not stat.S_ISREG(path.lstat().st_mode):"),
        ("if entries != [path] or not stat.S_ISREG(path.lstat().st_mode):", "if entries != [path]:"),
        # S2.1.T12: the judge project gets no library
        ('    install_library(root)\n', ''),
        # S2.1.T12: a library that does not match the pin is installed anyway
        ('    if digest != pins()["research_library"]:\n        raise', '    if False:\n        raise'),
        # S2.1.T12: the judge's lakefile does not declare the library
        ("            f'[[lean_lib]]\\nname = \"{LIBRARY}\"\\n')", "            '')"),
    ],
    "signature.py": [
        ('if event["kind"] == "statement_frozen" and _context(events[:seq + 1], claim)[1] != event["data"]["artifact"]:', "if False:"),
        ("        return [], [\"the ledger's chain is broken, so no signature counts\"]", "        pass"),
        ('env = {k: v for k, v in os.environ.items() if k != "SSH_AUTH_SOCK"} if no_agent else None', "env = None"),
        ("    if ledger.verify().errors:\n        raise SignatureError", "    if False:\n        raise SignatureError"),
        ('if target is None or target.get("claim") != claim:', "if target is None:"),
        ('"identity": identity, "claim": claim,', '"claim": claim,'),
        ('"claim": claim, "informal_text": text,', '"claim": claim, "informal_text": None,'),
        ("if ledger_dir is not None and Path(ledger_dir).resolve() in signers.parents:", "if False:"),
        ("if rc != 0:\n            notes.append(f\"signature event {where}: ssh-keygen did not verify", "if False:\n            notes.append(f\"signature event {where}: ssh-keygen did not verify"),
        ('if event.get("claim") != signed["claim"]:', "if False:"),
        ("if expected != signed or _context(", "if False and _context("),
        ('if isinstance(head, int) and not isinstance(head, bool) and head >= where:', "if False:"),
        ('"-I", identity, "-n", NAMESPACE,', '"-n", NAMESPACE,'),
        ('    if not isinstance(event, dict) or validate_event(event) or event.get("kind") not in SIGNABLE:', '    if not isinstance(event, dict):'),
        ('"target_event": Ledger.event_hash(event),', '"target_event": None,'),
    ],
    "statement.py": [
        ("if not isinstance(name, str) or not _NAME.fullmatch(name):", "if False:"),
        ("if _IMPORT.search(preamble) or _IMPORT.search(prop):", "if False:"),
        ('neg = "¬ " if polarity == "negation" else ""', 'neg = ""'),
        ("return first, first + claim.count(\"\\n\")", "return first, first + 1"),
        ("first = preamble.count(\"\\n\") + 1", "first = preamble.count(\"\\n\")"),
        ("found = _FORBIDDEN.search(text)", "found = None"),
        ('if ":=" in prop:', "if False:"),
        ("        if line[:1].strip() and not (", "        if False and not ("),
        ('and "in" not in line.split()[1:])):', ')):'),
        ("if not isinstance(item, dict) or not all(isinstance(v, str) for v in item.values()):", "if False:"),
        ('if not isinstance(entry, dict) or entry.get("name") != record["name"]:', "if not isinstance(entry, dict):"),
        ("str(first), str(second)]", "str(second), str(first)]"),
        ('if rc != 0:\n        raise StatementError("the binding check failed: "', 'if False:\n        raise StatementError("the binding check failed: "'),
        ("if not _printable(preamble) or not _printable(prop):", "if False:"),
        ('if data.get("name") != record["name"] or data.get("revises") != record.get("revises"):', "if False:"),
        ('if extra or not isinstance(raw.get("claim"), str):', "if False:"),
        ("if record != raw:", "if False:"),
        ('if record["claim"] != claim:', "if False:"),
        ("if claim not in created:", "if False:"),
        ("if frozen(ledger, claim):\n        raise", "if False:\n        raise"),
        ("if revises == claim:", "if False:"),
        ('if (old["name"], old["preamble"], old["prop"]) == (record["name"], record["preamble"], record["prop"]):',
         "if False:"),
        ("binding = compiler(record, project) if project is not None else", "binding = None or"),
    ],
    "authority.py": [
        ("if seq_frozen > seq:", "if False:"),
        ('if not _binding_ok(result.get("binding")):', "if False:"),
        ('if record is None or data["target_decl"] != statements.target(record, data["polarity"]):', "if False:"),
        ('"--signer-workflow", f"{repo}/{WORKFLOW}", "--source-ref", SOURCE_REF,', ""),
        ('            "--deny-self-hosted-runners", "--format", "json"]', '            "--format", "json"]'),
        ('if not _REPO.fullmatch(repo) or ".." in repo:\n        return f"not a repository name', 'if False:\n        return f"not a repository name'),
        ('if not _REPO.fullmatch(repo) or ".." in repo:\n        return [], [f"not a repository name', 'if False:\n        return [], [f"not a repository name'),
        ("if proc.returncode != 0:", "if False:"),
        ('if report.get("sandboxed") is not True:', "if False:"),
        ('if type(report.get("judge_version")) is not int or report["judge_version"] != JUDGE_VERSION:', "if False:"),
        ('if type(report.get("judge_version")) is not int or report["judge_version"] != JUDGE_VERSION:',
         'if report.get("judge_version") != JUDGE_VERSION:'),
        ('if report.get("permitted_axioms") != PERMITTED_AXIOMS or report.get("definition_names") != []:', "if False:"),
        ('if report.get("toolchain") != pin["toolchain"] or report.get("mathlib_rev") != pin["mathlib_rev"]:', "if False:"),
        ('if report.get("format") != FORMAT:', "if False:"),
        ("if ledger.verify().errors:\n        return [], [", "if False:\n        return [], ["),
        ('if seq >= len(events) or Ledger.event_hash(events[seq]) != report["ledger_head"]:', "if seq >= len(events):"),
        ("not 0 <= where <= seq:", "not 0 <= where:"),
        ("if local != claimed:", "if False:"),
        ('if current != result["challenge_hash"]:', "if False:"),
        ('if result["result"] == "pass":\n                notes.append(f"ignored a pass', 'if True:\n                notes.append(f"ignored a pass'),
        ('and report["ledger_genesis"] != genesis:', ":"),
        ('if not isinstance(report.get("ledger_genesis"), str) or not _HEX64.fullmatch(report["ledger_genesis"]):', "if False:"),
        ("for order, report, content, where in sources:", "for order, report, content, where in [max(sources, key=lambda x: x[0])]:"),
        ("elif key not in seen:", "elif True:"),
        ("if by_path:\n            anchors.append", "if True:\n            anchors.append"),
        ('chosen = {e["challenge_hash"] for at, e in entries if at == latest}', 'chosen = {e["challenge_hash"] for at, e in entries}'),
        ("latest = max(at for at, _ in entries)", "latest = min(at for at, _ in entries)"),
        ('sources.append(((report["ledger_seq"], -position), report, content, where))',
         'sources.append(((report["ledger_seq"], 0), report, content, where))'),
        ("judged = _combine(sources, ledger, notes)",
         'judged = _combine([x for x in sources if ledger_path(x[1]["ledger_path"]) == want], ledger, notes)'),
        ('if result["result"] not in ("pass", "fail"):', "if False:"),
        ('if not isinstance(event, dict) or event.get("kind") != "check" or validate_event(event):', "if False:"),
        ("if reason:\n            notes.append", "if False:\n            notes.append"),
        # S1.3.T4 anchors
        ("if ledger.verify().errors:\n        return False", "if False:\n        return False"),
        ('return seq < len(events) and Ledger.event_hash(events[seq]) == report["ledger_head"]', "return seq < len(events)"),
        ("if not anchors_ok(report, ledger):", "if False:"),
        ('by_path = ledger_path(report["ledger_path"]) == want', "by_path = True"),
        ('newest = max(anchors, key=lambda a: a[0]["ledger_seq"])', "newest = anchors[0]"),
        ('newest = max(anchors, key=lambda a: a[0]["ledger_seq"])', "newest = anchors[-1]"),
        ('"--branch", "main",\n', "\n"),
        ('"--status", "success", ', ""),
        ("if len(ids) >= RUN_LIMIT", "if False"),
        ('if not isinstance(report.get("ledger_path"), str):', "if False:"),
        ("path.write_bytes(content)", 'path.write_bytes(b"{}")'),
        # S2.1.T12: verify accepts a report from another library
        ('    if report.get("research_library") != pin["research_library"]:', '    if False:'),
    ],
    "cli.py": [
        ('"triage", "failed_route"}', '"triage"}'),
        ('if difference["kind"] in ("anchor", "no-anchor"):', "if False:"),
        ("anchor_violations=violations, signed=signed)", "anchor_violations=[], signed=signed)"),
        ('if not authority["anchors"]:', "if False:"),
        ("if not args.ledger_path:", "if False:"),
    ],
    "report.py": [
        (r"""return [f"> \\{line}" if line[:1] in ("=", "-", "+") else f"> {line}" for line in lines] or [">"]""", "return lines"),
        (r"""return _MARKUP.sub(r"\\\1", _clean(text).replace("\n", " "))""", r"""return _clean(text).replace("\n", " ")"""),
        (r"""lines = [_MARKUP.sub(r"\\\1", line.lstrip()) for line in _clean(text).splitlines()]""", "lines = _clean(text).splitlines()"),
        ("line.lstrip()", "line"),
        ('if c["result"] == "pass" and key(c) not in failed]', 'if c["result"] == "pass"]'),
        ('notes = [e.get("data", {}) for e in mine if not is_status_bearing(str(e.get("kind"))) and isinstance(e.get("data"), dict)]', 'notes = [e["data"] for e in mine if e.get("kind") == "note"]'),
        ('return [f"    {line}" for line in _clean(text).splitlines()]', "return _clean(text).splitlines()"),
        ("""f"**Verdict:** {status['verdict']}", "",""", """"**Verdict:** VALID", "","""),
        ('open_items + status["warnings"]', "[]"),
        ('if unicodedata.category(c)[0] == "C" or unicodedata.category(c) in ("Zl", "Zp") else c', "if False else c"),
        (r""".replace("\n", "\\n")""", ""),
    ],
    "packet.py": [
        # S7.1.T2: a step counts as checked with no check
        ('if not s.get("lean") or s["lean"] not in checked), None)', 'if not s.get("lean")), None)'),
        # S7.1.T2: a failing check no longer cancels a pass
        ('and key(check) not in failed:', ':'),
        # S7.1.T2: any polarity checks a step
        ('if check["polarity"] == "step" and check["result"] == "pass"', 'if check["result"] == "pass"'),
        # S7.1.T2: a conflict reads as kernel-passed
        ('and status["headline"] != "conflict"', ''),
        # S7.1.T2: a failed kernel check reads as kernel-passed
        ('in ("passed-local", "judged")', 'in ("passed-local", "judged", "failed")'),
        # S7.1.T2: step text is not escaped
        ("lines += [f\"{i}. {_text(step['claim'])}{mark}\"", "lines += [f\"{i}. {step['claim']}{mark}\""),
        # S7.1.T2: step checks shown in the comparison view
        ('_proved_section(ledger, [c for c in checks if c["polarity"] != "step"])', '_proved_section(ledger, checks)'),
        # S7.1.T2: the approval ceiling is dropped
        ('justification, and find the first step that does not follow.", "", APPROVAL_CEILING, ""]',
         'justification, and find the first step that does not follow.", ""]'),
    ],
    # The checker lives beside the package, not in it.
    "../lean_check.py": [
        # S2.1.T12: the library is importable without the pin
        ('or (library and root == RESEARCH_LIB)', 'or root == RESEARCH_LIB'),
        # S2.1.T12: only .lean files count toward the hash
        ('directory.rglob("*") if p.is_file()', 'directory.rglob("*.lean") if p.is_file()'),
        # S2.1.T12: a symlinked library file is hashed through
        ('        if path.is_symlink() or not path.is_file():\n            return None', '        if False:\n            return None'),
        # S2.1.T12: srcDir and other keys on a lean_lib are allowed
        ('or any(not isinstance(lib, dict) or set(lib) != {"name"} for lib in libs)', 'or False'),
        # S2.1.T12: package-level keys such as moreLeanArgs are allowed
        ('or set(config) - LAKEFILE_KEYS', ''),
        # S2.1.T12: a Lean option may be set to anything
        ('any(k not in LEAN_OPTIONS or v is not False for k, v in options.items())', 'False'),
        # S2.1.T12: a lakefile.lean beside the checked lakefile.toml is allowed
        ('    if (project / "lakefile.lean").exists() or (project / "lakefile.lean").is_symlink():', '    if False:'),
        # S2.1.T12: a symlinked library directory is hashed through
        ('if root.is_symlink() or not root.is_file() or directory.is_symlink():', 'if not root.is_file():'),
        # S2.1.T12: the library may be declared more than once
        ('if (len(entries) != 1 or not isinstance(libs, list)', 'if (not isinstance(libs, list)'),
    ],
}

def run_mutant(item):
    filename, old, new = item
    with tempfile.TemporaryDirectory() as d:
        # The same layout as the repository, so the judge finds the research library at ../../lean.
        copy = Path(d, "skill", "scripts")
        shutil.copytree(ROOT / "skill" / "scripts", copy, ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copytree(ROOT / "lean" / "MathProofLib", Path(d, "lean", "MathProofLib"))
        shutil.copyfile(ROOT / "lean" / "MathProofLib.lean", Path(d, "lean", "MathProofLib.lean"))
        path = copy / "mathproof_core" / filename
        text = path.read_text(encoding="utf-8")
        if text.count(old) != 1:
            return f"{filename}: text not found exactly once: {old[:70]}"
        path.write_text(text.replace(old, new), encoding="utf-8")
        run = subprocess.run([sys.executable, "-m", "unittest", *SUITES], cwd=HERE, capture_output=True, text=True,
                             timeout=180, env={**os.environ, "MATHPROOF_TEST_SCRIPTS": str(copy), "PYTHONDONTWRITEBYTECODE": "1"})
        return None if run.returncode != 0 else f"{filename}: survived: {old[:70]}"


class MutantTests(unittest.TestCase):
    def test_every_mutant_is_caught(self):
        items = [(f, old, new) for f, pairs in MUTANTS.items() for old, new in pairs]
        self.assertGreaterEqual(len(items), 5)
        with ThreadPoolExecutor(4) as pool:
            problems = [p for p in pool.map(run_mutant, items) if p]
        self.assertEqual(problems, [])


if __name__ == "__main__":
    unittest.main()
