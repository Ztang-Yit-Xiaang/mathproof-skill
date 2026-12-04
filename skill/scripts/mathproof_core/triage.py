"""Precision escalation for recorded numerical violations, without status changes."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
from typing import Any

from .ledger import Ledger


class TriageError(Exception):
    """A check could not evaluate a recorded violation under the triage protocol."""


def _run_check(code: bytes, violation: Any, mode: str, digits: int | None,
               timeout: float) -> dict[str, Any]:
    request = {"violation": violation, "mode": mode, "digits": digits}
    try:
        with tempfile.TemporaryDirectory(prefix="mps_triage_") as directory:
            script = Path(directory) / "check.py"
            script.write_bytes(code)
            run = subprocess.run([sys.executable, str(script)], cwd=directory,
                                 input=json.dumps(request), capture_output=True,
                                 text=True, encoding="utf-8", timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise TriageError(f"{mode} check timed out after {timeout} seconds") from exc
    except (OSError, UnicodeError) as exc:
        raise TriageError(f"{mode} check could not run: {exc}") from exc
    if run.returncode != 0:
        raise TriageError(f"{mode} check exited {run.returncode}: {run.stderr.strip()}")
    try:
        response = json.loads(run.stdout)
    except ValueError as exc:
        raise TriageError(f"{mode} check returned invalid JSON: {exc}") from exc
    if not isinstance(response, dict):
        raise TriageError(f"{mode} check must return a JSON object")
    return response


def _evaluate(code: bytes, violation: Any, require_exact: bool,
              timeout: float) -> tuple[str, str, list[dict[str, Any]]]:
    modes = [("exact", None)]
    if not require_exact:
        modes += [("interval", None), ("decimal", 50), ("decimal", 100)]
    evidence = []
    method = None
    decimal_margins = []
    for mode, digits in modes:
        response = _run_check(code, violation, mode, digits, timeout)
        evidence.append({"mode": mode, "digits": digits, "response": response})
        if set(response) == {"unsupported"} and response["unsupported"] is True:
            continue
        fields = ("lo", "hi") if mode == "interval" else ("margin",)
        if set(response) != set(fields):
            raise TriageError(f"{mode} check must return {', '.join(fields)} as strings or unsupported")
        if any(not isinstance(response[field], str) for field in fields):
            raise TriageError(f"{mode} check needs strings; exact values cannot be JSON numbers")
        try:
            values = [Decimal(response[field]) if mode == "decimal" else Fraction(response[field])
                      for field in fields]
        except (ValueError, ZeroDivisionError, InvalidOperation) as exc:
            raise TriageError(f"{mode} check returned an invalid numeric string") from exc
        method = mode
        if mode == "exact":
            classification = "numerical-artifact" if values[0] > 0 else "strong-candidate"
            return classification, method, evidence
        if mode == "interval":
            lo, hi = values
            if lo > hi:
                raise TriageError("interval check needs lo <= hi")
            if hi <= 0:
                return "strong-candidate", method, evidence
            if lo > 0:
                return "numerical-artifact", method, evidence
        else:
            if not values[0].is_finite():
                raise TriageError("decimal check needs a finite margin")
            decimal_margins.append(values[0])
    if method is None:
        raise TriageError("exact check is unsupported" if require_exact else "every check mode is unsupported")
    classification = ("numerical-artifact" if len(decimal_margins) == 2
                      and all(margin > 0 for margin in decimal_margins) else "candidate")
    return classification, method, evidence


def triage(ledger: Ledger, experiment_seq: int, check_path: str | os.PathLike[str],
           violation_index: int | None = None, require_exact: bool = False,
           timeout: float = 60) -> list[dict[str, Any]]:
    """Evaluate all selected violations before storing the script and triage events."""
    experiment = next((event for event in ledger.read() if event["seq"] == experiment_seq), None)
    if experiment is None:
        raise TriageError(f"no event with seq {experiment_seq}")
    if experiment["kind"] != "experiment":
        raise TriageError(f"event {experiment_seq} is not an experiment event")
    violations = experiment["data"].get("violations", [])
    if violation_index is not None and (type(violation_index) is not int
                                        or not 0 <= violation_index < len(violations)):
        raise TriageError(f"violation index out of range: {violation_index}")
    indices = range(len(violations)) if violation_index is None else [violation_index]
    try:
        code = Path(check_path).read_bytes()
    except OSError as exc:
        raise TriageError(f"could not read check script: {exc}") from exc
    results = []
    for index in indices:
        classification, method, evidence = _evaluate(code, violations[index], require_exact, timeout)
        results.append({"experiment_seq": experiment_seq, "violation_index": index,
                        "violation": violations[index], "classification": classification,
                        "method": method, "evidence": evidence, "require_exact": require_exact})
    check_hash = ledger.put_artifact(code)
    actor = {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"),
             "role": "cli", "kind": "self-declared"}
    for data in results:
        data["check_hash"] = check_hash
        ledger.append("triage", experiment["claim"], data, actor)
    return results
