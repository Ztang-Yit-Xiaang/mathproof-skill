"""Generate satisfiability goals and record local witnesses for frozen statements (S2.4.T1.1).

The fixed Lean driver derives the goal from the compiled Challenge and checks the witness's type
and axioms. Before that, the witness source gets the checker's scan for kernel-bypassing constructs
(`sorry`, `axiom`, `debug.skipKernelTC`, ...), and after it compiles, the toolchain's `leanchecker`
replays it through the kernel, as `lean_check.py` does for checks. This is the local tier: it
defends against accidents and shortcuts, not against code that tampers with the machine it runs on.
A witness that fails is recorded; an environment failure records nothing.
"""

from __future__ import annotations

import importlib.util
import json
import os
import tempfile
from pathlib import Path

from . import gate, statement
from .events import valid_binders
from .ledger import Ledger

MODES = ("satisfiable", "vacuous")
DRIVER = Path(__file__).resolve().parents[1] / "lean_witness.lean"


class WitnessError(Exception):
    """The witness could not be checked, so there is no result to record."""


class NoStatement(WitnessError):
    """The claim has no usable frozen statement, so there is no goal."""


def _fail(problem: str) -> dict:
    return {"result": "fail", "problem": problem, "goal": "", "axioms": []}


def _lean_check():
    """The checker script shipped beside this package (gate.CHECKER), loaded by path for its scan."""
    spec = importlib.util.spec_from_file_location("mathproof_lean_check", gate.CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_problems(source: bytes) -> list[str]:
    """The checker's scan for constructs that bypass or extend the kernel, outside comments and strings."""
    lean_check = _lean_check()
    try:
        code = lean_check.strip_strings(lean_check.strip_comments(source.decode("utf-8")))
    except UnicodeDecodeError:
        return ["the witness is not UTF-8"]
    return [f"the witness uses {label}" for pattern, label in lean_check.FORBIDDEN_SOURCE if pattern.search(code)]


def _replay(project: Path, env: dict, timeout: int, directory: str) -> str | None:
    """Replay the compiled Witness module through the kernel. Returns the problem, or None."""
    rc, output = statement._run(["lake", "env", "lean", "--print-prefix"], project, env, timeout)
    leanchecker = Path(output.strip().splitlines()[-1] if output.strip() else "", "bin", "leanchecker")
    if rc != 0 or not leanchecker.is_file():
        raise WitnessError("kernel replay unavailable: no leanchecker in the toolchain")
    rc, output = statement._run(["lake", "env", str(leanchecker), "Witness"], project, env, timeout)
    return None if rc == 0 else "kernel replay rejected the witness: " + statement._tail(output, directory)


def _validated(report: object) -> dict:
    """The driver's report, or WitnessError if it is not the shape lean_witness.lean writes."""
    if not (isinstance(report, dict) and report.get("result") in ("pass", "fail")
            and isinstance(report.get("goal"), str) and isinstance(report.get("axioms"), list)
            and all(isinstance(a, str) for a in report["axioms"])
            and (report.get("problem") is None if report["result"] == "pass" else isinstance(report.get("problem"), str))):
        raise WitnessError("the witness driver wrote a malformed report")
    return {k: report[k] for k in ("result", "problem", "goal", "axioms")}


def decl_name(record: dict, mode: str) -> str:
    return record["name"] + ("_witness" if mode == "satisfiable" else "_vacuous")


def _run(record: dict, source: bytes | None, mode: str | None, project: str | Path, timeout: int) -> dict:
    if source is not None:
        scanned = source_problems(source)
        if scanned:
            return _fail("; ".join(scanned))
    project = Path(project).resolve()
    with tempfile.TemporaryDirectory(prefix="mps_witness_") as directory:
        tmp = Path(directory)
        try:
            statement.compile_into(record, project, tmp, timeout)
            env = {**os.environ, "LEAN_PATH": str(tmp)}
            args = ["goal", record["name"]]
            if source is not None:
                (tmp / "Witness.lean").write_bytes(source)
                rc, output = statement._run(
                    ["lake", "env", "lean", f"--root={tmp}", "-o", str(tmp / "Witness.olean"),
                     str(tmp / "Witness.lean")], project, env, timeout)
                if rc != 0:
                    return _fail("the witness does not compile: " + statement._tail(output, directory))
                replayed = _replay(project, env, timeout, directory)
                if replayed:
                    return _fail(replayed)
                args = ["check", record["name"], decl_name(record, mode), mode]
            out = tmp / "witness.json"
            rc, output = statement._run(["lake", "env", "lean", "--run", str(DRIVER), *args, str(out)],
                                        project, env, timeout)
            if rc != 0 or not out.is_file():
                raise WitnessError("the witness driver could not run: " + statement._tail(output, directory))
            report = json.loads(out.read_text(encoding="utf-8"))
            if source is None:
                if not (isinstance(report, dict) and isinstance(report.get("goal"), str)
                        and isinstance(report.get("binders"), list)):
                    raise WitnessError("the witness driver wrote no goal")
                return report
            return _validated(report)
        except (statement.StatementError, OSError, ValueError) as error:
            raise WitnessError(statement._tail(str(error), directory)) from None


def run_goal(record: dict, project: str | Path, timeout: int = 1800) -> dict:
    return _run(record, None, None, project, timeout)


def run_check(record: dict, source: bytes, mode: str, project: str | Path, timeout: int = 1800) -> dict:
    return _run(record, source, mode, project, timeout)


def _statement(ledger: Ledger, claim: str) -> dict:
    try:
        record = statement.load(ledger, claim)
    except statement.StatementError as error:
        raise NoStatement(f"cannot use the frozen statement: {error}") from None
    if record is None:
        raise NoStatement(f"{claim} has no frozen statement; freeze one with `statement` first")
    return record


def goal(ledger: Ledger, claim: str, project: str | Path, runner=run_goal) -> dict:
    return runner(_statement(ledger, claim), project)


def record_binders(ledger: Ledger, claim: str, project: str | Path, runner=run_goal) -> dict:
    record = _statement(ledger, claim)
    frozen = statement.frozen(ledger, claim)[0]
    project = Path(project).resolve()
    report = runner(record, project)
    if not isinstance(report, dict) or not valid_binders(report.get("binders")):
        raise WitnessError("the witness driver wrote malformed binders")
    data = {"statement": frozen["data"]["artifact"],
            "binders": [{k: b[k] for k in ("name", "type", "binder", "prop", "local_head")}
                        for b in report["binders"]],
            "tier": "local", "project": os.path.relpath(project)}
    actor = {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"), "role": "gate", "kind": "runner"}
    return ledger.append("binders", claim, data, actor)


def record_witness(ledger: Ledger, claim: str, file: str | Path, mode: str, project: str | Path,
                   runner=run_check) -> dict:
    if mode not in MODES:
        raise WitnessError(f"unknown witness mode: {mode}")
    record = _statement(ledger, claim)
    frozen = statement.frozen(ledger, claim)[0]
    source = Path(file).read_bytes()
    project = Path(project).resolve()
    report = _validated(runner(record, source, mode, project))
    data = {"goal": report["goal"], "artifact": ledger.put_artifact(source),
            "statement": frozen["data"]["artifact"], "mode": mode, "decl": decl_name(record, mode),
            "result": report["result"], "problem": report["problem"], "axioms": sorted(report["axioms"]),
            "tier": "local", "project": os.path.relpath(project)}
    actor = {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"), "role": "gate", "kind": "runner"}
    return ledger.append("witness", claim, data, actor)
