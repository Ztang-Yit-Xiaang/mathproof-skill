"""Read-only, file-based Lean diagnostics and remaining proof goals."""

from __future__ import annotations

import json
import math
import os
import shutil
import signal
import subprocess
import tempfile
import time
from pathlib import Path

# The same default as lean_check.py; mathproof_core imports only the standard library.
DEFAULT_PROJECT = Path.home() / ".mathproof" / "lean"


def find_project(start: Path) -> Path | None:
    """The nearest directory up from `start` with a lakefile, else $MATHPROOF_LEAN_PROJECT or the default."""
    env = os.environ.get("MATHPROOF_LEAN_PROJECT")
    for directory in [start, *start.parents, *([Path(env).expanduser()] if env else []), DEFAULT_PROJECT]:
        if any((directory / name).is_file() for name in ("lakefile.toml", "lakefile.lean")):
            return directory.resolve()
    return None


def run_stage(cmd: list[str], cwd: Path, deadline: float) -> subprocess.CompletedProcess | None:
    """Run `cmd`, or return None when the deadline passes. `lake env` starts Lean as a child, so a
    timeout kills the whole process group."""
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            start_new_session=True)
    try:
        stdout, stderr = proc.communicate(timeout=max(1.0, deadline - time.monotonic()))
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        return None
    return subprocess.CompletedProcess(cmd, proc.returncode, stdout, stderr)


def parse_messages(output: str, file: str) -> list[dict]:
    """Keep Lean's JSON diagnostics, ignoring Lake's non-JSON output."""
    messages = []
    for line in output.splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            continue
        if not isinstance(message, dict) or message.get("severity") not in ("error", "warning", "information"):
            continue
        pos = message.get("pos", {})
        end = message.get("endPos") or pos
        messages.append({"file": str(file), "line": pos.get("line", 1), "column": pos.get("column", 0),
                         "end_line": end.get("line", pos.get("line", 1)),
                         "end_column": end.get("column", pos.get("column", 0)),
                         "severity": message["severity"], "kind": message.get("kind", ""),
                         "message": message.get("data", "")})
    return messages


def try_file(file: str | Path, project: str | Path | None = None, timeout: float = 300) -> dict:
    """Elaborate a temporary copy; this report never records a verification result."""
    start = time.monotonic()
    report = {"backend": "file", "file": str(file), "errors": [], "warnings": [], "goals": [],
              "environment_error": None, "seconds": 0.0}
    try:
        if not math.isfinite(timeout) or timeout <= 0:
            raise ValueError("timeout must be a positive, finite number")
        source = Path(file).resolve()
        content = source.read_bytes()
        directory = Path(project).expanduser().resolve() if project is not None else find_project(source.parent)
        if directory is None:
            raise ValueError("no Lean project found; use --project DIR")
        if shutil.which("lake") is None:
            raise ValueError("lake is not on PATH")
        with tempfile.TemporaryDirectory(prefix="mps_try_") as work:
            target = Path(work) / "Proof.lean"
            out = Path(work) / "report.json"
            target.write_bytes(content)
            driver = Path(__file__).resolve().parents[1] / "lean_try.lean"
            cmd = ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "--run", str(driver), str(target), str(out)]
            proc = run_stage(cmd, directory, start + timeout)
            if proc is None:
                raise ValueError(f"Lean timed out after {timeout:g}s")
            if proc.returncode != 0 or not out.is_file():
                detail = (proc.stderr + proc.stdout).strip()
                raise ValueError(detail or f"Lean exited with code {proc.returncode}")
            data = json.loads(out.read_text(encoding="utf-8"))
            messages = parse_messages("\n".join(json.dumps(m) for m in data["messages"]), str(file))
            report["errors"] = [m for m in messages if m["severity"] == "error"]
            report["warnings"] = [m for m in messages if m["severity"] == "warning"]
            report["goals"] = [{**g, "file": str(file)} for g in data["goals"]]
            # A partial suggestion from apply? can insert sorry without a source
            # marker for the goal collector. Preserve Lean's own warning and
            # report why this otherwise clean run is incomplete.
            if not report["goals"] and not report["errors"]:
                for warning in report["warnings"]:
                    if warning["kind"] == "hasSorry":
                        report["errors"].append({
                            **warning, "severity": "error", "kind": "mathproof.incompleteProof",
                            "message": "Incomplete proof. Lean reported a placeholder without a source goal.",
                        })
    except (OSError, ValueError, KeyError, TypeError) as error:
        report["environment_error"] = str(error)
    report["seconds"] = round(time.monotonic() - start, 3)
    return report
