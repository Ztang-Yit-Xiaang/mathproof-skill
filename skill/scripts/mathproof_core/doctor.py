"""Read-only diagnostics for the running skill and its local Lean project."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import runpy
import shutil
import sys
from pathlib import Path
from types import SimpleNamespace

from . import judge, lean_try

SKILL = Path(__file__).resolve().parents[2]
LAUNCHER = SKILL / "scripts" / "mathproof.py"
CACHES = {"__pycache__", ".cache", ".pytest_cache", ".mypy_cache", ".ruff_cache"}
PIN_LABELS = {"toolchain": "Lean toolchain", "mathlib_rev": "Mathlib revision",
              "research_library": "MathProofLib SHA-256"}


def _runtime(root: Path, issues: list[str]) -> tuple[dict[str, str], str | None]:
    """Hash relative names and contents only. Never follow links inside a comparison tree."""
    files = {}
    start = len(issues)

    def visit(directory: Path) -> None:
        for path in directory.iterdir():
            if path.name in CACHES or path.suffix in (".pyc", ".pyo"):
                continue
            name = path.relative_to(root).as_posix()
            try:
                if path.is_symlink():
                    files[name] = "link:" + os.readlink(path)
                elif path.is_dir():
                    visit(path)
                elif path.is_file():
                    files[name] = hashlib.sha256(path.read_bytes()).hexdigest()
                else:
                    issues.append(f"Not a regular file: {path}")
            except OSError as exc:
                issues.append(str(exc))

    try:
        visit(root)
    except OSError as exc:
        issues.append(str(exc))
    manifest = json.dumps(files, sort_keys=True, separators=(",", ":")).encode()
    return files, hashlib.sha256(manifest).hexdigest() if len(issues) == start else None


def _compare(path: Path, files: dict[str, str], issues: list[str]) -> dict:
    other, digest = _runtime(path, issues)
    missing = sorted(files.keys() - other.keys())
    extra = sorted(other.keys() - files.keys())
    changed = sorted(p for p in files.keys() & other.keys() if files[p] != other[p])
    if missing or extra or changed:
        issues.append(f"Skill differs at {path}: {len(missing)} missing, {len(extra)} extra, {len(changed)} changed")
    return {"path": str(path), "runtime_sha256": digest, "ok": digest is not None and not (missing or extra or changed),
            "missing": missing, "extra": extra, "changed": changed}


def _mathlib_olean(project: Path, issues: list[str]) -> Path:
    directory = project / ".lake/packages/mathlib"
    try:
        manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
        package, = (p for p in manifest["packages"] if p.get("name") == "mathlib")
        directory = project / manifest.get("packagesDir", ".lake/packages") / (package.get("dir") or "mathlib")
    except (OSError, ValueError, TypeError, AttributeError, KeyError):
        issues.append("Missing or invalid lake-manifest.json (expected one mathlib package)")
    return directory / ".lake/build/lib/lean/Mathlib.olean"


def _check_project(project: Path, report: dict) -> None:
    issues = report["issues"]
    # run_path also accepts executable directories. Only load the adjacent source file.
    if judge.CHECKER.is_symlink() or not judge.CHECKER.is_file():
        report["checker"]["sha256"] = None
        issues.append(f"Missing or linked checker: {judge.CHECKER}")
        return
    checker = SimpleNamespace(**runpy.run_path(str(judge.CHECKER)))
    report["checker"]["version"] = checker.CHECKER_VERSION
    expected = {"toolchain": checker.LEAN_TOOLCHAIN, "mathlib_rev": checker.MATHLIB_REV,
                "research_library": checker.RESEARCH_LIB_HASH}
    try:
        toolchain, mathlib = checker.project_pins(project)
    except (TypeError, AttributeError):
        # A malformed manifest can make project_pins discard an otherwise readable toolchain.
        pin = project / "lean-toolchain"
        toolchain = pin.read_text(encoding="utf-8").strip() if pin.is_file() else None
        mathlib = None
    except (OSError, ValueError) as exc:
        issues.append(f"Cannot read lean-toolchain: {exc}")
        toolchain = mathlib = None
    actual = {"toolchain": toolchain, "mathlib_rev": mathlib, "research_library": checker.library_hash(project)}
    report["pins"] = {"expected": expected, "actual": actual}
    for key in ("toolchain", "mathlib_rev"):
        if actual[key] != expected[key]:
            issues.append(f"{PIN_LABELS[key]} mismatch: expected {expected[key]}, found {actual[key] or 'unknown'}")
    report["library_problems"] = checker.library_problems(project)
    issues.extend(report["library_problems"])


def _diagnose(args: argparse.Namespace, commands: list[str]) -> dict:
    issues = []
    files, digest = _runtime(SKILL, issues)
    tools = {name: shutil.which(name) for name in ("lean", "lake", "git", "elan", "gh", "ssh-keygen", "claude")}
    tools["python"] = sys.executable
    for name in ("lean", "lake", "git"):
        if not tools[name]:
            issues.append(f"{name} not found on PATH")
    project = (args.project or lean_try.find_project(Path.cwd()) or os.environ.get("MATHPROOF_LEAN_PROJECT")
               or lean_try.DEFAULT_PROJECT)
    project = Path(project).expanduser().resolve()
    if not project.is_dir():
        issues.append(f"Missing Lean project: {project}")
    olean = _mathlib_olean(project, issues)
    built = olean.is_file()
    if not built:
        issues.append(f"Missing built Mathlib: {olean}")
    report = {
        "skill": str(SKILL), "launcher": str(LAUNCHER.resolve()), "project": str(project),
        "mathlib_olean": str(olean), "mathlib_built": built,
        "runtime_sha256": digest, "commands": commands, "tools": tools, "issues": issues,
        "checker": {"path": str(judge.CHECKER), "sha256": files.get("scripts/lean_check.py"), "version": None},
        "judge_version": judge.JUDGE_VERSION, "pins": {}, "library_problems": None,
        "comparisons": [_compare(p.expanduser().resolve(), files, issues) for p in args.compare],
    }
    try:
        _check_project(project, report)
    except Exception as exc:  # A broken local checker must not suppress the rest of the diagnostics.
        issues.append(f"Cannot check project with {judge.CHECKER}: {exc}")
    report["ok"] = not issues
    return report


def _print_report(report: dict) -> None:
    print("mathproof doctor:", "OK" if report["ok"] else "issues found")
    for key in ("skill", "launcher", "project", "runtime_sha256"):
        print(f"{key}: {report[key]}")
    checker = report["checker"]
    print(f"checker: {checker['path']} (version {checker['version']}, SHA-256 {checker['sha256']})")
    print("judge version:", report["judge_version"])
    pins = report["pins"]
    for key, expected in pins.get("expected", {}).items():
        print(f"{PIN_LABELS[key]}: {pins['actual'][key] or 'unknown'} (expected {expected})")
    if report["library_problems"] == []:
        print("MathProofLib checks: OK")
    print("Mathlib built:", "yes" if report["mathlib_built"] else "no", report["mathlib_olean"])
    print("commands:", " ".join(report["commands"]))
    for name, path in report["tools"].items():
        print(f"{name}: {path or 'not found'}")
    for diff in report["comparisons"]:
        state = "match" if diff["ok"] else "issues"
        print(f"compare {diff['path']}: {state} ({diff['runtime_sha256'] or 'unavailable'})")
        for kind in ("missing", "extra", "changed"):
            for path in diff[kind]:
                print(f"  {kind}: {path}")
    for issue in report["issues"]:
        print(f"issue: {issue}")


def _cmd_doctor(args: argparse.Namespace, commands: list[str]) -> int:
    report = _diagnose(args, commands)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        _print_report(report)
    return 0 if report["ok"] else 1


def add_parser(subparsers) -> None:
    parser = subparsers.add_parser("doctor", help="Inspect the installation and Lean project without running tools.",
                                   description="Check the local installation. Exit 0 if healthy, 1 for issues.")
    parser.add_argument("--project", type=Path, metavar="DIR", help="Lean project to inspect.")
    parser.add_argument("--compare", type=Path, metavar="DIR", action="append", default=[],
                        help="Report files missing from, extra in or changed in DIR relative to this skill (repeatable).")
    parser.add_argument("--json", action="store_true", help="Print a JSON report.")
    parser.set_defaults(handler=lambda args: _cmd_doctor(args, sorted(subparsers.choices)))
