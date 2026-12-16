"""Local custody and freeze for finite proof audits. POSIX, trusted single operator."""
import fcntl
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import time

from hard_cases import digest, dumps, require, suite, unique, VERDICTS

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
CHECKER = ROOT / "skill" / "scripts" / "lean_check.py"
DRIVER = CHECKER.with_name("lean_audit.lean")


def read_json(blob):
    def bad_constant(_):
        raise ValueError("invalid JSON number")
    return json.loads(blob, object_pairs_hook=unique, parse_constant=bad_constant)


def write(path, content):
    """Publish once, with no partially readable result or overwrite."""
    temp = path.with_suffix(path.suffix + ".writing")
    with temp.open("xb") as f:
        f.write(content)
        f.flush()
        os.fsync(f.fileno())
    try:
        os.link(temp, path)
    finally:
        temp.unlink()


def save(path, obj):
    write(path, dumps(obj).encode())


def pins():
    files = [SCRIPTS / f"hard_{name}.py" for name in ("audit", "cases", "score", "store", "worker")]
    return {path.name: digest(path.read_bytes()) for path in [*files, CHECKER, DRIVER]}


def check_grid(cases, keys):
    """Require the predeclared 8+24 family design before any live generation."""
    require(len(cases) == len(keys) == 32, "expected 32 cases")
    for split, n in (("dev", 1), ("held", 3)):
        for verdict in VERDICTS:
            for band in ("medium", "hard"):
                count = sum(c["split"] == split and k["verdict"] == verdict and k["band"] == band
                            for c, k in zip(cases, keys))
                require(count == n, "unbalanced split, verdict or difficulty")
    early = sum(c["split"] == "held" and k["step"] is not None and
                k["step"] * 3 <= len(c["steps"]) and len(c["steps"]) - k["step"] >= 3
                for c, k in zip(cases, keys))
    require(early >= 6, "need six early held-out errors")


class Vault:
    """Append access intents before reads. The log covers this CLI, not other processes."""

    def __init__(self, directory, actor):
        self.path = Path(directory).resolve(strict=True)
        require(not self.path.is_relative_to(ROOT) and self.path.is_dir() and
                self.path.stat().st_uid == os.getuid() and not self.path.stat().st_mode & 0o077,
                "use an owner-only directory outside the checkout")
        require(type(actor) is str and 0 < len(actor.strip()) <= 80, "missing operator")
        self.actor = actor
        self.log = self.path / "access.jsonl"

    def record(self, action, pin=None, cases="all"):
        fd = os.open(self.log, os.O_CREAT | os.O_APPEND | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "r+b") as f:
            require(stat.S_ISREG(os.fstat(fd).st_mode), "invalid access log")
            fcntl.flock(fd, fcntl.LOCK_EX)
            prev, i = "0" * 64, 0
            prior = []
            for i, line in enumerate(f, 1):
                entry = read_json(line)
                require(entry["previous"] == prev and type(entry["seq"]) is int and
                        entry["seq"] == i and line.endswith(b"\n"), "broken access log")
                prev = digest(line)
                if entry["pin"] == pin:
                    prior.append(entry["action"])
            row = dict(seq=i + 1, previous=prev, time_ns=time.time_ns(),
                       actor=self.actor, action=action, pin=pin, cases=cases)
            f.write((dumps(row) + "\n").encode())
            f.flush()
            os.fsync(fd)
            return prior

    def read(self, name):
        path = self.path / name
        require(path.is_file() and not path.is_symlink() and path.resolve() == path
                and path.is_relative_to(self.path), "missing or linked evidence")
        return path.read_bytes()

    def prepare(self, cases):
        self.record("author")
        tasks, src = suite(cases)
        keys = [key for _, key, _ in tasks]
        check_grid(cases, keys)
        save(self.path / "cases.json", cases)
        write(self.path / "References.lean", src.encode())
        self.record("prepared", digest(src.encode()))
        return len(cases)

    def check(self, project):
        self.record("check")
        before = pins()
        cases = read_json(self.read("cases.json"))
        tasks, src = suite(cases)
        require(src.encode() == self.read("References.lean"), "reference drift")
        args = [sys.executable, "-B", str(CHECKER), "--project", str(project), "--json"]
        for _, key, _ in tasks:
            decl = "audit_" + key["id"]
            args.extend(["--require", decl, "--require", decl + "_values"])
        proc = subprocess.run([*args, str(self.path / "References.lean")],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=1900)
        if proc.returncode:
            self.record("check rejected")
            save(self.path / f"rejected-{time.time_ns()}.json",
                 {"stdout": proc.stdout.decode(errors="replace"), "stderr": proc.stderr.decode(errors="replace")})
            raise ValueError("Lean reference check failed. See the private rejection report.")
        report = read_json(proc.stdout)
        validate_report(report, tasks)
        require(src.encode() == self.read("References.lean") and before == pins(),
                "reference changed during checking")
        save(self.path / "reference-check.json", dict(source=digest(src.encode()), report=report))
        self.record("checked", digest(dumps(report).encode()))
        return len(tasks) * 2

    def evidence(self):
        blobs = {name: self.read(name) for name in ("cases.json", "References.lean", "reference-check.json")}
        cases = read_json(blobs["cases.json"])
        tasks, src = suite(cases)
        require(src.encode() == blobs["References.lean"], "source changed")
        receipt = read_json(blobs["reference-check.json"])
        require(receipt["source"] == digest(src.encode()), "check belongs to a different input")
        validate_report(receipt["report"], tasks)
        check_grid(cases, [key for _, key, _ in tasks])
        data = []
        for case, (question, key, _) in zip(cases, tasks):
            data.append((case["split"], question, dict(key, verified=True)))
        hashes = {k: digest(v) for k, v in blobs.items()}
        hashes["labels"] = digest(dumps([k for _, _, k in data]).encode())
        return data, hashes

    def freeze(self, config):
        self.record("freeze")
        _, hashes = self.evidence()
        manifest = dict(files=hashes, scripts=pins(), config=config)
        pin = digest(dumps(manifest).encode())
        save(self.path / "manifest.json", manifest)
        self.record("frozen", pin)
        return pin

    def open(self, pin, action):
        prior = self.record(action, pin)
        try:
            raw = self.read("manifest.json")
            require(pin == digest(raw), "unexpected freeze digest")
            require(prior.count("frozen") == 1, "missing freeze record")
            manifest = read_json(raw)
            require(manifest["scripts"] == pins(), "script drift")
            data, hashes = self.evidence()
            require(manifest["files"] == hashes, "evidence drift")
            return manifest["config"], data
        except (ValueError, OSError, KeyError):
            self.record("denied " + action, pin)
            raise


def validate_report(report, tasks):
    require(report["status"] == "PASS" and report["pinned"] is True and
            report["stages"]["replay"]["status"] == "pass" and not report["problems"] and
            report["checker"]["sha256_checker"] == digest(CHECKER.read_bytes()) and
            report["checker"]["sha256_driver"] == digest(DRIVER.read_bytes()), "failed gate")
    names = ["audit_" + k["id"] + suffix for _, k, _ in tasks for suffix in ("", "_values")]
    decls = [d for d in report["declarations"] if d["kind"] == "theorem"]
    require(sorted(d["name"] for d in decls) == sorted(names) and
            all(not d["nonstandard_axioms"] for d in decls), "unverified reference")
