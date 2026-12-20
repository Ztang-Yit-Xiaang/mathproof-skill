"""Deterministic validation sample of miniF2F-v2s. No network, test prompts or solutions."""
from __future__ import annotations

import hashlib
import json
import re

REVISION = "905eca84f37cf38a49ec54f0f03e7bf99b510168"
URL = f"https://raw.githubusercontent.com/roozbeh-mohit/miniF2F_v2/{REVISION}/datasets/miniF2F_v2s.jsonl"
SHA256 = "c22f9f7fbd72fda095c0284a891d97bd97b3e48ed413ac518de7fca49d5fcaa5"
OPEN = "open BigOperators Real Nat Topology Rat"
HEADER = "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 0\n\n" + OPEN + "\n\n"
# Retain the namespaces and put a finite heartbeat limit on every tactic.
PREFIX = HEADER.replace("set_option maxHeartbeats 0\n\n", "")
GROUPS = ("mathd_algebra_", "mathd_numbertheory_", "other")


def group(name):
    return next((g for g in GROUPS[:-1] if name.startswith(g)), GROUPS[-1])


def draw(items, block=0):
    """Return a disjoint block of four rows per stratum in the fixed hash order."""
    if type(block) is not int or block < 0:
        raise ValueError("invalid sample block")
    start = 4 * block
    rows = [r for r in items if r["split"] == "valid"]
    if len({r["name"] for r in rows}) != len(rows):
        raise ValueError("duplicate validation name")
    selected = []
    for category in GROUPS:
        pool = [r for r in rows if group(r["name"]) == category]
        if len(pool) < start + 4:
            raise ValueError("undersized stratum")
        pool.sort(key=lambda r: hashlib.sha256(("BM-003/v1/" + r["name"]).encode()).digest())
        selected.extend(pool[start:start+4])
    return selected


def proposition(name, raw):
    """Translate only the pinned sample's explicit binders for the claim ledger.

    The proof gate uses the original header and checks the bridge to this type.
    """
    # Only the ledger parser ignores padding after "by". Keep the original
    # spacing in the declaration sent to the model and the final checker.
    raw = raw.rstrip(" \t")
    if (not re.fullmatch("[a-z][a-z0-9_]*", name) or not raw.startswith("theorem " + name)
            or not raw.endswith(":= by") or raw.count(":=") != 1):
        raise ValueError("unexpected declaration")
    tail = raw[len("theorem " + name):-len(":= by")].strip()
    depth = 0
    for i, ch in enumerate(tail):
        if not depth and ch == ":":
            args, goal = tail[:i].strip(), tail[i+1:].strip()
            if not goal:
                break
            return ("∀ " + args + ", " if args else "") + goal
        if not depth and not ch.isspace() and ch != "(":
            break
        depth += (ch == "(") - (ch == ")")
    raise ValueError("unsupported binder syntax")


def sample(raw, block=0):
    # Check the bytes first. Input files can contain executable Lean source.
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("source digest mismatch")
    result = []
    for r in draw(map(json.loads, raw.splitlines()), block):
        if r["header"] != HEADER:
            raise ValueError("unexpected header")
        # Some pinned statements include a placeholder in the proof slot.
        # Accept only the two terminal placeholder spellings after "by".
        name = r["name"]
        theorem = r["formal_statement"]
        suffix = " sorry" if theorem.endswith(":= by sorry") else "\n  sorry"
        theorem = theorem.removesuffix(suffix)
        # Lean 4.35 removed the old big-operator separator. Limit the migration
        # to a single simple identifier directly after the summation symbol.
        theorem = re.sub(r"∑ ([a-zA-Z][a-zA-Z0-9_]*) in ", r"∑ \1 ∈ ", theorem)
        result.append(dict(name=name, stratum=group(name), theorem=theorem,
                           prop=proposition(name, theorem), informal=r["informal statement"]))
    return result
