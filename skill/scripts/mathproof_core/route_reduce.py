"""Bounded, diagnostic-preserving reductions for a trusted Lean project.

A reduced example is debugging material. It never replaces the input to the checker.
"""

from __future__ import annotations

import re

_NAMES = re.compile(r"[\w']+")
_BINDER = re.compile(r"([\w' ]+) : (.+)")
_DECL = re.compile(r"^(?:private |protected |noncomputable )*(?:theorem|lemma|example|def|instance)\b")


def focus(report):
    """Prefer a real error, even when Lean supplied no goal markers."""
    if report["errors"]:
        first = report["errors"][0]
        return first, first["message"]
    first = report["goals"][0]
    return first, first["goal"]


def _goal_example(goal, tactic, lines, message):
    """Keep single-line binders needed by the goal/tactic and direct constraints on them.

    This is only a proposal. The caller must reproduce the diagnostic at the copied tactic.
    """
    context, sep, target = goal.rpartition("⊢ ")
    if not sep or not target or "\n" in target:
        return None
    bindings = []
    names = set()
    for line in context.splitlines():
        if line.startswith("case "):
            continue
        match = _BINDER.fullmatch(line)
        if not match or ":=" in line:
            return None
        group, typ = match.groups()
        group = group.split()
        if not group or names.intersection(group):
            return None
        bindings.append((line, group, typ, names.intersection(_NAMES.findall(typ))))
        names.update(group)
    needed = names.intersection(_NAMES.findall(target + " " + tactic))
    for _, group, _, refs in reversed(bindings):
        if needed.intersection(group):
            needed.update(refs)

    params, replacements = [], {}
    for line, group, typ, refs in bindings:
        selected = [name for name in group if name in needed]
        if not selected and refs and refs <= needed:
            selected = group
        replacements[line] = None
        if selected:
            binder = f"{' '.join(selected)} : {typ}"
            replacements[line] = binder
            params.append(f"({binder})")
    imports = []
    for line in lines:
        if line.startswith("import "):
            imports.append(line)
        elif line.strip() and not line.startswith("--"):
            break
    header = " ".join(["example", *params]) + f" : {target} := by"
    fragment = "\n".join([*imports, *([""] if imports else []), header, "  " + tactic, ""])
    # Drop only the omitted local hypotheses and the enclosing proof's case label.
    expected = [replacements.get(line, line) for line in message.splitlines()
                if not line.startswith("case ")]
    return fragment, "\n".join(line for line in expected if line is not None)


def _project(source, report, probe):
    """Ask Lean for the goal before a single-line failing tactic using a disposable hole."""
    if not report["errors"]:
        return None
    error, message = focus(report)
    row, col, end = error["line"], error["column"], error.get("end_column")
    lines = source.splitlines()
    if (row != error.get("end_line") or end is None or not 1 <= row <= len(lines)
            or not 0 < col < end <= len(lines[row - 1])):
        return None
    line = lines[row - 1]
    tactic = line[col:end]
    if line[end:].strip() or line[:col].strip() not in ("", "·") or not tactic.strip():
        return None
    masked = lines.copy()
    masked[row - 1] = line[:col] + "sorry"
    before = probe("\n".join(masked) + "\n")
    if not before:
        return None
    goal = next((g["goal"] for g in before["goals"] if (g["line"], g["column"]) == (row, col)), None)
    proposal = _goal_example(goal, tactic, lines, message) if goal else None
    if not proposal:
        return None
    fragment, expected = proposal
    if len(fragment.encode()) >= len(source.encode()):
        return None
    fresh = probe(fragment)
    if not fresh or not fresh["errors"]:
        return None
    found, detail = focus(fresh)
    if ((found["line"], found["column"]) != (len(fragment.splitlines()), 2)
            or found.get("kind") != error.get("kind") or detail != expected):
        return None
    return fragment, fresh, "goal-example"


def reduce_failure(source, report, probe):
    """Yield progressively smaller reproducers. A None probe signals a spent limit or tool failure."""
    projected = _project(source, report, probe)
    if projected:
        yield projected
        return
    issue, message = focus(report)
    lines = source.splitlines(keepends=True)
    row = issue["line"] - 1
    if not 0 <= row < len(lines):
        return
    # Never delete imports, the nearest declaration header or the original diagnostic span.
    header = next((n for n in range(row, -1, -1) if _DECL.match(lines[n])), None)
    end = max(row + 1, issue.get("end_line", row + 1))
    keep = {i for i, line in enumerate(lines) if line.startswith("import ") or i == header or row <= i < end}
    live = list(range(len(lines)))
    size = max(1, len(lines) // 2)
    while True:
        changed = False
        removable = [i for i in live if i not in keep]
        # Try a trailing block first. It often contains secondary errors.
        for offset in range(0, len(removable), size):
            drop = set(removable[::-1][offset:offset + size])
            trial = [i for i in live if i not in drop]
            fragment = "".join(lines[i] for i in trial)
            fresh = probe(fragment)
            if fresh is None:
                return
            if bool(fresh["errors"]) != bool(report["errors"]) or not (fresh["errors"] or fresh["goals"]):
                continue
            found, detail = focus(fresh)
            if (detail != message or found.get("kind") != issue.get("kind")
                    or [g["goal"] for g in fresh["goals"]] != [g["goal"] for g in report["goals"]]
                    or found["line"] != trial.index(row) + 1 or found["column"] != issue["column"]):
                continue
            live = trial
            changed = True
            yield fragment, fresh, "line-deletion"
        if size == 1 and not changed:
            return
        size = max(1, size // 2)
