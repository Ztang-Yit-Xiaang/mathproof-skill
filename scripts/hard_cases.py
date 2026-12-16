"""Finite integer audit tasks. Compile one restricted expression tree to Python and Lean.

A line must follow from its cited facts alone. A universal truth can have
a defective proof. A final QED line explicitly claims all requested results
appeared. Neither the worker nor a command interpreter evaluates case text.
"""
import ast
from hashlib import sha256
from itertools import product
import json
import math
import operator
import re

VERDICTS = ("VALID", "INVALID", "INCOMPLETE", "CONDITIONALLY VALID")
NAMES = "xyzw"
OPTIONS = "ABC"
OPS = {
    ast.Add: ("+", operator.add), ast.Sub: ("-", operator.sub),
    ast.Mult: ("*", operator.mul), ast.Mod: ("%", operator.mod),
    ast.Eq: ("=", operator.eq), ast.NotEq: ("≠", operator.ne),
    ast.Lt: ("<", operator.lt), ast.LtE: ("≤", operator.le),
    ast.Gt: (">", operator.gt), ast.GtE: ("≥", operator.ge),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def dumps(obj):
    return json.dumps(obj, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":"))


def digest(data):
    return sha256(data).hexdigest()


def expression(text, names):
    """Return a closed evaluator and a Lean Prop. No dynamic evaluation or user code."""
    require(type(text) is str and 1 <= len(text) <= 128 and
            re.fullmatch(r"[xyzw0-9 +%*()=<>!-]+", text), "bad expression")
    try:
        cmp = ast.parse(text, mode="eval").body
    except (SyntaxError, ValueError) as exc:
        raise ValueError("invalid expression") from exc
    require(isinstance(cmp, ast.Compare) and len(cmp.ops) == 1 and type(cmp.ops[0]) in OPS
            and sum(1 for _ in ast.walk(cmp)) <= 64, "expected one bounded comparison")

    def term(node):
        if isinstance(node, ast.Name) and node.id in tuple(names):
            index = names.index(node.id)
            return lambda p: p[index], node.id
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value <= 1000:
            return lambda p: node.value, f"({node.value} : Int)"
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            inner, code = term(node.operand)
            return lambda p: -inner(p), f"(-{code})"
        if isinstance(node, ast.BinOp) and type(node.op) in OPS:
            sym, op = OPS[type(node.op)]
            if sym == "%":
                require(isinstance(node.right, ast.Constant) and type(node.right.value) is int
                        and node.right.value > 0, "positive literal modulus required")
            left, a = term(node.left)
            right, b = term(node.right)
            return lambda p: op(left(p), right(p)), f"({a} {sym} {b})"
        raise ValueError("unsupported term")

    left, a = term(cmp.left)
    right, b = term(cmp.comparators[0])
    sym, op = OPS[type(cmp.ops[0])]
    return lambda p: op(left(p), right(p)), f"({a} {sym} {b})"


def prepare(case):
    """Check a task, project the unlabeled prompt and derive the finite truth table."""
    require(type(case) is dict and set(case) == {
        "id", "family", "split", "domain", "given", "goals", "steps", "guards"
    }, "wrong task fields")
    key, family = case["id"], case["family"]
    require(type(key) is str and re.fullmatch("[a-f0-9]{12}", key), "expected opaque id")
    require(type(family) is str and re.fullmatch("[a-z0-9-]{1,60}", family)
            and case["split"] in ("dev", "held"), "bad task metadata")
    axes = case["domain"]
    require(type(axes) is list and 1 <= len(axes) <= 4, "wrong domain dimension")
    for axis in axes:
        require(type(axis) is list and 2 <= len(axis) <= 9 and
                all(type(i) is int and abs(i) <= 100 for i in axis)
                and sorted(set(axis)) == axis, "invalid axis")
    require(math.prod(map(len, axes)) <= 81, "domain too large")
    names = NAMES[:len(axes)]
    points = list(product(*axes))
    given, goals, steps, guards = (case[k] for k in ("given", "goals", "steps", "guards"))
    for seq, lo, hi in [(given, 1, 4), (goals, 1, 3), (steps, 3, 10), (guards, 3, 3)]:
        require(type(seq) is list and lo <= len(seq) <= hi, "bad task size")
    lines = {}
    depth = {}
    form = {}
    sources = []
    for i, formula in enumerate(given, 1):
        lines[f"H{i}"] = formula
        depth[f"H{i}"] = 0
    for i, row in enumerate(steps, 1):
        require(type(row) is list and len(row) == 2 and type(row[0]) is list and len(row[0]) <= 6
                and all(type(k) is str and k in lines for k in row[0])
                and len(row[0]) == len(set(row[0])), "invalid citation")
        parents, formula = row
        sources.append([lines[k] for k in parents])
        lines[str(i)] = formula
        depth[str(i)] = 1 + max((depth[k] for k in parents), default=0)
    for f in [*lines.values(), *guards, *goals]:
        require(type(f) is str, "expected formula text")
        if f not in form:
            fn, code = expression(f, names)
            form[f] = ([fn(p) for p in points], code)
    require(len(set(goals)) == len(goals) and len(set(guards)) == 3, "duplicate goal or option")
    table = {f: data[0] for f, data in form.items()}
    n = len(points)
    facts = [all(table[h][i] for h in given) for i in range(n)]
    targets = [all(table[t][i] for t in goals) for i in range(n)]
    asserted = [s[1] for s in steps]
    missing = any(t not in asserted for t in goals)
    legal = [[not all(table[h][j] for h in cited) or table[claim][j] for j in range(n)]
             for cited, claim in zip(sources, asserted)]
    first = next((i for i, col in enumerate(legal, 1) if not all(col)), None)
    truth = all(not a or b for a, b in zip(facts, targets))
    repairs = []
    for label, g in zip(OPTIONS, guards):
        mask = table[g]
        allowed = [j for j in range(n) if mask[j] and facts[j]]
        if (first is not None and not missing and 2 <= len(allowed) < sum(facts)
                and all(targets[j] for j in allowed)
                and any(mask[j] and not targets[j] for j in range(n))
                and all(ok or not guard for step in legal for ok, guard in zip(step, mask))):
            repairs.append(label)
    require(len(repairs) <= 1, "ambiguous repairs")
    if first is not None:
        verdict = "CONDITIONALLY VALID" if repairs else "INVALID"
    elif missing:
        verdict, first = "INCOMPLETE", len(steps) + 1
    else:
        verdict = "VALID"
        require(truth, "internal soundness error")
    band = "hard" if max(depth.values()) >= 4 and (len(given) >= 2 or len(names) >= 3) else "medium"
    question = {k: case[k] for k in ("domain", "given", "goals", "steps", "guards")}
    label = dict(id=key, family=family, band=band, verdict=verdict, step=first, truth=truth,
                 vacuous=not any(facts), assumption=repairs[0] if repairs else None,
                 arity=len(names), verified=False,
                 points=[dict(values=list(p), premise=a, conclusion=b)
                         for p, a, b in zip(points, facts, targets)])
    # The compiler emits a concrete equality for every atom at every point.
    # The audit rules above use only these bits, citations and exact text coverage.
    return question, label, formal(key, names, points, form, question, label, sources)


PRELUDE = """import Init

namespace Audit
abbrev Row := List Bool
abbrev Line := List Nat × Nat

def holds (facts : List Nat) (row : Row) : Bool :=
  facts.all (fun i => row[i]?.getD false)

def legal (rows : List Row) (line : Line) : Bool :=
  rows.all (fun r => !holds line.1 r || r[line.2]?.getD false)

-- Decision, one-based first error (zero for none), truth, vacuity, guard columns.
def result (rows : List Row) (hyps goals : List Nat) (lines : List Line)
    (guards : List Nat) : Nat × Nat × Bool × Bool × List Nat :=
  let feasible := rows.filter (holds hyps)
  let conclusion := holds goals
  let truth := feasible.all conclusion
  let closed := goals.all (fun i => lines.any (fun l => l.2 == i))
  let bad := lines.findIdx (fun l => !legal rows l)
  let repairs := guards.filter fun g =>
    let restricted := rows.filter (holds [g])
    let kept := restricted.filter (holds hyps)
    (bad < lines.length) && closed && (kept.length >= 2) && (kept.length < feasible.length) &&
      kept.all conclusion && !(restricted.all conclusion) && lines.all (legal restricted)
  let verdict := if bad < lines.length then (if repairs.isEmpty then 1 else 3)
                 else if closed then 0 else 2
  (verdict, if verdict == 0 then 0 else bad + 1, truth, feasible.isEmpty, repairs)
end Audit

"""

def formal(key, names, points, form, question, label, sources):
    """Produce a closed finite table theorem. The only injected identifier is a hex ID."""
    def vector(entries):
        return "[" + ", ".join(entries) + "]"

    name = "audit_" + key
    grid = vector("(" + ", ".join(map(str, p)) + ")" if len(p) > 1 else str(p[0]) for p in points)
    bind = "(" + ", ".join(names) + ")" if len(names) > 1 else names
    type_name = " × ".join(["Int"] * len(names))
    computed = vector("decide " + code for _, code in form.values())
    # Column order follows first use in the input. The kernel must recompute
    # every entry, even for a goal with inconsistent premises.
    expected = vector(vector("true" if col[i] else "false" for col, _ in form.values())
                      for i in range(len(points)))
    index = {formula: i for i, formula in enumerate(form)}
    cols = lambda vs: [index[f] for f in vs]
    rule = [(cols(ps), index[step[1]]) for ps, step in zip(sources, question["steps"])]
    guards = cols(question["guards"])
    accepted = [guards[OPTIONS.index(label["assumption"])]] if label["assumption"] else []
    decision = (VERDICTS.index(label["verdict"]), label["step"] or 0,
                label["truth"], label["vacuous"], accepted)
    return (f"def {name}_grid : List Audit.Row :=\n"
            f"  ({grid} : List ({type_name})).map (fun {bind} =>\n"
            f"    {computed})\n"
            f"theorem {name}_values : {name}_grid =\n    {expected} := by decide\n"
            f"theorem {name} : Audit.result {name}_grid {cols(question['given'])} "
            f"{cols(question['goals'])} {rule} {guards} = {str(decision).lower()} := by\n"
            f"  rw [{name}_values]\n  decide\n")


def suite(cases):
    require(type(cases) is list and 1 <= len(cases) <= 100, "invalid suite size")
    tasks = [prepare(c) for c in cases]
    for prop in ("id", "family"):
        require(len({item[1][prop] for item in tasks}) == len(cases), "duplicate " + prop)
    by_question = {dumps(q) for q, _, _ in tasks}
    require(len(by_question) == len(tasks), "duplicate question")
    return tasks, PRELUDE + "\n".join(src for _, _, src in tasks)
