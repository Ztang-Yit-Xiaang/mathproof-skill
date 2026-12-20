# Evaluation suite

The [external Lean proof comparison](proof-floor.md) runs a matched model-plus-Lean baseline and Loop 1 on a pinned miniF2F-v2s validation sample. It retains the latest locally checked proof of each original statement and compares against final-only selection on the same attempts. A separate continuation experiment holds the challenger fixed and tests whether a second tactic should start over or finish the remaining goals. The goal-guided comparison keeps continuation fixed and tests when a rule should change the model’s proposed second tactic. The fixed fallback experiment tests whether reading the remaining goal adds anything beyond avoiding an immediate repeat with a predetermined tactic. The [menu experiment](proof-floor.md#does-menu-order-influence-the-first-tactic) counterbalances opening tactic positions while holding the fallback fixed. The [wording experiment](proof-floor.md#does-the-opening-instruction-change-the-result) holds both menus and both response schemas identical and varies only the first instruction.

For the separate [finite proof audit](hard-audit.md), use the paired local runner. It checks first errors, missing conditions and proposed counterexamples with frozen labels. The original 22-case suite below is unchanged.

`cases.jsonl` contains one self-contained proof-audit case per line.

## Fields

| Field | Meaning |
| --- | --- |
| `id` | Unique stable case identifier |
| `title` | Human-readable label |
| `domain` | Primary mathematical area |
| `claim` | Claim the proof attempts to establish |
| `proof_steps` | Ordered material steps; indexing starts at 1 |
| `expected_verdict` | One of the five skill verdicts |
| `expected_first_bad_step` | First false or unsupported step, or `null` |
| `missing_assumption` | Weak natural missing condition, or `null` |
| `counterexample` | Explicit counterexample, or `null` |
| `notes` | Short grading clarification |
| `lean` | Optional. Machine-checked formalization; see below |

The benchmark mixes invalid (14) and valid (8) arguments, so a model cannot score well by rejecting everything. It has no `CONDITIONALLY VALID` or `INCOMPLETE` cases yet; contributions of those, and of harder cases in general, are especially welcome.

## Running models

`scripts/run_benchmark.py` sends every case to a model with and without the skill's instructions and scores the verdict and first bad step. Results and every raw answer are in [`results/`](results/README.md). On the first 21 cases, current models already scored 19–21/21 either way, so this set is too easy to show the skill's effect on informal verdicts.

## Lean formalizations

The optional `lean` object links a case to a file under `lean/`:

| Key | Meaning |
| --- | --- |
| `file` | Path from the repository root, e.g. `lean/MathProofSkill/Evals/Logic001.lean` |
| `declarations` | Names the checker must find (the main theorem, refutation, or witness facts) |
| `formalization` | `faithful`, `instance` (a specific case; refutations only), or `partial` (a strict special case) |
| `scope_note` | What the formalization covers or leaves out; required for `partial` |

`validate_evals.py` checks that the file exists and declares every listed name. `check_lean_evals.py` compiles each file and runs the axiom audit:

```bash
python3 scripts/check_lean_evals.py        # all cases
python3 scripts/check_lean_evals.py logic-001 linear-002
```

Every case currently has a passing formalization. A `VALID` case may not use an `instance` formalization.

## Suggested scoring

- verdict accuracy;
- first-error localization accuracy, conditional on an invalid or incomplete case;
- missing-assumption identification;
- counterexample validity;
- false-rejection rate on `VALID` cases.

Use exact-match scoring only for IDs, verdicts, and step numbers. Grade free-text diagnoses semantically and verify every generated counterexample independently.
