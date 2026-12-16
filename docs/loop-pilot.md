# Measuring a local proof loop

A paired trial compares two ways to spend three calls on the same argument. The baseline asks a prover to review its draft. The loop gives the review to a challenger and passes any objections and failed routes to a fresh prover. Both arms use a fresh process for every role, the same local model and seeds, and the same Lean feedback limits. These are constrained policies. The result measures the combined prompts and handoffs.

## Before running

Use a trusted, built Lean project with the repository pins, a checkout containing failed-route memory and a local Ollama server with an already installed local model. Keep the runtime and project unchanged throughout. The scripts contact only the loopback endpoint on port 11434. They do not install models. Use only data approved for the server and machine. Treat targets, runtime and project as executable input. Keep private work outside version control.

Decide the cases, trusted formal targets, reference key, model digest, trial order, budgets, scoring rule and any decision margin before generation. Preserve their hashes separately. For an actual held-out test, put the labels outside the workers' environment. Filtering a prompt alone does not enforce access control.

Here is one synthetic case for testing the plumbing. Use separate files.

**cases.jsonl**

```json
{"id":"example-1","claim":"Adding zero to a natural leaves it unchanged.","proof_steps":["Fix a natural n.","Use the additive identity."]}
```

**targets.json**

```json
{"example-1":"∀ n : ℕ, n + 0 = n"}
```

**key.json** stays with the scorer.

```json
[{"id":"example-1","argument":"VALID","first_bad_step":null,"vacuous":false,"claim_truth":"true"}]
```

Steps start at 1. Choose an argument label from `VALID`, `INVALID`, `INCOMPLETE` and `CONDITIONALLY VALID`. Record the truth of the unconditional formal target separately as `true`, `true vacuously`, `false` or `false without sign check`. A true conclusion can have a defective proof.

## Run, verify and score

From the checkout, use `python3 -I -B scripts/pilot_model.py --tags` to inspect installed local models. Set `MODEL` and `DIGEST` to one returned name and its 64-character SHA-256. Set `DATA` to the input directory and `OUT` to a new private output directory. The commands below illustrate a single-case trial. Size the time cap before a larger run.

```sh
python3 -I -B scripts/loop_pilot.py --project lean \
  --cases "$DATA/cases.jsonl" --targets "$DATA/targets.json" --out "$OUT" \
  --model "$MODEL" --digest "$DIGEST" --seeds 58,151,311 --campaign-seconds 3000
python3 -I -B scripts/pilot_verify.py "$OUT" --project lean \
  --cases "$DATA/cases.jsonl" --targets "$DATA/targets.json" --gate-out "$OUT/gate"
python3 -I -B scripts/pilot_score.py "$OUT/rows.json" "$DATA/key.json" 58,151,311
```

Pass the same `--runtime CHECKOUT` to generation and verification if the runtime is in another checkout. The agent selects from a fixed tactic menu or a bounded integer witness. Only this typed choice enters Lean. The model sees one case, the target, instructions and its current trajectory's history. Each arm gets at most 480 seconds and three calls, with seeds incremented by stage. Each call gets 120 seconds, 224 output tokens, a 4,096-token context and temperature 0.35. The two prover attempts can each spend up to 90 seconds on Lean diagnostics. No reducer probes run. First arm alternates by case and seed index. Keep the same hardware and avoid competing workloads.

The launcher uses a new ledger for every trajectory. It publishes `rows.json` after the grid finishes and pins and deadline are checked. A complete grid with failed trajectories returns exit 1. Keep those failures in the denominator. Exit 2 or a missing `rows.json` requires investigation. Never score a partial run or retry selected rows. A subprocess timeout can take extra time to clean up. Record the actual elapsed time and the server's token counts. Prefix caching can affect counts. Missing counts make the reported totals lower bounds.

The verifier checks the manifest, ledgers, recorded roles and prompts, source bytes and score inputs. It compares self-reported elapsed time to receipt durations. These consistency checks assume an honest local operator and stable model service. They cannot authenticate a rewritten directory. With `--gate-out`, it also checks each distinct clean final source once under the full original header. This is separate local work with separate timings. Check `results.json` for passing proof hashes. No candidate creates a signed or authoritative verdict.

## Read the results

The offline scorer requires a complete case × seed × arm grid and never calls a model. Run it only after verification. A paired win requires the later arm alone to get all four fields correct, namely argument verdict, first bad step, vacuity and claim polarity. A failed or abstaining answer earns no correctness credit. Null and always-invalid controls cover verdicts only.

- `candidate` counts clean final Lean feedback under reduced imports. A proof needs a separate passing gate result for its source. When extending the tactic menu, treat `apply?` suggestions with care. Lean may exit successfully after inserting a placeholder. If Lean reports `hasSorry` without any visible goals or errors, `lean try` preserves the warning, adds a `mathproof.incompleteProof` diagnostic and returns exit 1.
- `false_accept` counts a VALID answer or a claim polarity on a false original, including an abstention that chooses claim polarity. `false_promotion` tracks authoritative headlines that should be impossible in this local trial.
- `changed` compares initial and final proof source bytes. It does not grade a change of opinion or attribute causation.
- `open_patches` counts outstanding findings. The three-call policy ends before a fresh challenger can certify a repair.
- `missing_tokens` counts trajectories with incomplete usage. Totals include all available counts.

Report proof checking, informal fidelity and usefulness for the intended research question separately. Free-text repairs and counterexamples need independent evaluation. These experiments cannot establish generalization or replace a blinded review.
