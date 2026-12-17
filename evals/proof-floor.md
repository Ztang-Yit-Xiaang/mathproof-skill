# External Lean proof comparison

The [proof-floor runner](../scripts/proof_floor.py) compares two ways to choose a proof tactic for a fixed theorem. It reuses the Loop 1 scheduler, context receipts and ledger replay. It does not add authority to a research claim.

## What is measured

Use the validation split from [miniF2F-v2s at the pinned revision](https://github.com/roozbeh-mohit/miniF2F_v2/tree/905eca84f37cf38a49ec54f0f03e7bf99b510168). The [paper by Ospanov, Farnia and Yousefzadeh](https://arxiv.org/abs/2511.03108) describes the dataset. The upstream [license](https://github.com/roozbeh-mohit/miniF2F_v2/blob/905eca84f37cf38a49ec54f0f03e7bf99b510168/LICENSE) is Apache-2.0. The runner requires the exact JSONL digest before it selects any statement. The repository's tests use synthetic data.

The [sampler](../scripts/minif2f_sample.py) takes four validation names each from `mathd_algebra_`, `mathd_numbertheory_` and the remaining entries. Within each stratum, it ranks names by the SHA-256 of UTF-8 `BM-003/v1/` followed by the name. It takes the lowest four. The prover receives the formal theorem, instructions and the history of this attempt. No solutions or informal problem descriptions enter the prompt.

| Rule | Both arms |
|---|---|
| Model | Pinned local Ollama llama3.2:latest, temperature 0.35, context 4,096 |
| Trial | One draft, one review, one revision. Fresh worker contexts with seeds 58, 59 and 60. Alternate which arm goes first. |
| Limits | 224 generated tokens per call, up to 120 seconds per call, 90 seconds per Lean feedback check, 225 seconds per worker, 480 seconds per trial and 12,000 seconds per campaign |
| Proof language | One of eight tactics after introductions. Only the validated menu choice can reach Lean. |
| Score | One point for a complete, replayable trial with a clean final attempt and a fresh local kernel check of the original declaration and ledger type. Timeouts and failed attempts earn zero. |
| Decision | The loop must solve at least two more distinct targets than the baseline, a net gain of 2/12. Count each target once per arm. |

The baseline asks the same local model to review its draft after seeing Lean feedback. Loop 1 asks a challenger to identify the failing obligation, then includes the resulting objections and failure information in the final request. A successful draft alone earns no point. A failed tactic cannot refute a theorem.

## Run locally

Use a separate built copy of the repository's pinned Lean project. Start from the repository root with Python 3.12 and local Ollama available. Keep the downloaded corpus, outputs and ledgers outside Git. The script refuses a different local model digest. Inspect the upstream formal statements before allowing Lean to elaborate them.

```sh
OUT="$(mktemp -d)"
PROJECT=/absolute/path/to/built/lean
curl -fsSL 'https://raw.githubusercontent.com/roozbeh-mohit/miniF2F_v2/905eca84f37cf38a49ec54f0f03e7bf99b510168/datasets/miniF2F_v2s.jsonl' -o "$OUT/v2s.jsonl"
python3 -I -B scripts/pilot_model.py --tags
python3 -I -B scripts/proof_floor.py freeze --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json"
```

Retain the printed plan digest separately. Inspect the plan, declare the margin and record your assessment of informal-to-formal correspondence before generation. Use the new directory for this experiment only.

```sh
PIN=replace_with_retained_plan_digest
python3 -I -B scripts/proof_floor.py run --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json" --pin "$PIN" --run "$OUT/trial"
```

Keep the completion digest separately as well. The replay recomputes the sample and plan, reconstructs role prompts and generation settings, verifies transcript receipts and proof feedback, checks the summaries against the ledgers and rebuilds eligible source files. The worker records a digest of each model request. This binds the requested seed to the transcript but cannot attest what the model server actually did. Replay uses no model. The gate action repeats replay and checks each distinct clean final proof. A failed proof is recorded in the results. If the checker cannot run, no complete score is issued.

```sh
RECEIPT=replace_with_retained_completion_digest
python3 -I -B scripts/proof_floor.py replay --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json" --pin "$PIN" --run "$OUT/trial" \
  --receipt "$RECEIPT"
python3 -I -B scripts/proof_floor.py gate --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json" --pin "$PIN" --run "$OUT/trial" \
  --receipt "$RECEIPT" --out "$OUT/checks"
```

Inspect `checks/results.json`, the generated sources and individual reports. Recheck with a fresh output path. Keep the original runtime when replaying old measurements. A runtime change invalidates its plan hash.

A campaign stops before a shortened final trial. Replay requires the full trial allowance. Each formal row retains the monotonic duration and the span between the first and last ledger timestamps. If either exceeds 480 seconds or the ledger clock moves backwards, the row stays in the denominator and earns zero. Report these rows separately, since a suspended machine can affect one arm more than the other. Both arms treat Lean infrastructure diagnostics, including heartbeat exhaustion, as an unsuccessful worker run. A stored gate result must match the exact target for every attempt that cites it.

## Interpretation

The ledger uses an equivalent universal proposition. Trial feedback uses smaller imports. The final source retains the original theorem statement and opened namespaces, restores full imports and omits the unbounded heartbeat override. A second declaration instantiates the external theorem at the ledger type. The local checker must accept both names on the pinned project. Its default timeout applies separately per distinct source. This is local evidence. The operator, installed packages and model server are trusted.

Report total calls, tokens, missing usage, wall time and checking time per arm. Divide total arm cost by the number of distinct targets proved, leaving the ratio undefined on zero successes. If both arms used the same proof, report its checking cost once for wall time and once per arm for comparison. Keep fidelity judgments separate. A proof about the wrong statement still counts in a formal benchmark and does not solve the informal problem. Public problems can occur in training data. This small validation sample and a bounded tactic menu support a local comparison only.
