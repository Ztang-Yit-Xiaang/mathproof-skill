# External Lean proof comparison

The [proof-floor runner](../scripts/proof_floor.py) compares two ways to choose a proof tactic for a fixed theorem. It reuses the Loop 1 scheduler, context receipts and ledger replay. It does not add authority to a research claim.

## What is measured

Use the validation split from [miniF2F-v2s at the pinned revision](https://github.com/roozbeh-mohit/miniF2F_v2/tree/905eca84f37cf38a49ec54f0f03e7bf99b510168). The [paper by Ospanov, Farnia and Yousefzadeh](https://arxiv.org/abs/2511.03108) describes the dataset. The upstream [license](https://github.com/roozbeh-mohit/miniF2F_v2/blob/905eca84f37cf38a49ec54f0f03e7bf99b510168/LICENSE) is Apache-2.0. The runner requires the exact JSONL digest before it selects any statement. The repository's tests use synthetic data.

The [sampler](../scripts/minif2f_sample.py) takes four validation names each from `mathd_algebra_`, `mathd_numbertheory_` and the remaining entries. Within each stratum, it ranks names by the SHA-256 of UTF-8 `BM-003/v1/` followed by the name. The default block, 0, takes the lowest four. Block 1 takes positions five through eight in every stratum. Larger nonnegative blocks take the next disjoint groups of four and fail if a stratum has too few cases. The block is part of the plan digest. A declaration may end in a single placeholder after `:= by`, either inline or on an indented line. The sampler removes that exact suffix and applies the legacy sum notation update described below. The prover receives the formal theorem, instructions and the history of this attempt. No solutions or informal problem descriptions enter the prompt.

| Rule | Both arms |
|---|---|
| Model | Pinned local Ollama llama3.2:latest, temperature 0.35, context 4,096 |
| Trial | One draft, one review, one revision. Fresh worker contexts with seeds 58, 59 and 60. Alternate which arm goes first. |
| Limits | 224 generated tokens per call, up to 120 seconds per call, 90 seconds per Lean feedback check, 225 seconds per worker, 480 seconds per trial and 12,000 seconds per campaign |
| Proof language | One of eight tactics after introductions. Only the validated menu choice can reach Lean. |
| Eligibility | A replayable, in-budget trial can nominate a completed draft and a completed revision with clean Lean feedback. The full checker must accept both the original declaration and ledger type for each selected proof. |
| Preservation | Keep the latest verified proof in each trial. Count a problem at most once per arm. Compare against final-only selection on the same trials. |
| Decisions | One recovered Loop 1 target meets the preservation pilot threshold. The separate comparison between arms retains the original net margin of two targets. |

The baseline asks the same local model to review its draft after seeing Lean feedback. Loop 1 asks a challenger to identify the failing obligation, then includes the resulting objections and failure information in the final request. A failed tactic cannot refute a theorem.

## How preservation works

Each worker submits a tactic choice. A clean draft remains eligible if the reviewer or revision worker fails within the trial limit. Replay checks the trial, including the first worker's receipt and generated proof artifact even after a later failure. Only choices from that trial can supply its proof. A clean feedback result alone earns no credit.

The gate reconstructs each eligible source from its pinned statement and validated tactic. It checks each distinct source once, up to two sources per trial. A passing revision wins. If it fails, is missing or has no clean feedback, the passing draft survives. A failed draft cannot displace a passing revision. If neither passes, no proof is selected. A missing check, a wrong declaration or an unavailable checker cannot earn a pass. Checker infrastructure failure interrupts scoring, keeping the existing artifacts available for a new verification run.

The two selectors share the same model responses, feedback and proof checks. The final-only control ignores the draft. Report the number and time of extra draft checks compared with checking revisions alone. Reusing a byte-identical result saves physical checking time and confers no credit on a trial that did not submit that proof.

## Continuing a partial tactic

Use `--experiment continuation` on **every** command from freeze through gate to compare two Loop 1 revision strategies. Choose a fresh block in advance. For example, `--block 2` selects ranks 9 through 12. Omitting the experiment flag selects the existing self-review versus challenger comparison. The plan binds the experiment, order and sample.

Both new arms use a challenger and keep the latest checked proof. Each target has two independent trials with the same seeds and budgets. Within each stratum, sort the four names by the SHA-256 of UTF-8 `BM-003/continue/v1/` followed by the name. The lowest two try continuation first. The others try restart first. Generated worker identifiers are kept in the ledger and excluded from the paired revision prompts.

A draft qualifies for continuation only if the first Lean attempt failed solely with structured `Tactic.unsolvedGoals` errors, the visible feedback contains a goal, and there are no other holes or environment errors. The verifier checks the saved failed source and report and recomputes eligibility. A goal printed alongside a tactic error is insufficient. An unfinished goal can be unchanged from the original.

- **Restart** chooses one replacement tactic after introductions.
- **Continue** keeps the qualifying draft tactic and applies the new choice to all remaining goals using `all_goals`. Without a qualifying draft it follows the same restart path.

Each arm gets one revision. The retained prefix always comes from that trial’s validated draft, never from generated Lean text or a proposed repair. The runner reconstructs both the trial source and full checker source. A partial draft earns no standalone credit. In the completion rows, `partial` records a qualifying tactic and `prefix` records its use in a completed revision.

The gate reports wins from the perspective of continuation. `extension_wins` lists targets won by a checked extension where both arms had the same partial tactic. `continuation_met` requires one or more such wins and zero restart-only wins. The original two-target net margin remains a secondary comparison. Report total trials, matched opportunities, attempts, completions, losses and costs separately. A sample with no qualifying drafts cannot estimate the success rate of extensions.

## Choosing from the remaining goals

Use `--experiment goals` on every command. This compares two continuation policies. Both use the same Loop 1 challenger and keep verified drafts. Both request one tactic on a qualifying partial draft. A failed tactic or environment error never supplies a prefix. On a completed draft that does not qualify, the two arms use the same ordinary revision policy.

- **Free** runs the proposed menu tactic.
- **Guided** selects `norm_num` for a visible numeric relation unless the prefix was already `norm_num`. This conservative text filter requires one goal marker, an ASCII digit on each side, only numeric-expression characters or simple type annotations, a single relation on the last line and fewer than 700 characters of feedback.
- For other goals the guided arm accepts a new proposal. If the model repeats the prefix, use `omega` for a relation in an apparent natural or integer context, `nlinarith` for other single relations and `grind` otherwise. A fallback that would still repeat the prefix changes to `grind` or, after `grind`, to `simp_all`.

Repeating a tactic can be useful. The policy treats repetition as a possible stall. Text classification has no proof authority. The worker transcript keeps the model's original answer. On completed partial revisions, `choice` records the proposal, executed route and rule. The completion row's `answer` is the executed action. Replay recomputes the choice from the original draft feedback, checks the proof source and verifies the closing budget against the worker and trial timers.

Within each stratum the two names with the lowest SHA-256 of UTF-8 `BM-003/goals/v1/` followed by the name run guided first. A matched opportunity requires the same prefix, the same three request hashes and the same proposed tactic. The gate reports `matched`, `changed_choices` and `guided_wins` as target lists. The pilot flag `guidance_met` requires a checked guided-only win on a matched change and no free-only wins anywhere in the sample. The primary denominator still includes every pair. An empty list of changed choices leaves the effect of the rule unmeasured.

## Fixed fallback versus goal guidance

Use `--experiment fallback` on every command to isolate the value of consulting the goal. Both arms keep checked drafts and extend the same kinds of partial proofs. The model receives the same instructions and menu in both arms. The goal-guided arm keeps the rule above.

The **fixed** arm executes any proposal different from the prefix. For an immediate repeat it uses `nlinarith`, switching to `grind` if the prefix itself is `nlinarith`. It ignores the text of the residual goal. The guided arm can also override a non-repeated proposal for a numeric goal. This experiment compares the complete policies.

Balance the order as above with the salt `BM-003/fallback/v1/`. A matched pair requires the same prefix, request hashes and proposal. Compare the **executed** tactics, since the two rules can choose the same fallback. Report agreements and changes separately. `guidance_met` requires a guided-only checked win on a matched change and zero fixed-only wins over the whole block. For multiple blocks, freeze all plans before generation, report the pooled counts with the same rule and keep every pair in the denominator.

For compatibility with Lean 4.35, the sampler updates the separator in simple legacy sums such as `∑ k in S, k` to `∑ k ∈ S, k` before building either view. Keep the pinned input alongside the migrated declaration and disclose any affected targets. Padding after `:= by` is ignored only when extracting the ledger type. The checker still checks the declaration and its binding.

## Does menu order influence the first tactic?

Use `--experiment menu` for all four commands below and run two consecutive fresh blocks. Freeze both plans before starting either block. Use separate paths for each plan, trial directory and check directory. The two blocks together give eight targets in each stratum.

The fixed arm uses the original order throughout. The balanced arm permutes the eight tactics in **both** the opening prompt and the response schema. All other settings, including “Choose the first tactic,” stay the same. Both arms restore canonical order for the challenge and revision, use the fixed continuation rule and keep checked drafts. Later prompts can differ as a result of the first answer and its Lean feedback.

The assignment uses a Williams design. In each stratum across the two blocks, every tactic occupies every position once and immediately precedes each other tactic once. One row reproduces the fixed order, giving three same-menu controls in the 24 pairs. Each block alone is only half of this design.

1. Within each block and stratum, sort names by SHA-256 of UTF-8 `BM-003/menu-row/v1/` plus name. With zero-based rank `r` and stratum index `g`, set `k = (4 * (block % 2) + 2 * g + r) % 8`.
2. Use `W = [0, 1, 7, 2, 6, 3, 5, 4]`. For each value `v` in W, take the canonical tactic at index `W.index((v + k) % 8)`. The resulting menu is pinned in the plan.
3. Separately, run the balanced arm first on the two lowest hashes using the `BM-003/menu/v1/` salt in each group.

The gate reports first-choice counts by position in `positions`, starting with position one. Inspect `reordered`, `changed_openings` and `missing_openings` alongside proof outcomes. Report the pooled net gain on all 24 targets, with a two-target pilot threshold. Report same-menu controls and the 21 reordered cases separately. A position change alone earns no credit. This design measures the prompt and schema together and cannot isolate either effect.

## Does the opening instruction change the result?

Use `--experiment wording` at freeze, run, replay and gate on two consecutive fresh blocks. Freeze both plans before generating any answers. Each target receives the same Williams row in both arms, including its exact JSON enum. The plan stores `menus` and the two `instructions`. Only the opening instruction changes.

- `first` uses “Choose the first tactic.”
- `goal` uses “Select the tactic most likely to solve this goal. List order carries no information.”

Within each block and stratum, run `goal` first on the two lowest hashes with salt `BM-003/wording/v1/`. Both arms then use the canonical order, the same challenger and fixed continuation rule, and retain the latest verified proof. The next requests must match for identical histories. The comparison measures the entire instruction change, including the explicit cue about order.

Report the net number of verified problems (`goal` minus `first`) over all 24 targets. The pilot threshold is two additional verified problems. Compare `positions` and `changed_openings` separately. The fields `from_first` and `to_first` list problems where the selected tactic moved away from or onto the top item. Incomplete pairs appear in `missing_openings` and remain in the proof denominator. All pairs have identical menus, so any mismatch invalidates this comparison.

## Run locally

Use a separate built copy of the repository's pinned Lean project. Start from the repository root with Python 3.12 and local Ollama available. Keep the downloaded corpus, outputs and ledgers outside Git. The commands below use block 1 for the follow-up. Keep the same block for every command. The script refuses a different local model digest. Inspect the upstream formal statements before allowing Lean to elaborate them.

```sh
OUT="$(mktemp -d)"
PROJECT=/absolute/path/to/built/lean
curl -fsSL 'https://raw.githubusercontent.com/roozbeh-mohit/miniF2F_v2/905eca84f37cf38a49ec54f0f03e7bf99b510168/datasets/miniF2F_v2s.jsonl' -o "$OUT/v2s.jsonl"
python3 -I -B scripts/pilot_model.py --tags
python3 -I -B scripts/proof_floor.py freeze --block 1 --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json"
```

Retain the printed plan digest separately. Inspect the plan, declare the margin and record your assessment of informal-to-formal correspondence before generation. Use the new directory for this experiment only.

```sh
PIN=replace_with_retained_plan_digest
python3 -I -B scripts/proof_floor.py run --block 1 --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json" --pin "$PIN" --run "$OUT/trial"
```

Keep the completion digest separately as well. The replay recomputes the sample and plan, reconstructs role prompts and generation settings, verifies transcript receipts and proof feedback, checks the summaries against the ledgers and rebuilds eligible source files. The worker records a digest of each model request. This binds the requested seed to the transcript but cannot attest what the model server actually did. Replay uses no model. The gate action repeats replay and checks eligible drafts and revisions. A failed proof is recorded in the results. If the checker cannot run, no complete score is issued.

```sh
RECEIPT=replace_with_retained_completion_digest
python3 -I -B scripts/proof_floor.py replay --block 1 --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json" --pin "$PIN" --run "$OUT/trial" \
  --receipt "$RECEIPT"
python3 -I -B scripts/proof_floor.py gate --block 1 --data "$OUT/v2s.jsonl" \
  --project "$PROJECT" --plan "$OUT/plan.json" --pin "$PIN" --run "$OUT/trial" \
  --receipt "$RECEIPT" --out "$OUT/checks"
```

Inspect `checks/results.json` and the individual reports. The `selections` list identifies the target, arm, chosen stage and source digest. Its `file` field points to a copy of the checked bytes under `checks/selected/` when a proof exists. The `comparison` and `final_only` fields score the two selection policies. The `recovered` counts measure their difference per arm. In the default experiment, `retention_met` concerns recoveries in Loop 1. Each policy's `margin_met` flag compares the two arms. Recheck with a fresh output path. Keep the original runtime when replaying old measurements. A runtime change invalidates its plan hash.

A campaign stops before a shortened final trial. Replay requires the full trial allowance. Each formal row retains the monotonic duration and the span between the first and last ledger timestamps. If either exceeds 480 seconds or the ledger clock moves backwards, the row stays in the denominator and earns zero. Report these rows separately, since a suspended machine can affect one arm more than the other. Both arms treat Lean infrastructure diagnostics, including heartbeat exhaustion, as an unsuccessful worker run. A stored gate result must match the exact target for every attempt that cites it.

## Interpretation

The ledger uses an equivalent universal proposition. Trial feedback uses smaller imports. Each checker input retains the theorem statement with the documented notation migration and opened namespaces, restores full imports and omits the unbounded heartbeat override. A second declaration instantiates the external theorem at the ledger type. The local checker must accept both names on the pinned project. Its default timeout applies separately per distinct source. This is local evidence. The operator, installed packages and model server are trusted.

Report total calls, tokens, missing usage, wall time and checking time per arm. Divide total arm cost by the number of distinct targets proved, leaving the ratio undefined on zero successes. If both arms used the same proof, report its checking cost once for wall time and once per arm for comparison. Keep fidelity judgments separate. A proof about the wrong statement still counts in a formal benchmark and does not solve the informal problem. Public problems can occur in training data. This small validation sample and a bounded tactic menu support a local comparison only.
