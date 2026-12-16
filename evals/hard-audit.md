# Auditing finite proofs

A correct conclusion can have a bad proof. This benchmark checks the first unsupported line, records separately whether the original statement holds, and tests proposed counterexamples against **every** original premise. It compares two reviewers at the same budget. Nothing in the benchmark changes a claim status.

The protocol uses explicit finite integer domains. This makes every line and proposed witness decidable by enumeration. It cannot establish how well a reviewer handles ordinary mathematical prose or statements on infinite domains.

## One synthetic example

```json
{
  "id": "a1b2c3d4e5f6",
  "family": "sign-of-a-product",
  "split": "dev",
  "domain": [[-2,-1,0,1,2],[-2,-1,0,1,2]],
  "given": ["x >= y"],
  "goals": ["x*x >= y*y"],
  "steps": [
    [["H1"],"x-y >= 0"],
    [["1"],"(x-y)*(x+y) >= 0"],
    [["2"],"x*x >= y*y"]
  ],
  "guards": ["x+y >= 0","x < 0","y <= 0"]
}
```

Line 2 loses the sign of the second factor. At `(0, -1)` the premise holds but the goal fails. Adding guard A fixes the inference and retains several admissible inputs. The requested verdict is CONDITIONALLY VALID with first error 2. The original target is false.

Use a JSON array. Give each case an opaque 12-digit lowercase hexadecimal ID and a distinct family slug. Keep related constructions out of the opposite split. The CLI checks unique identifiers and exact repeated questions. A curator must also review semantic overlap and whether the formal representation captures the intended reasoning.

- The domain gives independent axes for `x, y, z, w` in order. Use one to four axes, each a sorted list of 2–9 distinct integers from −100 to 100, at most 81 tuples altogether.
- Supply 1–4 premises, 1–3 goals, 3–10 proof lines and exactly three candidate guards. A line cites only the listed premises (`H1`, …) and earlier lines (`1`, …). An empty citation list requires a grid-wide fact.
- Use a single comparison with `== != < <= > >=`. Terms use variables, integer literals up to 1000 in magnitude, parentheses, unary minus, addition, subtraction, multiplication and nonnegative remainder by a positive literal modulus. The parser rejects arbitrary code. Expressions are bounded in length and syntax size.

## How a case gets a label

Each line is a finite implication from its own citations. Check the implications in order.

1. A failing implication earns INVALID unless exactly one offered guard repairs the whole proof. A qualifying guard must make each inference valid, leave at least two but strictly fewer feasible inputs, and make all goals true under the premises. The guard alone must allow a counterexample. All goals must appear in the proof. An eligible repair earns CONDITIONALLY VALID. Multiple eligible guards invalidate the case.
2. If every inference works, the numbered QED line claims that all goal formulas appeared explicitly. An absent formula earns INCOMPLETE at QED. Coverage is literal. An equivalent paraphrase does not count.
3. Otherwise the proof earns VALID, with no bad step. An empty set of feasible inputs raises the separate vacuity flag.

The generator emits an arithmetic table theorem and a verdict theorem per ID. Lean recomputes every column and independently applies the inference and guard rules. The local checker requires all theorems, the pinned project, replay, and no nonstandard axioms. The Python compiler, mapping to formulas and choice of domains remain part of the trust boundary. This runner refuses an unverified grid before generation. The scorer also reports exclusions when called directly on partially verified test fixtures.

## Rehearse locally

Use Python 3.11+ on a POSIX host, a trusted project built with the repository pins, and an owner-only directory outside the checkout. The rehearsal repeats synthetic templates to exercise dimensions. These are unsuitable for measuring generalization. A genuine campaign needs an independent set of cases. Keep unpublished data and logs outside Git and public CI.

```sh
umask 077
VAULT="$(mktemp -d)"
python3 -B tests/research/hard_fixtures.py > "$VAULT/input.json"
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor curator prepare < "$VAULT/input.json"
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor curator check --project "$PWD/lean"
python3 -I -B scripts/hard_worker.py --tags
```

The design has 8 development and 24 held-out cases. For each verdict supply one development case per band and three held-out cases per band. A hard case has a citation chain of at least four steps and either two premises or three variables at minimum. At least six held-out cases must fail in the first third and have three subsequent lines. Arrange cases before the freeze. The order is retained.

Use the digest of an already installed local `llama3.2:latest` model. Before generation, register the case source, seeds, caps, hypotheses and scoring rules. Retain the printed manifest digest outside the vault in a trusted location. The following limits are examples.

```sh
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor curator freeze \
  --digest "$DIGEST" --seeds 58 151 311 --dev-seconds 6000 --held-seconds 18000
```

Set `PIN` to the printed digest. Run each split once, with development first. The following commands perform inference on the local server and can take hours.

```sh
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor operator run --pin "$PIN" --split dev
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor scorer score --pin "$PIN" --split dev
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor operator run --pin "$PIN" --split held
python3 -I -B scripts/hard_audit.py --vault "$VAULT" --actor scorer score --pin "$PIN" --split held
```

The scorer replays recorded prompts, checks the grid and publishes aggregate JSON without a model call. Save the completion digest independently. An interrupted split remains unscored. Do not retry selected trials. A new campaign needs a new directory and a fresh registration. Keep the same code version for replay.

## Interpretation and limits

The three roles are draft, review and final audit. The middle prompt requests either self-review or a challenge. Both arms receive the same calculator feedback on the draft witness. Each request uses a fresh worker with an empty environment and temporary working directory. The transport uses a fixed loopback endpoint, checks the installed digest before and after generation, and passes no tools. The model sees one question and that trajectory's history. No IDs, keys, reference proofs or other cases are sent.

Use a trusted local operator and model host. The access log records CLI operations. A worker has no model-controlled filesystem interface, but the host processes share user permissions. Direct filesystem access, a malicious operator, a rewritten vault and log, or a dishonest model server need independent controls. The hashes are consistency checks. They are unsigned.

Report joint correct verdict and step by arm and paired differences by family. A win favors the challenger. Failed, malformed and abstaining responses receive zero correctness credit. Separate false acceptance of a flawed proof from endorsement of a false conclusion. Counterexample quality requires the right arity, grid membership, all premises true, and some goal false. The assumption metric grades the exact choice. Free-text explanations require separate review.

The sign test compares non-tied family totals across the paired seeds. The one-sided 95% Clopper–Pearson endpoint counts a defective family once if any repeat falsely accepts it. The binomial interpretation assumes independent families. The fixed strata and repeated prompts limit extrapolation. The null and always-INVALID controls cover verdicts only. Report available token totals as lower bounds when usage is incomplete.
