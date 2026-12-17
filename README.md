# MathProof Skill

[![Validate](https://github.com/Ztang-Yit-Xiaang/mathproof-skill/actions/workflows/validate.yml/badge.svg)](https://github.com/Ztang-Yit-Xiaang/mathproof-skill/actions/workflows/validate.yml)
[![Lean](https://github.com/Ztang-Yit-Xiaang/mathproof-skill/actions/workflows/lean.yml/badge.svg)](https://github.com/Ztang-Yit-Xiaang/mathproof-skill/actions/workflows/lean.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Have a well-defined problem? This skill helps you prove it or disprove it, and checks the answer in Lean.**
>
> A correctness-first AI skill that tries to break a mathematical proof before it accepts it.

**Website:** https://ztang-yit-xiaang.github.io/mathproof-skill/

AI-generated proofs often fail in a dangerous way: the algebra looks polished, but one unsupported implication is quietly buried in the middle. MathProof Skill changes the workflow from “reach the requested conclusion” to “verify that every dependency is earned.”

The reasoning is informal, and an informal audit does **not guarantee correctness**. To check results, the skill uses **Lean 4 with Mathlib**: it formalizes the claim (or its negation), checks that the formal statement says what the informal one says, proves it, and runs a checker that rejects `sorry`, custom axioms, and kernel bypasses. Only a check that passes counts as machine-checked.

<!-- BEGIN portfolio-project-animations -->
## Explore the proof demo

Scroll through a MathProof Skill audit from the user’s prompt to the Lean check. See how the agent catches an unsupported inference about gradient descent, tests it on 125 triples and repairs the proof.

[![A gradient descent audit, three research loops, the verified bound, and examples to try in your agent](docs/portfolio-previews/mathproof-skill.gif)](https://ztang-yit-xiaang.github.io/mathproof-skill/)

[Open the demo](https://ztang-yit-xiaang.github.io/mathproof-skill/) · [Explore the three loops](https://ztang-yit-xiaang.github.io/mathproof-skill/#loops) · [Test the bound](https://ztang-yit-xiaang.github.io/mathproof-skill/#showcase) · [Try another audit](https://ztang-yit-xiaang.github.io/mathproof-skill/#cases) · [Browse the Lean files](lean/MathProofSkill/Evals/)

Filter the triples, compare assumptions, then move the slider to see how the actual gap compares with Lean’s bound. Pick a case study to load its prompt in the setup section.

The page runs the numerical test locally and replays a recorded Lean check. The agent conversation is illustrative. Automated conjecture revision and generalization are planned.
<!-- END portfolio-project-animations -->

<!-- BEGIN demo-gifs -->
## See it run

A real session on [worked example 5](examples/05-lean-checked-refutation.md), the claim "a critical point is a global minimum".

<table>
  <tr>
    <th width="50%">1. Use the skill in the terminal</th>
    <th width="50%">2. Open the overall theorem</th>
  </tr>
  <tr>
    <td><img src="docs/demo/terminal-steps.gif" alt="Terminal: /mathproof-skill request, then mathproof init, claim add, check and status"></td>
    <td><img src="docs/demo/open-theorem.gif" alt="mathproof report, then the Lean file with theorem claim_false and the kernel PASS line"></td>
  </tr>
  <tr>
    <td>Ask with <code>/mathproof-skill</code>. The skill records the claim, runs the Lean checker on the refutation, and reads back the status derived from the ledger.</td>
    <td><code>mathproof report</code> summarizes the record, and the Lean file holds the exact statement and proof the kernel checked.</td>
  </tr>
</table>

### The theorem this session produced

**The submitted argument.** *Let $f:\mathbb{R}\to\mathbb{R}$ be differentiable with $f'(x_0)=0$. Then $x_0$ is a critical point, so $f$ attains its global minimum at $x_0$.*

**Audit.** The first unsupported step is "$x_0$ is a critical point, so $f$ attains its global minimum at $x_0$". Fermat's theorem says that an interior minimum of a differentiable function is a critical point. That is a *necessary* condition. The argument uses its converse, which is not a theorem. So the skill tried to refute the claim, and succeeded.

> **Theorem 1 (a critical point need not be a global minimum).** There exist a differentiable function $f:\mathbb{R}\to\mathbb{R}$ and a point $x_0\in\mathbb{R}$ with $f'(x_0)=0$ such that $f$ does not attain its global minimum at $x_0$. That is, it is false that $f(x_0)\le f(x)$ for all $x\in\mathbb{R}$.
>
> *Proof.* Let $f(x)=-x^2$ and $x_0=0$. We check the three requirements in turn.
>
> 1. *$f$ is differentiable on $\mathbb{R}$.* Fix $x\in\mathbb{R}$. For $h\neq 0$,
>    $$\frac{f(x+h)-f(x)}{h}=\frac{-(x+h)^2+x^2}{h}=\frac{-2xh-h^2}{h}=-2x-h.$$
>    As $h\to 0$ this tends to $-2x$. So $f$ is differentiable at every $x$, with $f'(x)=-2x$.
> 2. *$x_0=0$ is a critical point.* By step 1, $f'(0)=-2\cdot 0=0$.
> 3. *$f$ has no global minimum at $0$.* A global minimum at $0$ would need $f(0)\le f(x)$ for every $x$, in particular for $x=1$. But $f(1)=-1<0=f(0)$, so that inequality fails.
>
> Hence $f$ is differentiable and $f'(0)=0$, yet $f$ does not attain its global minimum at $0$. In fact $f(x)=-x^2\le 0=f(0)$ for all $x$, so $0$ is the global **maximum**. $\blacksquare$

**Repair.** The claim becomes true once $f$ is also convex.

> **Theorem 2.** Let $f:\mathbb{R}\to\mathbb{R}$ be convex and differentiable, and let $f'(x_0)=0$. Then $f(x_0)\le f(y)$ for every $y\in\mathbb{R}$.
>
> *Proof.* Fix $y$. If $y=x_0$ there is nothing to prove. For a convex differentiable function, the derivative at a point is bounded by the slopes of chords through that point:
> $$f'(x_0)\le\frac{f(y)-f(x_0)}{y-x_0}\quad\text{if } x_0<y,\qquad \frac{f(x_0)-f(y)}{x_0-y}\le f'(x_0)\quad\text{if } y<x_0.$$
> Put $f'(x_0)=0$. If $x_0<y$, then $0\le\frac{f(y)-f(x_0)}{y-x_0}$. Multiplying by $y-x_0>0$ gives $f(x_0)\le f(y)$. If $y<x_0$, then $\frac{f(x_0)-f(y)}{x_0-y}\le 0$. Multiplying by $x_0-y>0$ gives $f(x_0)-f(y)\le 0$, which is the same inequality. $\blacksquare$

**Machine check.** In this session the Lean kernel accepted Theorem 1, stated as the negation of the claim. It uses only Lean's standard axioms, and its recorded status is `kernel-passed-local`. Theorem 2 is `isMinOn_of_deriv_eq_zero` in [`Optimization002.lean`](lean/MathProofSkill/Evals/Optimization002.lean), which the eval suite checks in CI. The verdict stays `UNVERIFIED` until a clean-machine check and a signed fidelity review.

**Numerical check in R.** [`check_sample.R`](docs/demo/check_sample.R) tests both theorems numerically. It was recorded in the same ledger with `experiment run --lang r --seed 1`, and `experiment rerun` reproduced it exactly.
- *Theorem 1:* central differences give $f'(0)=0$ at every step size from $10^{-1}$ to $10^{-6}$, while $f(1)=-1<0=f(0)$. On a grid over $[-10,10]$, $f(0)$ is the largest value. The run logs this as one counterexample candidate to the original claim.
- *Theorem 2:* the script draws 1,000 random convex functions and finds each one's critical point $x_0$ by root-finding. Across 200 random $y$ per function, it finds no case with $f(y)<f(x_0)$. The smallest gap $f(y)-f(x_0)$ was $2.2\times10^{-9}\ge 0$.

These runs are evidence, not proof: they don't change the status, and only the Lean check does.

Each step of the proof of Theorem 1 has a matching line in the Lean proof:

| Proof step | Lean line in `claim_false` |
|---|---|
| Assume the claim, aiming for a contradiction | `intro h` |
| 1. $f(x)=-x^2$ is differentiable | `have hd : Differentiable ℝ (fun x => -x ^ 2) := by fun_prop` |
| 2. $f'(0)=0$ | `have hstat : deriv (fun x => -x ^ 2) 0 = 0 := by simp` |
| 3. The claim would give $f(0)\le f(1)$ | `have := h _ hd 0 hstat (mem_univ 1)` |
| That says $0\le -1$, which is false | `norm_num at this` |

<details><summary>Full Lean source (<a href="lean/MathProofSkill/Evals/Optimization001.lean">Optimization001.lean</a>)</summary>

```lean
def Claim : Prop :=
  ∀ f : ℝ → ℝ, Differentiable ℝ f → ∀ x, deriv f x = 0 → IsMinOn f univ x

theorem claim_false : ¬ Claim := by
  intro h
  have hd : Differentiable ℝ (fun x : ℝ => -x ^ 2) := by fun_prop
  have hstat : deriv (fun x : ℝ => -x ^ 2) 0 = 0 := by simp
  have := h _ hd 0 hstat (mem_univ 1)
  norm_num at this
```

</details>

The GIFs are rendered by [`docs/demo/render_gifs.py`](docs/demo/render_gifs.py) from the recorded output in [`docs/demo/session.json`](docs/demo/session.json).
<!-- END demo-gifs -->

## Three nested loops

A single proof attempt is the inner loop. When it fails, the cause may be a missing assumption or a wrong conjecture rather than a missing tactic, so the work moves outward. Every loop reads and writes the same hash-chained ledger. Each loop is labeled with what works today.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/loops/loops-dark.gif">
    <img src="docs/assets/loops/loops-light.gif" width="880" alt="Animated: a pulse of energy runs through three nested loops and their arrows, ending in the shared ledger. Loop 1, proof and falsification (working today): proof construction, then Lean 4 checking and R or Python experiments, with failure, repair, retest, reprove. Loop 2, hypotheses and knowledge (partly today): literature search and conjecture revision with feedback between them. Loop 3, research frontier (planned): generalization that weakens assumptions, strengthens conclusions and restarts the cycle. All loops share one theorem and evidence ledger.">
  </picture>
</p>

| Loop | The question it answers | When it fails, it… | Status |
|---|---|---|---|
| 🟢 **1 · Verification** | Can we prove or disprove this exact claim? | Repairs a lemma, searches for counterexamples, reruns Lean. | Working today |
| 🔵 **2 · Discovery** | Are we pursuing the right theorem, under the right assumptions? | Returns to the literature and the conjecture with what it found. | Partly: literature via `RESEARCH` mode; conjecture revision planned (M2) |
| 🟣 **3 · Generalization** | What deeper or more general result is there? | Poses a new problem and restarts the whole process. | Planned (M3) |

> **Why the middle loop matters.** When Lean can't close a goal, another tactic is often the wrong fix. The goal may need an assumption the statement left out, a lemma under it may be false, or the conjecture itself may need to change. So a failure is recorded, not hidden, and the work can step out to Loop 2 instead of retrying forever.

The energy follows one pass of the work, lighting each box and arrow as it reaches them: proof construction splits into the Lean and R/Python checks, which feed the repair cycle; a lap of Loop 1; new evidence flows up to Literature and Conjectures, which exchange; a lap of Loop 2; Generalization and its three directions; the restart arrow and a lap of Loop 3; and finally the ledger, whose records light up one by one. The diagram is drawn by [`make_loops_svg.py`](docs/assets/loops/make_loops_svg.py) and animated by [`animate_loops.py`](docs/assets/loops/animate_loops.py); the website draws the same structure in HTML, with the same flow animated in CSS.

## Why not just ask an LLM?

A chatbot gives a fluent answer you must still check yourself, and rarely says it is unsure. MathProof Skill adds:

- **The exact first failing step plus a counterexample**, pinpointing where reasoning breaks down rather than offering vague skepticism.
- **A Lean 4 proof or refutation checked by the kernel**, where the checker rejects `sorry`, custom axioms, and `native_decide`.
- **Numerical checks in R** (or Python) that test the math on many random instances. They are seeded and recorded, so anyone can re-run them. They can flag a counterexample, but they never count as a proof.
- **A fidelity check comparing the Lean statement with the original question**, ensuring it cannot quietly prove an easier theorem.
- **Honest labels** (`LEAN-CHECKED (partial)`, `NOT FORMALIZED`, `UNVERIFIED`) instead of a confident guess.

In short: you trust the proof checker, not the prose.

## The core idea

```text
Claim -> Assumptions -> Adversarial audit -> Dependency map
      -> Proof or inspection -> Second audit -> Lean check -> Verdict
```

The distinctive rule is simple:

> When a step is challenged, freeze the proof immediately before that step and re-derive it using only facts already available. Later algebra cannot rescue an unsupported step.

## Ten-second example

**Proposed reasoning**

$$
f'(x)>0 \quad\Longrightarrow\quad f(x)>0.
$$

**Audit: `INVALID`**

The premise establishes that $f$ is increasing, not that its values are positive. Let $f(x)=x$ on $(-2,-1)$. Then $f'(x)=1>0$, while $f(x)<0$ throughout the domain.

## Examples

Each example below is an evaluation case. The Lean code is the file in `lean/MathProofSkill/Evals/`, and the output is from a real run of `skill/scripts/lean_check.py` (paths shortened).

### 1. Refuting a plausible claim: `INVALID` · `LEAN-CHECKED`

> *Claim.* Every continuous function on $(0,1)$ attains a maximum.

**First unsupported step:** applying the extreme value theorem, which needs a compact domain; $(0,1)$ is bounded but not closed. **Counterexample:** $f(x)=x$ has no maximum on $(0,1)$.

```lean
def Claim : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) → ∃ x ∈ Ioo (0 : ℝ) 1, IsMaxOn f (Ioo 0 1) x

theorem claim_false : ¬ Claim := by
  intro h
  obtain ⟨x, ⟨hx0, hx1⟩, hmax⟩ := h id continuousOn_id
  have hy : (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have : (x + 1) / 2 ≤ x := hmax hy
  linarith
```

```text
PASS: lean/MathProofSkill/Evals/Analysis001.lean
  MathProofSkill.Evals.Analysis001.Claim : Prop
    := ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Ioo 0 1) → ∃ x ∈ Set.Ioo 0 1, IsMaxOn f (Set.Ioo 0 1) x
  MathProofSkill.Evals.Analysis001.claim_false : ¬MathProofSkill.Evals.Analysis001.Claim
    axioms: propext, Classical.choice, Quot.sound
```

The checker prints the full body of `Claim`, so the reader can confirm that the refuted statement is the informal one and not a weaker look-alike.

### 2. Accepting a correct proof: `VALID` · `LEAN-CHECKED`

> *Claim.* The square of an even integer is even. *Proof.* $n=2k\Rightarrow n^2=2(2k^2)$.

A skeptical auditor must also accept correct work. The Lean proof follows the informal witness argument, but with one encoding detail the fidelity check catches: Mathlib defines `Even n` as $\exists r,\ n=r+r$, not $n=2r$.

```lean
theorem even_sq (n : ℤ) (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h          -- n = k + k
  exact ⟨2 * k ^ 2, by ring⟩    -- (k + k)^2 = 2k^2 + 2k^2
```

```text
PASS: lean/MathProofSkill/Evals/Number001.lean
  MathProofSkill.Evals.Number001.even_sq : ∀ (n : ℤ), Even n → Even (n ^ 2)
    axioms: propext
```

### 3. A probability trap: `INVALID` · `LEAN-CHECKED`

> *Claim.* For every square-integrable $X$, $\mathbb{E}[X^2]=(\mathbb{E}[X])^2$.

**Counterexample:** $X=\pm1$ with probability $1/2$ each, so $\mathbb{E}[X]=0$ but $\mathbb{E}[X^2]=1$. The Lean file builds that probability space (the uniform measure on `Bool`), proves `X` is in $L^2$, computes both moments, and derives `¬ Claim`:

```lean
theorem mean_X : ∫ b, X b ∂P = 0 := by rw [integral_P]; norm_num [X]
theorem second_moment_X : ∫ b, X b ^ 2 ∂P = 1 := by rw [integral_P]; norm_num [X]

theorem claim_false : ¬ Claim := by
  intro h
  have := h X X_memLp
  rw [mean_X, second_moment_X] at this
  norm_num at this
```

```text
PASS: lean/MathProofSkill/Evals/Probability003.lean
  MathProofSkill.Evals.Probability003.claim_false : ¬MathProofSkill.Evals.Probability003.Claim
    axioms: propext, Classical.choice, Quot.sound
```

### 4. Honest scope: `VALID` · `LEAN-CHECKED (partial: simple graphs)`

> *Claim.* In a finite undirected graph, the degrees sum to twice the number of edges.

Mathlib's `SimpleGraph` has no loops or multi-edges, so the Lean theorem covers only part of the informal claim. The skill reports that instead of claiming full coverage:

```text
PASS: lean/MathProofSkill/Evals/Combinatorics001.lean
  MathProofSkill.Evals.Combinatorics001.handshake : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj], ∑ v, G.degree v = 2 * G.edgeFinset.card
```

| Informal | Lean | Match |
| --- | --- | --- |
| finite graph | `[Fintype V]` | faithful |
| undirected graph | `SimpleGraph V` | **partial**: excludes loops and multi-edges |
| sum of degrees = 2·edges | `∑ v, G.degree v = 2 * G.edgeFinset.card` | faithful |

### 5. Catching a fake proof: checker `FAIL`

A `sorry` hidden behind a custom tactic contains no literal `sorry`, so searching the source does not find it. The axiom audit does:

```lean
macro "trust_me" : tactic => `(tactic| exact sorryAx _ false)
theorem t (n : Nat) : n * 1 = n := by trust_me
```

```text
FAIL: tests/lean_check/fail_hidden_sorry.lean
  ✗ Lean warning: …fail_hidden_sorry.lean:3:8: warning: declaration uses `sorry`
  ✗ t depends on non-standard axioms: sorryAx
```

The same audit rejects custom `axiom`s and `native_decide` (which trusts compiled code). See [`tests/lean_check/`](tests/lean_check/) for every case.

### 6. Basic Optimization Example Proof: the $O(1/k)$ rate of gradient descent · `VALID` · `LEAN-CHECKED`

> *Theorem* (Nesterov, *Lectures on Convex Optimization*, Thm 2.1.14). Let $f$ be convex and differentiable on a real Hilbert space, with $L$-Lipschitz gradient. Gradient descent $x_{k+1}=x_k-\frac1L\nabla f(x_k)$ satisfies
> $$f(x_k)-f(x^\star)\le\frac{L\,\|x_0-x^\star\|^2}{2k}\qquad(k\ge1).$$

The skill proves it in **PROVE** mode as a chain of named lemmas, each mirrored by a Lean theorem:

| Step | Statement | Lean |
| --- | --- | --- |
| Descent lemma | $f(y)\le f(x)+\langle\nabla f(x),y-x\rangle+\frac L2\|y-x\|^2$ | `descent_lemma` |
| First-order convexity | $f(x)+\langle\nabla f(x),y-x\rangle\le f(y)$ | `convex_first_order` |
| Sufficient decrease | $f(x_{k+1})\le f(x_k)-\frac1{2L}\|\nabla f(x_k)\|^2$ | `sufficient_decrease` |
| One-step progress | $f(x_{k+1})-f^\star\le\frac L2(\|x_k-x^\star\|^2-\|x_{k+1}-x^\star\|^2)$ | `one_step` |
| Lyapunov bound | $\Phi_k=k(f(x_k)-f^\star)+\frac L2\|x_k-x^\star\|^2$ is nonincreasing | `lyapunov` |
| Rate | $k(f(x_k)-f^\star)\le\frac L2\|x_0-x^\star\|^2$ | `gd_rate`, `gd_rate'` |

Nothing beyond Mathlib's definitions is assumed: the descent lemma is derived from `LipschitzWith L (∇ f)` with a mean-value argument along the segment, and first-order convexity from `ConvexOn` by restricting $f$ to a line.

```lean
theorem gd_rate' {f : E → ℝ} {L : ℝ≥0} (hL0 : 0 < L) (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) (x : ℕ → E)
    (hx : ∀ k, x (k + 1) = x k - (1 / (L : ℝ)) • ∇ f (x k))
    (hconv : ConvexOn ℝ univ f) {xstar : E} (k : ℕ) (hk : 0 < k) :
    f (x k) - f xstar ≤ L * ‖x 0 - xstar‖ ^ 2 / (2 * k)
```

```text
PASS: lean/MathProofSkill/Evals/Optimization003.lean
  …Optimization003.gd_rate' : … → ConvexOn ℝ Set.univ f → ∀ {xstar : E} (k : ℕ), 0 < k →
      f (x k) - f xstar ≤ ↑L * ‖x 0 - xstar‖ ^ 2 / (2 * ↑k)
    axioms: propext, Classical.choice, Quot.sound
```

**What the formal proof found.** The hypothesis "$`x^\star`$ is a minimizer" is never used: Lean's linter flagged it as unused. The bound holds for every reference point $x^\star$; minimality only matters for reading $f(x_k)-f(x^\star)$ as the optimality gap. The formal theorem omits the hypothesis, which makes it strictly stronger. The fidelity check also caught a junk-value trap: Lean defines $a/0=0$, so the primary theorem is stated division-free and the textbook form is derived only for $k\ge1$.

The full write-up, with proofs of every lemma, the post-audit, and the fidelity table, is [Example 6](examples/06-gradient-descent-rate.md).

More worked audits, including fidelity tables, are in [`examples/`](examples/). [Example 7](examples/07-assumption-that-hurts.md) shows the assumption cost audit rejecting a tempting repair: "assume $A$ invertible" fixes the proof of "$A^2=0 \implies A=0$" only by making its hypotheses unsatisfiable.

## Modes

| Mode | Purpose | Typical output |
| --- | --- | --- |
| `PROVE` | Construct and then attack a proof | Strategy, lemmas, proof, post-audit |
| `AUDIT` | Inspect a supplied proof without silently repairing it | First bad step, diagnosis, verdict, optional repair |
| `EXPLAIN` | Teach a proof while preserving its logic | Typed notation, intuition, step-by-step dependencies |
| `RESEARCH` | Verify named, recent, or uncertain external results | Exact theorem, hypothesis bridge, primary citation |
| `INVESTIGATE` | Keep a durable, re-runnable record of one claim | Ledger of checks and experiments, derived status, `verify` result |

Possible verdicts are `VALID`, `INVALID`, `CONDITIONALLY VALID`, `INCOMPLETE`, and `UNVERIFIED`. Each one also carries a Lean status: `LEAN-CHECKED`, `LEAN-CHECKED (partial: …)`, `LEAN-FAILED`, or `NOT FORMALIZED`.

### `INVESTIGATE`: a record you can re-run

*On `main`, not yet in a release.* For a claim worth keeping, the skill records everything that happens to it in an append-only, hash-chained ledger: Lean checks, numerical experiments, fidelity tables, and notes. The status is derived from that record by the tool. The agent never writes a status, and a status it writes has no effect.

```bash
python3 skill/scripts/mathproof.py init inv
python3 skill/scripts/mathproof.py claim add --dir inv --id inv/c1 --kind theorem --text "The informal claim."
python3 skill/scripts/mathproof.py check --dir inv --claim inv/c1 --polarity claim --decl Full.Name --project <lean-project> File.lean
python3 skill/scripts/mathproof.py experiment run --dir inv --claim inv/c1 --code check.R --lang r --seed 1
python3 skill/scripts/mathproof.py status --dir inv --claim inv/c1
python3 skill/scripts/mathproof.py verify inv
```

- **Polarity is explicit.** A check proves the claim (`claim`), refutes it (`negation`), or proves one `step`. A step never settles the claim.
- **Experiments are evidence, never proof.** A seeded Python or R program is recorded with its code, seed, parameters, environment, and results hash, and `experiment rerun` checks that it reproduces. It can flag a counterexample candidate. It can't raise a status.
- **Replay.** `verify` re-runs Lean checks and verifies the stored files, including agent prompts and transcripts. A successful replay does not attest to an agent's reasoning.
- **Loop 1.** The optional `loop` command alternates a prover and a fresh challenger under a required budget. A checked candidate with a matching unsigned audit can stop at `ready-for-review`. Use the guide below for the evidence format and agent permissions.
- **Verdicts.** A local check can reach `kernel-passed-local`. An attested sandboxed comparator report can reach `judged-unreviewed`. Both still read `UNVERIFIED`. The proof challenge and dependency gates remain open even with signatures.

The full guide is in [`skill/references/investigate.md`](skill/references/investigate.md).

## Lean verification

```bash
python3 skill/scripts/lean_check.py path/to/File.lean --require main_theorem
```

The checker passes only if the file imports nothing beyond the real Lean and Mathlib libraries, the project's packages match their manifest, the file compiles, uses no `sorry`, depends only on the real `propext`, `Classical.choice`, and `Quot.sound` (so no custom `axiom` and no `native_decide`), and survives a replay through Lean's kernel. The audit runs in a separate process, so the file cannot forge the result. It prints each declaration's elaborated statement for comparison with the informal claim, ignoring notation the file defines, along with an explicit form showing hidden instances and numeric types and every definition from the file that the statement depends on, because a passing proof of the wrong statement verifies nothing.

The checker stops accidents, agent shortcuts, and the attacks in `tests/lean_check/`. It is not proof against a deliberately hostile file: compiling Lean runs the file's code as you. See [the trust boundary](skill/references/lean-verification.md#7-trust-boundary).

**Known issue, to be solved: the checker's output can be long.** To show what a statement really means, it prints every definition from the file that the statement depends on, including generated helpers, private definitions, and instances, plus an explicit form of each statement. This is deliberately simple and thorough, but it is cumbersome to read for files with many definitions. We want an easier way to show the same information, and will replace this one when we find it. Until then, read the whole list, because a misleading definition can sit anywhere in it. The skill records that comparison in a fidelity table and flags Lean's junk values (`x / 0 = 0`, truncated `ℕ` subtraction, `deriv` of a non-differentiable function) and Mathlib definitions that bundle extra content.

Without a Lean project at hand, create a pinned one (one-time Mathlib download of several GB):

```bash
python3 skill/scripts/lean_check.py --init ~/proofcheck
```

Requires [elan](https://lean-lang.org/install). The full protocol is in [`skill/references/lean-verification.md`](skill/references/lean-verification.md).

## What it checks

- reversed implications and one-sided “if and only if” proofs;
- missing existence, nonzero, compactness, rank, convexity, or independence assumptions;
- circular dependencies and use of downstream facts;
- approximation or asymptotic claims silently treated as equality;
- invalid exchanges of limits, integrals, derivatives, and expectations;
- matrix-analysis traps such as symmetric versus PSD;
- optimization traps such as stationarity versus global optimality;
- citations whose theorem hypotheses do not match the current problem.

## Repository layout

```text
mathproof-skill/
├── README.md
├── LICENSE
├── CONTRIBUTING.md
├── CITATION.cff
├── skill/                  # Installable, runtime-only skill
│   ├── SKILL.md
│   ├── references/         # Includes lean-verification.md
│   └── scripts/            # lean_check.py, lean_audit.lean, mathproof.py + mathproof_core/ (INVESTIGATE)
├── lean/                   # Lean 4 + Mathlib project; machine-checks every eval case
├── examples/               # Human-readable demonstrations
├── evals/                  # Adversarial benchmark cases, linked to Lean files
├── scripts/                # Eval validation and Lean eval checking
├── tests/lean_check/       # Regression fixtures for the checker
├── tests/research/         # Tests for the ledger, statuses, replay, and experiments
└── launch/                 # Xiaohongshu launch materials
```

## Install

**Claude Code (plugin, one step):**

```text
/plugin install mathproof-skill --marketplace Ztang-Yit-Xiaang/mathproof-skill
```

On older Claude Code versions, run `/plugin marketplace add Ztang-Yit-Xiaang/mathproof-skill` first, then `/plugin install mathproof-skill@mathproof`.

**Every agent on the machine (Claude Code, Codex, Antigravity) plus the Lean project:**

```bash
git clone https://github.com/Ztang-Yit-Xiaang/mathproof-skill.git
cd mathproof-skill && ./scripts/install.sh
```

The installer also links `~/.mathproof/lean`, so the Lean checker works outside the repository. `scripts/uninstall.sh` reverses it.

To identify the running version and detect stale copies, run this from the checkout after installation.

```bash
python3 skill/scripts/mathproof.py doctor --compare "$HOME/.codex/skills/mathproof-skill"
```

Repeat `--compare DIR` for other installations. Use `--project lean` to inspect the checkout's Lean project or omit it to check project discovery from the current directory. Add `--json` for CI. The command reports paths, tool availability, runtime and checker digests, project pins, the MathProofLib source hash and differences from the running skill. It returns 1 on problems. It never installs, builds or runs a model. A clean diagnostic still needs a live import test to confirm the build.

**Manually:** Copy the `skill/` directory into your agent's personal skills directory and name the destination `mathproof-skill`. The resulting install should have `SKILL.md` at its root:

```text
mathproof-skill/
├── SKILL.md
├── references/
└── scripts/
```

Then ask the agent to use `@mathproof-skill` on a proof problem or proof audit.

## Try it

```text
Use @mathproof-skill in AUDIT mode. Number the material steps,
identify the first unsupported step, and do not repair it until after
you give a verdict:

[paste proof]
```

See [`examples/`](examples/) for complete demonstrations.

## Evaluation

The initial benchmark contains valid and invalid proofs across logic, calculus, linear algebra, optimization, probability, approximation, and set reasoning. Each case records:

- expected verdict;
- expected first bad step;
- missing assumption, if any;
- counterexample, if any.

Run the deterministic schema and consistency checks:

```bash
python3 scripts/validate_evals.py
```

Every case is also formalized in `lean/`: valid claims are proved and invalid ones are formally refuted (a few formalizations are explicitly marked `partial`, e.g. one-variable or simple-graph versions). Machine-check them all:

```bash
cd lean && lake exe cache get && cd ..
python3 scripts/check_lean_evals.py
python3 tests/lean_check/run_tests.py   # checker regression tests
python3 tests/lean_check/test_pins.py   # Lean and Mathlib pins agree
python3 -m unittest discover -s tests/research   # INVESTIGATE records and experiments
```

The benchmark tests whether an agent localizes the right failure; it is not evidence that every future verdict is correct.

[Run a paired local proof-loop trial](docs/loop-pilot.md) to compare self-review with a challenger under equal model and Lean budgets. The guide covers frozen inputs, ledger replay, kernel checks and offline scoring.

## Project status

This is experimental. The latest release is `v0.2.2`, and `INVESTIGATE` mode is on `main` for the next one. The immediate goal is to expand the benchmark with independently reviewed valid proofs and subtle research-math failure cases.

Contributions are welcome, especially minimal counterexamples, missing-assumption cases, and valid proofs that prevent the auditor from becoming reflexively negative. See [`CONTRIBUTING.md`](CONTRIBUTING.md).

## Author

**Yit Xiaang Ztang** — [ztangyitxiaang@gmail.com](mailto:ztangyitxiaang@gmail.com)

## License

MIT License. See [`LICENSE`](LICENSE).
