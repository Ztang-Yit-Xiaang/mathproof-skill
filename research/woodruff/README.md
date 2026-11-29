# Woodruff survey: research ledger

The research ledger for proving results from David Woodruff, *Sketching as a Tool for Numerical
Linear Algebra* (arXiv 1411.4357), a published survey. Thirteen claims, each with a Lean proof
that passed the local checker on Lean v4.35.0 and `lake comparator` in CI.

- `ledger/`: the hash-chained event log and its content-addressed artifacts.
- `ledger/challenges.json`: the registered Challenge for each claim, by artifact hash.
- `proofs/`: the current proof of each claim that uses the shared research library
  (`lean/MathProofLib`, S2.1.T12), readable. Each is its Challenge with the `sorry` replaced, plus
  the claim's own lemmas in a namespace under `MathProofLib`; the reused layers are imported, not
  copied. The ledger holds the same bytes as the artifacts of the later check events. Theorem 13
  and Lemmas 44 and 45 reuse nothing, so their earlier proofs stand.
- `challenges/`: the same Challenge files, readable. Each is the claim's statement proved by
  `sorry`, exactly as judged by `lake comparator` in the earlier CI runs. Four of them
  (theorems 13 and 14, lemmas 44 and 45) are single-theorem cuts of a two-theorem Statements
  file; the statement text is unchanged.

## Provenance

This ledger is a copy of the working ledger kept outside the repository, with one change: each
check event's `project` field, an absolute local path, is replaced by the repo-relative `lean`.
Every event's `prev` and `hash` were then recomputed, so the chain verifies, but its hashes differ
from the working copy's. Head of the working copy: `262d1bd9…e404`; head of the copy, event 49:
`55f9e36cf23872e2f7ff89980e845ee9dd12871839c1e5e75c27606090c3c8f0`. No other field changed.

Events 50 to 59 were recorded here directly, by `mathproof check --project lean` from the repository
root: one local check of each file in `proofs/`, all passing on checker 2.6 with research library
`d06e91ba…b9ec589`. Head here, event 59:
`4abbd11591d1a231b7f1c43c1535e559ddd5e136b157a4f5d55f61a3dee1a9d0`. Judge version 4 retires the
earlier judge reports, so every claim stands at its local status until the ledger is judged again.

To judge it, dispatch the *Authoritative judge* workflow on `main` with `ledger` set to
`research/woodruff/ledger`, then run `mathproof verify --authoritative`.
