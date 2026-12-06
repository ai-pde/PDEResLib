# Instances on the bundled spaces (2026-11-28)

## Problem

Instance search on the bundled spaces (`WkpSpace`, `WkpZero`/`H1Zero`, `HkNeg`/`H1Neg`) was
pathologically slow on `EuclideanSpace ℝ (Fin d)` with `volume`, and fast on a general `E`.
Examples: `InnerProductSpace ℝ (H1Zero volume Ω ℝ)`, `IsBoundedSMul`/`ContinuousAdd` on
`WkpSpace volume Ω 2 1 ℝ`, `positivity` on `‖T‖`. Consumers had worked around it with
`synthInstance.maxHeartbeats`, pinned local instances and explicit `@`-terms (14 sites).

## Causes

1. **Two Mathlib instances of `InnerProductSpace ℝ ℝ`.** `RCLike.innerProductSpace` and
   `RCLike.toInnerProductSpaceReal` agree only at default transparency. Top-level and nested
   searches picked different ones, so `PiLp.innerProductSpace` produced two values of
   `InnerProductSpace ℝ ℝᵈ`. Instance arguments that do not occur in an instance's type
   (e.g. `[InnerProductSpace ℝ E]` on the `WkpSpace` and Frobenius instances) are re-searched at
   every use, and comparing the two copies unfolds the nested PiLp/Lp/Frobenius structure. On a
   general `E` the instance is a local hypothesis, so there is only one copy.
2. **Diamonds in `Basic/Zero.lean`.** `WkpZero`'s normed space was found through
   `Submodule.normedSpace`, its inner-product space was built over a hand-made normed group, and
   the two agree only after unfolding the `WkpSpace` norm.

## Fix (no norm changed, no statement changed)

* `Basic/Defs.lean`: shortcut instance `instInnerProductSpaceRealReal : InnerProductSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal`, so every search returns the same term.
* `Basic/Zero.lean`: one normed group (`NormedAddCommGroup.ofSeparation` over the submodule
  seminorm), a shortcut seminormed instance pointing to it, the scalar normed space declared
  first and the inner product built over the same instance.
* All 14 workaround sites removed. Change log: `INSTANCE-FIX-STATEMENTS-2026-11-28.tsv`.
* Timings (repro file): failing queries 5.4 s timeout → under 13 ms; total instance search
  22.3 s → 0.82 s.

## Convention for bundled spaces

* Derive every metric, uniform, topological, normed and inner-product structure on a type from
  **one** seminormed group, and declare the instances in that order (seminormed group → normed
  group → normed space → inner product space), so that elaborated instance arguments are
  syntactically the search results.
* For a submodule type, add shortcut instances (no extra instance arguments) for the structures
  that Mathlib's generic submodule instances would otherwise supply along a second path.
* Instance arguments that do not occur in an instance's type are re-searched at each use: their
  values must be canonical (hence the `InnerProductSpace ℝ ℝ` shortcut).
* **Never add a shortcut instance on an abbrev of a generic type** (e.g. `HkNeg`, an abbrev of
  `StrongDual ℝ _`): it is indexed under every continuous-linear-map type and is tried, and
  fails slowly, in unrelated searches. Such an instance caused a regression in
  `Traces/ExplicitConstants` and was removed.
* Do not raise `maxHeartbeats`/`synthInstance.maxHeartbeats` to get around instance problems;
  find the second path instead.

## Known remaining slowness

`MemLp.zero` for `H⁻¹`-valued maps needs the explicit argument `(ε := …)` (one site each in
`Galerkin/Tests/Problem101` and `Problem102`). The same search is slow in pure Mathlib for
`StrongDual ℝ K` with `K` a submodule, so this is a Mathlib-level issue, not ours.
