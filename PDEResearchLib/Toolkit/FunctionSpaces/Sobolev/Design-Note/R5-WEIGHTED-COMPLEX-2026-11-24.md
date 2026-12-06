# R5 design note: the weighted space `Hkw` and complex scalars (24 Nov 2026)

**Status: D1 (A), D2 and D3 (canonical) approved 24 Nov 2026.**

## 1. What is needed

The old `Weighted/` folder (1,608 lines) defines `Hkw n m k W`: the weighted space `Hᵏ_w(ℝⁿ; ℂᵐ)`
as the **completion of test functions** in the weighted `Hᵏ` norm, a complex Hilbert space. The
weight `W : Weight n` is smooth, positive, with `‖Dʲw‖ ≤ Cⱼ w` for every `j`.

Consumers (7 files, about 4,500 lines):

- `HyperbolicEquations/SymmetricSystems/Linear/Hk/{Basic,Weighted,Mollifier,Friedrichs,Generation}`;
- `FluidEquations/Euler/Compressible/Implosion/LinearStability/{RangeLE,K5Bridge}`.

They use the complex Hilbert structure throughout: `→L[ℂ]` operators (about 55 occurrences),
adjoints and `IsSelfAdjoint` (about 60), complex inner products `⟪·,·⟫_ℂ`, test functions
(`ofTest`) with dense range, and extension by continuity from test functions.

## 2. What Core has

`Core/Weighted/`: `MemWeightedWkp`, `WeightedWkp`, `WeightedWkpSpace μ w p k F` on any open
`Ω ⊆ E`, with `ContinuousWeight Ω`. Proved so far:

- completeness, and the Hilbert structure for `p = 2` (Frobenius norms);
- smooth multipliers, commutator estimates, local Rellich;
- the unitary map `L²(w μ) ≅ L²(μ)` (already for `𝕜 = ℝ` or `ℂ`).

Two gaps:

- **G1. No density theorem.** Core does not prove that test functions are dense in
  `WeightedWkpSpace`. That is what "completion = W" means.
- **G2. Real scalars only.** `FrobeniusMultilinear`, `WkpSpace`, `WeightedWkpSpace` (and the spaces
  built on them) are `Module ℝ` / `NormedSpace ℝ` / `InnerProductSpace ℝ` only. A `ℂ`-valued
  function space is currently only a real Hilbert space, so the consumers' `→L[ℂ]` operators,
  adjoints and complex inner products have no home.

`BesselPotentialSpace` (Hˢ) is already complex (Mathlib's `MemSobolev`), so it is not affected.

## 3. Decisions

### D1. Complex scalars (the main decision)

- **(A) Scalar-generic structure — recommended.** Keep every definition as it is: weak
  derivatives are real-linear in `x` because `E` is a real space. Add the scalar structure over
  any `𝕜` with `[RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]`:
  - `Module 𝕜` and `NormedSpace 𝕜` on `FrobeniusMultilinear`, `WkpSpace`, `WeightedWkpSpace`,
    `WkpZero`/`HkZero`;
  - `InnerProductSpace 𝕜` for `p = 2` when `[InnerProductSpace 𝕜 F]`.

  The existing real instances become the case `𝕜 = ℝ`, so there is one instance family and no
  duplicate. This is the Mathlib pattern (as for `Lp`). It changes instance declarations, not
  theorem statements, but it is a change to definitions-level API, hence this question.
- (B) Add separate complex instances next to the real ones. Rejected: two parallel instance
  families, and instance diamonds where both apply.
- (C) Leave Core real; consumers treat `ℂᵐ` as a real space. Rejected: loses `ℂ`-linearity,
  adjoints and complex inner products, which the consumers use everywhere.

Risk with (A): an instance diamond between the real Frobenius inner product and
`InnerProductSpace.complexToReal` of the complex one. In Mathlib `complexToReal` is a `def`, not
a global instance, so no diamond arises unless someone declares it as an instance on these types.
Core will not.

### D2. No second weighted-space definition

Do **not** port `Hkw` as a completion type: it would be a second definition of the weighted Sobolev
space, which you have ruled out. Instead prove **density** (G1):

> for a continuous weight `w` on `ℝⁿ` (more generally a finite-dimensional `E`, `Ω = univ`) with
> `w(x + y) ≤ C w(x)` for `‖y‖ ≤ 1`, and `1 ≤ p < ∞`, test functions are dense in
> `W^{k,p}(E, w; F)`.

Then "`Hkw` = completion of test functions" is a theorem about `WeightedWkpSpace`. The consumers'
`ofTest`, dense range and extension by continuity work unchanged on the one space.

The hypothesis `w(x + y) ≤ C w(x)` (uniform local comparability) is the weakest condition the
proof needs (cut-off at infinity plus mollification). It follows from the old `‖∇w‖ ≤ C w`, and
from the old `Weight` structure. The higher bounds `‖Dʲw‖ ≤ Cⱼ w` stay hypotheses of the
theorems that use them (multipliers, commutators), not part of a new weight structure.

### D3. Real-valued elements (question 6 from R3a/R3b) — DECIDED: canonical notion

One notion of realness, on distributions: `u` is real when `u (conj φ) = conj (u φ)` for every test
function `φ` (on `E` for tempered distributions; on `Ω` if a consumer needs it). Then:

- `BesselPotentialSpace.IsReal` is redefined as "the distribution of `u` is real", keeping its
  lemmas; Fourier-side Hermitian symmetry `𝓕u(−ξ) = conj 𝓕u(ξ)` becomes a theorem;
- for locally integrable functions, "real as a distribution" ⇔ "values real a.e." is a theorem.

About 100–250 lines. This avoids two independent notions of realness (a seam).

## 4. Work plan (after approval)

1. **R5a (D1):** the scalar-generic instances on `FrobeniusMultilinear`, `WkpSpace`, `WkpZero`/
   `HkZero`, `WeightedWkpSpace`, with `inner_def` over `𝕜`. No theorem statement changes, verified
   by script. Estimate 0.4–0.8k lines of changes, mostly instance plumbing.
2. **R5b (D2):** the density theorem for uniformly locally comparable weights, any `k`, any
   `1 ≤ p < ∞`, plus the bundled `Dense` form and the "extension by continuity from test
   functions" API the consumers use. Estimate 0.6–1.0k lines.
3. **R5c (D3):** canonical realness on distributions; redefine `IsReal` through it.
4. Coverage check against old `Weighted/{Basic,Space,L2Iso,Leibniz,Rellich,RellichAux}.lean`.
   Consumer migration stays a separate later step.

## Correction and decision (25 Nov 2026)

D2 stated that `w(x + y) ≤ C w(x)` for `‖y‖ ≤ 1` is the weakest hypothesis for density. That was
wrong: it is needed only if one mollifies before cutting off. Cutting off first (valid for any
measure) leaves a compactly supported function, on whose compact neighbourhood a continuous positive
weight is bounded above and below, so the unweighted mollification argument applies. **Decision
(user):** density and its consequences (dense range, extension by continuity, `ext`, uniqueness) are
re-proved for **every continuous positive weight**; the comparability condition stays only on the two
mollifier lemmas (weighted Young inequality, mollifier convergence in `Lᵖ(w)`), where it is necessary,
and is not given a name.
