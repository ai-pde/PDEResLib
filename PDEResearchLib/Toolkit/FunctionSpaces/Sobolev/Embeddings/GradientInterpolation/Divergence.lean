import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Lp

/-!
# Gradient interpolation in `Lᵖ` on `W₀^{1,p}(Ω)`, `p ≥ 2`, given the divergence of `|Du|^{p-2}∇u`

Let `E` be a finite-dimensional real inner-product space of dimension `n` with an additive Haar
measure `μ`, `Ω ⊆ E` open (no boundedness or regularity) and `2 ≤ p < ∞`. For `u ∈ W₀^{1,p}(Ω)`
such that the vector field `F = |Du|^{p-2} ∇u` has a weak divergence `g ∈ L^{p'}(Ω)`,
`p' = p/(p-1)`, with `|g| ≤ K |Du|^{p-2} |h|` for some `h ∈ Lᵖ(Ω)`,

  `∫_Ω |Du|^p ≤ K^{p/2} (∫_Ω |u|^p)^{1/2} (∫_Ω |h|^p)^{1/2}`.

For `u ∈ W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)` one expects `div F` to exist with
`|div F| ≤ (p - 1) n |Du|^{p-2} |D²u|` (chain rule for `z ↦ |z|^{p-2} z` applied to `Du`); this is
the input of `MemWkp.setIntegral_norm_weakFDeriv_rpow_le_of_divergence`, with `|D²u|` the Frobenius
norm. For `p = 2` the field is `∇u`, its divergence is `Δu`, and the inequality holds outright
(`MemWkp.setIntegral_norm_weakFDeriv_sq_le_finrank_mul`); on `W₀^{2,p}(Ω)` it holds outright for all
`p ≥ 2` (`MemWkpZero.eLpNorm_weakFDeriv_le`).

## Main results

* `PDEResLib.MemWkpZero.setIntegral_norm_weakFDeriv_rpow_le_of_divergence`: the inequality for
  `u ∈ W₀^{1,p}(Ω)`, given the weak divergence of `F` and the bound on it.
* `PDEResLib.MemWkp.setIntegral_norm_weakFDeriv_rpow_le_of_divergence`: the case
  `u ∈ W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)`, `h = |D²u|_F`, `K = (p - 1) n`.

## Implementation notes

* `∫ |Du|^p = ∫ Du(F) = -∫ u g` (integration by parts on `W₀^{1,p}(Ω)`,
  `MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg`), then the three-factor Hölder inequality with
  exponents `(p, p/(p-2), p)` (`integral_prod_rpow_le`) and the algebraic step
  `X ≤ C X^{(p-2)/p} ⇒ X^{1/p} ≤ C^{1/2}` (`rpow_one_div_le_of_le_mul_rpow`).
* The chain rule for the non-Lipschitz map `z ↦ |z|^{p-2} z` (`2 < p`) is not available, so the
  divergence of `F` is a hypothesis, stated for the given `u` only.
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace Distributions
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- `p` and `p' = p/(p-1)` are Hölder conjugate (`2 ≤ p < ∞`). -/
theorem holderConjugate_ofReal_div_sub_one {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hpt : p ≠ ⊤) :
    p.HolderConjugate (ENNReal.ofReal (p.toReal / (p.toReal - 1))) := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
  have hrc : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
    Real.HolderConjugate.conjExponent (by linarith)
  rw [ENNReal.holderConjugate_iff]
  have h := hrc.inv_add_inv_ennreal
  rwa [ENNReal.ofReal_toReal hpt] at h

end PDEResLib
