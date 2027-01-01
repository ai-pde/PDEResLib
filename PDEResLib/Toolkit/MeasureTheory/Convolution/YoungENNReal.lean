import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungBilinear

/-!
# Young's convolution inequality for `ℝ≥0∞`-valued functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`. For
`K, G : E → ℝ≥0∞` and real exponents `1 ≤ p, r`, `0 < q` with `1/p + 1/r = 1 + 1/q`,

  `‖∫ K(t) G(· - t) dt‖_{L^q} ≤ ‖K‖_{L^r} ‖G‖_{Lᵖ}`,

with lower integrals throughout, so no integrability is assumed. The pointwise three-factor
Hölder step is `YoungConvolution.lintegral_mul_le_rpow`
(`Toolkit/MeasureTheory/Convolution/YoungBilinear.lean`).

## Main results

* `PDEResLib.eLpNorm_lintegral_mul_sub_le`: Young's convolution inequality for lower integrals
  (proved in `YoungBilinear.lean`, where the bilinear version is deduced from it).
  The case `p = q = 2`, `r = 1` is `PDEResLib.eLpNorm_two_lintegral_mul_sub_le`
  (`Sobolev/Bessel/Products/Basic.lean`), squared `PDEResLib.lintegral_convolution_sq_le`
  (`Sobolev/Bessel/Products/Multiplication.lean`).
* `PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le`: the case `r = 1` for `1 ≤ p ≤ ∞`, under an a.e.
  pointwise bound `‖F x‖ ≤ ∫ K (x - y) ‖g y‖ dμ(y)` with vector-valued `F`, `g`:
  `‖F‖_{Lᵖ} ≤ (∫ K) ‖g‖_{Lᵖ}`.

The general kernel version and Hölder's inequality for a positive kernel
(`PDEResLib.lintegral_mul_rpow_le_lintegral_rpow_mul`) are in `KernelYoung.lean`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Young's inequality** (`L¹ ⋆ Lᵖ → Lᵖ`) for a pointwise bound by a positive convolution: if
`‖F x‖ ≤ ∫ K (x - y) ‖g y‖ dμ(y)` for a.e. `x`, then `‖F‖_p ≤ (∫ K) ‖g‖_p`, `1 ≤ p ≤ ∞` (for an
additive Haar measure, `K` a.e.-measurable). This is the `r = 1` case of
`PDEResLib.eLpNorm_lintegral_mul_sub_le`, extended to `p = ∞` and stated with a pointwise bound
and vector values. -/
theorem eLpNorm_le_lintegral_mul_of_enorm_le {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {p : ℝ≥0∞} (hp : 1 ≤ p) {F : E → G}
    (hFm : AEStronglyMeasurable F μ) {K : E → ℝ≥0∞} (hK : AEMeasurable K μ) {g : E → H}
      (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖F x‖ₑ ≤ ∫⁻ y, K (x - y) * ‖g y‖ₑ ∂μ) :
    eLpNorm F p μ ≤ (∫⁻ t, K t ∂μ) * eLpNorm g p μ := by
  have h' := eLpNorm_lintegral_mul_sub_le_of_inv_add_inv hK hg.eNorm (q := p) hp le_rfl
    (by rw [inv_one, add_comm])
  rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable, eLpNorm_eNorm _ hg] at h'
  refine (eLpNorm_mono_eNorm_ae hFm (h.mono fun x hx ↦ hx.trans_eq ?_)).trans h'
  rw [← lintegral_sub_left_eq_self _ x]
  simp

end PDEResLib
