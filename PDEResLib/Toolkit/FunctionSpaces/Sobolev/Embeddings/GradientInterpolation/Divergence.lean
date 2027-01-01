import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.GradientInterpolation.Lp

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
  exponents `(p, p/(p-2), p)` (`integrable_and_integral_mul_rpow_mul_le`) and the algebraic step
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

omit [μ.IsAddHaarMeasure] in
/-- **Gradient interpolation on `W₀^{1,p}(Ω)`, `2 ≤ p < ∞`, given the divergence of the field
`F = |Du|^{p-2} ∇u`**: if `F` has a weak divergence `g ∈ L^{p'}(Ω)` (`∫_Ω Dφ(F) = -∫_Ω φ g` for
all test functions `φ`) with `|g| ≤ K |Du|^{p-2} |h|` a.e. on `Ω`, `h ∈ Lᵖ(Ω)`, then
`∫_Ω |Du|^p ≤ K^{p/2} (∫_Ω |u|^p)^{1/2} (∫_Ω |h|^p)^{1/2}`. -/
theorem MemWkpZero.setIntegral_norm_weakFDeriv_rpow_le_of_divergence [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hpt : p ≠ ⊤) {u : E → ℝ} (hu : MemWkpZero μ Ω p 1 u) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p.toReal / (p.toReal - 1))) (μ.restrict Ω))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) •
      (InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)) ∂μ = -∫ x in Ω, φ x * g x ∂μ)
    {h : E → ℝ} (hh : MemLp h p (μ.restrict Ω)) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᵐ x ∂μ.restrict Ω, |g x| ≤ K * (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) * |h x|)) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ p.toReal ∂μ ≤
      K ^ (p.toReal / 2) * (∫ x in Ω, |u x| ^ p.toReal ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x in Ω, |h x| ^ p.toReal ∂μ) ^ (1 / 2 : ℝ) := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
  have hp0 : p ≠ 0 := (two_pos.trans_le hp2).ne'
  have := holderConjugate_ofReal_div_sub_one hp2 hpt
  have huL := hu.memWkp.memLp
  have hDu := hu.memWkp.memLp_weakFDeriv le_rfl
  set r := p.toReal
  set Du := weakFDeriv μ Ω u
  set J := (InnerProductSpace.toDual ℝ E).symm
  have hr0 : 0 < r := by linarith
  -- the field is in `L^{p'}(Ω)`
  have hF : MemLp (fun x ↦ ‖Du x‖ ^ (r - 2) • J (Du x)) (.ofReal (r / (r - 1)))
      (μ.restrict Ω) := by
    have hpow := hDu.norm_rpow_div (q := ENNReal.ofReal (r - 1)) (.inl hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith), ← ENNReal.ofReal_toReal hpt,
      ← ENNReal.ofReal_div_of_pos (by linarith)] at hpow
    refine hpow.of_le
      ((hDu.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable.smul
      (J.continuous.comp_aestronglyMeasurable hDu.aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, J.norm_map, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← Real.rpow_add_one' (norm_nonneg _) (by linarith)]
    ring_nf; rfl
  have hDF (x : E) : Du x (‖Du x‖ ^ (r - 2) • J (Du x)) = ‖Du x‖ ^ r := by
    rw [map_smul, smul_eq_mul, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      J.norm_map, ← Real.rpow_add_natCast' (norm_nonneg _) (by push_cast; linarith)]
    norm_num
  obtain ⟨hprod, hH⟩ := integrable_and_integral_mul_rpow_mul_le (μ := μ.restrict Ω) hr
    (fun x ↦ abs_nonneg (u x)) (fun x ↦ norm_nonneg (Du x)) (fun x ↦ abs_nonneg (h x))
    (huL.integrable_norm_rpow hp0 hpt)
    (hDu.integrable_norm_rpow hp0 hpt) (hh.integrable_norm_rpow hp0 hpt)
  set X := ∫ x in Ω, ‖Du x‖ ^ r ∂μ
  set A := ∫ x in Ω, |u x| ^ r ∂μ
  set B := ∫ x in Ω, |h x| ^ r ∂μ
  have hX0 : 0 ≤ X := integral_nonneg fun x ↦ by positivity
  have hA : 0 ≤ A := integral_nonneg fun x ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun x ↦ by positivity
  have hmain : X ≤ (K * A ^ (1 / r) * B ^ (1 / r)) * X ^ ((r - 2) / r) := by
    calc X = -∫ x in Ω, u x * g x ∂μ := by
          rw [← hu.setIntegral_weakFDeriv_apply_eq_neg hF hg hdiv]
          exact integral_congr_ae (ae_of_all _ fun x ↦ (hDF x).symm)
      _ ≤ ∫ x in Ω, K * (|u x| * (‖Du x‖ ^ (r - 2) * |h x|)) ∂μ := by
          rw [← integral_neg]
          refine integral_mono_ae (memLp_one_iff_integrable.1 (huL.fun_mul hg)).neg
            (hprod.const_mul K) (hbound.mono fun x hx ↦ (neg_le_abs _).trans ?_)
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)
      _ = K * ∫ x in Ω, |u x| * (‖Du x‖ ^ (r - 2) * |h x|) ∂μ := integral_const_mul _ _
      _ ≤ K * (A ^ (1 / r) * X ^ ((r - 2) / r) * B ^ (1 / r)) := by gcongr
      _ = _ := by ring
  calc X = (X ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul hX0, one_div_mul_cancel hr0.ne', Real.rpow_one]
    _ ≤ ((K * A ^ (1 / r) * B ^ (1 / r)) ^ (1 / 2 : ℝ)) ^ r :=
        Real.rpow_le_rpow (by positivity)
          (rpow_one_div_le_of_le_mul_rpow hr hX0 (by positivity) hmain) hr0.le
    _ = _ := by
        rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hK (by positivity), ← Real.rpow_mul hA, ← Real.rpow_mul hB,
          show 1 / r * (1 / 2 * r) = 1 / 2 by field_simp, one_div_mul_eq_div]

/-- **Gradient interpolation in `W^{2,p}(Ω) ∩ W₀^{1,p}(Ω)`, `2 ≤ p < ∞`**, given the chain-rule
input for `F = |Du|^{p-2} ∇u`: if `F` has a weak divergence `g ∈ L^{p'}(Ω)` with
`|g| ≤ (p - 1) n |Du|^{p-2} |D²u|` a.e. (`|D²u|` the Frobenius norm, `n = dim E`), then
`∫_Ω |Du|^p ≤ ((p - 1) n)^{p/2} (∫_Ω |u|^p)^{1/2} (∫_Ω |D²u|^p)^{1/2}`. -/
theorem MemWkp.setIntegral_norm_weakFDeriv_rpow_le_of_divergence {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hpt : p ≠ ⊤) {u : E → ℝ} (hu : MemWkp μ Ω p 2 u) (hu0 : MemWkpZero μ Ω p 1 u) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p.toReal / (p.toReal - 1))) (μ.restrict Ω))
    (hdiv : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) •
      (InnerProductSpace.toDual ℝ E).symm (weakFDeriv μ Ω u x)) ∂μ = -∫ x in Ω, φ x * g x ∂μ)
    (hbound : ∀ᵐ x ∂μ.restrict Ω, |g x| ≤ (p.toReal - 1) * finrank ℝ E *
      (‖weakFDeriv μ Ω u x‖ ^ (p.toReal - 2) *
        ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 2 u x)‖)) :
    ∫ x in Ω, ‖weakFDeriv μ Ω u x‖ ^ p.toReal ∂μ ≤
      ((p.toReal - 1) * finrank ℝ E) ^ (p.toReal / 2) *
        (∫ x in Ω, |u x| ^ p.toReal ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x in Ω, ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 2 u x)‖ ^ p.toReal
          ∂μ) ^ (1 / 2 : ℝ) := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
  have hh : MemLp (fun x ↦ ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 2 u x)‖)
      p (μ.restrict Ω) :=
    (((FrobeniusMultilinear.continuousLinearEquiv E ℝ 2).symm :
      (E [×2]→L[ℝ] ℝ) →L[ℝ] FrobeniusMultilinear E ℝ 2).comp_memLp'
        (hu.memLp_weakIteratedFDeriv le_rfl)).norm
  have := hu0.setIntegral_norm_weakFDeriv_rpow_le_of_divergence hp2 hpt hg hdiv hh
    (K := (p.toReal - 1) * finrank ℝ E) (by have : (0 : ℝ) ≤ p.toReal - 1 := by linarith
                                            positivity)
    (hbound.mono fun x hx ↦ by rwa [abs_norm])
  simpa only [abs_norm] using this

end PDEResLib
