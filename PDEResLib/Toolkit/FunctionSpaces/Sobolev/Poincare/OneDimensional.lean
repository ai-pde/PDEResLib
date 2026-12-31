import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Slab

/-!
# The one-dimensional Poincaré inequality with the constant `|U|`

Let `F` be a real Banach space and `1 ≤ p ≤ ∞`. A `C¹` function `g : ℝ → F` with compact support
in a set `U ⊆ ℝ` satisfies

  `‖g‖_{Lᵖ} ≤ |U| ‖g'‖_{Lᵖ}`.

The constant is the measure of `U`, not the length of an interval containing `U`
(`PDEResLib.eLpNorm_le_of_support_subset_Icc`): the bound is scale invariant and does not see
the gaps of a disconnected `U`. It is the case `n = 1` of the scale-invariant Poincaré inequality
`‖u‖_{Lᵖ(Ω)} ≤ A |Ω|^{1/n} ‖Du‖_{Lᵖ(Ω)}`
(`PDEResLib.exists_eLpNorm_le_measure_rpow_mul_eLpNorm_fderiv`) with the explicit constant
`A = 1`.

## Main results

* `PDEResLib.eLpNorm_le_measure_mul_eLpNorm_deriv`: `‖g‖_{Lᵖ} ≤ |U| ‖g'‖_{Lᵖ}`.

## Implementation notes

By the fundamental theorem of calculus `‖g(t)‖ ≤ ∫_U ‖g'‖` for every `t`, since `g'` vanishes
outside `tsupport g ⊆ U`. Hence `‖g‖_{Lᵖ} = ‖g‖_{Lᵖ(U)} ≤ |U|^{1/p} ∫_U ‖g'‖`, and Hölder's
inequality `∫_U ‖g'‖ ≤ |U|^{1 - 1/p} ‖g'‖_{Lᵖ(U)}` concludes.
-/

open MeasureTheory Set Function
open scoped ENNReal

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The one-dimensional Poincaré inequality with the constant `|U|`**: for `1 ≤ p ≤ ∞` and a
compactly supported `C¹` function `g : ℝ → F` with `tsupport g ⊆ U`,
`‖g‖_{Lᵖ} ≤ |U| ‖g'‖_{Lᵖ}`. -/
theorem eLpNorm_le_measure_mul_eLpNorm_deriv {g : ℝ → F} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {U : Set ℝ} (hU : tsupport g ⊆ U) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm g p volume ≤ volume U * eLpNorm (deriv g) p volume := by
  set M := ∫⁻ t in U, ‖deriv g t‖ₑ
  -- the pointwise bound `‖g t‖ ≤ ∫_U ‖g'‖`
  have hpt : ∀ x, ‖g x‖ₑ ≤ M := fun x ↦ by
    obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall 0
    have hsupp : support g ⊆ (ContinuousLinearMap.id ℝ ℝ) ⁻¹' Icc (-R) R := fun y hy ↦ by
      have := hR (subset_tsupport g hy)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact abs_le.1 this
    refine (enorm_le_setLIntegral_enorm_fderiv hg _ (v := 1) rfl hsupp x).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    simp only [smul_eq_mul, mul_one]
    rw [lintegral_add_left_eq_self (fun t ↦ ‖fderiv ℝ g t 1‖ₑ) x]
    exact (setLIntegral_eq_of_support_subset fun t ht ↦
      hU (support_deriv_subset (f := g) (eNorm_ne_zero.1 ht))).symm
  have hgU : eLpNorm g p volume = eLpNorm g p (volume.restrict U) :=
    (eLpNorm_restrict_eq_of_support_subset hg.continuous.aestronglyMeasurable
      ((subset_tsupport g).trans hU)).symm
  have h1 : eLpNorm g p volume ≤ M * volume U ^ p.toReal⁻¹ := by
    rw [hgU]
    refine (eLpNorm_le_of_ae_eNorm_bound hg.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [Measure.restrict_apply_univ, smul_eq_mul]
  -- Hölder's inequality on `U`
  have h2 : M ≤ eLpNorm (deriv g) p volume * volume U ^ (1 - p.toReal⁻¹) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      ((hg.continuous_deriv le_rfl).aestronglyMeasurable (μ := volume.restrict U))
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), Measure.restrict_apply_univ,
      ENNReal.toReal_one,
      div_one, one_div] at h
    exact h.trans (by gcongr; exact Measure.restrict_le_self)
  have hp' : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  calc eLpNorm g p volume ≤ M * volume U ^ p.toReal⁻¹ := h1
    _ ≤ eLpNorm (deriv g) p volume * volume U ^ (1 - p.toReal⁻¹) * volume U ^ p.toReal⁻¹ :=
        by gcongr
    _ = volume U * eLpNorm (deriv g) p volume := by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp') (by positivity),
          sub_add_cancel, ENNReal.rpow_one, mul_comm]

end PDEResLib
