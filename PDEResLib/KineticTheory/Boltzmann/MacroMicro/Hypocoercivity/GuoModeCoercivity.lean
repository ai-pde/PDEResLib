import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.GuoMacroDensity

/-! # The macroscopic coercivity of the normalized Guo mode -/

open MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- The norm of a macroscopic function is bounded by its density, momentum and energy coefficients.
-/
private theorem modeMacro_norm_sq_le {f : ModeVelocity} (hf : f ∈ modeMacroVelocity) :
    let c := modeMacroCoefficients f
    ‖f‖ ^ 2 ≤ 24 * (c.density ^ 2 + (∑ j, c.momentum j ^ 2) + c.energy ^ 2) := by
  intro c
  let m (i : HydroIdx 3) := ⟪macroBasisL2 i, f⟫
  have hSum : (∑ i : HydroIdx 3, m i • macroBasisL2 i) = f := by
    rw [← velocityMacroProjection_apply, ← modeMacroVelocity_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hf
  have he : ‖f‖ ^ 2 = ∑ i : HydroIdx 3, m i ^ 2 := by
    have h := (orthonormal_macroBasisL2 (d := 3) (by decide)).inner_sum m m Finset.univ
    simpa only [hSum, real_inner_self_eq_norm_sq, RCLike.conj_to_real, ← pow_two] using h
  have hPos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hc : Real.sqrt 6 * c.energy = m .energy := by
    simp only [c, modeMacroCoefficients, modeMacroCoefficientCLM, modeMacroCoefficientVector,
      innerSL_apply_apply, real_inner_smul_left]
    change Real.sqrt 6 * ((Real.sqrt 6)⁻¹ * m .energy) = _
    rw [← mul_assoc, mul_inv_cancel₀ hPos.ne', one_mul]
  have ha : c.density + 3 * c.energy = m .mass := by
    simp only [c, modeMacroCoefficients, modeMacroCoefficientCLM, modeMacroCoefficientVector,
      innerSL_apply_apply, real_inner_smul_left, inner_sub_left]
    change m .mass - (3 / Real.sqrt 6) * m .energy + _ = _
    rw [div_eq_mul_inv]
    ring
  have hb (j : Fin 3) : m (.mom j) = c.momentum j := rfl
  rw [he, HydroIdx.sum_eq, ← ha, ← hc]
  simp_rw [hb, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hB : 0 ≤ ∑ j, c.momentum j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith only [sq_nonneg (c.density - 3 * c.energy), sq_nonneg c.density, hB]

/-- The macroscopic rate at frequency `ξ` is proportional to the normalized gradient squared. -/
def guoModeRate (ξ : Vel 3) (δ : ℝ) : ℝ :=
  guoModeWeight ξ * ((∑ j : Fin 3, ξ j ^ 2) * min δ 1 / 24)

/-- The decay rate of the mode at frequency `ξ` is nonnegative. -/
theorem guoModeRate_nonneg (ξ : Vel 3) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ guoModeRate ξ δ := by
  have hm : 0 ≤ min δ 1 := le_min hδ zero_le_one
  unfold guoModeRate
  have hw := guoModeWeight_pos ξ
  positivity

/-- The scalar mode transport form controls the full macroscopic norm. -/
theorem guoModeRate_mul_norm_sq_le_speed (ξ : Vel 3) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : (modeSpeedOp ξ).domain) (hf : (f : ModeVelocity) ∈ modeMacroVelocity) :
    guoModeRate ξ δ * ‖(f : ModeVelocity)‖ ^ 2 ≤
      ⟪guoVelocityInteraction ξ δ (modeSpeedOp ξ f), (f : ModeVelocity)⟫ := by
  rw [inner_guoVelocityInteraction_speed ξ δ f hf]
  let c := modeMacroCoefficients f
  let S := ∑ j : Fin 3, ξ j ^ 2
  let B := ∑ j : Fin 3, c.momentum j ^ 2
  let m := min δ 1
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm : 0 ≤ m := le_min hδ zero_le_one
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN : ‖(f : ModeVelocity)‖ ^ 2 ≤ 24 * (c.density ^ 2 + B + c.energy ^ 2) :=
    modeMacro_norm_sq_le hf
  have h₁ := mul_le_mul_of_nonneg_left hN (show 0 ≤ S * m / 24 by positivity)
  have h₂ : m * (c.density ^ 2 + B + c.energy ^ 2) ≤
      δ * c.density ^ 2 + B + c.energy ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left δ 1) (sq_nonneg c.density),
      mul_le_mul_of_nonneg_right (min_le_right δ 1) (add_nonneg hB (sq_nonneg c.energy))]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hS
  have h₄ : 0 ≤ ∑ j, (ξ j * c.momentum j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : S * m / 24 * ‖(f : ModeVelocity)‖ ^ 2 ≤
      S * (δ * c.density ^ 2 + B + c.energy ^ 2) + ∑ j, (ξ j * c.momentum j) ^ 2 := by
    nlinarith only [h₁, h₃, h₄]
  change (guoModeWeight ξ * (S * m / 24)) * _ ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (guoModeWeight_pos ξ).le

/-- Macroscopic transport differentiates the Guo correction with a coercive sign.
The macro-to-macro term with transport in the second argument vanishes by density cancellation. -/
theorem guoMode_macro_coercive (ξ : Vel 3) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : (modeTransport ξ).domain) (hf : (f : VelocityMode) ∈ modeMacroSpace) :
    guoModeRate ξ δ * ‖(f : VelocityMode)‖ ^ 2 ≤
      ⟪guoModeMicro ξ δ (modeTransport ξ f), (f : VelocityMode)⟫ +
      ⟪guoModeMacro ξ δ (modeTransport ξ f), (f : VelocityMode)⟫ +
      ⟪guoModeMacro ξ δ f, modeTransport ξ f⟫ := by
  let x : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).fst, f.property.1⟩
  let y : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).snd, f.property.2⟩
  have hx : (x : ModeVelocity) ∈ modeMacroVelocity := hf.1
  have hy : (y : ModeVelocity) ∈ modeMacroVelocity := hf.2
  have hT : modeTransport ξ f = WithLp.toLp 2 (-modeSpeedOp ξ y, modeSpeedOp ξ x) := rfl
  have hK : guoModeMacro ξ δ f = guoModeInteraction ξ δ f := by
    rw [guoModeMacro, ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hf]
  have e : ⟪guoModeMacro ξ δ f, modeTransport ξ f⟫ = 0 := by
    rw [hK, inner_guoModeInteraction, hT]
    change ⟪guoVelocityInteraction ξ δ y, -modeSpeedOp ξ y⟫ -
      ⟪guoVelocityInteraction ξ δ x, modeSpeedOp ξ x⟫ = 0
    rw [inner_neg_right, inner_guoVelocityInteraction_macro_left ξ δ hy,
      inner_guoVelocityInteraction_macro_left ξ δ hx, modeMacroDensity_speed_macro ξ x hx,
      modeMacroDensity_speed_macro ξ y hy, mul_zero, mul_zero, neg_zero, sub_self]
  rw [e, add_zero, ← inner_add_left, ← add_apply, guoModeMicro_add_macro,
    inner_guoModeInteraction, hT]
  change guoModeRate ξ δ * ‖(f : VelocityMode)‖ ^ 2 ≤
    ⟪guoVelocityInteraction ξ δ (modeSpeedOp ξ x), (x : ModeVelocity)⟫ -
      ⟪guoVelocityInteraction ξ δ (-modeSpeedOp ξ y), (y : ModeVelocity)⟫
  rw [map_neg, inner_neg_left, sub_neg_eq_add, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  exact add_le_add (guoModeRate_mul_norm_sq_le_speed ξ hδ x hx)
    (guoModeRate_mul_norm_sq_le_speed ξ hδ y hy)

end KineticTheory.Boltzmann.Hypocoercivity
