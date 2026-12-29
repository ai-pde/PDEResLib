import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.GuoMacroRows

/-! # Density cancellation in the Guo interaction on macroscopic inputs -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- The coefficient vector of the mass is `(5 - ‖v‖²)/2` times the square root of the Maxwellian. -/
private theorem densityVector_apply_ae :
    (modeMacroCoefficientVector .mass : Vel 3 → ℝ) =ᵐ[volume]
      fun v ↦ ((5 - ‖v‖ ^ 2) / 2) * stdMaxwellian 3 v ^ (1 / 2 : ℝ) := by
  let m : ModeVelocity := macroBasisL2 .mass
  let e : ModeVelocity := macroBasisL2 .energy
  let a := 3 / Real.sqrt 6
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  filter_upwards [Lp.coeFn_sub m (a • e), Lp.coeFn_smul a e,
    (macroBasisSchwartz (d := 3) .mass).coeFn_toLp two_ne_zero volume,
    (macroBasisSchwartz (d := 3) .energy).coeFn_toLp two_ne_zero volume] with v h₁ h₂ h₃ h₄
  change (m - a • e : ModeVelocity) v = _
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]
  change (macroBasisSchwartz (d := 3) .mass).toLp 2 volume v -
    a * (macroBasisSchwartz (d := 3) .energy).toLp 2 volume v = _
  rw [h₃, h₄, macroBasisSchwartz_apply, macroBasisSchwartz_apply]
  simp only [macroBasis, hydroPoly, sub_zero, div_one, one_mul, Nat.cast_ofNat,
    ← Real.sqrt_eq_rpow, show (2 : ℝ) * 3 = 6 by norm_num]
  change Real.sqrt (stdMaxwellian 3 v) - (3 / Real.sqrt 6) *
    ((‖v‖ ^ 2 - 3) / Real.sqrt 6 * Real.sqrt (stdMaxwellian 3 v)) = _
  have hcoef : (3 / Real.sqrt 6) / Real.sqrt 6 = 1 / 2 := by
    rw [div_div, ← sq, hs]
    norm_num
  calc
    _ = Real.sqrt (stdMaxwellian 3 v) - ((3 / Real.sqrt 6) / Real.sqrt 6) *
        (‖v‖ ^ 2 - 3) * Real.sqrt (stdMaxwellian 3 v) := by ring
    _ = _ := by rw [hcoef]; ring

/-- The integral of an odd function of the velocity vanishes. -/
private theorem integral_odd_velocity (f : Vel 3 → ℝ) (h : ∀ v, f (-v) = -f v) :
    (∫ v, f v) = 0 := by
  have e := (Measure.measurePreserving_neg (volume : Measure (Vel 3))).integral_comp'
    (f := MeasurableEquiv.neg (Vel 3)) (g := f)
  change (∫ v, f (-v)) = ∫ v, f v at e
  simp_rw [h] at e
  rw [integral_neg] at e
  linarith

/-- The weight of the density is orthogonal to the transported macroscopic fields. -/
private theorem integral_modeDensity_weight (ξ : Vel 3) (c : MacroCoefficients) :
    (∫ v, ((5 - ‖v‖ ^ 2) / 2) * stdMaxwellian 3 v ^ (1 / 2 : ℝ) *
      (modeSpeed ξ v * c.field v)) = 0 := by
  let b : Vel 3 := WithLp.toLp 2 c.momentum
  let M := maxwellian (d := 3) 1 0 1
  let f₀ (v : Vel 3) :=
    M v * ((2 : ℝ)⁻¹ * (5 - ‖v‖ ^ 2) * (⟪ξ, v⟫ * (c.density + c.energy * ‖v‖ ^ 2)))
  let f₁ (v : Vel 3) := M v * (⟪ξ, v⟫ * ⟪b, v⟫)
  let f₂ (v : Vel 3) := M v * (⟪ξ, v⟫ * (⟪b, v⟫ * ‖v‖ ^ 2))
  have hM : (1 : ℝ) > 0 := one_pos
  have h₀ : Integrable f₀ := by dsimp only [f₀, M]; maxwellian_integrable
  have h₁ : Integrable f₁ := by dsimp only [f₁, M]; maxwellian_integrable
  have h₂ : Integrable f₂ := by dsimp only [f₂, M]; maxwellian_integrable
  have hOdd : (∫ v, f₀ v) = 0 := integral_odd_velocity _ (fun v ↦ by
    have hMv : M (-v) = M v := by simp [M, maxwellian, norm_neg]
    simp only [f₀, hMv, norm_neg, inner_neg_right]
    ring)
  have e₁ : (∫ v, f₁ v) = ⟪ξ, b⟫ := by
    simpa only [f₁, M, sub_zero, mul_one, one_mul] using
      integral_maxwellian_mul_inner_sub_mul_inner_sub (ρ := 1) (u := (0 : Vel 3)) hM ξ b
  have e₂ : (∫ v, f₂ v) = 5 * ⟪ξ, b⟫ := by
    norm_num [f₂, M] at ⊢
    simpa [show (3 : ℝ) + 2 = 5 by norm_num, f₂, M] using
      integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq
      (ρ := 1) (u := (0 : Vel 3)) hM ξ b
  have hEq (v : Vel 3) : ((5 - ‖v‖ ^ 2) / 2) * stdMaxwellian 3 v ^ (1 / 2 : ℝ) *
      (modeSpeed ξ v * c.field v) = f₀ v + (5 / 2 : ℝ) * f₁ v - (1 / 2 : ℝ) * f₂ v := by
    have hb : ⟪b, v⟫ = ∑ j, c.momentum j * v j := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply, b]
    have hp : stdMaxwellian 3 v ^ (1 / 2 : ℝ) * stdMaxwellian 3 v ^ (1 / 2 : ℝ) = M v := by
      rw [← Real.rpow_add (stdMaxwellian_pos v), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.rpow_one]
      rfl
    rw [MacroCoefficients.field, MacroCoefficients.polynomial, ← hb, modeSpeed]
    dsimp only [f₀, f₁, f₂]
    rw [← hp]
    ring
  simp_rw [hEq]
  have hAdd := integral_add h₀ (h₁.const_mul (5 / 2))
  have hSub := integral_sub (h₀.add (h₁.const_mul (5 / 2))) (h₂.const_mul (1 / 2))
  simp only [Pi.add_apply, hAdd, integral_const_mul, hOdd, e₁, e₂] at hSub
  rw [hSub]
  ring

/-- The density coefficient of transport applied to a macroscopic input vanishes. -/
theorem modeMacroDensity_speed_macro (ξ : Vel 3) (f : (modeSpeedOp ξ).domain)
    (hf : (f : ModeVelocity) ∈ modeMacroVelocity) :
    modeMacroCoefficientCLM .mass (modeSpeedOp ξ f) = 0 := by
  rw [modeMacroCoefficientCLM, innerSL_apply_apply, MeasureTheory.L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_modeDensity_weight ξ (modeMacroCoefficients f))
  filter_upwards [densityVector_apply_ae, modeSpeedOp_apply_ae ξ f, modeMacroVelocity_eq_field hf]
    with v h₁ h₂ h₃
  rw [Real.inner_apply, h₁, h₂, h₃, mul_comm]

end KineticTheory.Boltzmann.Hypocoercivity
