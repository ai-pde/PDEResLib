import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.GuoModeInteraction

/-! # Macroscopic values of the Guo interaction rows -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- The macroscopic coefficients that are all zero. -/
private def zeroCoefficients : MacroCoefficients := ⟨0, 0, 0⟩

/-- The field of the zero coefficients is zero. -/
private theorem zeroCoefficients_field (v : Vel 3) : zeroCoefficients.field v = 0 := by
  simp [zeroCoefficients, MacroCoefficients.field, MacroCoefficients.polynomial]

/-- The dual moments of an expansion in the moment basis are its coefficients. -/
private theorem modeDualMoment_of_expansion (f : ModeVelocity) (r : MacroMomentIdx → ℝ)
    (hf : (f : Vel 3 → ℝ) =ᵐ[volume] fun v ↦ ∑ i, r i * macroMomentSchwartz i v)
    (i : MacroMomentIdx) : modeDualMoment i f = r i := by
  let φ (j : MacroMomentIdx) : ModeVelocity := (macroMomentSchwartz j).toLp 2 volume
  have he : f = ∑ j, r j • φ j := by
    apply Lp.ext
    filter_upwards [hf, Lp.coeFn_finsetSum (s := Finset.univ) (fun j ↦ r j • φ j),
      ae_all_iff.mpr (fun j ↦ Lp.coeFn_smul (r j) (φ j)),
      ae_all_iff.mpr (fun j ↦ (macroMomentSchwartz j).coeFn_toLp two_ne_zero volume)] with v h h₁ h₂
        h₃
    rw [h, h₁, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h₂ j, Pi.smul_apply, smul_eq_mul, h₃ j]
  rw [he, modeDualMoment, innerSL_apply_apply, real_inner_comm, sum_inner]
  simp only [φ, real_inner_smul_left, inner_macroMoment_macroMomentDual, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- The velocity coefficients of a macroscopic input are the time-derivative part of
the thirteen moment equations with the spatial derivative set to zero. -/
theorem modeDualMoment_macro {f : ModeVelocity} (hf : f ∈ modeMacroVelocity) (i : MacroMomentIdx) :
    modeDualMoment i f = macroTransportMomentCoefficients (modeMacroCoefficients f)
      (fun _ ↦ zeroCoefficients) i := by
  apply modeDualMoment_of_expansion
  filter_upwards [modeMacroVelocity_eq_field hf] with v hv
  rw [hv, ← macroTransport_field_eq_sum]
  simp only [zeroCoefficients_field, mul_zero, Finset.sum_const_zero, add_zero]

/-- In the first argument of the interaction, transport of a macroscopic input gives exactly
the spatial-derivative part of the thirteen moment equations. -/
theorem modeDualMoment_speed_macro (ξ : Vel 3) (f : (modeSpeedOp ξ).domain)
    (hf : (f : ModeVelocity) ∈ modeMacroVelocity) (i : MacroMomentIdx) :
    modeDualMoment i (modeSpeedOp ξ f) = macroTransportMomentCoefficients zeroCoefficients
      (fun j ↦ (modeMacroCoefficients f).scale (ξ j)) i := by
  apply modeDualMoment_of_expansion
  filter_upwards [modeSpeedOp_apply_ae ξ f, modeMacroVelocity_eq_field hf] with v h₁ h₂
  rw [h₁, h₂, ← macroTransport_field_eq_sum, zeroCoefficients_field, zero_add, modeSpeed,
    PiLp.inner_apply, Finset.sum_mul]
  simp only [Real.inner_apply, MacroCoefficients.scale_field]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The cubic and stress rows have zero value on a macroscopic input. -/
theorem inner_guoVelocityInteraction_macro_left (ξ : Vel 3) (δ : ℝ) {f : ModeVelocity}
    (hf : f ∈ modeMacroVelocity) (g : ModeVelocity) :
    ⟪guoVelocityInteraction ξ δ f, g⟫ =
      guoModeWeight ξ * δ *
        (∑ j, ξ j * modeMacroCoefficientCLM (.mom j) f) * modeMacroCoefficientCLM .mass g := by
  rw [inner_guoVelocityInteraction]
  simp only [modeDualMoment_macro hf]
  simp_rw [macroMomentumStress_transport]
  simp [macroTransportMomentCoefficients, MacroMomentIdx.linear, MacroMomentIdx.cubic,
    zeroCoefficients, modeMacroCoefficients, mul_assoc]

/-- Contraction of the JFA stress row with the momentum gradient at frequency `ξ`. -/
private theorem sum_modeStress_gradient (ξ : Vel 3) (c : MacroCoefficients) :
    (∑ i, (∑ j, ξ j * macroMomentumStress
        (macroTransportMomentCoefficients zeroCoefficients (fun k ↦ c.scale (ξ k))) i j) *
          c.momentum i) =
      (∑ j, ξ j ^ 2) * (∑ i, c.momentum i ^ 2) +
        ∑ i, (ξ i * c.momentum i) ^ 2 := by
  simp_rw [macroMomentumStress_transport]
  simp [MacroCoefficients.scale, Fin.sum_univ_three]
  ring

/-- The diagonal transport term is a positive sum of the coefficient gradients. -/
theorem inner_guoVelocityInteraction_speed (ξ : Vel 3) (δ : ℝ) (f : (modeSpeedOp ξ).domain)
    (hf : (f : ModeVelocity) ∈ modeMacroVelocity) :
    let c := modeMacroCoefficients f
    ⟪guoVelocityInteraction ξ δ (modeSpeedOp ξ f), (f : ModeVelocity)⟫ =
      guoModeWeight ξ * ((∑ j, ξ j ^ 2) *
        (δ * c.density ^ 2 + (∑ i, c.momentum i ^ 2) + c.energy ^ 2) +
          ∑ j, (ξ j * c.momentum j) ^ 2) := by
  intro c
  rw [inner_guoVelocityInteraction]
  simp_rw [modeDualMoment_speed_macro ξ f hf]
  change guoModeWeight ξ * (δ * (∑ j, ξ j *
    macroTransportMomentCoefficients zeroCoefficients (fun k ↦ c.scale (ξ k)) (.linear j)) *
    c.density + (∑ i, (∑ j, ξ j * macroMomentumStress
      (macroTransportMomentCoefficients zeroCoefficients (fun k ↦ c.scale (ξ k))) i j) *
       c.momentum i) + (∑ j, ξ j *
    macroTransportMomentCoefficients zeroCoefficients (fun k ↦ c.scale (ξ k)) (.cubic j)) *
      c.energy) = _
  rw [sum_modeStress_gradient]
  congr 1
  simp [macroTransportMomentCoefficients, MacroMomentIdx.linear, MacroMomentIdx.cubic,
    zeroCoefficients, MacroCoefficients.scale, Fin.sum_univ_three]
  ring

end KineticTheory.Boltzmann.Hypocoercivity
