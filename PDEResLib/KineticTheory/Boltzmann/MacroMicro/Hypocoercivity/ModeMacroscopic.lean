import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.ModeTransport

/-! # The Maxwellian modes and their polynomial coefficients -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- The five hydrodynamic modes with real coefficients. -/
def modeMacroVelocity : Submodule ℝ ModeVelocity :=
  Submodule.span ℝ (Set.range (macroBasisL2 (d := 3)))

/-- The macroscopic velocity space is finite dimensional. -/
instance instFiniteDimensionalModeMacroVelocity : FiniteDimensional ℝ modeMacroVelocity :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The macroscopic velocity space is complete. -/
instance instCompleteSpaceModeMacroVelocity : CompleteSpace modeMacroVelocity :=
  FiniteDimensional.completeSpace ℝ _

/-- The orthogonal projection agrees with the velocity moment formula. -/
theorem modeMacroVelocity_starProjection (f : ModeVelocity) :
    modeMacroVelocity.starProjection f = velocityMacroProjection 3 f := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [velocityMacroProjection_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro g hg
    have h : modeMacroVelocity ≤ LinearMap.ker ((innerSL ℝ
        (f - velocityMacroProjection 3 f)).toLinearMap) := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      change ⟪f - velocityMacroProjection 3 f, macroBasisL2 i⟫ = 0
      rw [real_inner_comm]
      exact inner_macroBasis_sub_velocityMacroProjection (by decide) f i
    have he := h hg
    exact he

/-- The macroscopic subspace in the real representation of one Fourier mode. -/
def modeMacroSpace : Submodule ℝ VelocityMode :=
  (modeMacroVelocity.prod modeMacroVelocity).comap (WithLp.linearEquiv 2 ℝ _).toLinearMap

/-- The macroscopic space of a mode is complete. -/
instance instCompleteSpaceModeMacroSpace : CompleteSpace modeMacroSpace := by
  have h : IsClosed (modeMacroSpace : Set VelocityMode) :=
    (modeMacroVelocity.isClosed_of_finiteDimensional.prod
      modeMacroVelocity.isClosed_of_finiteDimensional).preimage
        (WithLp.prodContinuousLinearEquiv 2 ℝ ModeVelocity ModeVelocity).continuous
  exact completeSpace_coe_iff_isComplete.mpr h.isComplete

/-- The real-pair macroscopic projection acts componentwise. -/
theorem modeMacroSpace_starProjection (f : VelocityMode) :
    modeMacroSpace.starProjection f =
      WithLp.toLp 2 (modeMacroVelocity.starProjection f.fst,
        modeMacroVelocity.starProjection f.snd) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨modeMacroVelocity.starProjection_apply_mem _,
      modeMacroVelocity.starProjection_apply_mem _⟩
  · intro g hg
    have h₁ : g.fst ∈ modeMacroVelocity := hg.1
    have h₂ : g.snd ∈ modeMacroVelocity := hg.2
    rw [WithLp.prod_inner_apply]
    change ⟪f.fst - modeMacroVelocity.starProjection f.fst, g.fst⟫ +
      ⟪f.snd - modeMacroVelocity.starProjection f.snd, g.snd⟫ = 0
    rw [modeMacroVelocity.starProjection_inner_eq_zero _ _ h₁,
      modeMacroVelocity.starProjection_inner_eq_zero _ _ h₂, add_zero]

/-- Every macroscopic mode belongs to the transport domain. -/
theorem modeMacroSpace_le_transportDomain (ξ : Vel 3) :
    modeMacroSpace ≤ (modeTransport ξ).domain := by
  have h : modeMacroVelocity ≤ (modeSpeedOp ξ).domain := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact schwartz_mem_modeSpeedDomain ξ (macroBasisSchwartz i))
  exact fun f hf ↦ ⟨h hf.1, h hf.2⟩

/-- The vectors representing the coefficient maps in the polynomial basis. -/
def modeMacroCoefficientVector : HydroIdx 3 → ModeVelocity
  | .mass => macroBasisL2 .mass - (3 / Real.sqrt 6) • macroBasisL2 .energy
  | .mom j => macroBasisL2 (.mom j)
  | .energy => (Real.sqrt 6)⁻¹ • macroBasisL2 .energy

/-- The coefficient vectors lie in the macroscopic velocity space. -/
theorem modeMacroCoefficientVector_mem (i : HydroIdx 3) :
    modeMacroCoefficientVector i ∈ modeMacroVelocity := by
  have h (j : HydroIdx 3) : macroBasisL2 j ∈ modeMacroVelocity :=
    Submodule.subset_span ⟨j, rfl⟩
  cases i
  · exact modeMacroVelocity.sub_mem (h .mass) (modeMacroVelocity.smul_mem _ (h .energy))
  · exact h _
  · exact modeMacroVelocity.smul_mem _ (h .energy)

/-- The polynomial coefficient maps `a, b, c` on the velocity Hilbert space. -/
def modeMacroCoefficientCLM (i : HydroIdx 3) : ModeVelocity →L[ℝ] ℝ :=
  innerSL ℝ (modeMacroCoefficientVector i)

/-- The scalar polynomial coefficients agree with those of the velocity projection. -/
theorem modeMacroCoefficientCLM_apply_starProjection (i : HydroIdx 3) (f : ModeVelocity) :
    modeMacroCoefficientCLM i (modeMacroVelocity.starProjection f) =
      modeMacroCoefficientCLM i f := by
  change ⟪modeMacroCoefficientVector i, modeMacroVelocity.starProjection f⟫ =
    ⟪modeMacroCoefficientVector i, f⟫
  rw [← modeMacroVelocity.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (modeMacroCoefficientVector_mem i)]

/-- The polynomial coefficients of a scalar velocity input. -/
def modeMacroCoefficients (f : ModeVelocity) : MacroCoefficients :=
  ⟨modeMacroCoefficientCLM .mass f, fun j ↦ modeMacroCoefficientCLM (.mom j) f,
    modeMacroCoefficientCLM .energy f⟩

/-- The polynomial coefficients agree with the physical velocity moment formula. -/
theorem modeMacroCoefficients_eq (f : ModeVelocity) :
    modeMacroCoefficients f = MacroCoefficients.ofVelocity f := by
  have h (i : HydroIdx 3) : ⟪macroBasisL2 i, f⟫ = ∫ v, f v * macroBasis 0 1 i v := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(macroBasisSchwartz i).coeFn_toLp two_ne_zero volume] with v hv
    change ⟪(macroBasisSchwartz i).toLp 2 volume v, f v⟫ = _
    rw [hv, macroBasisSchwartz_apply, Real.inner_apply, mul_comm]
  unfold modeMacroCoefficients MacroCoefficients.ofVelocity
  simp only [modeMacroCoefficientCLM, modeMacroCoefficientVector, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left, h, div_eq_mul_inv]
  congr 1 <;> ring

/-- A macroscopic velocity input agrees almost everywhere with its polynomial times the
square root of the Maxwellian. -/
theorem modeMacroVelocity_eq_field {f : ModeVelocity} (h : f ∈ modeMacroVelocity) :
    (f : Vel 3 → ℝ) =ᵐ[volume] (modeMacroCoefficients f).field := by
  have hf : velocityMacroProjection 3 f = f := by
    rw [← modeMacroVelocity_starProjection, Submodule.starProjection_eq_self_iff]
    exact h
  rw [modeMacroCoefficients_eq]
  have he := velocityMacroProjection_apply_ae f
  rw [hf] at he
  exact he.trans
    (Eventually.of_forall (macroProj_eq_coefficients_field f))

end KineticTheory.Boltzmann.Hypocoercivity
