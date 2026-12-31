import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.TransportExpansion
import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.PhaseMoments

/-! # The macroscopic and microscopic projections on velocity and phase space -/

open Filter MeasureTheory PDEResLib TimeDependent
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

local notation "L" => fun d ↦ Lp ℝ 2 (volume : Measure (Vel d))

/-- The hydrodynamic basis as velocity Hilbert-space elements. -/
def macroBasisL2 {d : ℕ} (i : HydroIdx d) : L d :=
  (macroBasisSchwartz i).toLp 2 volume

/-- The basis functions in `L²` are represented by the macroscopic basis. -/
private theorem macroBasisL2_apply_ae {d : ℕ} (i : HydroIdx d) :
    (macroBasisL2 i : Vel d → ℝ) =ᵐ[volume] macroBasis 0 1 i :=
  ((macroBasisSchwartz i).coeFn_toLp two_ne_zero volume).trans
    (Eventually.of_forall (macroBasisSchwartz_apply i))

/-- The normalized hydrodynamic basis is orthonormal in ordinary velocity
square-integrability. -/
theorem orthonormal_macroBasisL2 {d : ℕ} (hd : 0 < d) :
    Orthonormal ℝ (macroBasisL2 (d := d)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [MeasureTheory.L2.inner_def, ← integral_macroBasis_mul_macroBasis (u := (0 : Vel d))
    (θ := 1) one_pos hd i j]
  apply integral_congr_ae
  filter_upwards [macroBasisL2_apply_ae i, macroBasisL2_apply_ae j] with v hi hj
  change ⟪macroBasisL2 i v, macroBasisL2 j v⟫ = _
  rw [Real.inner_apply, hi, hj, mul_comm]

/-- The orthogonal projection onto the hydrodynamic span in velocity. -/
def velocityMacroProjection (d : ℕ) : L d →L[ℝ] L d :=
  ∑ i : HydroIdx d, (innerSL ℝ (macroBasisL2 i)).smulRight (macroBasisL2 i)

/-- The macroscopic projection is the sum of the components in the macroscopic basis. -/
theorem velocityMacroProjection_apply {d : ℕ} (g : L d) :
    velocityMacroProjection d g = ∑ i : HydroIdx d, ⟪macroBasisL2 i, g⟫ • macroBasisL2 i := by
  simp [velocityMacroProjection]

/-- The velocity projection represents the Maxwellian moment formula. -/
theorem velocityMacroProjection_apply_ae {d : ℕ} (g : L d) :
    (velocityMacroProjection d g : Vel d → ℝ) =ᵐ[volume] macroProj 0 1 g := by
  rw [velocityMacroProjection_apply]
  have he (i : HydroIdx d) :
      ⟪macroBasisL2 i, g⟫ = ∫ v, g v * macroBasis (0 : Vel d) 1 i v := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [macroBasisL2_apply_ae i] with v hv
    change ⟪macroBasisL2 i v, g v⟫ = _
    rw [Real.inner_apply, hv, mul_comm]
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ)
    (fun i : HydroIdx d ↦ ⟪macroBasisL2 i, g⟫ • macroBasisL2 i),
    ae_all_iff.mpr (fun i : HydroIdx d ↦ Lp.coeFn_smul ⟪macroBasisL2 i, g⟫ (macroBasisL2 i)),
    ae_all_iff.mpr (fun i : HydroIdx d ↦ macroBasisL2_apply_ae i)] with v hS hM hB
  rw [hS, macroProj, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [hM i, Pi.smul_apply, smul_eq_mul, hB i, he i])

/-- Orthogonality to every hydrodynamic mode in the microscopic component. -/
theorem inner_macroBasis_sub_velocityMacroProjection {d : ℕ} (hd : 0 < d)
    (g : L d) (i : HydroIdx d) : ⟪macroBasisL2 i, g - velocityMacroProjection d g⟫ = 0 := by
  rw [inner_sub_right, velocityMacroProjection_apply, inner_sum]
  have h := (orthonormal_iff_ite.mp (orthonormal_macroBasisL2 hd))
  simp [real_inner_smul_right, h]

/-- The phase projection acts only on velocity, leaving the spatial
variable and its measure arbitrary. -/
def phaseMacroProjectionCLM {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : ℕ) :
    Lp ℝ 2 (μ.prod (volume : Measure (Vel d))) →L[ℝ] Lp ℝ 2 (μ.prod (volume : Measure (Vel d))) :=
  let E := lpUncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (μ := μ)
    (ν := (volume : Measure (Vel d)))
  E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((velocityMacroProjection d).compLpL 2 μ).comp
      E.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The bounded projection has the physical slice-wise moment formula as its
representative. -/
theorem phaseMacroProjectionCLM_apply_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {d : ℕ} (f : Lp ℝ 2 (μ.prod (volume : Measure (Vel d)))) :
    (phaseMacroProjectionCLM μ d f : X × Vel d → ℝ) =ᵐ[μ.prod volume]
      fun z ↦ macroProj 0 1 (fun v ↦ f (z.1, v)) z.2 := by
  let ν := (volume : Measure (Vel d))
  let E := lpUncurry ℝ (E := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (μ := μ) (ν := ν)
  let g := E.symm f
  let G := (velocityMacroProjection d).compLp g
  change ⇑(E G) =ᵐ[μ.prod ν] _
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable (E G)).measurable ?_)).2 ?_
  · unfold macroProj
    apply Finset.measurable_sum
    intro i _
    have hi := (continuous_macroBasis (u := (0 : Vel d)) (θ := 1) i).measurable
    have hf := (Lp.stronglyMeasurable f).measurable.mul (hi.comp measurable_snd)
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.comp
      measurable_fst |>.mul (hi.comp measurable_snd)
  filter_upwards [lpUncurry_apply_ae ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) G,
    (velocityMacroProjection d).coeFn_compLp' g,
    lpUncurry_symm_apply_ae ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f] with x hG hx hg
  change (fun v ↦ E G (x, v)) =ᵐ[ν] _
  refine hG.trans ?_
  rw [show G x = velocityMacroProjection d (g x) from hx]
  refine (velocityMacroProjection_apply_ae (g x)).trans (Eventually.of_forall fun v ↦ ?_)
  unfold macroProj
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact integral_congr_ae (hg.mono fun w hw ↦ congrArg (· * macroBasis 0 1 i w) hw)

/-- The ordinary physical coefficients of the macroscopic projection
are obtained by changing from the normalized hydrodynamic basis. -/
def macroPhysicalCoefficients (g : Vel 3 → ℝ) : MacroCoefficients where
  density := ∑ i : HydroIdx 3, (∫ v, g v * macroBasis 0 1 i v) * hydroCoeffA 3 i
  momentum := fun j ↦ ∑ i : HydroIdx 3, (∫ v, g v * macroBasis 0 1 i v) * hydroCoeffB 1 i j
  energy := ∑ i : HydroIdx 3, (∫ v, g v * macroBasis 0 1 i v) * hydroCoeffC 1 i

/-- The macroscopic projection has the polynomial convention of
AMUXY JFA 2012, §6. -/
theorem macroPhysicalCoefficients_field (g : Vel 3 → ℝ) (v : Vel 3) :
    (macroPhysicalCoefficients g).field v = macroProj 0 1 g v := by
  let c (i : HydroIdx 3) := ∫ v, g v * macroBasis 0 1 i v
  have hμ : maxwellian 1 (0 : Vel 3) 1 v = stdMaxwellian 3 v := by
    simp [maxwellian, stdMaxwellian_def]
  have h (i : HydroIdx 3) : macroBasis (0 : Vel 3) 1 i v =
      (hydroCoeffA 3 i + ⟪hydroCoeffB 1 i, v⟫ + hydroCoeffC 1 i * ‖v‖ ^ 2) *
        stdMaxwellian 3 v ^ (1 / 2 : ℝ) := by
    rw [macroBasis, hydroPoly_eq, sub_zero, hμ, Real.sqrt_eq_rpow]
  have he : macroProj 0 1 g v = ∑ i, c i * macroBasis 0 1 i v := rfl
  rw [he]
  simp_rw [h, ← mul_assoc, ← Finset.sum_mul]
  change (macroPhysicalCoefficients g).polynomial v * _ = _
  congr 1
  change (∑ i, c i * hydroCoeffA 3 i) +
      (∑ j, (∑ i, c i * hydroCoeffB 1 i j) * v j) +
      (∑ i, c i * hydroCoeffC 1 i) * ‖v‖ ^ 2 = _
  simp only [PiLp.inner_apply, Real.inner_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    mul_assoc]
  congr 1
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

end KineticTheory.Boltzmann
