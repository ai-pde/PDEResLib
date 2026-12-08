import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.MomentPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy

/-!
# The spatially integrated linearized moment equation

For a separated test `θ(t) η(x) ψ(v)` with Gaussian `ψ`, the linearized term of the physical weak
equation is `∫ (L g(x, ·), η(x) ψ) dx`. This file shows that the two linearized moments with fixed
Schwartz profiles are in `L²(ℝ³_x)`, and that the linearized pairing equals the spatial pairing of
`η` with the microscopic linearized moment. This is how the linearized part of `l` enters (6.3).

## Main results

* `IsPowerLawNonCutoff.memLp_fixedVelocityMoments`: the moments are in spatial `L²`.
* `IsPowerLawNonCutoff.physicalLinearizedPairing_eq_microscopicMoment`: the pairing identity.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- The two linearized moments `x ↦ (Γ(q, f(x, ·)), ψ)` and `x ↦ (Γ(f(x, ·), q), ψ)` are measurable.
-/
private theorem AMUXY.JFA.aestronglyMeasurable_fixedVelocityMoments
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f : Phase → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (q ψ : S) :
    AEStronglyMeasurable (fun x : V => collisionForm K q (fun v => f (x, v)) ψ) volume ∧
      AEStronglyMeasurable (fun x : V => collisionForm K (fun v => f (x, v)) q ψ) volume := by
  let Q := hK.schwartzToVelocityDissipation q
  let H := hK.schwartzToVelocityDissipation ψ
  let u (x : V) := velocitySlice K f x
  let B := hK.globalCollisionForm hγ
  have hB : Continuous (B : (Fin 3 → VelocityDissipationSpace K) → ℝ) := map_continuous B
  have hU := aestronglyMeasurable_phaseVelocitySlice hf hf₂ hfD
  have h₁ : Continuous (fun F => B ![Q, F, H]) := hB.comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const)
  have h₂ : Continuous (fun F => B ![F, Q, H]) := hB.comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const)
  constructor
  · refine (h₁.comp_aestronglyMeasurable hU).congr ?_
    filter_upwards [ae_finite_velocity_section hf hf₂ hfD] with x hx
    exact hK.globalCollisionForm_eq_of_ae hγ ![Q, u x, H]
      (f := ![(q : V → ℝ), (fun v => f (x, v)), (ψ : V → ℝ)])
      (fun i => by
        fin_cases i
        · exact q.continuous.measurable
        · exact hf.comp (by fun_prop)
        · exact ψ.continuous.measurable)
      (fun i => by
        fin_cases i
        · exact q.coeFn_toLp 2 volume
        · exact hx.2.2
        · exact ψ.coeFn_toLp 2 volume)
  · refine (h₂.comp_aestronglyMeasurable hU).congr ?_
    filter_upwards [ae_finite_velocity_section hf hf₂ hfD] with x hx
    exact hK.globalCollisionForm_eq_of_ae hγ ![u x, Q, H]
      (f := ![(fun v => f (x, v)), (q : V → ℝ), (ψ : V → ℝ)])
      (fun i => by
        fin_cases i
        · exact hf.comp (by fun_prop)
        · exact q.continuous.measurable
        · exact ψ.continuous.measurable)
      (fun i => by
        fin_cases i
        · exact hx.2.2
        · exact q.coeFn_toLp 2 volume
        · exact ψ.coeFn_toLp 2 volume)

/-- With two fixed Schwartz profiles each linearized spatial moment
belongs to ordinary spatial L² for a field of finite collision energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.memLp_fixedVelocityMoments
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f : Phase → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (q ψ : S) :
    MemLp (fun x : V => collisionForm K q (fun v => f (x, v)) ψ) 2 volume ∧
      MemLp (fun x : V => collisionForm K (fun v => f (x, v)) q ψ) 2 volume := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_fixedCollisionMoment_le hγ q ψ
  obtain ⟨h₁, h₂⟩ := aestronglyMeasurable_fixedVelocityMoments hK hγ hf hf₂ hfD q ψ
  have hB : ∀ᵐ x ∂(volume : Measure V),
      ‖collisionForm K q (fun v => f (x, v)) ψ‖ₑ ≤ C * velocitySliceDissipation K f x ∧
      ‖collisionForm K (fun v => f (x, v)) q ψ‖ₑ ≤ C * velocitySliceDissipation K f x := by
    filter_upwards [ae_finite_velocity_section hf hf₂ hfD,
      ae_velocitySliceDissipation_sq hf hf₂ hfD] with x hx hE
    have hr : (nonIsotropicEnergy K (fun v => f (x, v))) ^ (1 / 2 : ℝ) =
        velocitySliceDissipation K f x := by
      rw [← hE, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [hr] using hBound (f := fun v => f (x, v)) (hf.comp (by fun_prop)) hx.2.1
  have hF : C * (∫⁻ x, velocitySliceDissipation K f x ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    have h := lintegral_velocitySliceDissipation_sq hf hf₂ hfD
    simp only [ENNReal.rpow_two] at h
    rw [h]
    exact ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfD)
  exact ⟨⟨h₁, lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hF
    (eLpNorm_le_of_enorm_le hC (hB.mono fun _ h => h.1)))⟩,
    ⟨h₂, lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hF
    (eLpNorm_le_of_enorm_le hC (hB.mono fun _ h => h.2)))⟩⟩

/-- The linearized spatial pairing of a separated test is the
microscopic moment of the linearized operator paired in position. -/
theorem NonCutoff.IsPowerLawNonCutoff.physicalLinearizedPairing_eq_microscopicMoment
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤)
    {a : V → ℝ} (ha : MemLp a 2 volume) (ψ : S) :
    physicalLinearizedPairing K f (fun z => a z.1 * ψ z.2) =
      -(∫ x, a x * microscopicLinearizedMoment K (f - phaseMacroProjection f) ψ x) := by
  let q := maxwellianHalf
  let F (x : V) (v : V) := f (x, v)
  let Q (x : V) := collisionForm K q (F x) ψ
  let R (x : V) := collisionForm K (F x) q ψ
  have hq : (q : V → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) := maxwellianHalf_apply
  obtain ⟨C, hC, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hE (p : S) : nonIsotropicEnergy K p ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hSch p)
  have hm := hK.memLp_fixedVelocityMoments hγ hf hf₂ hfD q ψ
  have hI₁ : Integrable (fun x => a x * Q x) volume := ha.integrable_mul hm.1
  have hI₂ : Integrable (fun x => a x * R x) volume := ha.integrable_mul hm.2
  have hOne (x : V) (hx : MemLp (F x) 2 volume) (hEx : nonIsotropicEnergy K (F x) ≠ ⊤) :
      collisionForm K q (F x) (a x • (ψ : V → ℝ)) = a x * Q x ∧
        collisionForm K (F x) q (a x • (ψ : V → ℝ)) = a x * R x := by
    have hxM : Measurable (F x) := hf.comp (by fun_prop)
    exact ⟨(hK.collisionForm_smul hγ (a x) q.continuous.measurable hxM ψ.continuous.measurable
      (q.memLp 2 volume) hx (ψ.memLp 2 volume) (hE q) hEx (hE ψ)).2.2,
      (hK.collisionForm_smul hγ (a x) hxM q.continuous.measurable ψ.continuous.measurable
        hx (q.memLp 2 volume) (ψ.memLp 2 volume) hEx (hE q) (hE ψ)).2.2⟩
  have hp₁ : (∫ x, collisionForm K q (F x) (a x • (ψ : V → ℝ))) = ∫ x, a x * Q x := by
    apply integral_congr_ae
    filter_upwards [ae_finite_velocity_section hf hf₂ hfD] with x hx
    exact (hOne x hx.1 hx.2.1).1
  have hp₂ : (∫ x, collisionForm K (F x) q (a x • (ψ : V → ℝ))) = ∫ x, a x * R x := by
    apply integral_congr_ae
    filter_upwards [ae_finite_velocity_section hf hf₂ hfD] with x hx
    exact (hOne x hx.1 hx.2.1).2
  change -((∫ x, collisionForm K (fun v => Real.sqrt (stdMaxwellian 3 v)) (F x)
    (a x • (ψ : V → ℝ))) + ∫ x, collisionForm K (F x)
      (fun v => Real.sqrt (stdMaxwellian 3 v)) (a x • (ψ : V → ℝ))) = _
  rw [← hq]
  rw [hp₁, hp₂, ← integral_add hI₁ hI₂]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_finite_velocity_section hf hf₂ hfD] with x hx
  have he := hK.collisionForm_linearized_eq_micro hγ (f := F x) (hf.comp (by fun_prop))
    hx.1 hx.2.1 ψ
  change a x * Q x + a x * R x = a x * _
  rw [← mul_add]
  simp only [Q, R, hq, microscopicLinearizedMoment]
  exact congrArg (a x * ·) he

end KineticTheory.Boltzmann
