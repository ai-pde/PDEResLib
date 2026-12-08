import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.ProjectionNorm

/-!
# Comparing the velocity norms of macroscopic graph components

Each velocity slice of `P g` is a finite Gaussian synthesis, so its non-isotropic norm is bounded by
its ordinary `L²_v` norm with a constant independent of the spatial order. This is the velocity fact
used in `J¹²`, `J²¹` and `MixedSpatialPairing`.

## Main results

* `IsPowerLawNonCutoff.exists_velocitySlice_macroPart_dissipation_le`: the slice bound.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "I" => PhaseDerivativeIndex

/-- The velocity projection depends only on the almost everywhere class of the field. -/
private theorem AMUXY.JFA.macroProj_congr_ae {f g : V → ℝ} (h : f =ᵐ[volume] g) :
    macroProj 0 1 f = macroProj 0 1 g := by
  funext v
  unfold macroProj
  refine Finset.sum_congr rfl fun i _ => congrArg (· * macroBasis 0 1 i v) ?_
  exact integral_congr_ae (h.mono fun w hw => congrArg (· * macroBasis 0 1 i w) hw)

/-- Each macroscopic slice has its collision norm bounded by its own
ordinary velocity norm. The constant is independent of spatial order. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_velocitySlice_macroPart_dissipation_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ} (u : W K N) (a : I (derivativeOrders N 0)),
      let f := ((spatialMacroPart hK u).toEnergy.components a : Phase → ℝ)
      ∀ᵐ x ∂(volume : Measure V),
        velocitySliceDissipation K f x ≤ C * velocitySliceL2 K f x := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_velocityMomentEnergy_le
    (macroBasisSchwartz (d := 3)) macroBasisSchwartz
  refine ⟨C ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,
    fun {N} u a => ?_⟩
  intro f
  have hf := finite_spatialGraphComponent (spatialMacroPart hK u) a
  let g := (u.toEnergy.components a : Phase → ℝ)
  have hProj : ∀ᵐ x ∂(volume : Measure V),
      (fun v => f (x, v)) =ᵐ[volume] macroProj 0 1 (fun v => g (x, v)) :=
    Measure.ae_ae_of_ae_prod (spatialMacroPart_component hK u a)
  filter_upwards [hProj, ae_finite_velocity_section hf.1 hf.2.1 hf.2.2] with x hx hfx
  let p := velocitySlice K f x
  have hp : (p.toL2 : V → ℝ) =ᵐ[volume] macroProj 0 1 (fun v => g (x, v)) :=
    hfx.2.2.trans hx
  have he : (p.toL2 : V → ℝ) =ᵐ[volume] macroProj 0 1 p.toL2 := by
    rw [macroProj_congr_ae hp, macroProj_macroProj one_pos (by decide : 0 < 3)]
    exact hp
  have h := hBound p.measurable_toL2
  have h₁ : nonIsotropicEnergy K (macroProj 0 1 p.toL2) ≤ C * eLpNorm p.toL2 2 volume ^ 2 := by
    unfold macroProj
    simpa only [macroBasisSchwartz_apply] using h
  have h₂ := ENNReal.rpow_le_rpow h₁ (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hm : Measurable (macroProj 0 1 p.toL2) := by
    unfold macroProj
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (continuous_macroBasis (u := (0 : V)) (θ := 1) i).measurable
  have he' : nonIsotropicEnergy K p.toL2 = nonIsotropicEnergy K (macroProj 0 1 p.toL2) := by
    rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K p.measurable_toL2,
      nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hm,
      eLpNorm_congr_ae (velocityCollisionVector_congr_ae K he)]
  rw [← he', p.collisionRoot_eq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h₂
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h₂
  simpa only [velocitySliceDissipation, velocitySliceL2, p, Lp.enorm_def] using h₂

end KineticTheory.Boltzmann
