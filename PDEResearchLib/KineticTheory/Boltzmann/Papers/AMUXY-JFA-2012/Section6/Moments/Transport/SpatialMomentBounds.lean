import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearTerms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.ConservedMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.PolynomialMomentExtension

/-!
# Spatial norms of the linear and quadratic velocity moments

This file bounds, in `L²(ℝ³_x)`, the velocity moments that appear in (6.4) and (6.5): a Schwartz
moment (including the flux tests `vⱼ ψ`) by the phase collision norm, and the linearized moment
`(L g₂, e*)` by the microscopic collision energy at the same order.

## Main results

* `eLpNorm_le_of_enorm_le`: pointwise to `L²` bounds.
* `IsPowerLawNonCutoff.exists_eLpNorm_velocityMoment_le_phaseDissipation`: Schwartz moments.
* `microscopicLinearizedMoment`,
  `IsPowerLawNonCutoff.exists_eLpNorm_microscopicLinearizedMoment_le`: the linearized moment and its
  bound.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "D" => fun (K : CollisionKernel 3) (f : Phase → ℝ) => sliceDissipation K f ^ (1 /
  2 : ℝ)

/-- An almost-everywhere pointwise bound gives a spatial L² estimate. -/
theorem AMUXY.JFA.eLpNorm_le_of_enorm_le {f : V → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {G : V → ℝ≥0∞} (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ C * G x) :
    eLpNorm f 2 volume ≤ C * (∫⁻ x, G x ^ 2) ^ (1 / 2 : ℝ) := by
  have H := lintegral_mono_ae (h.mono fun x hx =>
    pow_le_pow_left' hx (2 : ℕ))
  simp only [mul_pow] at H
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC), ← eLpNorm_two_sq] at H
  have hh := ENNReal.rpow_le_rpow H (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hh
  have hC₂ : (C ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = C := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hC₂] at hh
  simpa using hh

/-- The velocity integral of a Schwartz test has spatial L² norm
controlled by the phase collision norm, including velocity flux tests. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_eLpNorm_velocityMoment_le_phaseDissipation
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ψ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f → MemLp f 2 volume →
      sliceDissipation K f ≠ ⊤ → eLpNorm (velocityMoment volume f ψ) 2 volume ≤ C * D K f := by
  obtain ⟨C, hC, h⟩ := hK.exists_velocityMoment_le_collisionRoot ψ
  refine ⟨C, hC, fun {f} hf hf₂ hfD => ?_⟩
  have hA : ∀ᵐ x ∂(volume : Measure V),
      ‖velocityMoment volume f ψ x‖ₑ ≤ C * velocitySliceDissipation K f x := by
    filter_upwards [ae_velocitySliceDissipation_sq hf hf₂ hfD] with x hx
    have hR : (nonIsotropicEnergy K (fun v => f (x, v))) ^ (1 / 2 : ℝ) =
        velocitySliceDissipation K f x := by
      rw [← hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [← hR]
    exact h (hf.comp (by fun_prop))
  have hh := eLpNorm_le_of_enorm_le hC hA
  have hD := lintegral_velocitySliceDissipation_sq hf hf₂ hfD
  simp only [ENNReal.rpow_two] at hD
  rwa [hD] at hh

/-- The linearized part of the microscopic moment is the sum of the two
Maxwellian pairings at each position, with the sign of (6.4). -/
def AMUXY.JFA.microscopicLinearizedMoment (K : CollisionKernel 3) (f : Phase → ℝ)
    (ψ : S) (x : V) : ℝ :=
  let q (v : V) := Real.sqrt (stdMaxwellian 3 v)
  collisionForm K q (fun v => f (x, v)) ψ + collisionForm K (fun v => f (x, v)) q ψ

/-- The collision contribution to (6.5) is controlled by the full
microscopic collision energy at the same spatial derivative order. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_eLpNorm_microscopicLinearizedMoment_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (ψ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f → MemLp f 2 volume →
      sliceDissipation K f ≠ ⊤ →
      eLpNorm (microscopicLinearizedMoment K f ψ) 2 volume ≤ C * D K f := by
  let q := stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)
  have hq : (q : V → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) := by
    funext v
    rw [Real.sqrt_eq_rpow]
    exact stdMaxwellianPowerRealSchwartz_apply _ _ _ _
  obtain ⟨C, hC, h⟩ := hK.exists_fixedCollisionMoment_le hγ q ψ
  have hCf : C + C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC, hC⟩
  refine ⟨C + C, hCf, fun {f} hf hf₂ hfD => ?_⟩
  have hA : ∀ᵐ x ∂(volume : Measure V),
      ‖microscopicLinearizedMoment K f ψ x‖ₑ ≤ (C + C) * velocitySliceDissipation K f x := by
    filter_upwards [ae_velocitySliceDissipation_sq hf hf₂ hfD,
      ae_finite_velocity_section hf hf₂ hfD] with x hx hfv
    have hR : (nonIsotropicEnergy K (fun v => f (x, v))) ^ (1 / 2 : ℝ) =
        velocitySliceDissipation K f x := by
      rw [← hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    obtain ⟨h₁, h₂⟩ := h (f := fun v => f (x, v)) (hf.comp (by fun_prop)) hfv.2.1
    rw [hq, hR] at h₁ h₂
    exact (enorm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [add_mul]))
  have hb := eLpNorm_le_of_enorm_le hCf hA
  have hD := lintegral_velocitySliceDissipation_sq hf hf₂ hfD
  simp only [ENNReal.rpow_two] at hD
  rwa [hD] at hb

end KineticTheory.Boltzmann
