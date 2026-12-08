import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointEnergy
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # Transposition in the viscous jet space of AMSY (7.10) -/

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Interval

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Hahn–Banach for the viscous problem in (7.4), given the adjoint bound
in (7.9). The adjoint image is represented by Riesz in the viscous jet
norm, so the solution has the velocity weight and derivative of (7.10).
The two contributions to the data functional are the initial trace and
the time-integrated Maxwellian source. -/
theorem exists_viscous_transposition_of_adjoint_energy {T κ C M₀ M₁ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup X] [Module ℝ X]
    (h : X → ℝ → H) (u : X → ℝ)
    (A : X →ₗ[ℝ] Lp H 2
      (volume.restrict (Ioo 0 T))) (ℓ : X →ₗ[ℝ] ℝ)
    (henergy : ∀ φ, u φ ^ 2 + κ / 2 * (∫ t in 0..T, ‖h φ t‖ ^ 2) ≤
      C ^ 2 / (2 * κ) * (∫ t in 0..T, ‖A φ t‖ ^ 2))
    (hℓ : ∀ φ, |ℓ φ| ≤ M₀ * u φ + M₁ * √(∫ t in 0..T, ‖h φ t‖ ^ 2)) :
    ∃ fκ : Lp H 2 (volume.restrict (Ioo 0 T)),
      (∀ φ, ⟪fκ, A φ⟫_ℝ = ℓ φ) ∧
      ‖fκ‖ ≤ M₀ * (C / √(2 * κ)) + M₁ * (C / κ) := by
  refine LinearMap.exists_inner_eq_of_norm_le
    (H := Lp H 2 (volume.restrict (Ioo 0 T)))
    A ℓ (by positivity) fun φ => ?_
  have hq : (∫ t in 0..T, ‖A φ t‖ ^ 2) = ‖A φ‖ ^ 2 := by
    have hf := L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq (Lp.memLp (A φ))
    rw [← Lp.norm_def] at hf
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo, hf,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hnonneg : 0 ≤ ∫ t in 0..T, ‖h φ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have hu₁ := henergy φ
  rw [hq] at hu₁
  have husq : u φ ^ 2 ≤ (C / √(2 * κ) * ‖A φ‖) ^ 2 := by
    have hterm := mul_nonneg (show 0 ≤ κ / 2 by positivity) hnonneg
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hu₁, hterm]
  have hu : u φ ≤ C / √(2 * κ) * ‖A φ‖ := by
    exact (abs_le_of_sq_le_sq' husq (by positivity)).2
  have hvsq : (∫ t in 0..T, ‖h φ t‖ ^ 2) ≤ (C / κ * ‖A φ‖) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < κ / 2 by positivity)
    calc
      _ ≤ C ^ 2 / (2 * κ) * ‖A φ‖ ^ 2 := by linarith only [hu₁, sq_nonneg (u φ)]
      _ = _ := by field_simp [hκ.ne'] <;> ring
  have hv : √(∫ t in 0..T, ‖h φ t‖ ^ 2) ≤ C / κ * ‖A φ‖ :=
    (Real.sqrt_le_sqrt hvsq).trans_eq (Real.sqrt_sq (by positivity))
  exact (hℓ φ).trans ((add_le_add (mul_le_mul_of_nonneg_left hu hM₀)
    (mul_le_mul_of_nonneg_left hv hM₁)).trans_eq (by ring))

end KineticTheory.Boltzmann.AMSY
