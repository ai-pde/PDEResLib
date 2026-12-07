import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointEnergy
import PDEResearchLib.Toolkit.MeasureTheory.L2ProductConvergence

/-! # The backward energy estimate in the viscous Hilbert dual -/

open MeasureTheory Set
open scoped ENNReal Interval InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Assume `0 ≤ C`, `0 ≤ D`, and `‖u‖ ^ 2 ≤ C * D`. Then the absolute value of `⟪A, u⟫_ℝ` is
bounded above by `√D * (√C * ‖A‖)`. -/
private theorem adjoint_residual_abs_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u A : H} {C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D) (hU : ‖u‖ ^ 2 ≤ C * D) :
    |⟪A, u⟫_ℝ| ≤ √D * (√C * ‖A‖) := by
  have h := Real.sqrt_le_sqrt hU
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC] at h
  calc
    _ ≤ ‖A‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * (√C * √D) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

/-- Estimate (7.9) in the single Hilbert norm used for the weak viscous existence
proof. The Riesz representative of the residual is measured in the same space
as the viscous test. -/
theorem backward_viscous_energy_le_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T κ C : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C)
    {E r D : ℝ → ℝ} {u A : ℝ → H} (hA : MemLp A 2 (volume.restrict (Ioo 0 T)))
    (hE : AbsolutelyContinuousOnInterval E 0 T) (hET : E T = 0)
    (hr : IntervalIntegrable r volume 0 T) (hD : ContinuousOn D (Icc 0 T))
    (hE₀ : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hr₀ : ∀ t ∈ Icc 0 T, 0 ≤ r t) (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hU : ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 ≤ C * D t)
    (hdiff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      -deriv E t + κ * D t ≤ r t * E t + 2 * ⟪A t, u t⟫_ℝ) :
    ∀ t ∈ Icc 0 T, E t + κ / 2 * (∫ τ in t..T, D τ) ≤
      ((2 * Real.exp (∫ τ in 0..T, r τ)) ^ 2 / (2 * κ)) * C *
        (eLpNorm A 2 (volume.restrict (Ioo 0 T))).toReal ^ 2 := by
  let q (t : ℝ) := √C * ‖A t‖
  let P (t : ℝ) := √(D t) * q t
  let M := 2 * Real.exp (∫ τ in 0..T, r τ)
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hQ : MemLp q 2 (volume.restrict (Ioo 0 T)) := hA.norm.const_mul _
  have hqi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
    (hQ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hq₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
    ((memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mp hQ)
  have hPi : IntervalIntegrable P volume 0 T := by
    have hcont := Real.continuous_sqrt.comp_continuousOn
      (by simpa [uIcc_of_le hT] using hD : ContinuousOn D (uIcc 0 T))
    simpa only [P, Function.comp_apply, mul_comm] using hqi.mul_continuousOn hcont
  have hDi : IntervalIntegrable D volume 0 T := hD.intervalIntegrable_of_Icc hT
  have hbound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      -deriv E t + κ * D t ≤ r t * E t + 2 * P t := by
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Icc] with t ht htI
    have hb : |⟪A t, u t⟫_ℝ| ≤ P t := adjoint_residual_abs_le hC (hD₀ t htI) (hU t htI)
    linarith only [ht, (le_abs_self _).trans hb]
  have hB := backward_viscous_energy_le hT hκ.le hE hET hr hDi hPi hE₀ hr₀ hD₀
    (fun _ _ => by unfold P q; positivity) hbound
  have h := backward_viscous_energy_L2 (C := M) hκ hD₀ hDi hq₂ hPi hB
  intro t ht
  have hM : 0 ≤ M ^ 2 / (2 * κ) := by positivity
  have hle := intervalIntegral.integral_mono_interval (μ := volume) (f := fun t => q t ^ 2)
    ht.1 ht.2 le_rfl (ae_of_all _ fun _ => sq_nonneg _) hq₂
  have he : (∫ τ in 0..T, q τ ^ 2) =
      C * (eLpNorm A 2 (volume.restrict (Ioo 0 T))).toReal ^ 2 := by
    simp only [q, mul_pow, Real.sq_sqrt hC, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
      L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hA]
  refine (h t ht).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle.trans_eq he) hM

end KineticTheory.Boltzmann.AMSY
