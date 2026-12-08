import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.VelocityLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.GaussianDecomposition

/-! # Pointwise Gaussian bounds for the differentiated background in (4.4)

The derivatives `∂^{β₃} μ^{1/2}` that appear in the Leibniz rule (4.4) of [AMUXY12] are Gaussians
times polynomials. This file introduces the unnormalized Gaussian `G_a(v) = exp(-a|v|²)` and
proves the pointwise bounds used to move Gaussian decay across a collision: a Gaussian times a
Schwartz profile has Gaussian decay together with its gradient, and the increment of such a
background between two velocities is bounded by the clipped distance times Gaussians of slightly
smaller exponent at the two endpoints.

## Main definitions

* `backgroundGaussian a v = exp(-a|v|²)`, written `G a` in this folder.

## Main results

* `hasFDerivAt_backgroundGaussian`: `∇G_a(v) = -2a G_a(v) v`.
* `exists_gaussianProfile_bounds`: `|G_a r| ≤ C G_a` and `|∇(G_a r)| ≤ C G_a` for Schwartz `r`.
* `gaussianProfile_sub_le_min`: `|m(w) - m(v)| ≤ A e min(|w - v|, 1) (G_{5/32}(v) + G_{5/32}(w))`
  when `|m|, |∇m| ≤ A G_{3/16}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped SchwartzMap RealInnerProductSpace LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
/-- The unnormalized radial Gaussian `G_a(v) = exp(-a|v|²)` used in the background bounds. The
square-root Maxwellian is `(2π)^{-3/4} G_{1/4}`. -/
def backgroundGaussian (a : ℝ) (v : V) : ℝ := Real.exp (-(a * ‖v‖ ^ 2))

local notation "G" => backgroundGaussian

/-- The derivative of the unnormalized radial Gaussian: `DG_a(v) = G_a(v) · (-a) · 2⟨v, ·⟩`. -/
theorem hasFDerivAt_backgroundGaussian (a : ℝ) (v : V) : HasFDerivAt (G a)
    ((G a v) • ((-a) • ((2 : ℝ) • (innerSL ℝ v)))) v := by
  unfold backgroundGaussian
  have hsq : HasFDerivAt (fun w : V => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    have hs : HasFDerivAt (fun w : V => ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ v) v := by
      simpa using (hasFDerivAt_id v).norm_sq
    exact hs.congr_fderiv (by simp only [two_smul])
  have hd := hsq.const_mul (-a)
  simpa only [neg_mul] using hd.exp

/-- A Gaussian times a Schwartz profile retains Gaussian decay after
one derivative. The profile absorbs the linear factor from the derivative
of the Gaussian. -/
theorem exists_gaussianProfile_bounds (a : ℝ) (ha : 0 < a) (r : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V,
      ‖G a v * r v‖ ≤ C * G a v ∧
      ‖fderiv ℝ (fun w : V => G a w * r w) v‖ ≤ C * G a v := by
  let C₀ := SchwartzMap.seminorm ℝ 0 0 r
  let C₁ := SchwartzMap.seminorm ℝ 0 1 r
  let C₂ := SchwartzMap.seminorm ℝ 1 0 r
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _
  have hC₁ : 0 ≤ C₁ := apply_nonneg _ _
  have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  refine ⟨C₀ + C₁ + 2 * a * C₂, by positivity, fun v => ?_⟩
  have hG₀ : 0 ≤ G a v := Real.exp_nonneg _
  have hGd := hasFDerivAt_backgroundGaussian a v
  have hDv : ‖fderiv ℝ (G a) v‖ ≤ G a v * (a * (2 * ‖v‖)) := by
    rw [hGd.fderiv, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hG₀, norm_neg,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        innerSL_apply_norm]
  have hrv : ‖r v‖ ≤ C₀ := SchwartzMap.norm_le_seminorm ℝ r v
  have hr₁ : ‖fderiv ℝ r v‖ ≤ C₁ := by
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ r 1 v
  have hr₂ : ‖v‖ * ‖r v‖ ≤ C₂ := by
    simpa only [pow_one, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ 1 0 r v
  constructor
  · rw [norm_mul, Real.norm_of_nonneg hG₀, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrv.trans ((le_add_of_nonneg_right hC₁).trans
      (le_add_of_nonneg_right (by positivity)))) hG₀
  · rw [fderiv_fun_mul hGd.differentiableAt r.differentiable.differentiableAt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hG₀]
    calc
      _ ≤ G a v * C₁ + ‖r v‖ * (G a v * (a * (2 * ‖v‖))) :=
        add_le_add (mul_le_mul_of_nonneg_left hr₁ hG₀)
          (mul_le_mul_of_nonneg_left hDv (norm_nonneg _))
      _ = (C₁ + 2 * a * (‖v‖ * ‖r v‖)) * G a v := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left hC₀

/-- A Gaussian with slightly weaker decay bounds its translates on a unit ball. -/
private theorem gaussian_three_sixteenths_on_unitBall {v w : V} (h : ‖w - v‖ ≤ 1) :
    G (3 / 16 : ℝ) w ≤ Real.exp 1 * G (5 / 32 : ℝ) v := by
  have hv : ‖v‖ ≤ ‖w‖ + 1 := by
    calc
      ‖v‖ = ‖w - (w - v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖w‖ + ‖w - v‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right h _
  have hvsq := pow_le_pow_left₀ (norm_nonneg v) hv 2
  unfold backgroundGaussian
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hvsq, sq_nonneg (‖w‖ - 5)]

/-- The background increment is bounded by a clipped distance times the
Gaussians at the two endpoints. The retained exponent allows one quarter
Maxwellian to be moved to the input square. For `|w - v| ≤ 1` the mean value theorem on the
segment is used, otherwise the two values are bounded separately. -/
theorem gaussianProfile_sub_le_min {m : S} {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (v w : V) :
    ‖m w - m v‖ ≤ A * Real.exp 1 * min ‖w - v‖ 1 *
      (G (5 / 32 : ℝ) v + G (5 / 32 : ℝ) w) := by
  by_cases h : ‖w - v‖ ≤ 1
  · have hball : w ∈ closedBall v 1 := by simpa only [mem_closedBall, dist_eq_norm] using h
    have hbound (x : V) (hx : x ∈ closedBall v 1) :
        ‖fderiv ℝ m x‖ ≤ A * (Real.exp 1 * G (5 / 32 : ℝ) v) := by
      have hx' : ‖x - v‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hx
      exact (hd x).trans (mul_le_mul_of_nonneg_left (gaussian_three_sixteenths_on_unitBall hx') hA)
    have hmv : ‖m w - m v‖ ≤ (A * (Real.exp 1 * G (5 / 32 : ℝ) v)) * ‖w - v‖ :=
      (convex_closedBall v 1).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => m.differentiable x) hbound (mem_closedBall_self (by norm_num)) hball
    rw [min_eq_left h]
    refine hmv.trans ?_
    rw [show A * (Real.exp 1 * G (5 / 32 : ℝ) v) * ‖w - v‖ =
      (A * Real.exp 1 * ‖w - v‖) * G (5 / 32 : ℝ) v by ring]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [min_eq_right (le_of_not_ge h), mul_one]
    refine (norm_sub_le _ _).trans ((add_le_add (hm w) (hm v)).trans ?_)
    rw [← mul_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    unfold backgroundGaussian
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_comm (Real.exp (-(3 / 16 * ‖w‖ ^ 2)))]
    exact add_le_add (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖]))
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖]))

end KineticTheory.Boltzmann.AMUXY.JFA
