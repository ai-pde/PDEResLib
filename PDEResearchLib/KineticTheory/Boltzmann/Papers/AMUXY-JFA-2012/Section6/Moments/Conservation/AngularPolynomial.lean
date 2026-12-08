import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.AngularMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.PolynomialRemainder

/-!
# Uniform angular integration of the moment-polynomial increments

The second-order Taylor expansion in the proof of (6.7) (p. 992):
`q(v') − q(v) = ∇q(v)·(v' − v) + ∫₀¹ (1 − τ) ∇²q(…) dτ (v' − v)²`. The first term is integrated with
the angular cancellation of `AngularMoments` and the remainder with `|v' − v|² ∼ θ² |v − v_*|²`.
This gives `|∫ b (q(v') − q(v)) dσ| ≲ |v − v_*| + |v − v_*|²`, which makes the collision moment
integrable for `γ + 1 > −3`, uniformly in the angular truncation.

## Main results

* `abs_integral_angularPolynomial_increment_le`: the angular bound.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "μ" => sphereMeasure 3

/-- The angular-truncated kernel is integrable on the sphere. -/
private theorem integrable_truncatedAngular {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) {ε : ℝ} (hε : 0 < ε) (z : V) :
    Integrable (fun σ : S => (K.angularTruncation ε).ang (⟪z, (σ : V)⟫ / ‖z‖)) μ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  let b := (K.angularTruncation ε).ang
  have hb : Measurable (fun σ : S => b (⟪z, (σ : V)⟫ / ‖z‖)) :=
    (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by fun_prop)
  refine ⟨hb.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg ((K.angularTruncation ε).ang_nonneg _)]
  have hB := h.lintegral_sphere_angularTruncation_le (by decide : 2 ≤ 3)
    (norm_smul_inv_norm (𝕜 := ℝ) hz) hε
  simp only [real_inner_smul_left, ← div_eq_inv_mul] at hB
  exact hB.trans_lt (by finiteness)

/-- The angular integral of the second-order Taylor remainder of a moment polynomial is bounded by a
constant times `(1 + |v| + |z|) |z|²`. -/
private theorem integral_angularPolynomial_remainder_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) (i : MacroMomentIdx) (v z : V) :
    let b (σ : S) := (K.angularTruncation ε).ang (⟪z, (σ : V)⟫ / ‖z‖)
    let δ (σ : S) := -postVelStar z 0 σ
    |∫ σ, b σ * (macroMomentPolynomial i (v + δ σ) - macroMomentPolynomial i v -
      macroMomentLinearPart i v (δ σ)) ∂μ| ≤
      ((C : ℝ) * angularMomentConst 3 s) * ((1 + 3 * ‖v‖ + ‖z‖) * ‖z‖ ^ 2) := by
  intro b δ
  let A := 1 + 3 * ‖v‖ + ‖z‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb := integrable_truncatedAngular h hε z
  have hδ (σ : S) : ‖δ σ‖ ≤ ‖z‖ := by
    simpa only [δ, norm_neg] using norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ)
  have hm : Measurable (fun σ : S => b σ * ‖δ σ‖ ^ 2) := by
    have hMeas : Measurable b :=
      (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by fun_prop)
    exact hMeas.mul (by unfold δ postVelStar; fun_prop)
  have hInt : Integrable (fun σ : S => b σ * ‖δ σ‖ ^ 2) μ := by
    refine (hb.const_mul (‖z‖ ^ 2)).mono' hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun σ => ?_
    rw [Real.norm_of_nonneg (mul_nonneg ((K.angularTruncation ε).ang_nonneg _) (sq_nonneg _))]
    rw [mul_comm (‖z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hδ σ) 2)
      ((K.angularTruncation ε).ang_nonneg _)
  have hE := (h.angularTruncation ε).lintegral_sphere_postVelStar_sq_le (by decide : 2 ≤ 3) hs z
  have hI : (∫ σ : S, b σ * ‖δ σ‖ ^ 2 ∂μ) ≤ (C : ℝ) * (angularMomentConst 3 s * ‖z‖ ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ =>
      mul_nonneg ((K.angularTruncation ε).ang_nonneg _) (sq_nonneg _)) hInt.1]
    have h' := ENNReal.toReal_mono (by finiteness) hE
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal
      (mul_nonneg (angularMomentConst_nonneg hs) (sq_nonneg _))] at h'
    simpa only [b, δ, norm_neg] using h'
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hInt.const_mul A) ?_).trans ?_
  · refine ae_of_all _ fun σ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((K.angularTruncation ε).ang_nonneg _)]
    rw [mul_left_comm A]
    refine mul_le_mul_of_nonneg_left ?_ ((K.angularTruncation ε).ang_nonneg _)
    exact (abs_macroMomentPolynomial_sub_linearPart_le i v (δ σ)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (hδ σ) (1 + 3 * ‖v‖)) (sq_nonneg _))
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hI hA).trans_eq (by dsimp [A]; ring)

/-- The angular average of a polynomial increment grows at most linearly
in the relative speed near zero. Its linear term uses angular cancellation. -/
theorem abs_integral_angularPolynomial_increment_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) (i : MacroMomentIdx) (v z : V) :
    let b (σ : S) := (K.angularTruncation ε).ang (⟪z, (σ : V)⟫ / ‖z‖)
    let δ (σ : S) := -postVelStar z 0 σ
    |∫ σ, b σ * (macroMomentPolynomial i (v + δ σ) - macroMomentPolynomial i v) ∂μ| ≤
      ((C : ℝ) * angularMomentConst 3 s) * (3 * (1 + ‖v‖) ^ 2 * ‖z‖ +
        (1 + 3 * ‖v‖ + ‖z‖) * ‖z‖ ^ 2) := by
  intro b δ
  let L := macroMomentLinearPart i v
  let d (σ : S) := b σ • δ σ
  let q (σ : S) := macroMomentPolynomial i (v + δ σ) - macroMomentPolynomial i v
  have hb := integrable_truncatedAngular h hε z
  have hδ (σ : S) : ‖δ σ‖ ≤ ‖z‖ := by
    simpa only [δ, norm_neg] using norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ)
  have hMeas : Measurable b :=
    (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by fun_prop)
  have hδMeas : Measurable δ := by unfold δ postVelStar; fun_prop
  have hd : Integrable d μ := by
    refine (hb.const_mul ‖z‖).mono' (hMeas.smul hδMeas).aestronglyMeasurable ?_
    exact ae_of_all _ fun σ => by
      change ‖b σ • δ σ‖ ≤ ‖z‖ * b σ
      rw [norm_smul, Real.norm_of_nonneg ((K.angularTruncation ε).ang_nonneg _), mul_comm ‖z‖]
      exact mul_le_mul_of_nonneg_left (hδ σ) ((K.angularTruncation ε).ang_nonneg _)
  have hL : Integrable (fun σ => L (d σ)) μ := L.integrable_comp hd
  have hR : Integrable (fun σ => b σ * (q σ - L (δ σ))) μ := by
    let A := (1 + 3 * ‖v‖ + ‖z‖) * ‖z‖ ^ 2
    have hq : Measurable q := by
      unfold q macroMomentPolynomial
      split <;> fun_prop
    refine (hb.const_mul A).mono' (hMeas.mul (hq.sub (L.continuous.measurable.comp
      hδMeas))).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    change ‖b σ * (q σ - L (δ σ))‖ ≤ A * b σ
    rw [norm_mul, Real.norm_of_nonneg ((K.angularTruncation ε).ang_nonneg _), mul_comm A]
    apply mul_le_mul_of_nonneg_left _ ((K.angularTruncation ε).ang_nonneg _)
    rw [Real.norm_eq_abs]
    refine (abs_macroMomentPolynomial_sub_linearPart_le i v (δ σ)).trans ?_
    exact mul_le_mul (add_le_add_right (hδ σ) (1 + 3 * ‖v‖)) (pow_le_pow_left₀ (norm_nonneg _)
      (hδ σ) 2)
      (sq_nonneg _) (by positivity)
  have hdBound : ‖∫ σ, d σ ∂μ‖ ≤ (C : ℝ) * angularMomentConst 3 s * ‖z‖ := by
    simpa only [d, δ, smul_neg, integral_neg, norm_neg] using
      norm_integral_angularTruncation_displacement_le h (by decide : 2 ≤ 3) hs hε z
  have hEq : (fun σ => b σ * q σ) = fun σ => L (d σ) + b σ * (q σ - L (δ σ)) := by
    funext σ
    rw [show L (d σ) = b σ * L (δ σ) from L.map_smul (b σ) (δ σ)]
    ring
  change |∫ σ, b σ * q σ ∂μ| ≤ _
  rw [hEq, integral_add hL hR, L.integral_comp_comm hd]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (3 * (1 + ‖v‖) ^ 2) * ((C : ℝ) * angularMomentConst 3 s * ‖z‖) +
        ((C : ℝ) * angularMomentConst 3 s) * ((1 + 3 * ‖v‖ + ‖z‖) * ‖z‖ ^ 2) :=
      add_le_add ((abs_macroMomentLinearPart_le i v _).trans
        (mul_le_mul_of_nonneg_left hdBound (by positivity)))
        (integral_angularPolynomial_remainder_le h hs hε i v z)
    _ = _ := by ring

end KineticTheory.Boltzmann.AMUXY.JFA
