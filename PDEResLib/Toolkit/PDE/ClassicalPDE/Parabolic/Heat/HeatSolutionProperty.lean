import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatSolution
import PDEResLib.Toolkit.MeasureTheory.Convolution.PointwiseApproximateIdentity

/-!
# Bounds and initial values for the heat equation

Properties of the solution `u(x, t) = ∫ Φ(x - y, t) g(y) dy` of the heat equation: the bound by the
data, and the initial condition, which follows from the general approximate identity
`PDEResLib.tendsto_integral_smul_of_tendsto_mass` once the Gaussian tail is shown to vanish as
`t → 0⁺`.

## Main results

* `Heat.heatND_maximum_principle`: if `|g| ≤ B` then `|u| ≤ B`.
* `Heat.heatKernelND_IVP_limit`: for bounded continuous `g`, `u(x, t) → g(x)` as `t → 0⁺`.
-/

namespace Heat

noncomputable section

open Real Set MeasureTheory Metric Filter Function Pointwise
open scoped BigOperators Topology Measure

/-- `heatKernelND α (-z) t` equals `heatKernelND α z t`. -/
lemma heatKernelND_even (z : E n) : heatKernelND α (-z) t = heatKernelND α z t := by
  unfold heatKernelND
  rw [norm_neg]

/-- The heat kernel has integral `1` in the variable `y`. -/
lemma heatKernelND_mass_one_x_sub_y_even (x : E n) (hα : 0 < α) (ht : 0 < t) :
    ∫ y : E n, heatKernelND α (x - y) t = (1 : ℝ) := by
  rw [show (fun y : E n ↦ heatKernelND α (x - y) t) = fun y : E n ↦ heatKernelND α (-x + y) t by
    ext y
    have h_eq : x - y = -(-x + y) := by abel
    rw [h_eq, heatKernelND_even]]
  rw [MeasureTheory.integral_add_left_eq_self (f := fun y : E n ↦ heatKernelND α y t)]
  exact integral_heatKernelND_one_gaussian α t hα ht

/-- The solution of the heat equation is bounded by the bound of its data. -/
lemma heatND_maximum_principle (x : E n) {α t B : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hg_meas : AEMeasurable g) (hBound : ∀ y, |g y| ≤ B) :
    |heatConvolutionHKND α g x t| ≤ B := by
  have _ := hg_meas
  have h := norm_integral_le_of_norm_le ((integrable_heatKernelND_slice hα ht x).mul_const B)
    (ae_of_all _ fun y ↦ (by
      rw [norm_mul, Real.norm_of_nonneg (heatKernelND_pos _ _ hα ht).le]
      exact mul_le_mul_of_nonneg_left (hBound y) (heatKernelND_pos _ _ hα ht).le :
      ‖heatKernelND α (x - y) t * g y‖ ≤ heatKernelND α (x - y) t * B))
  rwa [integral_mul_const, heatKernelND_mass_one_x_sub_y_even x hα ht, one_mul] at h

/-- The one-dimensional radial integral of the Gaussian tail under rescaling. -/
lemma integral_radial_1D_equiv {δ s : ℝ} {n : ℕ} (hs : 0 < s) (hn : n ≠ 0) :
    ∫ y : ℝ in Set.Ioi 0, y ^ (n - 1) * Set.indicator {w : ℝ | δ / s ≤ |s⁻¹ * w|} (fun w ↦
        Real.exp (-(s⁻¹ * w)^2)) y =
    s ^ (n : ℝ) * ∫ y : ℝ in Set.Ioi 0, y ^ (n - 1) * Set.indicator {w : ℝ | δ / s ≤ |w|} (fun w ↦
        Real.exp (-w^2)) y := by
  have h := integral_comp_mul_left_Ioi (fun y ↦ y ^ (n - 1) *
    {w : ℝ | δ / s ≤ |w|}.indicator (fun w ↦ Real.exp (-w ^ 2)) y) 0 (inv_pos.2 hs)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  have hpow : s ^ (n : ℝ) = s ^ (n - 1) * s := by
    rw [Real.rpow_natCast, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  rw [hpow, mul_assoc, ← h, ← integral_const_mul]
  simp only [indicator_apply, mem_ofPred_eq, mul_pow, inv_pow]
  field_simp

/-- The integral of the Gaussian tail under rescaling. -/
lemma integral_comp_smul_indicator_gaussian {δ s : ℝ} {n : ℕ} (hs : 0 < s) :
    ∫ z : E n, Set.indicator {w : E n | δ / s ≤ ‖s⁻¹ • w‖} (fun w ↦ Real.exp (-‖s⁻¹ • w‖^2)) z =
    s ^ (n : ℝ) * ∫ z : E n, Set.indicator {w : E n | δ / s ≤ ‖w‖} (fun w ↦
        Real.exp (-‖w‖^2)) z := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E n))
    ({w | δ / s ≤ ‖w‖}.indicator fun w ↦ Real.exp (-‖w‖ ^ 2)) hs.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast] at h
  exact h

/-- The mass of the heat kernel outside a ball, as a Gaussian tail. -/
lemma heatTail_changeOfVariablesND {α t δ : ℝ} {n : ℕ} (x : E n) (hα : 0 < α)
    (ht : 0 < t) :
    (∫ y : E n, Set.indicator {y : E n | δ ≤ ‖y - x‖}
              (fun y ↦ heatKernelND α (x - y) t) y)
    = (1 / Real.pi ^ ((n : ℝ) / 2)) *
      ∫ z : E n, Set.indicator
               {z : E n | (δ / Real.sqrt (4 * α * t)) ≤ ‖z‖}
               (fun z ↦ Real.exp (-‖z‖^2)) z := by
  set s : ℝ := √(4 * α * t) with hs_def
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 4 * α * t := Real.sq_sqrt (by positivity)
  have hc : (√(4 * π * α * t)) ^ n = π ^ ((n : ℝ) / 2) * s ^ (n : ℝ) := by
    rw [show 4 * π * α * t = π * (4 * α * t) by ring, Real.sqrt_mul pi_pos.le, mul_pow,
      Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast (π ^ _), ← Real.rpow_mul pi_pos.le,
      one_div_mul_eq_div]
  have hF (y : E n) : {y | δ ≤ ‖y - x‖}.indicator (fun y ↦ heatKernelND α (x - y) t) y =
      (1 / (√(4 * π * α * t)) ^ n) * {w : E n | δ / s ≤ ‖s⁻¹ • w‖}.indicator
        (fun w ↦ Real.exp (-‖s⁻¹ • w‖ ^ 2)) (y - x) := by
    have h1 : ‖s⁻¹ • (y - x)‖ = ‖y - x‖ / s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    simp only [indicator_apply, mem_ofPred_eq, h1, div_le_div_iff_of_pos_right hs, heatKernelND,
      norm_sub_rev x y, div_pow, hs2, neg_div, mul_ite, mul_zero]
  simp_rw [hF]
  rw [integral_const_mul, integral_sub_right_eq_self (fun w ↦ {w : E n | δ / s ≤
    ‖s⁻¹ • w‖}.indicator (fun w ↦ Real.exp (-‖s⁻¹ • w‖ ^ 2)) w) x,
    integral_comp_smul_indicator_gaussian hs, hc]
  field_simp

/-- The function `g` is bounded. -/
def IsBoundedAbsND (g : E n → ℝ) : Prop := ∃ B, ∀ y, |g y| ≤ B

/-- The Gaussian `exp (-‖z‖²)` is integrable on `ℝⁿ`. -/
lemma integrable_gaussianND : Integrable (fun z : E n ↦ Real.exp (-‖z‖^2)) :=
  .of_integral_ne_zero (by rw [integral_gaussian_norm_euclidean]; positivity)

/-- Outside the ball of radius `R` the Gaussian is at most `R⁻² ‖z‖² exp (-‖z‖²)`. -/
lemma gaussian_tail_boundND {R : ℝ} (hR : 0 < R) (z : E n) :
    Set.indicator {w : E n | R ≤ ‖w‖} (fun w ↦ Real.exp (-‖w‖^2)) z
      ≤ (1 / R ^ 2) * (‖z‖ ^ (2 : ℝ) * Real.exp (-‖z‖^2)) := by
  by_cases hz : R ≤ ‖z‖
  · rw [Set.indicator_of_mem (show z ∈ _ from hz), Real.rpow_two, ← mul_assoc, one_div_mul_eq_div]
    exact le_mul_of_one_le_left (Real.exp_pos _).le ((one_le_div (by positivity)).2 (by gcongr))
  · rw [Set.indicator_of_notMem (show z ∉ _ from hz)]
    positivity

/-- The function `‖z‖² exp (-‖z‖²)` is integrable. -/
lemma integrable_norm_rpow_two_mul_gaussianND :
    Integrable (fun z : E n ↦ ‖z‖ ^ (2 : ℝ) * Real.exp (-‖z‖^2)) := by
  -- `‖z‖² exp (-‖z‖²) ≤ 2 exp (-‖z‖² / 2)`
  have h : Integrable fun z : E n ↦ Real.exp (-(1 / 2) * ‖z‖ ^ 2) := .of_integral_ne_zero (by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]; positivity)
  refine (h.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_two,
    show -‖z‖ ^ 2 = -(1 / 2) * ‖z‖ ^ 2 + -(1 / 2) * ‖z‖ ^ 2 by ring, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 := Real.mul_exp_neg_le_exp_neg_one (1 / 2 * ‖z‖ ^ 2)
  rw [← neg_mul] at h1
  linarith [Real.exp_le_one_iff.2 (neg_one_lt_zero (R := ℝ)).le]

/-- The Gaussian tail tends to zero as the radius tends to infinity. -/
lemma gaussian_tail_tendsto_zeroND :
    Tendsto (fun R : ℝ ↦ ∫ z : E n, Set.indicator {w : E n | R ≤ ‖w‖} (fun w ↦ Real.exp (-‖w‖^2))
        z) atTop (𝓝 0) := by
  have h_lim : Tendsto (fun R : ℝ ↦ (1 / R ^ 2) * ∫ z : E n, ‖z‖ ^ (2 : ℝ) *
      Real.exp (-‖z‖^2)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (n := 2)
        (by norm_num))).mul_const _
  have h_bound : ∀ᶠ R in atTop, ∫ z : E n, Set.indicator {w : E n | R ≤ ‖w‖} (fun w ↦
      Real.exp (-‖w‖^2)) z ≤ (1 / R ^ 2) * ∫ z : E n, ‖z‖ ^ (2 : ℝ) * Real.exp (-‖z‖^2) := by
    refine eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩
    rw [← MeasureTheory.integral_const_mul]
    have hIntR : Integrable (fun z : E n ↦ (1 / R ^ 2) * (‖z‖ ^ (2 : ℝ) * Real.exp (-‖z‖^2))) :=
      integrable_norm_rpow_two_mul_gaussianND.const_mul (1 / R ^ 2)
    exact integral_mono (Integrable.indicator integrable_gaussianND
        (isClosed_le continuous_const continuous_norm).measurableSet) hIntR (fun z ↦
        gaussian_tail_boundND (by positivity) z)
  exact squeeze_zero' (Eventually.of_forall fun R ↦ integral_nonneg fun z ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) z) h_bound h_lim

/-- The mass of the heat kernel outside a fixed ball tends to zero as `t ↓ 0`. -/
lemma heatKernelND_tail_tendsto_zero {α δ : ℝ} (x : E n) (hα : 0 < α) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ ∫ y : E n, Set.indicator {y : E n | δ ≤ ‖y - x‖} (fun y ↦
        heatKernelND α (x - y) t) y) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have h_sqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * α * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    have h_cont : Continuous (fun t : ℝ ↦ Real.sqrt (4 * α * t)) :=
        continuous_sqrt.comp (continuous_const.mul continuous_id)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem self_mem_nhdsWithin
        fun t _ ↦ by aesop⟩
    simpa using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (tendsto_congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      heatTail_changeOfVariablesND x hα ht)).mpr ?_
  have h_comp := (@gaussian_tail_tendsto_zeroND n).comp
      (Tendsto.const_mul_atTop hδ (tendsto_inv_nhdsGT_zero.comp h_sqrt))
  have h_tendsto := Tendsto.const_mul (1 / Real.pi ^ ((n : ℝ) / 2)) h_comp
  rw [mul_zero] at h_tendsto
  refine Tendsto.congr' ?_ h_tendsto
  apply Eventually.of_forall
  intro t
  simp [Function.comp, div_eq_mul_inv]

/-- The solution of the heat equation takes the initial value `g x` as `t ↓ 0`. -/
theorem heatKernelND_IVP_limit
    {α : ℝ} (g : E n → ℝ) (x : E n)
    (hα : 0 < α)
    (g_bounded : IsBoundedAbsND g)
    (g_cont : Continuous g) :
    Tendsto (fun t : ℝ ↦ heatConvolutionHKND α g x t) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨B, hB⟩ := g_bounded
  refine PDEResLib.tendsto_integral_smul_of_tendsto_mass (F := 𝓝 x)
    (k := fun t y ↦ heatKernelND α (x - y) t)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ .of_forall fun y ↦ ?_)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ integrable_heatKernelND_slice hα ht x)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦
      (heatKernelND_mass_one_x_sub_y_even x hα ht).symm))
    (fun U hU ↦ ?_) g_cont.aestronglyMeasurable (.of_forall hB) (g_cont.tendsto x)
  · unfold heatKernelND; positivity
  · obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨_, hU, measurableSet_ball, ?_⟩
    have hc : (Metric.ball x δ)ᶜ = {y | δ ≤ ‖y - x‖} := by ext; simp [dist_eq_norm]
    refine (heatKernelND_tail_tendsto_zero x hα hδ).congr fun t ↦ ?_
    rw [← integral_indicator measurableSet_ball.compl, hc]

/-- The heat kernel is an approximate identity: the averaged difference `g y - g x` tends to zero.
-/
lemma heatKernelND_approx_identity {α : ℝ} (g : E n → ℝ) (x : E n)
    (hα : 0 < α) (g_bounded : IsBoundedAbsND g) (g_cont : Continuous g) :
    Tendsto (fun t : ℝ ↦ ∫ y : E n, heatKernelND α (x - y) t * (g y - g x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := g_bounded
  simpa only [heatConvolutionHKND, sub_self] using heatKernelND_IVP_limit (fun y ↦ g y - g x) x hα
    ⟨B + |g x|, fun y ↦ (abs_sub _ _).trans (by gcongr; exact hB y)⟩ (g_cont.sub continuous_const)

end
end Heat
