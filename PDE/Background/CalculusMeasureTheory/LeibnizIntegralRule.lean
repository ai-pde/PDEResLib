import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Leibniz Integral Rule (differentiation of integrals with moving endpoints)

For a `C¹` integrand `v : ℝ × ℝ → ℝ` (coordinates `(x, τ)`) and differentiable endpoints
`a, b : ℝ → ℝ`,

`(d/dτ) ∫_{a τ}^{b τ} v(x, τ) dx = v(b t, t) b'(t) − v(a t, t) a'(t) + ∫_{a t}^{b t} ∂_τ v(x, t) dx`.

The proof splits `v(x, τ) = v(x, t) + ∫_t^τ ∂_τ v(x, σ) dσ` (fundamental theorem of calculus in the
second variable): the frozen part is differentiated by the fundamental theorem of calculus composed
with the moving endpoint, and the remainder is handled by Fubini on a rectangle plus an
`o(τ − t)` estimate for the sliver between `b t` and `b τ`.

## Main declarations

* `hasDerivAt_slice_t` — the `t`-slice derivative of a `C¹` function on `ℝ × ℝ`.
* `sub_eq_integral_fderiv_t` — `v(x,τ) − v(x,t) = ∫_t^τ ∂_τ v(x,σ) dσ`.
* `integral_integral_swap_rect` — Fubini on a rectangle for a continuous integrand.
* `hasDerivAt_integral_frozen`, `hasDerivAt_integral_remainder`, `hasDerivAt_integral_right` —
  the Leibniz rule with a fixed left endpoint.
* `hasDerivAt_intervalIntegral_moving` — the **Leibniz integral rule** with both endpoints moving.
-/

open MeasureTheory Set intervalIntegral Filter Topology

namespace LeibnizIntegralRule

/-- A parametric interval integral of a continuous integrand is continuous in the parameter. -/
theorem continuous_parametric {w : ℝ × ℝ → ℝ} (hw : Continuous w) (c d : ℝ) :
    Continuous fun σ => ∫ x in c..d, w (x, σ) := by
  have : Continuous (fun p : ℝ × ℝ => w (p.2, p.1)) := hw.comp continuous_swap
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this c d

/-- Vertical slice derivative of a `C¹` function on `ℝ × ℝ`. -/
theorem hasDerivAt_slice_t {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (x t : ℝ) :
    HasDerivAt (fun t => v (x, t)) (fderiv ℝ v (x, t) (0, 1)) t := by
  have hγ : HasDerivAt (fun s => (x, s)) ((0, 1) : ℝ × ℝ) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hv.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t hγ

/-- Fundamental theorem of calculus in the second variable:
`v(x,τ) − v(x,t) = ∫_t^τ ∂_τ v(x,σ) dσ`. -/
theorem sub_eq_integral_fderiv_t {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (x t τ : ℝ) :
    v (x, τ) - v (x, t) = ∫ σ in t..τ, fderiv ℝ v (x, σ) (0, 1) := by
  have hderiv : ∀ σ ∈ uIcc t τ, HasDerivAt (fun s => v (x, s))
      (fderiv ℝ v (x, σ) (0, 1)) σ := fun σ _ => hasDerivAt_slice_t hv x σ
  have hcont : Continuous fun σ => fderiv ℝ v (x, σ) (0, 1) :=
    ((hv.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]

/-- Fubini on a rectangle for a continuous integrand. -/
theorem integral_integral_swap_rect {w : ℝ × ℝ → ℝ} (hw : Continuous w) (c d t τ : ℝ) :
    ∫ x in c..d, ∫ σ in t..τ, w (x, σ) = ∫ σ in t..τ, ∫ x in c..d, w (x, σ) := by
  -- Both sides are antiderivatives of g(s) = ∫ x in c..d, w(x,s) vanishing at s = t.
  -- By FTC uniqueness they are equal.
  have hg_cont : Continuous fun σ => ∫ x in c..d, w (x, σ) := continuous_parametric hw c d
  -- For each fixed x, σ ↦ w(x,σ) is continuous
  have hw_x : ∀ x, Continuous fun σ => w (x, σ) :=
    fun x => hw.comp (continuous_const.prodMk continuous_id)
  -- For each fixed s', x ↦ ∫ σ in t..s', w(x,σ) is continuous
  have hFx_cont : ∀ s', Continuous fun x => ∫ σ in t..s', w (x, σ) :=
    fun s' => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.curry w).uncurry from hw) t s'
  -- LHS has derivative g at every point via parametric differentiation
  have hLHS_deriv : ∀ s ∈ uIcc t τ, HasDerivAt (fun s' => ∫ x in c..d, ∫ σ in t..s', w (x, σ))
      (∫ x in c..d, w (x, s)) s := by
    intro s _
    have hK : IsCompact (uIcc c d ×ˢ Metric.closedBall s 1) :=
      isCompact_uIcc.prod (isCompact_closedBall s 1)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s one_pos)
      (Eventually.of_forall fun s' => (hFx_cont s').aestronglyMeasurable)
      ((hFx_cont s).intervalIntegrable _ _)
      (hw.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x hx s' hs' =>
        hM _ ⟨uIoc_subset_uIcc hx, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hs').le⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x _ s' _ =>
        integral_hasDerivAt_right ((hw_x x).intervalIntegrable _ _)
          ((hw_x x).stronglyMeasurableAtFilter volume (𝓝 s'))
          (hw_x x).continuousAt)).2
  have h := integral_eq_sub_of_hasDerivAt hLHS_deriv (hg_cont.intervalIntegrable _ _)
  -- h : ∫ y in t..τ, g(y) = LHS(τ) - LHS(t), with LHS(t) = ∫ x in c..d, ∫ σ in t..t, w(x,σ)
  simp only [integral_same, intervalIntegral.integral_zero, sub_zero] at h
  linarith

/-- Moving right endpoint, frozen integrand: `(d/dτ) ∫_c^{b τ} v(x, t) dx = v(b t, t) b'`. -/
theorem hasDerivAt_integral_frozen {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) {b : ℝ → ℝ}
    {b' t : ℝ} (hb : HasDerivAt b b' t) (c : ℝ) :
    HasDerivAt (fun τ => ∫ x in c..b τ, v (x, t)) (v (b t, t) * b') t := by
  have hcont : Continuous fun x => v (x, t) :=
    hv.continuous.comp (continuous_id.prodMk continuous_const)
  have hftc : HasDerivAt (fun β => ∫ x in c..β, v (x, t)) (v (b t, t)) (b t) :=
    integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (b t))) hcont.continuousAt
  exact (hftc.comp t hb).congr_deriv (smul_eq_mul _ _)

/-- The remainder `R(τ) = ∫_c^{b τ} (v(x,τ) − v(x,t)) dx` has derivative
`∫_c^{b t} ∂_τ v(x,t) dx` at `τ = t`. -/
theorem hasDerivAt_integral_remainder {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) {b : ℝ → ℝ}
    {b' t : ℝ} (hb : HasDerivAt b b' t) (c : ℝ) :
    HasDerivAt (fun τ => ∫ x in c..b τ, (v (x, τ) - v (x, t)))
      (∫ x in c..b t, fderiv ℝ v (x, t) (0, 1)) t := by
  -- Split: R(τ) = P(τ) + S(τ) via integral_add_adjacent_intervals
  -- P(τ) = ∫ x in c..b t, (v(x,τ)-v(x,t)) — fixed endpoints, differentiate under integral sign
  -- S(τ) = ∫ x in b t..b τ, (v(x,τ)-v(x,t)) — sliver, derivative 0 (little-o)
  have hv_sub_cont : ∀ τ', Continuous fun x => v (x, τ') - v (x, t) :=
    fun τ' => (hv.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (hv.continuous.comp (continuous_id.prodMk continuous_const))
  -- Split the integral
  have hR_split : (fun τ => ∫ x in c..b τ, (v (x, τ) - v (x, t))) =
      fun τ => (∫ x in c..b t, (v (x, τ) - v (x, t))) +
        ∫ x in b t..b τ, (v (x, τ) - v (x, t)) := by
    ext τ; exact (integral_add_adjacent_intervals
      ((hv_sub_cont τ).intervalIntegrable _ _) ((hv_sub_cont τ).intervalIntegrable _ _)).symm
  rw [hR_split]
  -- The derivative of w(x,σ) = fderiv ℝ v (x,σ) (0,1) is continuous
  have hcw : Continuous fun p : ℝ × ℝ => fderiv ℝ v p (0, 1) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- ---- Part P: differentiate under the integral sign ----
  have hP : HasDerivAt (fun τ => ∫ x in c..b t, (v (x, τ) - v (x, t)))
      (∫ x in c..b t, fderiv ℝ v (x, t) (0, 1)) t := by
    -- Compact bound
    have hK : IsCompact (uIcc c (b t) ×ˢ Metric.closedBall t 1) :=
      isCompact_uIcc.prod (isCompact_closedBall t 1)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcw.continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun τ' => (hv_sub_cont τ').aestronglyMeasurable)
      ((hv_sub_cont t).intervalIntegrable _ _)
      (hcw.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x hx τ' hτ' => hM _
        ⟨uIoc_subset_uIcc hx,
         Metric.mem_closedBall.mpr (Metric.mem_ball.mp hτ').le⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x _ τ' _ =>
        ((hasDerivAt_slice_t hv x τ').sub (hasDerivAt_const τ' (v (x, t)))).congr_deriv
          (sub_zero _))).2
  -- ---- Part S: sliver is o(τ - t) ----
  have hS : HasDerivAt (fun τ => ∫ x in b t..b τ, (v (x, τ) - v (x, t))) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [integral_same, sub_self, smul_zero, sub_zero]
    -- Need: (fun τ => ∫ x in b t..b τ, (v(x,τ)-v(x,t))) =o[𝓝 t] (fun τ => τ - t)
    -- Compact bound for the fderiv on closedBall (b t) 1 × closedBall t 1
    have hK2 : IsCompact (Metric.closedBall (b t) 1 ×ˢ Metric.closedBall t 1) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨M₁, hM₁⟩ := hK2.exists_bound_of_continuousOn hcw.continuousOn
    -- Use K = |M₁| + 1 > 0 as a uniform bound factor
    set K := |M₁| + 1 with hK_def
    have hK_pos : (0 : ℝ) < K := by positivity
    -- Key bound: ‖v(x,τ)-v(x,t)‖ ≤ K * |τ-t| for x near b t and τ near t
    have hinner_bound : ∀ τ', |τ' - t| < 1 → |b τ' - b t| < 1 →
        ∀ x ∈ Set.uIoc (b t) (b τ'), ‖v (x, τ') - v (x, t)‖ ≤ K * |τ' - t| := by
      intro τ' hτ't hbτ' x hx
      rw [sub_eq_integral_fderiv_t hv x t τ']
      apply (norm_integral_le_of_norm_le_const fun σ hσ => hM₁ _
        ⟨Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt
            (Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hx) left_mem_uIcc)
            (show dist (b t) (b τ') < 1 by rwa [Real.dist_eq, abs_sub_comm]))),
         Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt
            (Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hσ) left_mem_uIcc)
            (show dist t τ' < 1 by rwa [Real.dist_eq, abs_sub_comm])))⟩).trans _
      gcongr
      linarith [le_abs_self M₁]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hδ : (0 : ℝ) < min 1 (ε / K) := lt_min one_pos (div_pos hε hK_pos)
    filter_upwards [
      Metric.ball_mem_nhds t hδ,
      hb.continuousAt (Metric.ball_mem_nhds (b t) hδ)] with τ hτ_t hτ_b
    have hτ_t_dist : |τ - t| < min 1 (ε / K) := by
      rwa [← Real.dist_eq, ← Metric.mem_ball]
    have hτ_b_dist : |b τ - b t| < min 1 (ε / K) := by
      rwa [← Real.dist_eq, ← Metric.mem_ball]
    have hτ_t1 : |τ - t| < 1 := lt_of_lt_of_le hτ_t_dist (min_le_left _ _)
    have hτ_b1 : |b τ - b t| < 1 := lt_of_lt_of_le hτ_b_dist (min_le_left _ _)
    have hτ_bε : |b τ - b t| < ε / K := lt_of_lt_of_le hτ_b_dist (min_le_right _ _)
    calc ‖∫ x in b t..b τ, (v (x, τ) - v (x, t))‖
        ≤ K * |τ - t| * |b τ - b t| :=
          norm_integral_le_of_norm_le_const (hinner_bound τ hτ_t1 hτ_b1)
      _ ≤ K * |τ - t| * (ε / K) := by gcongr
      _ = ε * |τ - t| := by field_simp
      _ = ε * ‖τ - t‖ := by rw [Real.norm_eq_abs]
  -- ---- Combine P and S ----
  rw [show (∫ x in c..b t, fderiv ℝ v (x, t) (0, 1)) =
    (∫ x in c..b t, fderiv ℝ v (x, t) (0, 1)) + 0 from (add_zero _).symm]
  exact hP.add hS

/-- Leibniz rule with a fixed left endpoint `c`. -/
theorem hasDerivAt_integral_right {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) {b : ℝ → ℝ}
    {b' t : ℝ} (hb : HasDerivAt b b' t) (c : ℝ) :
    HasDerivAt (fun τ => ∫ x in c..b τ, v (x, τ))
      (v (b t, t) * b' + ∫ x in c..b t, fderiv ℝ v (x, t) (0, 1)) t := by
  -- Write v(x,τ) = v(x,t) + (v(x,τ) - v(x,t)), split the integral, use frozen + remainder.
  have hFG := (hasDerivAt_integral_frozen hv hb c).add (hasDerivAt_integral_remainder hv hb c)
  -- hFG : HasDerivAt (fun τ => frozen(τ) + remainder(τ)) (v(bt,t)*b' + ∫ fderiv) t
  -- The functions agree: v(x,t) + (v(x,τ) - v(x,t)) = v(x,τ)
  refine hFG.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  simp only [Pi.add_apply]
  have hf : IntervalIntegrable (fun x => v (x, τ)) volume c (b τ) :=
    (hv.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun x => v (x, t)) volume c (b τ) :=
    (hv.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  linarith [integral_sub hf hg]

/-- **Leibniz integral rule.** For `v ∈ C¹(ℝ²)` and differentiable endpoints `a`, `b`,
`(d/dτ) ∫_{a τ}^{b τ} v(x, τ) dx = v(b t, t) b' − v(a t, t) a' + ∫_{a t}^{b t} ∂_τ v(x, t) dx`. -/
theorem hasDerivAt_intervalIntegral_moving {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun τ => ∫ x in a τ..b τ, v (x, τ))
      (v (b t, t) * b' - v (a t, t) * a' + ∫ x in a t..b t, fderiv ℝ v (x, t) (0, 1)) t := by
  -- Write ∫_{aτ}^{bτ} = ∫_0^{bτ} - ∫_0^{aτ}, use hasDerivAt_integral_right for each piece.
  have hvc : Continuous v := hv.continuous
  have hvi : ∀ (p q : ℝ) (τ : ℝ), IntervalIntegrable (fun x => v (x, τ)) volume p q :=
    fun p q τ => (hvc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hR := hasDerivAt_integral_right hv hb 0
  have hL := hasDerivAt_integral_right hv ha 0
  have hRS := hR.sub hL
  -- hRS is about (fun τ => ∫_0^{bτ} v(x,τ) - ∫_0^{aτ} v(x,τ))
  -- which equals (fun τ => ∫_{aτ}^{bτ} v(x,τ))
  have hRS' : HasDerivAt (fun τ => ∫ x in a τ..b τ, v (x, τ))
      ((v (b t, t) * b' + ∫ x in (0:ℝ)..b t, fderiv ℝ v (x, t) (0, 1)) -
       (v (a t, t) * a' + ∫ x in (0:ℝ)..a t, fderiv ℝ v (x, t) (0, 1))) t :=
    hRS.congr_of_eventuallyEq (Eventually.of_forall fun τ =>
      (integral_interval_sub_left (hvi 0 (b τ) τ) (hvi 0 (a τ) τ)).symm)
  refine hRS'.congr_deriv ?_
  -- Simplify the derivative expression
  have hfii : ∀ p q, IntervalIntegrable (fun x => fderiv ℝ v (x, t) (0, 1)) volume p q :=
    fun p q => (((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  linarith [integral_interval_sub_left (hfii 0 (b t)) (hfii 0 (a t))]

end LeibnizIntegralRule
