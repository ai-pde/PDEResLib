import PDE.Inequalities.GagliardoNirenbergSobolevWkp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Morrey's local estimate off centre and the Hölder estimate

* `Morrey.integral_abs_sub_le_of_mem_ball`: the **local Morrey estimate at an arbitrary point**
  `y` of the ball `B = B(x,r)`: for `v ∈ C¹`,
  `∫_B |v(z) − v(y)| dz ≤ ((2r)ⁿ/n) ∫_B ‖Dv(z)‖/‖y − z‖^{n−1} dz`.
  It is deduced from the centred estimate `Morrey.core_inequality_pub` on the ball `B(y,2r) ⊇ B`
  applied to `‖Dv‖ ψ_k`, where `ψ_k ↓ 1_{B̄}` is a continuous cutoff, and dominated convergence
  (only the segments `[y,z]`, `z ∈ B`, enter on the left, and they stay in `B` by convexity).
* `Morrey.abs_sub_average_le`: `|v(y) − (v)_B| ≤ c(n) ∫_B ‖Dv(z)‖/‖y − z‖^{n−1} dz`,
  `c(n) = 2ⁿ/(n ω_n)`, for every `y ∈ B` (Evans §5.6.2, Lemma).
* `Morrey.exists_holder_bound`: **Morrey's Hölder estimate for `C¹` functions**: for `p > n` there
  is `C = C(n,p)` with `|v(x) − v(y)| ≤ C ‖x − y‖^{1−n/p} ‖Dv‖_{L^p}` whenever `Dv ∈ L^p`.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped ENNReal

namespace Morrey

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ## A continuous cutoff decreasing to the indicator of a closed ball -/

/-- `shellCutoff x r k w = max 0 (1 − k · dist(w, B̄(x,r)))`. -/
noncomputable def shellCutoff (x : E) (r : ℝ) (k : ℕ) (w : E) : ℝ :=
  max 0 (1 - (k : ℝ) * infDist w (closedBall x r))

theorem continuous_shellCutoff (x : E) (r : ℝ) (k : ℕ) : Continuous (shellCutoff x r k) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt _)))

theorem shellCutoff_nonneg (x : E) (r : ℝ) (k : ℕ) (w : E) : 0 ≤ shellCutoff x r k w :=
  le_max_left _ _

theorem shellCutoff_le_one (x : E) (r : ℝ) (k : ℕ) (w : E) : shellCutoff x r k w ≤ 1 := by
  unfold shellCutoff
  refine max_le zero_le_one ?_
  have : 0 ≤ (k : ℝ) * infDist w (closedBall x r) := mul_nonneg (Nat.cast_nonneg _) infDist_nonneg
  linarith

theorem shellCutoff_of_mem (x : E) (r : ℝ) (k : ℕ) {w : E} (hw : w ∈ closedBall x r) :
    shellCutoff x r k w = 1 := by
  unfold shellCutoff
  rw [infDist_zero_of_mem hw, mul_zero, sub_zero]
  exact max_eq_right zero_le_one

theorem tendsto_shellCutoff (x : E) {r : ℝ} (hr : 0 ≤ r) (w : E) :
    Tendsto (fun k : ℕ => shellCutoff x r k w) atTop
      (𝓝 ((closedBall x r).indicator (fun _ => (1 : ℝ)) w)) := by
  by_cases hw : w ∈ closedBall x r
  · rw [indicator_of_mem hw]
    exact tendsto_const_nhds.congr fun k => (shellCutoff_of_mem x r k hw).symm
  · rw [indicator_of_notMem hw]
    have hpos : 0 < infDist w (closedBall x r) :=
      (isClosed_closedBall.notMem_iff_infDist_pos (nonempty_closedBall.mpr hr)).mp hw
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist w (closedBall x r))
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    unfold shellCutoff
    symm
    refine max_eq_left ?_
    have h1 : 1 / infDist w (closedBall x r) < k := lt_of_lt_of_le hN (by exact_mod_cast hk)
    rw [div_lt_iff₀ hpos] at h1
    linarith


/-! ## Translation of set integrals over balls -/

theorem setIntegral_ball_translate' (y c : E) {r : ℝ} (f : E → ℝ) :
    ∫ z in ball c r, f z = ∫ w in ball (c - y) r, f (y + w) := by
  have hpre : (fun w : E => y + w) ⁻¹' ball c r = ball (c - y) r := by
    ext w
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    rw [show y + w - c = w - (c - y) by abel]
  rw [← hpre]
  exact ((measurePreserving_add_left volume y).setIntegral_preimage_emb
    (measurableEmbedding_addLeft y) f (ball c r)).symm

theorem closedBall_ae_eq_ball' [Nontrivial E] (x : E) (r : ℝ) :
    closedBall x r =ᵐ[(volume : Measure E)] ball x r := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume x r
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall]; exact measure_empty

/-! ## The local Morrey estimate at an arbitrary point of the ball -/

set_option maxHeartbeats 1600000 in
/-- **Local Morrey estimate at an arbitrary point** `y ∈ B(x,r)`, for `v ∈ C¹` (`n ≥ 1`):
`∫_B |v(z) − v(y)| dz ≤ ((2r)ⁿ/n) ∫_B ‖Dv(z)‖/‖y − z‖^{n−1} dz`. -/
theorem integral_abs_sub_le_of_mem_ball (hn : 0 < n) {v : E → ℝ} (hv : ContDiff ℝ 1 v) {x y : E}
    {r : ℝ} (hr : 0 < r) (hy : y ∈ ball x r) :
    ∫ z in ball x r, |v z - v y| ≤
      ((2 * r) ^ n / n) * ∫ z in ball x r, ‖fderiv ℝ v z‖ / ‖y - z‖ ^ (n - 1) := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set F : E → ℝ := fun z => ‖fderiv ℝ v z‖ with hF
  have hF_cont : Continuous F := (hv.continuous_fderiv one_ne_zero).norm
  have hF_nn : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hyx : ‖y - x‖ < r := by rwa [mem_ball, dist_eq_norm] at hy
  have h2r : 0 < 2 * r := by linarith
  have hint_ball : ∀ (g : E → ℝ), Continuous g → ∀ (c : E) (ρ : ℝ), IntegrableOn g (ball c ρ) :=
    fun g hg c ρ => (hg.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono
      ball_subset_closedBall le_rfl
  -- Step A: the segment FTC
  have h_abs_cont : Continuous (fun z : E => |v z - v y|) :=
    continuous_abs.comp (hv.continuous.sub continuous_const)
  have h_seg_cont : Continuous (fun z : E => ‖z - y‖ * ∫ t in (0:ℝ)..1, F (y + t • (z - y))) := by
    apply Continuous.mul (continuous_norm.comp (continuous_id.sub continuous_const))
    apply continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    exact hF_cont.comp
      (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  have stepA : ∫ z in ball x r, |v z - v y|
      ≤ ∫ z in ball x r, ‖z - y‖ * ∫ t in (0:ℝ)..1, F (y + t • (z - y)) := by
    apply setIntegral_mono_on (hint_ball _ h_abs_cont x r) (hint_ball _ h_seg_cont x r)
      isOpen_ball.measurableSet
    intro z _; exact abs_sub_le_integral_segment hv y z
  -- Step B: translate to `w = z − y`
  have stepB : ∫ z in ball x r, ‖z - y‖ * ∫ t in (0:ℝ)..1, F (y + t • (z - y))
      = ∫ w in ball (x - y) r, ‖w‖ * ∫ t in (0:ℝ)..1, F (y + t • w) := by
    rw [setIntegral_ball_translate' y x]
    congr 1; funext w; simp only [add_sub_cancel_left]
  -- the cutoff functions
  set ψ : ℕ → E → ℝ := fun k => shellCutoff x r k with hψ
  set G : ℕ → E → ℝ := fun k w => F (y + w) * ψ k (y + w) with hG
  have hG_cont : ∀ k, Continuous (G k) := fun k =>
    (hF_cont.comp (continuous_const.add continuous_id)).mul
      ((continuous_shellCutoff x r k).comp (continuous_const.add continuous_id))
  have hG_nn : ∀ k w, 0 ≤ G k w := fun k w => mul_nonneg (hF_nn _) (shellCutoff_nonneg _ _ _ _)
  -- segments from `y` to points of the ball stay in the ball
  have hmemB : ∀ w ∈ ball (x - y) r, ∀ t ∈ Icc (0:ℝ) 1, y + t • w ∈ ball x r := by
    intro w hw t ht
    have hw' : y + w ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at hw
      rwa [show y + w - x = w - (x - y) by abel]
    have := (convex_ball x r).add_smul_sub_mem hy hw' ht
    rwa [add_sub_cancel_left] at this
  -- Step C: on the ball the cutoff is invisible
  have stepC : ∀ k, ∫ w in ball (x - y) r, ‖w‖ * ∫ t in (0:ℝ)..1, F (y + t • w)
      = ∫ w in ball (x - y) r, ‖w‖ * ∫ t in (0:ℝ)..1, G k (t • w) := by
    intro k
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun w hw => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hG, hψ]
    rw [shellCutoff_of_mem x r k (ball_subset_closedBall (hmemB w hw t ht)), mul_one]
  -- Step D: enlarge to the ball `B(0,2r)`
  have hsub : ball (x - y) r ⊆ ball (0 : E) (2 * r) := by
    intro w hw
    rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - (x - y)) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖w - (x - y)‖ + ‖x - y‖ := norm_add_le _ _
      _ < r + r := by rw [norm_sub_rev x y]; linarith
      _ = 2 * r := by ring
  have hG_seg_cont : ∀ k, Continuous (fun w : E => ‖w‖ * ∫ t in (0:ℝ)..1, G k (t • w)) := by
    intro k
    apply Continuous.mul continuous_norm
    apply continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    exact (hG_cont k).comp (continuous_snd.smul continuous_fst)
  have stepD : ∀ k, ∫ w in ball (x - y) r, ‖w‖ * ∫ t in (0:ℝ)..1, G k (t • w)
      ≤ ∫ w in ball (0 : E) (2 * r), ‖w‖ * ∫ t in (0:ℝ)..1, G k (t • w) := by
    intro k
    refine setIntegral_mono_set (hint_ball _ (hG_seg_cont k) 0 (2 * r)) ?_
      (Eventually.of_forall hsub)
    exact Eventually.of_forall fun w => mul_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg zero_le_one fun t _ => hG_nn k _)
  -- Step E: the centred core inequality
  have stepE : ∀ k, ∫ w in ball (0 : E) (2 * r), ‖w‖ * ∫ t in (0:ℝ)..1, G k (t • w)
      ≤ ((2 * r) ^ n / n) * ∫ z in ball (0 : E) (2 * r), G k z / ‖z‖ ^ (n - 1) :=
    fun k => core_inequality_pub hn (hG_cont k) (hG_nn k) h2r
  -- Step F: translate the right side back
  have stepF : ∀ k, ∫ z in ball (0 : E) (2 * r), G k z / ‖z‖ ^ (n - 1)
      = ∫ z in ball y (2 * r), (F z * ψ k z) / ‖y - z‖ ^ (n - 1) := by
    intro k
    rw [setIntegral_ball_translate' y y (fun z => (F z * ψ k z) / ‖y - z‖ ^ (n - 1)), sub_self]
    congr 1; funext w
    simp only [hG]
    rw [show y - (y + w) = -w by abel, norm_neg]
  -- dominated convergence
  have hdom : IntegrableOn (fun z : E => F z / ‖y - z‖ ^ (n - 1)) (ball y (2 * r)) := by
    have h0 := integrableOn_div_norm_pow_pub hn (F := fun z => F (y + z))
      (hF_cont.comp (continuous_const.add continuous_id)) (fun z => hF_nn _) h2r
    have hmp : MeasurePreserving (fun w : E => y + w) volume volume :=
      measurePreserving_add_left volume y
    have hemb : MeasurableEmbedding (fun w : E => y + w) := measurableEmbedding_addLeft y
    have hpre : (fun w : E => y + w) ⁻¹' ball y (2 * r) = ball (0 : E) (2 * r) := by
      ext w; simp [mem_ball, dist_eq_norm]
    refine (hmp.integrableOn_comp_preimage hemb (f := fun z : E => F z / ‖y - z‖ ^ (n - 1))
      (s := ball y (2 * r))).mp ?_
    rw [hpre]
    refine h0.congr_fun (fun w _ => ?_) isOpen_ball.measurableSet
    simp only [Function.comp]
    rw [show y - (y + w) = -w by abel, norm_neg]
  have hlim : Tendsto (fun k => ∫ z in ball y (2 * r), (F z * ψ k z) / ‖y - z‖ ^ (n - 1)) atTop
      (𝓝 (∫ z in ball y (2 * r),
        (F z * (closedBall x r).indicator (fun _ => (1:ℝ)) z) / ‖y - z‖ ^ (n - 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => F z / ‖y - z‖ ^ (n - 1)) ?_ hdom ?_ ?_
    · intro k
      exact ((hF_cont.mul (continuous_shellCutoff x r k)).measurable.div
        ((measurable_const.sub measurable_id).norm.pow_const _)).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (hF_nn z)
        (shellCutoff_nonneg _ _ _ _)) (pow_nonneg (norm_nonneg _) _))]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hF_nn z) (shellCutoff_le_one _ _ _ _))
        (pow_nonneg (norm_nonneg _) _)
    · refine Eventually.of_forall fun z => ?_
      exact ((tendsto_shellCutoff x hr.le z).const_mul (F z)).div_const _
  -- identify the limit
  have hlimval : ∫ z in ball y (2 * r),
      (F z * (closedBall x r).indicator (fun _ => (1:ℝ)) z) / ‖y - z‖ ^ (n - 1)
      = ∫ z in ball x r, F z / ‖y - z‖ ^ (n - 1) := by
    have e1 : (fun z => (F z * (closedBall x r).indicator (fun _ => (1:ℝ)) z) / ‖y - z‖ ^ (n - 1))
        = (closedBall x r).indicator (fun z => F z / ‖y - z‖ ^ (n - 1)) := by
      funext z
      by_cases hz : z ∈ closedBall x r
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz]
    have e2 : ball y (2 * r) ∩ closedBall x r = closedBall x r := by
      refine inter_eq_right.mpr fun z hz => ?_
      rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz
      calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
        _ < r + r := by rw [norm_sub_rev x y]; linarith
        _ = 2 * r := by ring
    rw [e1, setIntegral_indicator measurableSet_closedBall, e2]
    exact setIntegral_congr_set (closedBall_ae_eq_ball' x r)
  have hfinal : ∀ k, ∫ z in ball x r, |v z - v y|
      ≤ ((2 * r) ^ n / n) * ∫ z in ball y (2 * r), (F z * ψ k z) / ‖y - z‖ ^ (n - 1) := fun k =>
    calc ∫ z in ball x r, |v z - v y| ≤ _ := stepA
      _ = _ := stepB
      _ = _ := stepC k
      _ ≤ _ := stepD k
      _ ≤ _ := stepE k
      _ = _ := by rw [stepF k]
  have hlim' := hlim.const_mul ((2 * r) ^ n / n)
  rw [hlimval] at hlim'
  exact ge_of_tendsto' hlim' hfinal

/-- **Evans §5.6.2, Lemma (Morrey's local estimate)**: for `u ∈ C¹(ℝⁿ)`, `B = B(x,r)` and
`y ∈ B`, `|u(y) − (u)_B| ≤ c(n) ∫_B ‖Du(z)‖/‖y − z‖^{n−1} dz`, with
`(u)_B = |B|⁻¹ ∫_B u` and `c(n) = 2ⁿ/(n ω_n)`, `ω_n = |B(0,1)|`. -/
theorem abs_sub_average_le (hn : 0 < n) {u : E → ℝ} (hu : ContDiff ℝ 1 u) {x y : E} {r : ℝ}
    (hr : 0 < r) (hy : y ∈ ball x r) :
    |u y - (volume (ball x r)).toReal⁻¹ * ∫ z in ball x r, u z| ≤
      (2 ^ n / (n * (volume (ball (0 : E) 1)).toReal)) *
        ∫ z in ball x r, ‖fderiv ℝ u z‖ / ‖y - z‖ ^ (n - 1) := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set V : ℝ := (volume (ball x r)).toReal with hV
  have hω : 0 < (volume (ball (0 : E) 1)).toReal := volume_ball_pos_lt_top hn
  have hVeq : V = r ^ n * (volume (ball (0 : E) 1)).toReal := by
    rw [hV, Measure.addHaar_ball volume x hr.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity), finrank_euclideanSpace_fin]
  have hVpos : 0 < V := by rw [hVeq]; positivity
  have hint : IntegrableOn u (ball x r) volume :=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono
      ball_subset_closedBall le_rfl
  have e1 : u y - V⁻¹ * ∫ z in ball x r, u z = V⁻¹ * ∫ z in ball x r, (u y - u z) := by
    have hc : IntegrableOn (fun _ : E => u y) (ball x r) volume :=
      integrableOn_const measure_ball_lt_top.ne
    rw [MeasureTheory.integral_sub hc hint, setIntegral_const,
      measureReal_def, smul_eq_mul, ← hV, mul_sub, ← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]
  rw [e1, abs_mul, abs_of_pos (inv_pos.mpr hVpos)]
  have e2 : |∫ z in ball x r, (u y - u z)| ≤ ∫ z in ball x r, |u z - u y| := by
    have := norm_integral_le_integral_norm (μ := volume.restrict (ball x r)) (fun z => u y - u z)
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    congr 1; funext z; rw [Real.norm_eq_abs, abs_sub_comm]
  calc V⁻¹ * |∫ z in ball x r, (u y - u z)|
      ≤ V⁻¹ * (((2 * r) ^ n / n) * ∫ z in ball x r, ‖fderiv ℝ u z‖ / ‖y - z‖ ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left (e2.trans (integral_abs_sub_le_of_mem_ball hn hu hr hy))
          (inv_nonneg.mpr hVpos.le)
    _ = (2 ^ n / (n * (volume (ball (0 : E) 1)).toReal)) *
        ∫ z in ball x r, ‖fderiv ℝ u z‖ / ‖y - z‖ ^ (n - 1) := by
        rw [hVeq, mul_pow]
        field_simp


/-! ## Morrey's Hölder estimate for `C¹` functions -/

/-- `‖w‖^{-a}` is integrable on every ball `B(0,R)` when `a < n`. -/
theorem integrableOn_norm_rpow_neg_ball_radius (hn : 0 < n) {a : ℝ} (ha : a < n) {R : ℝ}
    (hR : 0 < R) : IntegrableOn (fun z : E => ‖z‖ ^ (-a)) (ball (0 : E) R) := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y => y ^ (-a))]
  have hrank : Module.finrank ℝ E = n := by simp
  rw [hrank]
  have h1 : IntegrableOn (fun y : ℝ => y ^ (((n : ℝ) - 1) - a)) (Ioo 0 R) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy.1, Nat.cast_sub hn, Nat.cast_one]
  ring_nf

/-- Scaling of the weight integral: `∫_{B(0,R)} ‖w‖^{-a} = R^{n−a} ∫_{B(0,1)} ‖w‖^{-a}`. -/
theorem setIntegral_norm_rpow_neg_ball_scale (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ w in ball (0 : E) R, ‖w‖ ^ (-a)
      = R ^ ((n : ℝ) - a) * ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a) := by
  have h := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E))
    (fun w : E => ‖w‖ ^ (-a)) (ball (0 : E) 1) hR
  rw [smul_unitBall_of_pos hR, finrank_euclideanSpace_fin, smul_eq_mul] at h
  have h2 : ∫ w in ball (0 : E) 1, ‖R • w‖ ^ (-a) = R ^ (-a) * ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg _)]
  rw [h2] at h
  have hRn : (0 : ℝ) < R ^ n := pow_pos hR n
  calc ∫ w in ball (0 : E) R, ‖w‖ ^ (-a)
      = R ^ n * (R ^ (-a) * ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a)) := by
        rw [h, ← mul_assoc, mul_inv_cancel₀ hRn.ne', one_mul]
    _ = R ^ ((n : ℝ) - a) * ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a) := by
        rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR, sub_eq_add_neg]

set_option maxHeartbeats 1600000 in
/-- **Morrey's Hölder estimate for `C¹` functions** (`p > n ≥ 1`): there is `C = C(n,p) > 0` with
`|v(x) − v(y)| ≤ C ‖x − y‖^{1−n/p} ‖Dv‖_{L^p(ℝⁿ)}` for every `v ∈ C¹(ℝⁿ)` with `Dv ∈ L^p` and all
`x, y ∈ ℝⁿ`. -/
theorem exists_holder_bound (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ 1 v →
      MemLp (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume → ∀ x y : E,
      |v x - v y| ≤ C * ‖x - y‖ ^ (1 - (n : ℝ) / p) * (∫ z, ‖fderiv ℝ v z‖ ^ p) ^ (1 / p) := by
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := by linarith
  set q : ℝ := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  set a : ℝ := ((n : ℝ) - 1) * q with ha
  have ha_lt : a < n := conj_bound hn hp
  have ha0 : 0 ≤ a := mul_nonneg (by simp [Nat.one_le_cast.mpr hn]) hq0.le
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal with hω
  have hω_pos : 0 < ω := volume_ball_pos_lt_top hn
  set K : ℝ := (∫ z in ball (0 : E) 1, ‖z‖ ^ (-a)) ^ (1 / q) with hK
  have hK_nonneg : 0 ≤ K := Real.rpow_nonneg (integral_nonneg fun z => by positivity) _
  set c₀ : ℝ := 2 ^ n / (n * ω) with hc₀
  have hc₀_pos : 0 < c₀ := by positivity
  set γ : ℝ := 1 - (n : ℝ) / p with hγ
  have hγ_pos : 0 < γ := by
    rw [hγ, sub_pos, div_lt_one hp0]; exact hp
  -- the exponent identity `(n − a)/q = 1 − n/p`
  have hexp : ((n : ℝ) - a) / q = γ := by
    have hp' : p ≠ 0 := hp0.ne'
    have hq' : q ≠ 0 := hq0.ne'
    have hqp : q = p / (p - 1) := by rw [hq, Real.conjExponent]
    have hp1' : p - 1 ≠ 0 := by linarith
    rw [hγ, ha, hqp]
    field_simp
    ring
  set C : ℝ := 2 * c₀ * 4 ^ γ * K + 1 with hC
  have hC_pos : 0 < C := by
    have : 0 ≤ 2 * c₀ * 4 ^ γ * K := by positivity
    linarith
  refine ⟨C, hC_pos, fun v hv hvp x y => ?_⟩
  set F : E → ℝ := fun z => ‖fderiv ℝ v z‖ with hF
  have hF_cont : Continuous F := (hv.continuous_fderiv one_ne_zero).norm
  have hF_nn : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  set Dp : ℝ := (∫ z, F z ^ p) ^ (1 / p) with hDp
  have hDp_nonneg : 0 ≤ Dp := Real.rpow_nonneg (integral_nonneg fun z => by positivity) _
  have hF_p_int : Integrable (fun z => F z ^ p) volume := by
    have := hvp.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le, hF] using this
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero]
    positivity
  set ρ : ℝ := ‖x - y‖ with hρ
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set B : Set E := ball x (2 * ρ) with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hxB : x ∈ B := mem_ball_self (by linarith)
  have hyB : y ∈ B := by
    rw [hB, mem_ball, dist_eq_norm, norm_sub_rev]; linarith
  haveI : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- the weighted integral at a point `q' ∈ B` is controlled by Hölder's inequality
  have key : ∀ q' ∈ B, ∫ z in B, F z / ‖q' - z‖ ^ (n - 1) ≤ K * (4 * ρ) ^ γ * Dp := by
    intro q' hq'
    have hweight : ∀ z : E, F z / ‖q' - z‖ ^ (n - 1) = F z * ‖q' - z‖ ^ (-((n : ℝ) - 1)) := by
      intro z
      rw [div_eq_mul_inv, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_neg (norm_nonneg _)]
    simp_rw [hweight]
    -- `B ⊆ B(q', 4ρ)`
    have hBsub : B ⊆ ball q' (4 * ρ) := by
      intro z hz
      rw [mem_ball, dist_eq_norm]
      rw [hB, mem_ball, dist_eq_norm] at hz hq'
      calc ‖z - q'‖ = ‖(z - x) - (q' - x)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖q' - x‖ := norm_sub_le _ _
        _ < 2 * ρ + 2 * ρ := by linarith
        _ = 4 * ρ := by ring
    have h4ρ : (0 : ℝ) < 4 * ρ := by positivity
    have hw_meas : AEStronglyMeasurable (fun z : E => ‖q' - z‖ ^ (-((n : ℝ) - 1)))
        (volume.restrict B) := Measurable.aestronglyMeasurable (by fun_prop)
    -- integrability of the weight power on `B(q', 4ρ)`, hence on `B`
    have hw_int : IntegrableOn (fun z : E => ‖q' - z‖ ^ (-a)) (ball q' (4 * ρ)) := by
      have h0 := integrableOn_norm_rpow_neg_ball_radius hn ha_lt h4ρ
      have hpre : (fun z : E => z - q') ⁻¹' ball (0 : E) (4 * ρ) = ball q' (4 * ρ) := by
        ext z; simp [mem_ball, dist_eq_norm]
      have hmp : MeasurePreserving (fun z : E => z - q') volume volume :=
        measurePreserving_sub_right volume q'
      have hemb : MeasurableEmbedding (fun z : E => z - q') :=
        (MeasurableEquiv.subRight q').measurableEmbedding
      have := (hmp.integrableOn_comp_preimage hemb (f := fun w : E => ‖w‖ ^ (-a))
        (s := ball (0 : E) (4 * ρ))).mpr h0
      rw [hpre] at this
      refine this.congr_fun (fun z _ => ?_) measurableSet_ball
      simp only [Function.comp, norm_sub_rev]
    have hw_int' : IntegrableOn (fun z : E => ‖q' - z‖ ^ (-a)) B := hw_int.mono_set hBsub
    have hw_Lq : MemLp (fun z : E => ‖q' - z‖ ^ (-((n : ℝ) - 1))) (ENNReal.ofReal q)
        (volume.restrict B) := by
      rw [← integrable_norm_rpow_iff hw_meas (by simpa using hq0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le]
      refine hw_int'.congr_fun (fun z _ => ?_) hBm
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ha]
      ring_nf
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) hpq
      (Eventually.of_forall fun z => hF_nn z)
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (hvp.mono_measure Measure.restrict_le_self) hw_Lq
    refine hH.trans ?_
    have hfac1 : (∫ z in B, F z ^ p) ^ (1 / p) ≤ Dp :=
      Real.rpow_le_rpow (integral_nonneg fun z => by positivity)
        (setIntegral_le_integral hF_p_int (Eventually.of_forall fun z => by positivity))
        (by positivity)
    have hfac2 : (∫ z in B, (‖q' - z‖ ^ (-((n : ℝ) - 1))) ^ q) ^ (1 / q) ≤ K * (4 * ρ) ^ γ := by
      have h1 : ∀ z : E, (‖q' - z‖ ^ (-((n : ℝ) - 1))) ^ q = ‖q' - z‖ ^ (-a) := by
        intro z; rw [← Real.rpow_mul (norm_nonneg _), ha]; ring_nf
      simp_rw [h1]
      have h2 : ∫ z in B, ‖q' - z‖ ^ (-a) ≤ ∫ z in ball q' (4 * ρ), ‖q' - z‖ ^ (-a) :=
        setIntegral_mono_set hw_int
          (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall hBsub)
      have h3 : ∫ z in ball q' (4 * ρ), ‖q' - z‖ ^ (-a)
          = (4 * ρ) ^ ((n : ℝ) - a) * ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a) := by
        rw [setIntegral_ball_translate' q' q', sub_self]
        simp_rw [show ∀ w : E, q' - (q' + w) = -w from fun w => by abel, norm_neg]
        exact setIntegral_norm_rpow_neg_ball_scale a h4ρ
      have hKint : 0 ≤ ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a) := integral_nonneg fun z => by positivity
      calc (∫ z in B, ‖q' - z‖ ^ (-a)) ^ (1 / q)
          ≤ ((4 * ρ) ^ ((n : ℝ) - a) * ∫ w in ball (0 : E) 1, ‖w‖ ^ (-a)) ^ (1 / q) := by
            rw [← h3]
            exact Real.rpow_le_rpow (integral_nonneg fun z => by positivity) h2 (by positivity)
        _ = K * (4 * ρ) ^ γ := by
            rw [Real.mul_rpow (by positivity) hKint, ← Real.rpow_mul h4ρ.le, mul_comm, hK]
            congr 2
            rw [← hexp]; ring
    have hfac2_nn : 0 ≤ (∫ z in B, (‖q' - z‖ ^ (-((n : ℝ) - 1))) ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (integral_nonneg fun z =>
        Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _) _
    have hprod : (∫ z in B, F z ^ p) ^ (1 / p) * (∫ z in B, (‖q' - z‖ ^ (-((n : ℝ) - 1))) ^ q) ^ (1 / q)
        ≤ Dp * (K * (4 * ρ) ^ γ) := mul_le_mul hfac1 hfac2 hfac2_nn hDp_nonneg
    rw [mul_comm K, mul_assoc, mul_comm _ Dp, ← mul_assoc]
    exact hprod.trans (le_of_eq (by ring))
  -- combine the two averages
  have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
  have hx' := abs_sub_average_le hn hv h2ρ hxB
  have hy' := abs_sub_average_le hn hv h2ρ hyB
  have hIx := key x hxB
  have hIy := key y hyB
  set avg : ℝ := (volume B).toReal⁻¹ * ∫ z in B, v z with havg
  calc |v x - v y| = |(v x - avg) - (v y - avg)| := by congr 1; ring
    _ ≤ |v x - avg| + |v y - avg| := abs_sub _ _
    _ ≤ c₀ * (K * (4 * ρ) ^ γ * Dp) + c₀ * (K * (4 * ρ) ^ γ * Dp) :=
        add_le_add (hx'.trans (mul_le_mul_of_nonneg_left hIx hc₀_pos.le))
          (hy'.trans (mul_le_mul_of_nonneg_left hIy hc₀_pos.le))
    _ = (2 * c₀ * 4 ^ γ * K) * ρ ^ γ * Dp := by
        rw [Real.mul_rpow (by norm_num) hρ_pos.le]; ring
    _ ≤ C * ρ ^ γ * Dp := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          hDp_nonneg
        rw [hC]; linarith


/-! ## Transfer to `ℝᵈ = Fin d → ℝ` and to `W^{1,p}(ℝᵈ)` -/

section Transfer

variable {d : ℕ+}

/-- `‖x‖₂ ≤ √d ‖x‖_∞` under the identification `ℝᵈ ≃ EuclideanSpace ℝ (Fin d)`. -/
theorem norm_toLp_le_sqrt_mul (z : Fin d → ℝ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ≤ Real.sqrt d * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ i, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) i‖ ^ 2 ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := norm_le_pi_norm z i
    rw [PiLp.toLp_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  calc Real.sqrt (∑ i, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d)) i‖ ^ 2)
      ≤ Real.sqrt (d * ‖z‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt d * ‖z‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `‖ ‖D(φ ∘ L)‖ ‖_{L^p} ≤ ∑ᵢ ‖∂ᵢφ‖_{L^p}` for the identification `L : EuclideanSpace ≃ ℝᵈ`. -/
theorem eLpNorm_norm_fderiv_comp_eucl_le {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (φ ∘ eucl d) z‖) p volume
      ≤ ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) p volume := by
  have hmp : MeasurePreserving (eucl d) volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hcont : ∀ i : Fin d, Continuous fun y => fderiv ℝ φ y (Pi.single i 1) :=
    fun i => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  calc eLpNorm (fun z : EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (φ ∘ eucl d) z‖) p volume
      ≤ eLpNorm (∑ i, fun z : EuclideanSpace ℝ (Fin d) => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|)
          p volume := by
        refine eLpNorm_mono fun z => ?_
        rw [Finset.sum_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
          abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
        exact norm_fderiv_comp_eucl_le φ z
    _ ≤ ∑ i, eLpNorm (fun z : EuclideanSpace ℝ (Fin d) => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|)
          p volume :=
        eLpNorm_sum_le (fun i _ => ((hcont i).comp (eucl d).continuous).abs.aestronglyMeasurable) hp1
    _ = ∑ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) p volume := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have habs : (fun z : EuclideanSpace ℝ (Fin d) => |fderiv ℝ φ (eucl d z) (Pi.single i 1)|)
            = fun z => ‖((fun y => fderiv ℝ φ y (Pi.single i 1)) ∘ eucl d) z‖ := by
          funext z; simp [Real.norm_eq_abs]
        rw [habs, eLpNorm_norm]
        exact eLpNorm_comp_measurePreserving (hcont i).aestronglyMeasurable hmp

/-- **Morrey's Hölder estimate for test functions on `ℝᵈ`** (`p > d`): there is `C = C(d,p) > 0`
with `|φ(x) − φ(y)| ≤ C ‖x − y‖^{1−d/p} ∑ᵢ ‖∂ᵢφ‖_{L^p}` for all `φ ∈ C_c^∞(ℝᵈ)`, `x, y`. -/
theorem exists_holder_bound_test {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ ∈ Cc_infty d, ∀ x y : Fin d → ℝ,
      |φ x - φ y| ≤ C * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
        ∑ i, (eLpNorm (fun z => fderiv ℝ φ z (Pi.single i 1)) (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C, hC0, hC⟩ := exists_holder_bound d.pos hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_trans (by exact_mod_cast d.pos) hp.le)
  have hγ : 0 ≤ 1 - (d : ℝ) / p := by rw [sub_nonneg, div_le_one hp0]; exact hp.le
  refine ⟨C * Real.sqrt d ^ (1 - (d : ℝ) / p), by positivity, fun φ hφ x y => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
  set v : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ eucl d with hv
  have hv1 : ContDiff ℝ 1 v := hφ1.comp (eucl d).contDiff
  have hvc : HasCompactSupport v := hφ.1.comp_homeomorph (eucl d).toHomeomorph
  have hDv_cont : Continuous fun z => ‖fderiv ℝ v z‖ := (hv1.continuous_fderiv one_ne_zero).norm
  have hDv_cs : HasCompactSupport fun z => ‖fderiv ℝ v z‖ := (hvc.fderiv (𝕜 := ℝ)).norm
  have hvp : MemLp (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume :=
    hDv_cont.memLp_of_hasCompactSupport hDv_cs
  have hx : φ x = v (WithLp.toLp 2 x) := rfl
  have hy : φ y = v (WithLp.toLp 2 y) := rfl
  have h := hC v hv1 hvp (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [← hx, ← hy] at h
  have hconv : (∫ z, ‖fderiv ℝ v z‖ ^ p) ^ (1 / p)
      = (eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume).toReal := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top hvp,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp0.le, one_div]
    simp only [norm_norm]
  rw [hconv] at h
  have hfin : ∀ i, eLpNorm (fun y => fderiv ℝ φ y (Pi.single i 1)) (ENNReal.ofReal p) volume ≠ ⊤ := by
    intro i
    have hcont : Continuous fun y => fderiv ℝ φ y (Pi.single i 1) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport fun y => fderiv ℝ φ y (Pi.single i 1) :=
      (hφ.1.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) rfl
    exact (hcont.memLp_of_hasCompactSupport hcs).eLpNorm_ne_top
  have hsum : (eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume).toReal
      ≤ ∑ i, (eLpNorm (fun z => fderiv ℝ φ z (Pi.single i 1)) (ENNReal.ofReal p) volume).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => hfin i)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i)
      (eLpNorm_norm_fderiv_comp_eucl_le hφ1 hp1')
  have hnorm : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ (1 - (d : ℝ) / p)
      ≤ Real.sqrt d ^ (1 - (d : ℝ) / p) * ‖x - y‖ ^ (1 - (d : ℝ) / p) := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hγ
    rw [← WithLp.toLp_sub]
    exact norm_toLp_le_sqrt_mul (x - y)
  calc |φ x - φ y|
      ≤ C * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ (1 - (d : ℝ) / p) *
          (eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) volume).toReal := h
    _ ≤ C * (Real.sqrt d ^ (1 - (d : ℝ) / p) * ‖x - y‖ ^ (1 - (d : ℝ) / p)) *
          ∑ i, (eLpNorm (fun z => fderiv ℝ φ z (Pi.single i 1)) (ENNReal.ofReal p) volume).toReal :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm hC0.le) hsum ENNReal.toReal_nonneg
          (by positivity)
    _ = C * Real.sqrt d ^ (1 - (d : ℝ) / p) * ‖x - y‖ ^ (1 - (d : ℝ) / p) *
          ∑ i, (eLpNorm (fun z => fderiv ℝ φ z (Pi.single i 1)) (ENNReal.ofReal p) volume).toReal := by
        ring

/-- **Morrey's theorem in `W^{1,p}(ℝᵈ)`**, `p > d`: there is `C = C(d,p) > 0` such that for every
`v ∈ W^{1,p}(ℝᵈ)`, for a.e. `x` and a.e. `y`,
`|v(x) − v(y)| ≤ C ‖x − y‖^{1−d/p} ∑ᵢ ‖∂ᵢv‖_{L^p}` (the `ℓ¹`-norm of the weak gradient). -/
theorem exists_holder_bound_Wkp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (d : ℝ) < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpU d 1 p Set.univ isOpen_univ,
      ∀ᵐ x ∂(μU d Set.univ), ∀ᵐ y ∂(μU d Set.univ),
        |u x - u y| ≤ C * ‖x - y‖ ^ (1 - (d : ℝ) / p.toReal) *
          ∑ i, (eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p
            (μU d Set.univ)).toReal := by
  have hpt : p ≠ ⊤ := by
    intro h; rw [h, ENNReal.toReal_top] at hp
    exact absurd hp (not_lt.mpr (Nat.cast_nonneg _))
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  obtain ⟨C, hC0, hC⟩ := exists_holder_bound_test (d := d) hp
  have hφp : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hμ : μU d Set.univ = volume := Measure.restrict_univ
  refine ⟨C, hC0, fun u => ?_⟩
  -- approximating test functions
  have hu : u ∈ closure (WkpU0.baseSet d 1 p Set.univ isOpen_univ) := Sobolev.mem_Wkp0 hpt u
  obtain ⟨f, hfb, hflim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ hfφ using hfb
  -- `L^p` convergence of the representatives
  have hLp : Tendsto (fun j => eLpNorm (φ j - (u : (Fin d → ℝ) → ℝ)) p (μU d Set.univ)) atTop
      (𝓝 0) := by
    have h := (WkpU.tendsto_iff_all_derivELpNorm.mp hflim) ⟨0, Nat.succ_pos 1⟩ Fin.elim0
    refine h.congr fun j => ?_
    simp only [WkpU.derivELpNorm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Sobolev.WkpU.coeFn_sub' (f j) u, hfφ j] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hmeas : ∀ j, AEStronglyMeasurable (φ j) (μU d Set.univ) :=
    fun j => (hφ j).2.2.continuous.aestronglyMeasurable
  have hTIM : TendstoInMeasure (μU d Set.univ) φ atTop (u : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hmeas (WkpU.aestronglyMeasurable u) hLp
  obtain ⟨ns, hns, hae⟩ := hTIM.exists_seq_tendsto_ae
  -- convergence of the gradient norms
  have hgrad : ∀ i : Fin d, Tendsto
      (fun j => (eLpNorm (fun z => fderiv ℝ (φ j) z (Pi.single i 1)) p (μU d Set.univ)).toReal) atTop
      (𝓝 ((eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) p
        (μU d Set.univ)).toReal)) := by
    intro i
    have h1 := (WkpU.tendsto_iff_all_derivELpNorm.mp hflim) ⟨1, by norm_num⟩ (fun _ => i)
    have h2 : ∀ j, WkpU.derivELpNorm (f j - u) 1 (fun _ => i)
        = eLpNorm ((fun z => fderiv ℝ (φ j) z (Pi.single i 1))
          - (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)) p (μU d Set.univ) := by
      intro j
      rw [Inequalities.derivELpNorm_sub_eq]
      exact eLpNorm_congr_ae
        ((weakDeriv_ae_eq_of_ae_eq_test (f j) (hφ j) (hfφ j) i).sub (ae_eq_refl _))
    simp only [h2] at h1
    have hne := (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).eLpNorm_ne_top
    have h3 := Inequalities.tendsto_eLpNorm_of_tendsto_sub Fact.out
      (fun j => (((hφ j).2.2.of_le (WithTop.coe_le_coe.mpr le_top) :
        ContDiff ℝ 1 (φ j)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const |>.aestronglyMeasurable)
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).1 hne h1
    exact (ENNReal.tendsto_toReal hne).comp h3
  have hS := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hgrad i
  -- pass to the limit for a.e. `x` and a.e. `y`
  filter_upwards [hae] with x hx
  filter_upwards [hae] with y hy
  have hlhs : Tendsto (fun k => |φ (ns k) x - φ (ns k) y|) atTop (𝓝 |u x - u y|) := (hx.sub hy).abs
  have hrhs := ((hS.comp hns.tendsto_atTop).const_mul (C * ‖x - y‖ ^ (1 - (d : ℝ) / p.toReal)))
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k => ?_)
  have := hC (φ (ns k)) (hφ (ns k)) x y
  rw [hφp, ← hμ] at this
  exact this

end Transfer

end Morrey
