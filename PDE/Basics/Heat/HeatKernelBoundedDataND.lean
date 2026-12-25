import PDE.Basics.Heat.HeatSolutionND
import PDE.Basics.Heat.HeatSolutionPropertyND

/-!
# The heat kernel acting on bounded continuous data (`ℝⁿ`): joint initial trace
-/

open MeasureTheory Filter Topology Set Heat

namespace Heat

variable {n : ℕ} {α B : ℝ} {g : E n → ℝ}

private lemma hK_nn {z : E n} {α t : ℝ} : 0 ≤ heatKernelND α z t := by
  unfold heatKernelND; positivity

private lemma tail_integral_shift (x : E n) {α δ t : ℝ} (_hα : 0 < α) (_ht : 0 < t) :
    ∫ y : E n, Set.indicator {y : E n | δ ≤ ‖y - x‖}
        (fun y => heatKernelND α (x - y) t) y =
    ∫ z : E n, Set.indicator {z : E n | δ ≤ ‖z‖}
        (fun z => heatKernelND α z t) z := by
  have h_eq : (fun y : E n => Set.indicator {y | δ ≤ ‖y - x‖}
      (fun y => heatKernelND α (x - y) t) y) =
    fun y => Set.indicator {z | δ ≤ ‖z‖} (fun z => heatKernelND α z t) (y - x) := by
    ext y
    by_cases h : δ ≤ ‖y - x‖
    · have h1 : y ∈ ({y' : E n | δ ≤ ‖y' - x‖}) := h
      have h2 : y - x ∈ ({z : E n | δ ≤ ‖z‖}) := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        show x - y = -(y - x) from by abel, heatKernelND_even]
    · rw [Set.indicator_of_notMem (show y ∉ _ from h),
        Set.indicator_of_notMem (show y - x ∉ _ from h)]
  simp_rw [h_eq]; exact MeasureTheory.integral_sub_right_eq_self _ x

private lemma integrable_hK_mul_g (x : E n)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => heatKernelND α (x - y) t * g y) :=
  ((integrable_heatKernelND_slice hα ht x).mul_const B).mono'
    (show AEStronglyMeasurable (fun y => heatKernelND α (x - y) t * g y) volume from
      ((@cont_heatKernelND n α t x).mul hg).aestronglyMeasurable)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn (z := x - y))]
      exact mul_le_mul_of_nonneg_left (hB y) hK_nn)

private lemma integrable_hK_sub_c (x : E n) (c : ℝ)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => heatKernelND α (x - y) t * (g y - c)) :=
  ((integrable_hK_mul_g x hα ht hg hB).sub
    ((integrable_heatKernelND_slice hα ht x).mul_const c)).congr
    (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)

theorem tendsto_heatConvolutionHKND_of_bounded_continuous (hn : 0 < n) (hα : 0 < α)
    (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) (x₀ : E n) :
    Tendsto (fun p : E n × ℝ => heatConvolutionHKND α g p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hB_nn : 0 ≤ B := (abs_nonneg (g x₀)).trans (hB x₀)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  have h_tail := heatKernelND_tail_tendsto_zero x₀ hα (half_pos hδ_pos) hn.ne'
  obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp h_tail
      (ε / (4 * (B + |g x₀| + 1))) (by positivity))
  refine ⟨min (δ / 2) t₁, by positivity, fun ⟨x, t⟩ hp hdist => ?_⟩
  simp only [mem_prod, mem_univ, mem_Ioi, true_and] at hp
  rw [Prod.dist_eq] at hdist
  have hx_near : ‖x - x₀‖ < δ / 2 := by
    have := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_left _ _)
    rwa [dist_eq_norm] at this
  have ht_small : t < t₁ := by
    have h1 := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_right _ _)
    rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self t) h1
  have ht_pos := hp
  rw [Real.dist_eq]
  have hI := integrable_hK_sub_c x (g x₀) hα ht_pos hg hB
  -- Decompose: u(x,t) - g(x₀) = ∫ K(x-y,t)*(g(y)-g(x₀))
  have h_decomp : heatConvolutionHKND α g x t - g x₀ =
      ∫ y : E n, heatKernelND α (x - y) t * (g y - g x₀) := by
    unfold heatConvolutionHKND
    rw [show (fun y => heatKernelND α (x - y) t * (g y - g x₀)) =
      fun y => heatKernelND α (x - y) t * g y - heatKernelND α (x - y) t * g x₀ from
      funext fun y => by ring,
      integral_sub (integrable_hK_mul_g x hα ht_pos hg hB)
        ((integrable_heatKernelND_slice hα ht_pos x).mul_const _),
      integral_mul_const, heatKernelND_mass_one_x_sub_y_even x hα ht_pos, one_mul]
  rw [h_decomp]
  -- Split near / far at distance δ/2 from x
  set S := {z : E n | δ / 2 ≤ ‖z - x‖}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  set f := fun y => heatKernelND α (x - y) t * (g y - g x₀)
  -- near + far bound
  have h_near_le : |∫ y in Sᶜ, f y| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ y in Sᶜ, f y‖
      _ ≤ ∫ y in Sᶜ, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Sᶜ, heatKernelND α (x - y) t * (ε / 2) := by
          apply setIntegral_mono_on (hI.restrict).norm
            ((integrable_heatKernelND_slice hα ht_pos x).mul_const _).restrict hS.compl
          intro y hy
          simp only [S, mem_compl_iff, mem_setOf, not_le] at hy
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn (z := x - y))]
          apply mul_le_mul_of_nonneg_left _ (hK_nn (z := x - y))
          rw [Real.norm_eq_abs]
          have hy_x₀ : ‖y - x₀‖ < δ := calc
            ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
            _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
            _ < δ / 2 + δ / 2 := add_lt_add hy hx_near
            _ = δ := add_halves δ
          exact le_of_lt (hδ_cont (show dist y x₀ < δ by rwa [dist_eq_norm]))
      _ ≤ ∫ y, heatKernelND α (x - y) t * (ε / 2) := by
          apply setIntegral_le_integral
            ((integrable_heatKernelND_slice hα ht_pos x).mul_const _)
          exact Eventually.of_forall fun y => mul_nonneg hK_nn (by positivity)
      _ = ε / 2 := by
          rw [integral_mul_const, heatKernelND_mass_one_x_sub_y_even x hα ht_pos, one_mul]
  have h_far_lt : |∫ y in S, f y| < ε / 2 := by
    have h_B_gx₀ : 0 ≤ B + |g x₀| := add_nonneg hB_nn (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    calc ‖∫ y in S, f y‖
      _ ≤ ∫ y in S, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ (B + |g x₀|) * ∫ y in S, heatKernelND α (x - y) t := by
          rw [← integral_const_mul]
          apply setIntegral_mono_on (hI.restrict).norm
            (((integrable_heatKernelND_slice hα ht_pos x).restrict).const_mul _) hS
          intro y hy
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn (z := x - y)),
            mul_comm (B + |g x₀|)]
          apply mul_le_mul_of_nonneg_left _ (hK_nn (z := x - y))
          calc |g y - g x₀| ≤ ‖g y - g x₀‖ := le_of_eq (Real.norm_eq_abs _).symm
            _ ≤ ‖g y‖ + ‖g x₀‖ := norm_sub_le _ _
            _ = |g y| + |g x₀| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ B + |g x₀| := add_le_add (hB y) (le_refl _)
      _ = (B + |g x₀|) * ∫ y, S.indicator (fun y => heatKernelND α (x - y) t) y := by
          rw [integral_indicator hS]
      _ = (B + |g x₀|) * ∫ y, {z | δ / 2 ≤ ‖z - x₀‖}.indicator
            (fun y => heatKernelND α (x₀ - y) t) y := by
          congr 1; rw [tail_integral_shift x hα ht_pos, tail_integral_shift x₀ hα ht_pos]
      _ ≤ (B + |g x₀|) * (ε / (4 * (B + |g x₀| + 1))) := by
          apply mul_le_mul_of_nonneg_left _ h_B_gx₀
          have h1 := ht₁ (show t ∈ Ioi 0 from ht_pos) (by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_small)
          rw [Real.dist_eq, sub_zero] at h1; exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h1)
      _ < ε / 2 := by
          have hA_pos : (0 : ℝ) < B + |g x₀| + 1 := by linarith
          calc (B + |g x₀|) * (ε / (4 * (B + |g x₀| + 1)))
            _ = ε * (B + |g x₀|) / (4 * (B + |g x₀| + 1)) := by ring
            _ < ε * (B + |g x₀| + 1) / (4 * (B + |g x₀| + 1)) :=
                div_lt_div_of_pos_right (by nlinarith) (by positivity)
            _ = ε / 4 := by rw [mul_div_mul_right _ _ (ne_of_gt hA_pos)]
            _ < ε / 2 := by linarith
  -- Combine near and far
  have h_split := integral_add_compl hS hI
  rw [show ∫ y, f y = (∫ y in Sᶜ, f y) + (∫ y in S, f y) from by linarith [h_split]]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-! ### Extension by initial data -/

noncomputable def heatExtND (α : ℝ) (g : E n → ℝ) (x : E n) (t : ℝ) : ℝ :=
  if 0 < t then heatConvolutionHKND α g x t else g x

theorem heatExtND_of_pos {t : ℝ} (ht : 0 < t) (x : E n) :
    heatExtND α g x t = heatConvolutionHKND α g x t := if_pos ht

theorem heatExtND_zero (x : E n) : heatExtND α g x 0 = g x := if_neg (lt_irrefl 0)

/-! ### Joint continuity of the convolution for t > 0 -/

private lemma continuousAt_heatConvolutionHKND (hα : 0 < α)
    (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) (x₀ : E n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : E n × ℝ => heatConvolutionHKND α g p.1 p.2) (x₀, t₀) := by
  have hB_nn : 0 ≤ B := (abs_nonneg (g x₀)).trans (hB x₀)
  -- Rewrite as integral with z = x - y substituted
  have h_conv_eq : ∀ x t, 0 < t → heatConvolutionHKND α g x t =
      ∫ z : E n, heatKernelND α z t * g (x - z) := by
    intro x t ht; unfold heatConvolutionHKND
    conv_lhs => arg 2; ext y; rw [show heatKernelND α (x - y) t * g y =
      (fun z => heatKernelND α z t * g (x - z)) (x - y) from by
        simp only [show x - (x - y) = y from by abel]]
    exact MeasureTheory.integral_sub_left_eq_self
      (fun z : E n => heatKernelND α z t * g (x - z)) volume x
  suffices h : ContinuousAt (fun p : E n × ℝ => ∫ z : E n, heatKernelND α z p.2 * g (p.1 - z))
      (x₀, t₀) by
    exact h.congr (by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht₀⟩]
        with ⟨x, t⟩ ⟨_, ht⟩; exact (h_conv_eq x t ht).symm)
  -- Dominated convergence
  let bound : E n → ℝ := fun z =>
    B * (1 / Real.sqrt (4 * Real.pi * α * (t₀ / 2)) ^ n) *
      Real.exp (-‖z‖ ^ 2 / (4 * α * (3 * t₀ / 2)))
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · -- AEStronglyMeasurable near (x₀, t₀)
    filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
        (⟨trivial, ht₀⟩ : (x₀, t₀) ∈ univ ×ˢ Ioi 0)]
      with ⟨x, t⟩ ⟨_, ht⟩
    exact (show Continuous (fun z : E n => heatKernelND α z t * g (x - z)) by
      unfold heatKernelND; continuity).aestronglyMeasurable
  · -- Norm bound near (x₀, t₀)
    filter_upwards [Metric.ball_mem_nhds (x₀, t₀) (show 0 < t₀ / 2 by positivity)]
      with ⟨x, t⟩ hmem
    have hmem' := hmem; rw [Metric.mem_ball, Prod.dist_eq] at hmem'
    have ht_lower : t₀ / 2 < t := by
      have := lt_of_le_of_lt (le_max_right (dist x x₀) (dist t t₀)) hmem'
      rw [Real.dist_eq] at this; linarith [abs_sub_lt_iff.mp this]
    have ht_upper : t < 3 * t₀ / 2 := by
      have := lt_of_le_of_lt (le_max_right (dist x x₀) (dist t t₀)) hmem'
      rw [Real.dist_eq] at this; linarith [abs_sub_lt_iff.mp this]
    have ht_pos : 0 < t := lt_trans (by positivity) ht_lower
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn (z := z))]
    calc heatKernelND α z t * |g (x - z)|
        ≤ heatKernelND α z t * B := mul_le_mul_of_nonneg_left (hB _) hK_nn
      _ ≤ ((1 / Real.sqrt (4 * Real.pi * α * (t₀ / 2)) ^ n) *
            Real.exp (-‖z‖ ^ 2 / (4 * α * (3 * t₀ / 2)))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          unfold heatKernelND
          apply mul_le_mul
          · apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left (le_of_lt ht_lower) (by positivity))) _
          · apply Real.exp_le_exp_of_le; rw [neg_div, neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (by nlinarith))
          · positivity
          · positivity
      _ = bound z := by show _ = B * _ * _; ring
  · -- Integrable bound
    show Integrable bound
    have h3pos : (0 : ℝ) < 3 * t₀ / 2 := by positivity
    have h_eq : bound =
      fun z => (B * Real.sqrt (4 * Real.pi * α * (3 * t₀ / 2)) ^ n /
        Real.sqrt (4 * Real.pi * α * (t₀ / 2)) ^ n) * heatKernelND α z (3 * t₀ / 2) := by
      ext z; show B * (1 / _ ^ n) * _ = _
      unfold heatKernelND
      have : Real.sqrt (4 * Real.pi * α * (3 * t₀ / 2)) ^ n ≠ 0 :=
        ne_of_gt (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
      field_simp
    rw [h_eq]; exact (integrable_heatKernelND hα h3pos).const_mul _
  · -- Pointwise continuity at (x₀, t₀) for each z
    filter_upwards with z
    apply ContinuousAt.mul
    · show ContinuousAt ((fun t : ℝ => heatKernelND α z t) ∘ (Prod.snd : E n × ℝ → ℝ)) (x₀, t₀)
      apply ContinuousAt.comp _ continuousAt_snd
      show ContinuousAt (fun t : ℝ => heatKernelND α z t) t₀
      unfold heatKernelND
      have h_pos : (0 : ℝ) < 4 * Real.pi * α * t₀ := by positivity
      have h_at : (0 : ℝ) < 4 * α * t₀ := by positivity
      have h1 : ContinuousAt (fun t : ℝ => 1 / Real.sqrt (4 * Real.pi * α * t) ^ n) t₀ := by
        apply continuousAt_const.div
        · exact (Real.continuous_sqrt.continuousAt.comp
            (continuous_const.mul continuous_id).continuousAt).pow n
        · exact ne_of_gt (pow_pos (Real.sqrt_pos.mpr h_pos) _)
      have h2 : ContinuousAt (fun t : ℝ => Real.exp (-‖z‖ ^ 2 / (4 * α * t))) t₀ :=
        Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuous_const.mul continuous_id).continuousAt (ne_of_gt h_at))
      exact h1.mul h2
    · exact hg.continuousAt.comp (continuous_fst.continuousAt.sub continuousAt_const)

/-! ### Continuity on ℝⁿ × [0,∞) -/

theorem continuousOn_heatExtND (hn : 0 < n) (hα : 0 < α) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    ContinuousOn (fun p : E n × ℝ => heatExtND α g p.1 p.2) (univ ×ˢ Ici 0) := by
  intro ⟨x₀, t₀⟩ hmem
  simp only [mem_prod, mem_univ, mem_Ici, true_and] at hmem
  rcases lt_or_eq_of_le hmem with ht₀_pos | ht₀_zero
  · -- Case t₀ > 0: use continuity of convolution
    exact (continuousAt_heatConvolutionHKND hα hg hB x₀ ht₀_pos |>.congr (by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht₀_pos⟩]
        with ⟨x, t⟩ ⟨_, ht⟩; exact (heatExtND_of_pos ht x).symm)).continuousWithinAt
  · -- Case t₀ = 0: combine trace limit and initial data continuity
    subst ht₀_zero; rw [ContinuousWithinAt]
    have h_Ici : (Ici (0 : ℝ)) = Ioi 0 ∪ {0} := by
      ext t; simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h => (lt_or_eq_of_le h).imp_right Eq.symm,
        fun h => h.elim le_of_lt fun h => h ▸ le_refl _⟩
    rw [show univ ×ˢ Ici (0 : ℝ) = (univ ×ˢ Ioi 0) ∪ (univ ×ˢ {(0 : ℝ)}) from by
      rw [← prod_union, h_Ici], nhdsWithin_union,
      show heatExtND α g x₀ 0 = g x₀ from heatExtND_zero x₀]
    apply Filter.Tendsto.sup
    · -- t > 0 part: use the joint trace theorem
      exact (tendsto_heatConvolutionHKND_of_bounded_continuous hn hα hg hB x₀).congr' (by
        rw [Filter.eventuallyEq_iff_exists_mem]
        exact ⟨univ ×ˢ Ioi 0, self_mem_nhdsWithin,
          fun ⟨x, t⟩ ⟨_, ht⟩ => (heatExtND_of_pos ht x).symm⟩)
    · -- t = 0 part: g is continuous
      rw [show 𝓝[univ ×ˢ {(0 : ℝ)}] (x₀, (0 : ℝ)) =
        Filter.map (fun x : E n => (x, (0 : ℝ))) (𝓝 x₀) from by
          rw [nhdsWithin_prod_eq, nhdsWithin_univ, nhdsWithin_singleton]
          simp,
        Filter.tendsto_map'_iff]
      show Tendsto (fun x => heatExtND α g x 0) (𝓝 x₀) (𝓝 (g x₀))
      simp_rw [heatExtND_zero]; exact hg.continuousAt

end Heat
