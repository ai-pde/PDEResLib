import PDE.Basics.Heat.HeatKernelBoundedData1D

/-!
# Initial trace of `K ∗ g` for bounded continuous data (one space dimension)

For bounded continuous `g`, `K_α(·,t) ∗ g (x) → g(x₀)` as `(x,t) → (x₀, 0⁺)` (jointly). Hence the
extension `heatExt α g` (equal to `g` at `t = 0`) is continuous on `ℝ × [0,∞)`.
-/

open MeasureTheory Filter Topology Set

namespace Heat

variable {α B : ℝ} {g : ℝ → ℝ}

private lemma hK_nn {z α t : ℝ} : 0 ≤ heatKernel α z t := by
  unfold heatKernel; positivity

private lemma tail_integral_shift (x : ℝ) {α δ t : ℝ} (_hα : 0 < α) (_ht : 0 < t) :
    ∫ y : ℝ, Set.indicator {y : ℝ | δ ≤ |y - x|}
        (fun y => heatKernel α (x - y) t) y =
    ∫ z : ℝ, Set.indicator {z : ℝ | δ ≤ |z|}
        (fun z => heatKernel α z t) z := by
  have h_eq : (fun y : ℝ => Set.indicator {y | δ ≤ |y - x|}
      (fun y => heatKernel α (x - y) t) y) =
    fun y => Set.indicator {z | δ ≤ |z|} (fun z => heatKernel α z t) (y - x) := by
    ext y
    by_cases h : δ ≤ |y - x|
    · have h1 : y ∈ ({y' : ℝ | δ ≤ |y' - x|}) := h
      have h2 : y - x ∈ ({z : ℝ | δ ≤ |z|}) := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        show x - y = -(y - x) from by ring, heatKernel_even]
    · rw [Set.indicator_of_notMem (show y ∉ _ from h),
        Set.indicator_of_notMem (show y - x ∉ _ from h)]
  simp_rw [h_eq]; exact MeasureTheory.integral_sub_right_eq_self _ x

private lemma integrable_hK_mul_g (x : ℝ)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => heatKernel α (x - y) t * g y) :=
  ((integrable_heatKernel_slice hα ht x).mul_const B).mono'
    (show AEStronglyMeasurable (fun y => heatKernel α (x - y) t * g y) volume from
      (cont_heatKernel.mul hg).aestronglyMeasurable)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_left (hB y) hK_nn)

private lemma integrable_hK_sub_c (x : ℝ) (c : ℝ)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => heatKernel α (x - y) t * (g y - c)) :=
  ((integrable_hK_mul_g x hα ht hg hB).sub
    ((integrable_heatKernel_slice hα ht x).mul_const c)).congr
    (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)

/-- **Joint initial trace**: `(K ∗ g)(x,t) → g(x₀)` as `(x,t) → (x₀,0)` with `t > 0`. -/
theorem tendsto_heatConvolutionHK_of_bounded_continuous (hα : 0 < α) (hg : Continuous g)
    (hB : ∀ y, |g y| ≤ B) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α g p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hB_nn : 0 ≤ B := (abs_nonneg (g x₀)).trans (hB x₀)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  have h_tail := heatKernel_tail_tendsto_zero (x := x₀) hα (half_pos hδ_pos)
  obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp h_tail
      (ε / (4 * (B + |g x₀| + 1))) (by positivity))
  refine ⟨min (δ / 2) t₁, by positivity, fun ⟨x, t⟩ hp hdist => ?_⟩
  simp only [mem_prod, mem_univ, mem_Ioi, true_and] at hp
  rw [Prod.dist_eq] at hdist
  have hx_near : |x - x₀| < δ / 2 := by
    have := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_left _ _)
    rwa [dist_eq_norm, Real.norm_eq_abs] at this
  have ht_small : t < t₁ := by
    have h1 := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_right _ _)
    rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self t) h1
  have ht_pos := hp
  rw [Real.dist_eq]
  have hI := integrable_hK_sub_c x (g x₀) hα ht_pos hg hB
  -- Decompose: u(x,t) - g(x₀) = ∫ K(x-y,t)*(g(y)-g(x₀))
  have h_decomp : heatConvolutionHK α g x t - g x₀ =
      ∫ y : ℝ, heatKernel α (x - y) t * (g y - g x₀) := by
    unfold heatConvolutionHK
    rw [show (fun y => heatKernel α (x - y) t * (g y - g x₀)) =
      fun y => heatKernel α (x - y) t * g y - heatKernel α (x - y) t * g x₀ from
      funext fun y => by ring,
      integral_sub (integrable_hK_mul_g x hα ht_pos hg hB)
        ((integrable_heatKernel_slice hα ht_pos x).mul_const _),
      integral_mul_const, heatKernel_mass_one_x_sub_y_even x hα ht_pos, one_mul]
  rw [h_decomp]
  -- Split near / far at distance δ/2 from x
  set S := {z : ℝ | δ / 2 ≤ |z - x|}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const
      ((continuous_id.sub continuous_const).abs)).measurableSet
  set f := fun y => heatKernel α (x - y) t * (g y - g x₀)
  -- near bound
  have h_near_le : |∫ y in Sᶜ, f y| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ y in Sᶜ, f y‖
      _ ≤ ∫ y in Sᶜ, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Sᶜ, heatKernel α (x - y) t * (ε / 2) := by
          apply setIntegral_mono_on (hI.restrict).norm
            ((integrable_heatKernel_slice hα ht_pos x).mul_const _).restrict hS.compl
          intro y hy
          simp only [S, mem_compl_iff, mem_setOf, not_le] at hy
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hK_nn]
          apply mul_le_mul_of_nonneg_left _ hK_nn
          rw [Real.norm_eq_abs]
          have hy_x₀ : |y - x₀| < δ := by
            have : |y - x₀| ≤ |y - x| + |x - x₀| := by
              calc |y - x₀| = ‖y - x₀‖ := (Real.norm_eq_abs _).symm
                _ = ‖(y - x) + (x - x₀)‖ := by congr 1; ring
                _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
                _ = |y - x| + |x - x₀| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
            linarith
          exact le_of_lt (hδ_cont (show dist y x₀ < δ by rwa [Real.dist_eq]))
      _ ≤ ∫ y, heatKernel α (x - y) t * (ε / 2) := by
          apply setIntegral_le_integral
            ((integrable_heatKernel_slice hα ht_pos x).mul_const _)
          exact Eventually.of_forall fun y => mul_nonneg hK_nn (by positivity)
      _ = ε / 2 := by
          rw [integral_mul_const, heatKernel_mass_one_x_sub_y_even x hα ht_pos, one_mul]
  -- far bound
  have h_far_lt : |∫ y in S, f y| < ε / 2 := by
    have h_B_gx₀ : 0 ≤ B + |g x₀| := add_nonneg hB_nn (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    calc ‖∫ y in S, f y‖
      _ ≤ ∫ y in S, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ (B + |g x₀|) * ∫ y in S, heatKernel α (x - y) t := by
          rw [← integral_const_mul]
          apply setIntegral_mono_on (hI.restrict).norm
            (((integrable_heatKernel_slice hα ht_pos x).restrict).const_mul _) hS
          intro y hy
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hK_nn,
            mul_comm (B + |g x₀|)]
          apply mul_le_mul_of_nonneg_left _ hK_nn
          calc |g y - g x₀| ≤ ‖g y - g x₀‖ := le_of_eq (Real.norm_eq_abs _).symm
            _ ≤ ‖g y‖ + ‖g x₀‖ := norm_sub_le _ _
            _ = |g y| + |g x₀| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ B + |g x₀| := add_le_add (hB y) (le_refl _)
      _ = (B + |g x₀|) * ∫ y, S.indicator (fun y => heatKernel α (x - y) t) y := by
          rw [integral_indicator hS]
      _ = (B + |g x₀|) * ∫ y, {z | δ / 2 ≤ |z - x₀|}.indicator
            (fun y => heatKernel α (x₀ - y) t) y := by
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

/-- The heat-kernel solution extended by its initial data at `t ≤ 0`. -/
noncomputable def heatExt (α : ℝ) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < t then heatConvolutionHK α g x t else g x

theorem heatExt_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : heatExt α g x t = heatConvolutionHK α g x t :=
  if_pos ht

theorem heatExt_zero (x : ℝ) : heatExt α g x 0 = g x := if_neg (lt_irrefl 0)

/-- `heatExt α g` is continuous on `ℝ × [0,∞)`. -/
theorem continuousOn_heatExt (hα : 0 < α) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ => heatExt α g p.1 p.2) (univ ×ˢ Ici 0) := by
  intro ⟨x₀, t₀⟩ hmem
  simp only [mem_prod, mem_univ, mem_Ici, true_and] at hmem
  rcases lt_or_eq_of_le hmem with ht₀_pos | ht₀_zero
  · -- Case t₀ > 0: use continuity of convolution
    exact ((continuousOn_heatConvolutionHK_of_bounded hα hg.aestronglyMeasurable hB).continuousAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ _, mem_Ioi.mpr ht₀_pos⟩) |>.congr (by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ _, mem_Ioi.mpr ht₀_pos⟩]
        with ⟨x, t⟩ ⟨_, ht⟩; exact (heatExt_of_pos ht x).symm)).continuousWithinAt
  · -- Case t₀ = 0: combine trace limit and initial data continuity
    subst ht₀_zero; rw [ContinuousWithinAt]
    have h_Ici : (Ici (0 : ℝ)) = Ioi 0 ∪ {0} := by
      ext t; simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h => (lt_or_eq_of_le h).imp_right Eq.symm,
        fun h => h.elim le_of_lt fun h => h ▸ le_refl _⟩
    rw [show univ ×ˢ Ici (0 : ℝ) = (univ ×ˢ Ioi 0) ∪ (univ ×ˢ {(0 : ℝ)}) from by
      rw [← prod_union, h_Ici], nhdsWithin_union,
      show heatExt α g x₀ 0 = g x₀ from heatExt_zero x₀]
    apply Filter.Tendsto.sup
    · -- t > 0 part: use the joint trace theorem
      exact (tendsto_heatConvolutionHK_of_bounded_continuous hα hg hB x₀).congr' (by
        rw [Filter.eventuallyEq_iff_exists_mem]
        exact ⟨univ ×ˢ Ioi 0, self_mem_nhdsWithin,
          fun ⟨x, t⟩ ⟨_, ht⟩ => (heatExt_of_pos ht x).symm⟩)
    · -- t = 0 part: g is continuous
      rw [show 𝓝[univ ×ˢ {(0 : ℝ)}] (x₀, (0 : ℝ)) =
        Filter.map (fun x : ℝ => (x, (0 : ℝ))) (𝓝 x₀) from by
          rw [nhdsWithin_prod_eq, nhdsWithin_univ, nhdsWithin_singleton]
          simp,
        Filter.tendsto_map'_iff]
      show Tendsto (fun x => heatExt α g x 0) (𝓝 x₀) (𝓝 (g x₀))
      simp_rw [heatExt_zero]; exact hg.continuousAt

/-- `|heatExt α g| ≤ B` on `t ≥ 0`. -/
theorem abs_heatExt_le (hα : 0 < α) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) (x : ℝ) {t : ℝ}
    (_ht : 0 ≤ t) : |heatExt α g x t| ≤ B := by
  unfold heatExt
  split
  · exact heat_maximum_principle x hα ‹0 < t› hg.aestronglyMeasurable hB
  · exact hB x

end Heat
