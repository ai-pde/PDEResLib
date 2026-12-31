import PDEResLib.Toolkit.Calculus.Convex.Alexandrov

/-!
# Maxima of semiconvex functions

A function `w` is semiconvex if `w + (M/2) ‖·‖²` is convex. If such a function has a strict maximum
in a ball, then the points where it has, up to a small linear perturbation, a maximum over the ball
do not form a null set. Together with Alexandrov's theorem this gives points close to a maximum at
which a semiconvex function has a second-order Taylor expansion.

## Main results

* `exists_mem_ball_forall_le_add_inner`: **Jensen's lemma**.
* `ae_exists_hasTaylorTwoAt_of_semiconvex`: Alexandrov's theorem for semiconvex functions.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 5.1.
* R. Jensen, *The maximum principle for viscosity solutions of fully nonlinear second order partial
  differential equations*, Arch. Rational Mech. Anal. 101, 1988.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {w : E → ℝ} {M : ℝ}

/-- A semiconvex function which lies below an affine function near `x`, with equality at `x`, lies
above the same affine function minus `(M/2) ‖z - x‖²`. -/
theorem le_of_semiconvex_of_eventually_le (hw : ConvexOn ℝ univ fun x ↦ w x + M / 2 * ‖x‖ ^ 2)
    {x p : E} (h : ∀ᶠ z in 𝓝 x, w z ≤ w x + ⟪p, z - x⟫) (z : E) :
    w x + ⟪p, z - x⟫ - M / 2 * ‖z - x‖ ^ 2 ≤ w z := by
  obtain ⟨q, hq⟩ := hw.exists_isSubgradientAt x
  have h1 : ∀ z, w x + ⟪q - M • x, z - x⟫ - M / 2 * ‖z - x‖ ^ 2 ≤ w z := by
    intro z
    have h2 := hq z
    have h3 : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫ + ‖z - x‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    dsimp only at h2
    rw [h3] at h2
    rw [inner_sub_left, real_inner_smul_left]
    linarith
  set e := q - M • x - p with he
  have hlim : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖e‖ ^ 2 ≤ t * (M / 2 * ‖e‖ ^ 2) := by
    filter_upwards [hlim.eventually h, self_mem_nhdsWithin] with t ht ht0
    have h3 := (h1 (x + t • e)).trans ht
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
      inner_smul_right] at h3
    have h4 : ⟪q - M • x, e⟫ - ⟪p, e⟫ = ‖e‖ ^ 2 := by
      rw [← inner_sub_left, ← he, real_inner_self_eq_norm_sq]
    have h5 : 0 ≤ t * (t * (M / 2 * ‖e‖ ^ 2) - ‖e‖ ^ 2) := by
      rw [← h4] at h3 ⊢
      nlinarith
    linarith [nonneg_of_mul_nonneg_right h5 ht0]
  have h3 : ‖e‖ ^ 2 ≤ 0 := by
    have hl : Tendsto (fun t : ℝ ↦ t * (M / 2 * ‖e‖ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    exact ge_of_tendsto hl h2
  have h4 : q - M • x = p := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg e]))
  have h5 := h1 z
  rwa [h4] at h5

/-- The slopes of the affine functions which touch a semiconvex function from above in a ball depend
on the contact point in a Lipschitz way. -/
theorem norm_slope_sub_le_of_semiconvex (hM : 0 ≤ M)
    (hw : ConvexOn ℝ univ fun x ↦ w x + M / 2 * ‖x‖ ^ 2) {x₀ a b p q : E} {r ρ : ℝ}
    (ha : a ∈ ball x₀ ρ) (hb : b ∈ ball x₀ ρ) (hρ : 3 * ρ ≤ r)
    (hp : ∀ z ∈ ball x₀ r, w z ≤ w a + ⟪p, z - a⟫) (hq : ∀ z ∈ ball x₀ r, w z ≤ w b + ⟪q, z - b⟫) :
    ‖p - q‖ ≤ 2 * M * ‖a - b‖ := by
  rcases eq_or_ne a b with rfl | hab
  · have hn : ball x₀ r ∈ 𝓝 a := isOpen_ball.mem_nhds (ball_subset_ball (by
      linarith [dist_nonneg.trans_lt (mem_ball.1 ha)]) ha)
    have hloc : ∀ᶠ z in 𝓝 a, w z ≤ w a + ⟪q, z - a⟫ := by
      filter_upwards [hn] with z hz using hq z hz
    have hlim : Tendsto (fun t : ℝ ↦ a + t • (q - p)) (𝓝[>] 0) (𝓝 a) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖q - p‖ ^ 2 ≤ t * (M / 2 * ‖q - p‖ ^ 2) := by
      filter_upwards [hlim.eventually hn, self_mem_nhdsWithin] with t ht ht0
      have h3 := (le_of_semiconvex_of_eventually_le hw hloc _).trans (hp _ ht)
      rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
        inner_smul_right] at h3
      have h4 : ⟪q, q - p⟫ - ⟪p, q - p⟫ = ‖q - p‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have h5 : 0 ≤ t * (t * (M / 2 * ‖q - p‖ ^ 2) - ‖q - p‖ ^ 2) := by
        rw [← h4] at h3 ⊢
        nlinarith
      linarith [nonneg_of_mul_nonneg_right h5 ht0]
    have hl : Tendsto (fun t : ℝ ↦ t * (M / 2 * ‖q - p‖ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have h3 : ‖q - p‖ ^ 2 ≤ 0 := ge_of_tendsto hl h2
    rw [sub_self, norm_zero, mul_zero, norm_sub_rev]
    nlinarith [norm_nonneg (q - p)]
  rcases eq_or_ne p q with rfl | hpq
  · rw [sub_self, norm_zero]
    positivity
  set s := ‖a - b‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hn0 : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  rw [mem_ball, dist_eq_norm] at ha hb
  have hs2 : s < 2 * ρ := by
    have := norm_sub_le_norm_sub_add_norm_sub a x₀ b
    rw [norm_sub_rev x₀ b] at this
    linarith
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt ha
  -- move from `b` by the distance `s` in the direction of `p - q`
  set t : ℝ := s / ‖p - q‖ with ht
  have ht0 : 0 < t := by positivity
  set z := b + t • (p - q) with hz
  have hzb : z - b = t • (p - q) := by rw [hz, add_sub_cancel_left]
  have hzn : ‖z - b‖ = s := by
    rw [hzb, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hn0.ne']
  have hzr : z ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub z b x₀]
  have hza : ‖z - a‖ ≤ 2 * s := by
    have := norm_sub_le_norm_sub_add_norm_sub z b a
    rw [hzn, norm_sub_rev b a, ← hs] at this
    linarith
  have hn : ball x₀ r ∈ 𝓝 a := isOpen_ball.mem_nhds (by
    rw [mem_ball, dist_eq_norm]
    linarith)
  have h1 := le_of_semiconvex_of_eventually_le hw
    (by filter_upwards [hn] with z hz using hp z hz) z
  have h2 := hq z hzr
  have h3 := hp b (by rw [mem_ball, dist_eq_norm]; linarith)
  have h4 : ⟪p, z - a⟫ - ⟪p, b - a⟫ = ⟪p, z - b⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have h5 : ⟪p, z - b⟫ - ⟪q, z - b⟫ = s * ‖p - q‖ := by
    rw [← inner_sub_left, hzb, inner_smul_right, real_inner_self_eq_norm_sq, ht]
    field_simp
  have h6 : M / 2 * ‖z - a‖ ^ 2 ≤ M / 2 * (2 * s) ^ 2 := by gcongr
  have h7 : s * ‖p - q‖ ≤ s * (2 * M * s) := by nlinarith
  exact le_of_mul_le_mul_left h7 hs0

variable [MeasurableSpace E] [BorelSpace E]

/-- **Jensen's lemma.** Let `w` be semiconvex, and let `w ≤ c < w x₀` on the sphere of radius `r`
around `x₀`. Outside every null set `Z` there is a point `x` of the ball at which `w` is touched
from above, in the ball, by an affine function with an arbitrarily small slope `p`. -/
theorem exists_mem_ball_forall_le_add_inner (μ : Measure E) [μ.IsAddHaarMeasure] (hM : 0 ≤ M)
    (hw : ConvexOn ℝ univ fun x ↦ w x + M / 2 * ‖x‖ ^ 2) {x₀ : E} {r c : ℝ} (hr : 0 < r)
    (hc : c < w x₀) (hle : ∀ z ∈ sphere x₀ r, w z ≤ c) {Z : Set E} (hZ : μ Z = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ x ∈ ball x₀ r, x ∉ Z ∧ ∃ p, ‖p‖ < δ ∧ ∀ z ∈ closedBall x₀ r, w z ≤ w x + ⟪p, z - x⟫ := by
  by_contra! hcon
  have hwc : Continuous w := by
    have h1 : Continuous fun x ↦ w x + M / 2 * ‖x‖ ^ 2 :=
      continuousOn_univ.1 (hw.continuousOn isOpen_univ)
    have h2 : Continuous fun x ↦ (w x + M / 2 * ‖x‖ ^ 2) - M / 2 * ‖x‖ ^ 2 := by fun_prop
    simpa using h2
  set δ' : ℝ := min δ ((w x₀ - c) / r) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (div_pos (by linarith) hr)
  -- every small slope is attained
  have hex : ∀ p ∈ ball (0 : E) δ', ∃ x ∈ ball x₀ r,
      ∀ z ∈ closedBall x₀ r, w z ≤ w x + ⟪p, z - x⟫ := by
    intro p hp
    rw [mem_ball_zero_iff] at hp
    obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hr.le⟩
      (show Continuous fun z ↦ w z - ⟪p, z⟫ by fun_prop).continuousOn
    refine ⟨x, ?_, fun z hz ↦ ?_⟩
    · rcases (mem_closedBall.1 hx).lt_or_eq with h | h
      · exact h
      exfalso
      have h1 : w x₀ - ⟪p, x₀⟫ ≤ w x - ⟪p, x⟫ := hmax (mem_closedBall_self hr.le)
      have h2 := hle x h
      have h3 := neg_le_of_abs_le (abs_real_inner_le_norm p (x - x₀))
      rw [← dist_eq_norm, h, inner_sub_right] at h3
      have h4 : ‖p‖ * r < w x₀ - c := (lt_div_iff₀ hr).1 (hp.trans_le (min_le_right _ _))
      linarith
    · have h1 : w z - ⟪p, z⟫ ≤ w x - ⟪p, x⟫ := hmax hz
      rw [inner_sub_right]
      linarith
  set K : Set E := {x | x ∈ ball x₀ r ∧ ∃ p ∈ ball (0 : E) δ',
    ∀ z ∈ closedBall x₀ r, w z ≤ w x + ⟪p, z - x⟫} with hK
  have hKZ : K ⊆ Z := by
    rintro x ⟨hx, p, hp, h⟩
    by_contra hxZ
    obtain ⟨z, hz, hlt⟩ := hcon x hx hxZ p ((mem_ball_zero_iff.1 hp).trans_le (min_le_left _ _))
    exact absurd (h z hz) (not_le.2 hlt)
  choose! g hg hgz using fun x (hx : x ∈ K) ↦ hx.2
  have hslope : ∀ x ∈ K, ∀ ρ, 0 < ρ → 3 * ρ ≤ r - dist x x₀ → ∀ a ∈ ball x ρ, ∀ b ∈ ball x ρ, ∀ p q,
      (∀ z ∈ closedBall x₀ r, w z ≤ w a + ⟪p, z - a⟫) →
      (∀ z ∈ closedBall x₀ r, w z ≤ w b + ⟪q, z - b⟫) → ‖p - q‖ ≤ 2 * M * ‖a - b‖ := by
    intro x _ ρ _ hρr a ha b hb p q hp hq
    have hsub : ball x (r - dist x x₀) ⊆ closedBall x₀ r :=
      (ball_subset_ball' (by linarith)).trans ball_subset_closedBall
    exact norm_slope_sub_le_of_semiconvex hM hw ha hb hρr (fun z hz ↦ hp z (hsub hz))
      fun z hz ↦ hq z (hsub hz)
  have hrad : ∀ x ∈ K, 0 < (r - dist x x₀) / 3 := fun x hx ↦ by
    have := mem_ball.1 hx.1
    linarith
  have hlip : LocallyLipschitzOn K g := by
    intro x hx
    refine ⟨(2 * M).toNNReal, ball x ((r - dist x x₀) / 3) ∩ K,
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hrad x hx))) self_mem_nhdsWithin,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hslope x hx _ (hrad x hx) (by linarith) a ha.1 b hb.1 _ _ (hgz a ha.2) (hgz b hb.2)
  have himage : ball (0 : E) δ' ⊆ g '' K := by
    intro p hp
    obtain ⟨x, hx, h⟩ := hex p hp
    have hxK : x ∈ K := ⟨hx, p, hp, h⟩
    refine ⟨x, hxK, ?_⟩
    have h1 := hslope x hxK _ (hrad x hxK) (by linarith) x (mem_ball_self (hrad x hxK)) x
      (mem_ball_self (hrad x hxK)) _ _ (hgz x hxK) h
    rw [sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hnull := hlip.addHaar_image_eq_zero μ (measure_mono_null hKZ hZ)
  exact (measure_ball_pos μ (0 : E) hδ0).ne' (measure_mono_null himage hnull)

/-- **Alexandrov's theorem** for semiconvex functions. -/
theorem ae_exists_hasTaylorTwoAt_of_semiconvex (μ : Measure E) [μ.IsAddHaarMeasure]
    (hw : ConvexOn ℝ univ fun x ↦ w x + M / 2 * ‖x‖ ^ 2) :
    ∀ᵐ x ∂μ, ∃ L Q, HasTaylorTwoAt w L Q x := by
  filter_upwards [hw.ae_exists_hasTaylorTwoAt μ] with x ⟨L, Q, h⟩
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  refine ⟨L - M • J x, Q - M • J, h.congr' (Eventually.of_forall fun y ↦ ?_)
    EventuallyEq.rfl⟩
  have h3 : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  simp only [h3, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
    real_inner_self_eq_norm_sq]
  ring

end PDEResLib
