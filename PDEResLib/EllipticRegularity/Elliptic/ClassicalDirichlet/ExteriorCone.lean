import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.BoundaryChart

/-!
# Exterior cones and extension by zero
 Let `Ω` be an open set with a boundary of class `C^{2,α}`. Near every point of the closure there is
an open set of directions such that the points outside of `Ω` stay outside if they are moved by a
small distance against these directions. Hölder functions on an open set which vanish at the
boundary are Hölder functions on the whole space after the extension by zero.

## Main results

* `HasHolderBoundary.exists_exterior_cone`: the exterior cones.
* `HolderBound.indicator_of_tendsto_zero`: the extension by zero.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The region where a function with a nonzero differential is not positive contains cones. -/
theorem exists_cone_of_hasStrictFDerivAt {m : E → ℝ} {m' : E →L[ℝ] ℝ} {x₀ : E}
    (hm : HasStrictFDerivAt m m' x₀) (hm' : m' ≠ 0) :
    ∃ e : E, ∃ δ, 0 < δ ∧ ∀ x ∈ ball x₀ δ, ∀ y ∈ ball e δ, ∀ s ∈ Ico 0 δ,
      m (x - s • y) ≤ m x := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hm'
  set e := (m' v)⁻¹ • v with he
  have he1 : m' e = 1 := by rw [he, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hv
  -- the properties of the points near `(x₀, e, 0)`
  have hcont : Continuous fun p : E × E × ℝ ↦ (p.1 - p.2.2 • p.2.1, p.1) := by fun_prop
  have h1 := (hcont.tendsto' (x₀, e, 0) (x₀, x₀) (by simp)).eventually
    (hm.isLittleO.def (c := (2 * (‖e‖ + 1))⁻¹) (by positivity))
  have h2 : ∀ᶠ p : E × E × ℝ in 𝓝 (x₀, e, 0), ‖p.2.1‖ < ‖e‖ + 1 :=
    (by fun_prop : Continuous fun p : E × E × ℝ ↦ ‖p.2.1‖).continuousAt.eventually_lt_const
      (lt_add_one _)
  have h3 : ∀ᶠ p : E × E × ℝ in 𝓝 (x₀, e, 0), 1 / 2 < m' p.2.1 :=
    (by fun_prop : Continuous fun p : E × E × ℝ ↦ m' p.2.1).continuousAt.eventually_const_lt
      (by change 1 / 2 < m' e; rw [he1]; norm_num)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨e, δ, hδ, fun x hx y hy s hs ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := h (y := (x, y, s)) (max_lt hx (max_lt hy (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2)))
  simp only [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul,
    Real.norm_of_nonneg hs.1, sub_neg_eq_add] at h4
  have h7 : (2 * (‖e‖ + 1))⁻¹ * (s * ‖y‖) ≤ s * (1 / 2) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h5.le hs.1]
  linarith [(le_abs_self _).trans h4, mul_le_mul_of_nonneg_left h6.le hs.1]

/-- **Exterior cones**: near every point of the closure, the points outside of `Ω` stay outside if
they are moved against the directions in a ball. -/
theorem _root_.PDEResLib.HasHolderBoundary.exists_exterior_cone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) {Ω : Set E} (h : HasHolderBoundary 2 α Ω) (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ closure Ω) : ∃ e : E, ∃ δ, 0 < δ ∧ ∀ x ∈ ball x₀ δ, x ∉ Ω → ∀ y ∈ ball e δ,
      ∀ s ∈ Ico 0 δ, x - s • y ∉ Ω := by
  by_cases hx : x₀ ∈ Ω
  · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hΩ x₀ hx
    exact ⟨0, δ, hδ, fun x hx hxΩ ↦ (hxΩ (h1 hx)).elim⟩
  obtain ⟨Φ⟩ := h.nonempty_boundaryChart hα hα1 hΩ (by rw [hΩ.frontier_eq]; exact ⟨hx₀, hx⟩)
  -- the function which describes the domain
  have h2 := (Φ.form.hasStrictFDerivAt (x := Φ.toFun x₀)).comp x₀
    (Φ.contDiff_toFun.contDiffAt.hasStrictFDerivAt
      (Φ.contDiff_toFun.differentiable two_ne_zero x₀).hasFDerivAt two_ne_zero)
  have h3 : Φ.form.comp (fderiv ℝ Φ.toFun x₀) ≠ 0 := fun h0 ↦ Φ.form_ne_zero <| by
    have h4 := Φ.fderiv_comp_fderiv_invFun (Φ.toFun x₀)
    rw [Φ.left_inv] at h4
    rw [← Φ.form.comp_id, ← h4, ← ContinuousLinearMap.comp_assoc, h0,
      ContinuousLinearMap.zero_comp]
  obtain ⟨e, δ, hδ, hcone⟩ := exists_cone_of_hasStrictFDerivAt h2 h3
  -- the points remain in the domain of the chart
  have h5 : Continuous fun p : E × ℝ × E ↦ p.1 - p.2.1 • p.2.2 := by fun_prop
  have h4 := (h5.tendsto' (x₀, 0, e) x₀ (by simp)).eventually (Φ.nbhd_mem_nhds Φ.radius_pos)
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨e, min δ r, lt_min hδ hr, fun x hx hxΩ y hy s hs hmem ↦ ?_⟩
  have hiff : ∀ z ∈ Φ.nbhd Φ.radius, z ∈ Ω ↔ Φ.form (Φ.toFun x₀) < Φ.form (Φ.toFun z) :=
    fun z hz ↦ by simpa only [Φ.left_inv] using Φ.invFun_mem_iff (Φ.toFun z) hz
  have hs' : dist s 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_le (min_le_right _ _)
  have hx' := (mem_ball.1 hx).trans_le (min_le_right _ _)
  have hy' := (mem_ball.1 hy).trans_le (min_le_right _ _)
  have h6 := h5 (y := (x, s, y)) (max_lt hx' (max_lt hs' hy'))
  have h7 := h5 (y := (x, (0 : ℝ), y)) (max_lt hx' (max_lt (by rwa [dist_self]) hy'))
  simp only [zero_smul, sub_zero] at h7
  exact hxΩ ((hiff _ h7).2 (((hiff _ h6).1 hmem).trans_le
    (hcone x (ball_subset_ball (min_le_left _ _) hx) y (ball_subset_ball (min_le_left _ _) hy) s
      ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)))

/-- **Extension by zero** of a Hölder function on an open set which vanishes at the boundary. -/
theorem _root_.PDEResLib.HolderBound.indicator_of_tendsto_zero [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] {α N : ℝ} {φ : E → F} {Ω : Set E} (hφ : HolderBound α N φ Ω)
    (hα : 0 < α) (h0 : ∀ x ∈ frontier Ω, Tendsto φ (𝓝[Ω] x) (𝓝 0)) :
    HolderBound α N (Ω.indicator φ) univ := by
  have hN := hφ.nonneg
  have key : ∀ x ∈ Ω, ∀ y ∉ Ω, ‖φ x‖ ≤ N * dist x y ^ α := fun x hx y hy ↦ by
    have hne : Ω ≠ univ := fun h ↦ hy (h ▸ mem_univ y)
    obtain ⟨z, hz, hxz⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
    have h1 : dist x z ≤ dist x y := hxz ▸ infDist_le_dist_of_mem hy
    have h2 : (𝓝[Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.1
    have h3 : Tendsto (fun w ↦ N * dist x w ^ α) (𝓝[Ω] z) (𝓝 (N * dist x z ^ α)) :=
      ((((continuous_const.dist continuous_id).tendsto z).mono_left nhdsWithin_le_nhds).rpow_const
        (Or.inr hα.le)).const_mul N
    have h4 := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := φ x)).sub (h0 z hz)).norm h3
      (eventually_mem_nhdsWithin.mono fun w hw ↦ hφ.norm_sub_le x hx w hw)
    rw [sub_zero] at h4
    exact h4.trans (by gcongr)
  refine ⟨hN, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact hφ.norm_le x hx
    · rwa [indicator_of_notMem hx, norm_zero]
  · by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hy]
      exact hφ.norm_sub_le x hx y hy
    · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
      exact key x hx y hy
    · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg, dist_comm]
      exact key y hy x hx
    · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
      positivity

end EllipticRegularity
