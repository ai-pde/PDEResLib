import PDE.Basics.Heat.HeatMaximumPrincipleWholeSpace

/-!
# Whole-space comparison for heat supersolutions with a `liminf` condition at infinity

If `Δu − u_t ≤ 0` on `ℝⁿ × (0,T]`, `u(·,0) ≥ 0`, and `liminf_{|x|→∞} u(x,t) ≥ 0` uniformly in
`t ∈ [0,T]`, then `u ≥ 0` (minimum principle on large cylinders `B_R × [0,T]`: on the lateral
boundary `u ≥ −ε` for `R` large, so `u + ε ≥ 0` there and at `t = 0`, and the weak minimum principle for
supersolutions gives `u ≥ −ε` inside; let `ε → 0`).
-/

open Set Filter Topology Heat Metric

namespace Heat

variable {n : ℕ}

/-- Laplacian is unchanged by adding a constant. -/
private lemma laplacian_add_const {c : ℝ} {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) :
    laplacian (fun y => f y + c) x = laplacian f x := by
  have h1 := laplacian_add n f (fun _ => c) x hf contDiffAt_const
  have h2 : laplacian (fun _ : E n => c) x = 0 := by
    unfold laplacian div_field gradient; simp [LinearIsometryEquiv.map_zero]
  linarith

/-- **Minimum principle for supersolutions on a cylinder** `Ω × (0,T]`, `Ω` bounded open:
`Δu − u_t ≤ 0` in `Ω × (0,T]`, `u ≥ 0` on the parabolic boundary ⇒ `u ≥ 0`. -/
theorem nonneg_of_supersolution_cylinder (hn : 0 < n) {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T) {u : E n → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ∃ d, HasDerivAt (u x) d t ∧ laplacian (fun y => u y t) x - d ≤ 0)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u x 0) (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, 0 ≤ u x t) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  -- Handle the vacuous empty case
  by_cases hΩ_ne : Ω.Nonempty; swap
  · simp only [not_nonempty_iff_eq_empty] at hΩ_ne
    simp [hΩ_ne]
  -- The closure of the product cylinder
  have h_cl_eq : closure (Ω ×ˢ Ioc 0 T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  -- Apply the weak min principle (supersolution ⇔ min principle with α = 1)
  have h_min := heat_equation_min_principle_of_slice_regularity hn hΩ hb hΩ_ne hT
    (show (0 : ℝ) < 1 by linarith) u (h_cl_eq ▸ hcont)
    (fun x t ⟨hx, ht⟩ => hspace x hx t ht)
    (fun x t ⟨hx, ht⟩ => by
      obtain ⟨d, hd, _⟩ := htime x hx t ht
      exact hd.differentiableAt.differentiableWithinAt)
    (fun x t ⟨hx, ht⟩ => by
      obtain ⟨d, hd, hpde⟩ := htime x hx t ht
      have hudwa : UniqueDiffWithinAt ℝ (Iic T) t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact uniqueDiffWithinAt_Iic _
        · exact uniqueDiffWithinAt_of_mem_nhds (Iic_mem_nhds hlt)
      rw [hd.hasDerivWithinAt.derivWithin hudwa, one_mul]; linarith)
  -- Compactness of the closed cylinder
  have h_cl_comp : IsCompact (closure (Ω ×ˢ Ioc 0 T)) := by
    rw [h_cl_eq]; exact hb.isCompact_closure.prod isCompact_Icc
  -- The parabolic boundary is nonempty
  have h_bdry_ne : (closure (Ω ×ˢ Ioc 0 T) \ (Ω ×ˢ Ioc 0 T)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    exact ⟨(x₀, 0), h_cl_eq ▸ ⟨subset_closure hx₀, le_rfl, hT.le⟩, fun h => lt_irrefl 0 h.2.1⟩
  -- Conclude: every point in the closure has u ≥ 0
  intro x hx t ht
  calc (0 : ℝ)
      ≤ sInf ((fun p : E n × ℝ => u p.1 p.2) ''
          (closure (Ω ×ˢ Ioc 0 T) \ (Ω ×ˢ Ioc 0 T))) := by
        apply le_csInf (h_bdry_ne.image _)
        rintro _ ⟨⟨x', t'⟩, ⟨h_in_cl, h_not_in⟩, rfl⟩
        rw [h_cl_eq] at h_in_cl
        by_cases ht0 : t' = 0
        · subst ht0; exact h0 x' h_in_cl.1
        · exact hside x' (hΩ.frontier_eq ▸ ⟨h_in_cl.1, fun hx' =>
            h_not_in ⟨hx', lt_of_le_of_ne h_in_cl.2.1 (Ne.symm ht0), h_in_cl.2.2⟩⟩) t' h_in_cl.2
    _ = sInf ((fun p : E n × ℝ => u p.1 p.2) '' closure (Ω ×ˢ Ioc 0 T)) := h_min.symm
    _ ≤ u x t :=
        csInf_le (h_cl_comp.bddBelow_image (h_cl_eq ▸ hcont))
          ⟨(x, t), h_cl_eq ▸ ⟨hx, ht⟩, rfl⟩

/-- **Whole-space comparison with a `liminf` condition**: `Δu − u_t ≤ 0` on `ℝⁿ × (0,T]`,
`u(·,0) ≥ 0`, and `∀ ε > 0, ∃ R, ∀ x t, R ≤ ‖x‖ → t ∈ [0,T] → −ε ≤ u x t` ⇒ `u ≥ 0`. -/
theorem nonneg_of_supersolution_liminf (hn : 0 < n) {T : ℝ} (hT : 0 < T) {u : E n → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hspace : ∀ x t, t ∈ Ioc 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x t, t ∈ Ioc 0 T → ∃ d, HasDerivAt (u x) d t ∧ laplacian (fun y => u y t) x - d ≤ 0)
    (h0 : ∀ x, 0 ≤ u x 0)
    (hinf : ∀ ε > 0, ∃ R, ∀ x t, R ≤ ‖x‖ → t ∈ Icc 0 T → -ε ≤ u x t) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  intro x₀ t₀ ht₀
  -- Argue by contradiction: if u(x₀,t₀) < 0, pick ε = -u(x₀,t₀)/2 > 0
  by_contra h_neg
  push Not at h_neg
  set ε := -u x₀ t₀ / 2 with hε_def
  have hε_pos : 0 < ε := by linarith
  obtain ⟨R, hR⟩ := hinf ε hε_pos
  set R' := max R (‖x₀‖ + 1)
  have hR'_pos : 0 < R' := lt_max_of_lt_right (by positivity)
  have hx₀_ball : x₀ ∈ ball (0 : E n) R' := by
    simp only [mem_ball, dist_zero_right]; linarith [le_max_right R (‖x₀‖ + 1)]
  -- Apply the cylinder result to w(x,t) = u(x,t) + ε on B(0,R')
  have h_cyl := nonneg_of_supersolution_cylinder (u := fun x t => u x t + ε) hn
    isOpen_ball isBounded_ball hT
    -- ContinuousOn of w on closure(B) × [0,T]
    ((hcont.mono (prod_mono (subset_univ _) Subset.rfl)).add continuousOn_const)
    -- ContDiffAt of w in space
    (fun x _ t ht => (hspace x t ht).add contDiffAt_const)
    -- HasDerivAt + supersolution for w
    (fun x _ t ht => by
      obtain ⟨d, hd, hpde⟩ := htime x t ht
      refine ⟨d, ?_, ?_⟩
      · have := hd.add (hasDerivAt_const t ε); rwa [add_zero] at this
      · rw [laplacian_add_const (hspace x t ht)]; exact hpde)
    -- w ≥ 0 at t = 0
    (fun x _ => by linarith [h0 x])
    -- w ≥ 0 on the lateral boundary (sphere 0 R')
    (fun x hx_fr t ht => by
      rw [frontier_ball (0 : E n) hR'_pos.ne'] at hx_fr
      have hx_norm : ‖x‖ = R' := by rwa [mem_sphere_zero_iff_norm] at hx_fr
      linarith [hR x t (by linarith [le_max_left R (‖x₀‖ + 1)] : R ≤ ‖x‖) ht])
  -- Extract the contradiction: 0 ≤ u(x₀,t₀) + ε = u(x₀,t₀)/2 < 0
  have h_concl : 0 ≤ u x₀ t₀ + ε := h_cyl x₀ (subset_closure hx₀_ball) t₀ ht₀
  linarith

end Heat
