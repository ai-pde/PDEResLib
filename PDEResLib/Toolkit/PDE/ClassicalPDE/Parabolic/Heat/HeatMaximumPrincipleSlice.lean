import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatMaximumPrinciple

/-!
# The weak maximum and minimum principles for the heat equation

The proofs use only the classical parabolic class `C²₁(Ω_T)`:
* `C²` of each spatial slice `x' ↦ u x' t` at each point of the cylinder
  (for `ContDiffAt.laplacian_add` and the second-derivative test
  `PDEResLib.Laplace.laplacian_nonpos_of_isLocalMax`), and
* differentiability of each time slice `t' ↦ u x t'` within `Iic T`
  (two-sided for `t < T`, one-sided from below at `t = T`, for the
  first-derivative tests), together with
* the joint continuity on the closed cylinder.

The statements for functions that are jointly `C²` on the cylinder are special cases, by composing
with `x' ↦ (x', t)` resp. `t' ↦ (x, t')`.

## Main results

* `Heat.heat_equation_max_principle_of_slice_regularity`: the weak maximum principle.
* `Heat.heat_equation_min_principle_of_slice_regularity`: the weak minimum principle.
* `Heat.heat_equation_max_principle`, `Heat.heat_equation_min_principle`: the same for
  functions that are jointly `C²`.
-/

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval Laplacian Pointwise

namespace Heat

variable (n : ℕ) (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)

/-- One-sided first-derivative test at the right endpoint of `Iic T`: a
function differentiable within `Iic T` at `T` with a local max relative to
`Iic T` at `T` has nonnegative one-sided derivative there. Same
`posTangentConeAt` argument as `deriv_nonneg_of_isLocalMaxOn_Icc_right_general`,
with tangent direction `-1`, but requiring differentiability only at the
single point `T` (within `Iic T`) instead of `C¹` on a whole interval. -/
lemma derivWithin_Iic_nonneg_of_isLocalMaxOn
    {f : ℝ → ℝ} {T : ℝ}
    (hdiff : DifferentiableWithinAt ℝ f (Iic T) T)
    (hmax : IsLocalMaxOn f (Iic T) T) :
    0 ≤ derivWithin f (Iic T) T := by
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Iic T) T := by
    apply mem_posTangentConeAt_of_segment_subset
    rintro _ ⟨c, d, hc, hd, hsum, rfl⟩
    simp only [smul_eq_mul, mem_Iic]
    nlinarith [(by linear_combination T * hsum : c * T + d * T = T)]
  have h_eq : fderivWithin ℝ f (Iic T) T (-1 : ℝ)
      = derivWithin f (Iic T) T * (-1) := by
    rw [show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp, map_smul]
    simp [fderivWithin_derivWithin, mul_comm]
  have hnonpos := hmax.hasFDerivWithinAt_nonpos hdiff.hasFDerivWithinAt hy
  rw [h_eq] at hnonpos
  nlinarith

/-- **Strict differential inequality for the perturbed function** `v = u + ε‖x‖²`: if `u` is a
subsolution of the heat equation on the parabolic cylinder `Ω × (0, T]`, then
`∂ₜ v - α Δ v ≤ -2nαε` at every point of the cylinder, the time derivative being one-sided from
below at `t = T`. Only `C²` regularity of the spatial slices of `u` is needed. -/
lemma parabolic_perturbation_ineq_of_slice_regularity
    {n : ℕ}
    {Ω : Set (E n)}
    {T : ℝ} {α : ℝ} {ε : ℝ}
    {u v : E n → ℝ → ℝ}
    (hv_def : v = fun x t ↦ u x t + ε * ‖x‖ ^ 2)
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ u x' t) x)
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * Δ (fun x' ↦ u x' t) x) :
    ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * Δ (fun x' ↦ v x' t) x ≤ -2 * (n : ℝ) * α * ε := by
  intro x t hxt
  subst hv_def
  have h_v_t : derivWithin (fun t' ↦ u x t' + ε * ‖x‖ ^ 2) (Set.Iic T) t
      = derivWithin (fun t' ↦ u x t') (Set.Iic T) t :=
    derivWithin_add_const (ε * ‖x‖ ^ 2)
  have hc_norm : ContDiffAt ℝ 2 (fun x' ↦ ε * ‖x'‖ ^ 2) x :=
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have h_v_lapl : Δ (fun x' ↦ u x' t + ε * ‖x'‖ ^ 2) x
      = Δ (fun x' ↦ u x' t) x + 2 * (n : ℝ) * ε := by
    exact ((h_space x t hxt).laplacian_add hc_norm).trans (by rw [laplacian_norm_sq_smul])
  have h_sub := h_pde x t hxt
  calc derivWithin (fun t' ↦ u x t' + ε * ‖x‖ ^ 2) (Set.Iic T) t
        - α * Δ (fun x' ↦ u x' t + ε * ‖x'‖ ^ 2) x
      = derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        - α * Δ (fun x' ↦ u x' t) x - 2 * (n : ℝ) * α * ε := by
        rw [h_v_t, h_v_lapl]; ring
    _ ≤ -2 * (n : ℝ) * α * ε := by linarith

/-- No maximizer in the open interior `Ω × (0, T)` of the cylinder: a function satisfying the strict
differential inequality `∂ₜ v - α Δ v < 0` on `Ω × (0, T]`, with `C²` spatial slices and time slices
differentiable within `Iic T`, cannot attain its maximum over the closed cylinder there. At
`t₀ < T` the time slice is differentiable, so the usual first- and second-derivative tests apply. -/
lemma parabolic_no_interior_max_of_slice_regularity
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} {α : ℝ} (hα : 0 < α)
    {v : E n → ℝ → ℝ}
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ v x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * Δ (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ t₀, (x₀, t₀) ∈ Ω ×ˢ Set.Ioo 0 T →
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀) := by
  intro x₀ t₀ h_int h_max
  have h_cyl_mem : (x₀, t₀) ∈ Ω ×ˢ Set.Ioc 0 T :=
    ⟨h_int.1, Set.Ioo_subset_Ioc_self h_int.2⟩
  have h_open : IsOpen (Ω ×ˢ Set.Ioo 0 T) := hΩ_open.prod isOpen_Ioo
  have h_sub_cl : Ω ×ˢ Set.Ioo 0 T ⊆ closure (Ω ×ˢ Set.Ioc 0 T) :=
    (Set.prod_mono subset_rfl Set.Ioo_subset_Ioc_self).trans subset_closure
  have h_nhds : closure (Ω ×ˢ Set.Ioc 0 T) ∈ 𝓝 (x₀, t₀) :=
    mem_of_superset (h_open.mem_nhds h_int) h_sub_cl
  have h_local_max : IsLocalMax (fun p ↦ v p.1 p.2) (x₀, t₀) := h_max.isLocalMax h_nhds
  -- time slice: two-sided derivative vanishes at the interior local max
  have h_t_diff : DifferentiableAt ℝ (fun t' ↦ v x₀ t') t₀ :=
    (h_time x₀ t₀ h_cyl_mem).differentiableAt (Iic_mem_nhds h_int.2.2)
  have h_v_t_zero : deriv (fun t' ↦ v x₀ t') t₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (h_local_max.comp_of_tendsto (g := fun t' ↦ (x₀, t'))
        ((continuous_const.prodMk continuous_id).tendsto t₀))
      h_t_diff.hasDerivAt
  -- space slice: the laplacian is nonpositive at the local max
  have h_v_lapl_nonpos : Δ (fun x' ↦ v x' t₀) x₀ ≤ 0 :=
    PDEResLib.Laplace.laplacian_nonpos_of_isLocalMax (h_space x₀ t₀ h_cyl_mem)
      (h_local_max.comp_of_tendsto (g := fun x' ↦ (x', t₀))
        ((continuous_id.prodMk continuous_const).tendsto x₀))
  have h_ineq := h_v_pde_ineq x₀ t₀ h_cyl_mem
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds h_int.2.2), h_v_t_zero] at h_ineq
  nlinarith

/-- No maximizer on the open top edge `Ω × {T}`: under the hypotheses of
`parabolic_no_interior_max_of_slice_regularity`, with `0 < T`, no point `(x₀, T)` with `x₀ ∈ Ω`
maximizes `v` over the closed cylinder. The proof uses the one-sided first-derivative test
`derivWithin_Iic_nonneg_of_isLocalMaxOn`. -/
lemma parabolic_no_top_edge_max_of_slice_regularity
    {n : ℕ}
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    {v : E n → ℝ → ℝ}
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ v x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * Δ (fun x' ↦ v x' t) x < 0) :
    ∀ x₀ ∈ Ω,
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, T) := by
  intro x₀ hx₀ hmax
  have h_top_mem : ((x₀ : E n), T) ∈ Ω ×ˢ Set.Ioc 0 T :=
    ⟨hx₀, Set.right_mem_Ioc.mpr hT⟩
  -- spatial slice: local max of `x' ↦ v x' T` at `x₀`, so the laplacian is ≤ 0
  have h_nhds : Ω ∈ 𝓝 x₀ := hΩ_open.mem_nhds hx₀
  have h_max_x : IsLocalMax (fun x' ↦ v x' T) x₀ :=
    (show IsMaxOn (fun x' ↦ v x' T) Ω x₀ from fun x' hx' ↦
      hmax (show ((x', T) : E n × ℝ) ∈ closure (Ω ×ˢ Set.Ioc 0 T) from
        subset_closure ⟨hx', Set.right_mem_Ioc.mpr hT⟩)).isLocalMax h_nhds
  have h_vxx_le : Δ (fun x' ↦ v x' T) x₀ ≤ 0 :=
    PDEResLib.Laplace.laplacian_nonpos_of_isLocalMax (h_space x₀ T h_top_mem) h_max_x
  -- time slice: one-sided derivative from below is nonnegative at the max
  have h_t_max : IsLocalMaxOn (fun t ↦ v x₀ t) (Set.Iic T) T :=
    eventually_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT))) fun t ht ↦
      hmax (subset_closure (⟨hx₀, ht.2, ht.1⟩ :
        ((x₀ : E n), t) ∈ Ω ×ˢ Set.Ioc 0 T))
  have h_vt_ge : 0 ≤ derivWithin (fun t ↦ v x₀ t) (Set.Iic T) T :=
    derivWithin_Iic_nonneg_of_isLocalMaxOn (h_time x₀ T h_top_mem) h_t_max
  have h_ineq := h_v_pde_ineq x₀ T h_top_mem
  nlinarith

/-- **Weak maximum principle for subsolutions of the heat equation, with
classical `C²₁` slice regularity.** Variant of `heat_equation_max_principle`
whose regularity hypothesis is the classical parabolic class: each spatial
slice `x' ↦ u x' t` is `C²` at each point of the cylinder, and each time
slice `t' ↦ u x t'` is differentiable within `Iic T` (two-sided for
`t < T`, one-sided from below at `t = T`), plus continuity on the closed
cylinder. This is weaker than the joint `C²` hypothesis of
`heat_equation_max_principle` (which also demands a second time
derivative); the conclusion is identical. -/
theorem heat_equation_max_principle_of_slice_regularity
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ u x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ u x t') (Set.Iic T) t)
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * Δ (fun x' ↦ u x' t) x) :
    sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  obtain ⟨h_cl_comp, h_cl_ne, h_Γ_comp, h_Γ_ne⟩ :=
    parabolic_compact_nonempty n hΩ_open hΩ_bdd hΩ_ne hT
  have h_cl_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cl_comp
  have h_cl_ne' : (closure (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_cl_ne
  have h_Γ_comp' : IsCompact (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T)) := h_Γ_comp
  have h_Γ_ne' : (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T)).Nonempty := h_Γ_ne
  have h_Γ_sub : closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T) ⊆
      closure (Ω ×ˢ Set.Ioc 0 T) := Set.sdiff_subset
  have h_cl_eq : closure (Ω ×ˢ Set.Ioc 0 T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have h_Γbdd : BddAbove ((fun p : E n × ℝ ↦ u p.1 p.2) ''
      (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) :=
    (h_Γ_comp'.image_of_continuousOn (h_cont.mono h_Γ_sub)).bddAbove
  refine le_antisymm ?_ (csSup_le (h_Γ_ne'.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    exact le_csSup (h_cl_comp'.image_of_continuousOn h_cont).bddAbove ⟨p, h_Γ_sub hp, rfl⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h_comp_clΩ : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  let M := max (1 : ℝ) (sSup ((fun x : E n ↦ ‖x‖ ^ 2) '' closure Ω))
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl zero_lt_one)
  let ε := δ / M
  have hε : 0 < ε := div_pos hδ hM_pos
  have h_norm_sq_le : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ M := fun x hx ↦
    (le_csSup (h_comp_clΩ.image_of_continuousOn
      (continuous_norm.pow 2).continuousOn).bddAbove
      (Set.mem_image_of_mem _ hx)).trans (le_max_right 1 _)
  let v := fun x t ↦ u x t + ε * ‖x‖ ^ 2
  have hc_v_term : Continuous (fun p : E n × ℝ ↦ ε * ‖p.1‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  have h_v_cont : ContinuousOn (fun p : E n × ℝ ↦ v p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)) := h_cont.add hc_v_term.continuousOn
  -- slice regularity of the perturbed function
  have h_v_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ v x' t) x := fun x t hxt ↦
    (h_space x t hxt).add (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id))
  have h_v_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t := fun x t hxt ↦
    (h_time x t hxt).add (differentiableWithinAt_const (ε * ‖x‖ ^ 2))
  have h_strict : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t
        - α * Δ (fun x' ↦ v x' t) x < 0 := by
    intro x t hxt
    refine lt_of_le_of_lt
      (parabolic_perturbation_ineq_of_slice_regularity rfl h_space h_pde
        x t hxt) ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_pos : (0 : ℝ) < 2 * (n : ℝ) * α * ε := by positivity
    linarith
  obtain ⟨s, hs_Γ, hs_max⟩ :=
    parabolic_max_on_boundary hΩ_open hΩ_bdd hΩ_ne hT h_v_cont
      (parabolic_no_interior_max_of_slice_regularity hΩ_open hα h_v_space h_v_time h_strict)
      (parabolic_no_top_edge_max_of_slice_regularity hΩ_open hT hα h_v_space h_v_time h_strict)
  have hs1_cl : s.1 ∈ closure Ω := (h_cl_eq ▸ hs_Γ.1).1
  refine csSup_le (h_cl_ne'.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    calc u p.1 p.2
      _ ≤ v p.1 p.2 := le_add_of_nonneg_right (by positivity)
      _ ≤ v s.1 s.2 := hs_max p hp
      _ = u s.1 s.2 + ε * ‖s.1‖ ^ 2 := rfl
      _ ≤ sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
            (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) + ε * M :=
          add_le_add (le_csSup h_Γbdd ⟨s, hs_Γ, rfl⟩)
            (mul_le_mul_of_nonneg_left (h_norm_sq_le s.1 hs1_cl) hε.le)
      _ = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
            (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) + δ := by
          rw [div_mul_cancel₀ δ hM_pos.ne']

/-- **Weak minimum principle for supersolutions of the heat equation, with
classical `C²₁` slice regularity.** Variant of `heat_equation_min_principle`
with the regularity hypothesis weakened exactly as in
`heat_equation_max_principle_of_slice_regularity`. Proved by applying the
slice-regularity maximum principle to `-u`. -/
theorem heat_equation_min_principle_of_slice_regularity
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      ContDiffAt ℝ 2 (fun x' ↦ u x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ u x t') (Set.Iic T) t)
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≥ α * Δ (fun x' ↦ u x' t) x) :
    sInf ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sInf ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  have h_max := heat_equation_max_principle_of_slice_regularity hn hΩ_open hΩ_bdd
    hΩ_ne hT hα
    (fun x t ↦ -u x t)
    (h_cont.neg)
    (fun x t hxt ↦ (h_space x t hxt).neg)
    (fun x t hxt ↦ (h_time x t hxt).neg)
    (fun x t hxt ↦ by
      have h1 : derivWithin (fun t' ↦ -u x t') (Set.Iic T) t
          = -derivWithin (fun t' ↦ u x t') (Set.Iic T) t := derivWithin.fun_neg
      have h2 : Δ (fun x' ↦ -u x' t) x = -Δ (fun x' ↦ u x' t) x :=
        congrFun (laplacian_neg (f := fun x' ↦ u x' t)) x
      rw [h1, h2]
      have := h_pde x t hxt
      linarith)
  have h_img : ∀ A : Set (E n × ℝ),
      (fun p : E n × ℝ ↦ -u p.1 p.2) '' A = -((fun p : E n × ℝ ↦ u p.1 p.2) '' A) := by
    intro A
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by ring⟩
    · rintro ⟨p, hp, hy⟩; exact ⟨p, hp, by linarith⟩
  rw [h_img, h_img, Real.sSup_neg, Real.sSup_neg, neg_inj] at h_max
  exact h_max

/-! ### Joint regularity -/

/-- A function that is jointly `C²` on the parabolic cylinder has `C²` spatial slices and time
slices that are differentiable within `Iic T`. -/
theorem slice_regularity_of_contDiffOn {n : ℕ} {Ω : Set (E n)} (hΩ_open : IsOpen Ω) {T : ℝ}
    {u : E n → ℝ → ℝ}
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2) (Ω ×ˢ Set.Ioc 0 T)) :
    (∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T → ContDiffAt ℝ 2 (fun x' ↦ u x' t) x) ∧
      ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
        DifferentiableWithinAt ℝ (fun t' ↦ u x t') (Set.Iic T) t := by
  refine ⟨fun x t hxt ↦ ?_, fun x t hxt ↦ ?_⟩
  · exact (h_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun y hy ↦ ⟨hy, hxt.2⟩).contDiffAt (hΩ_open.mem_nhds hxt.1)
  · have h1 : ContDiffOn ℝ 2 (fun t' ↦ u x t') (Set.Ioc 0 T) :=
      h_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs ↦ ⟨hxt.1, hs⟩
    refine ((h1.differentiableOn two_ne_zero) t hxt.2).mono_of_mem_nhdsWithin ?_
    rw [← Set.Ioi_inter_Iic]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hxt.2.1)) self_mem_nhdsWithin

/-- **Weak maximum principle for subsolutions of the heat equation** on an
arbitrary nonempty open bounded domain (blueprint `thm:heat-max-principle-nd`).

If `u` is continuous on the closed parabolic cylinder `closure (Ω × (0,T])`,
is `C²` within the cylinder `Ω × (0,T]`, and satisfies the subsolution
inequality `∂ₜ u ≤ α Δ u` there (one-sided time derivative at the top edge
`t = T`), then the supremum of `u` over the closed cylinder equals its
supremum over the parabolic boundary. The sets are spelled inline
(`Ω ×ˢ Set.Ioc 0 T`), definitionally equal to `parabolicCylinder n Ω T`
resp. `parabolicBoundary n Ω T`. -/
theorem heat_equation_max_principle
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≤ α * Δ (fun x' ↦ u x' t) x) :
    sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sSup ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  obtain ⟨h_space, h_time⟩ := slice_regularity_of_contDiffOn hΩ_open h_smooth
  exact heat_equation_max_principle_of_slice_regularity hn hΩ_open hΩ_bdd hΩ_ne hT hα u h_cont
    h_space h_time h_pde

/-- **Weak minimum principle for supersolutions of the heat equation**
(blueprint `cor:heat-min-principle`): if `u` is a supersolution,
`∂ₜ u ≥ α Δ u` on the parabolic cylinder, with the same regularity as in
`heat_equation_max_principle`, then the infimum of `u` over the closed
cylinder equals its infimum over the parabolic boundary. A special
case of `heat_equation_min_principle_of_slice_regularity`. -/
theorem heat_equation_min_principle
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    (u : E n → ℝ → ℝ)
    (h_cont : ContinuousOn (fun p : E n × ℝ ↦ u p.1 p.2)
      (closure (Ω ×ˢ Set.Ioc 0 T)))
    (h_smooth : ContDiffOn ℝ 2 (fun p : E n × ℝ ↦ u p.1 p.2)
      (Ω ×ˢ Set.Ioc 0 T))
    (h_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ u x t') (Set.Iic T) t
        ≥ α * Δ (fun x' ↦ u x' t) x) :
    sInf ((fun p : E n × ℝ ↦ u p.1 p.2) '' closure (Ω ×ˢ Set.Ioc 0 T))
      = sInf ((fun p : E n × ℝ ↦ u p.1 p.2) ''
          (closure (Ω ×ˢ Set.Ioc 0 T) \ (Ω ×ˢ Set.Ioc 0 T))) := by
  obtain ⟨h_space, h_time⟩ := slice_regularity_of_contDiffOn hΩ_open h_smooth
  exact heat_equation_min_principle_of_slice_regularity hn hΩ_open hΩ_bdd hΩ_ne hT hα u h_cont
    h_space h_time h_pde

end Heat
