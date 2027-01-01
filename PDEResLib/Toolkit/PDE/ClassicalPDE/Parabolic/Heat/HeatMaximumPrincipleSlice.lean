import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatMaximumPrinciple

/-!
# The weak maximum and minimum principles for the heat equation

The maximum principle is a case of `Parabolic.exists_forall_le_of_deriv_le_mul_laplacian`. The
proofs use only the classical parabolic class `C²₁(Ω_T)`:
* `C²` of each spatial slice `x' ↦ u x' t` at each point of the cylinder, and
* differentiability of each time slice `t' ↦ u x t'` within `Iic T`
  (two-sided for `t < T`, one-sided from below at `t = T`), together with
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
    0 ≤ derivWithin f (Iic T) T :=
  hdiff.hasDerivWithinAt.nonneg_of_isLocalMaxOn_Iic hmax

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

/-- No maximizer in the cylinder `Ω × (0, T]` for functions satisfying the strict differential
inequality `∂ₜ v - α Δ v < 0`. -/
private lemma not_isMaxOn_of_strict_ineq {n : ℕ} {Ω : Set (E n)} (hΩ_open : IsOpen Ω) {T : ℝ}
    {α : ℝ} (hα : 0 < α) {v : E n → ℝ → ℝ}
    (h_space : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T → ContDiffAt ℝ 2 (fun x' ↦ v x' t) x)
    (h_time : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      DifferentiableWithinAt ℝ (fun t' ↦ v x t') (Set.Iic T) t)
    (h_v_pde_ineq : ∀ x t, (x, t) ∈ Ω ×ˢ Set.Ioc 0 T →
      derivWithin (fun t' ↦ v x t') (Set.Iic T) t - α * Δ (fun x' ↦ v x' t) x < 0)
    {x₀ : E n} {t₀ : ℝ} (h : (x₀, t₀) ∈ Ω ×ˢ Set.Ioc 0 T) :
    ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀) := fun hmax ↦ by
  obtain ⟨h1, h2⟩ := Parabolic.laplacian_nonpos_and_deriv_nonneg_of_isMaxOn hΩ_open h.1 h.2
    (hmax.of_subset subset_closure) (h_space x₀ t₀ h)
    ((h_time x₀ t₀ h).hasDerivWithinAt.mono (Iic_subset_Iic.2 h.2.2))
  linarith [h_v_pde_ineq x₀ t₀ h, mul_nonpos_of_nonneg_of_nonpos hα.le h1]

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
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, t₀) :=
  fun _ _ h ↦ not_isMaxOn_of_strict_ineq hΩ_open hα h_space h_time h_v_pde_ineq
    ⟨h.1, Ioo_subset_Ioc_self h.2⟩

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
      ¬ IsMaxOn (fun p ↦ v p.1 p.2) (closure (Ω ×ˢ Set.Ioc 0 T)) (x₀, T) :=
  fun _ h ↦ not_isMaxOn_of_strict_ineq hΩ_open hα h_space h_time h_v_pde_ineq ⟨h, hT, le_rfl⟩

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
  have _ := hn
  have h_cl : closure (Ω ×ˢ Ioc 0 T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  have h_Γ : closure (Ω ×ˢ Ioc 0 T) \ (Ω ×ˢ Ioc 0 T) = _ := parabolicBoundary_eq n hΩ_open hT
  obtain ⟨p, hp, hmax⟩ := Parabolic.exists_forall_le_of_deriv_le_mul_laplacian
    (z' := fun x t ↦ derivWithin (u x) (Iic T) t) hΩ_open hΩ_bdd hΩ_ne hT hα.le (h_cl ▸ h_cont)
    (fun x hx t ht ↦ h_space x t ⟨hx, ht⟩) (fun x hx t ht ↦
      (h_time x t ⟨hx, ht⟩).hasDerivWithinAt.mono (Iic_subset_Iic.2 ht.2))
    fun x hx t ht ↦ h_pde x t ⟨hx, ht⟩
  rw [← h_Γ] at hp
  rw [← h_cl] at hmax
  have h (S : Set (E n × ℝ)) (hpS : p ∈ S) (hS : S ⊆ closure (Ω ×ˢ Ioc 0 T)) :
      sSup ((fun p : E n × ℝ ↦ u p.1 p.2) '' S) = u p.1 p.2 :=
    IsGreatest.csSup_eq ⟨⟨p, hpS, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax q (hS hq)⟩
  rw [h _ hp.1 subset_rfl, h _ hp Set.sdiff_subset]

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
