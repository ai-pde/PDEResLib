import PDE.Basics.Heat.HeatMaximumPrincipleND

/-!
# Weak Maximum Principle for the Laplacian in n Dimensions

Blueprint chapter: `PDE_Basics_Laplace_LaplaceMaximumPrincipleND.tex`.

The weak maximum principle for subharmonic functions on an arbitrary open
bounded domain `Ω ⊆ ℝⁿ`, together with the companion minimum principle and
the pointwise boundary-bound corollaries. This is the elliptic
specialization of the perturbation argument carried out for the heat
equation in `PDE/Basics/Heat/HeatMaximumPrincipleND.lean`, whose Laplacian
toolkit (`local_max_implies_laplacian_nonpos`, `laplacian_add`,
`laplacian_norm_sq_smul`, `laplacian_neg`) is reused verbatim.
-/

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal

open Heat

namespace Laplace

/-- **No interior maximum under strict subharmonicity** (blueprint
`lem:laplace-no-interior-max-nd`): if `v` is `C²` at every point of the open
set `Ω` with `Δ v > 0` on `Ω`, then no point of `Ω` is a local maximum of
`v`. Immediate from `local_max_implies_laplacian_nonpos`. -/
lemma elliptic_no_interior_max
    {n : ℕ} {Ω : Set (E n)} {v : E n → ℝ}
    (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hv_pos : ∀ x ∈ Ω, 0 < laplacian v x) :
    ∀ x₀ ∈ Ω, ¬ IsLocalMax v x₀ := by
  intro x₀ hx₀ h_max
  exact absurd (local_max_implies_laplacian_nonpos n (hv_smooth x₀ hx₀) h_max)
    (not_le.mpr (hv_pos x₀ hx₀))

/-- **Nonempty topological boundary** (blueprint
`lem:laplace-boundary-nonempty`): a nonempty bounded open subset of `ℝⁿ`
(`n ≥ 1`) has nonempty topological boundary `closure Ω \ Ω`. Otherwise `Ω`
would be clopen, hence all of the connected space `ℝⁿ`, contradicting
boundedness. -/
lemma elliptic_boundary_nonempty
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) :
    (closure Ω \ Ω).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
  have h_cl : closure Ω = Ω := subset_antisymm h_empty subset_closure
  have h_clopen : IsClopen Ω := ⟨h_cl ▸ isClosed_closure, hΩ_open⟩
  have h_univ : Ω = Set.univ := h_clopen.eq_univ hΩ_ne
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (E n) :=
    ⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
      intro h
      have := congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) h) ⟨0, hn⟩
      simp [EuclideanSpace.single] at this⟩
  exact NormedSpace.unbounded_univ ℝ (E n) (h_univ ▸ hΩ_bdd)

/-- **Weak maximum principle for subharmonic functions** (blueprint
`thm:laplace-max-principle-nd`): if `Ω ⊆ ℝⁿ` (`n ≥ 1`) is open, bounded and
nonempty, and `u` is continuous on `closure Ω`, `C²` on `Ω` and subharmonic
(`Δ u ≥ 0` on `Ω`), then the supremum of `u` over `closure Ω` equals its
supremum over the topological boundary `closure Ω \ Ω`.

Proof: perturb `v = u + ε‖x‖²` with `ε = δ / M`; then `Δ v = Δ u + 2nε > 0`,
so the compact maximum of `v` cannot be interior
(`elliptic_no_interior_max`), and `u ≤ v ≤ sup_boundary u + δ` for every
`δ > 0`. -/
theorem elliptic_max_principle
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ laplacian u x) :
    sSup (u '' closure Ω) = sSup (u '' (closure Ω \ Ω)) := by
  have h_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have h_cl_ne : (closure Ω).Nonempty := hΩ_ne.closure
  have h_Γ_ne : (closure Ω \ Ω).Nonempty :=
    elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hΩ_ne
  have h_Γ_sub : closure Ω \ Ω ⊆ closure Ω := Set.sdiff_subset
  have h_Γ_closed : IsClosed (closure Ω \ Ω) := isClosed_closure.sdiff hΩ_open
  have h_Γ_comp : IsCompact (closure Ω \ Ω) :=
    h_comp.of_isClosed_subset h_Γ_closed h_Γ_sub
  have h_Γbdd : BddAbove (u '' (closure Ω \ Ω)) :=
    (h_Γ_comp.image_of_continuousOn (h_cont.mono h_Γ_sub)).bddAbove
  refine le_antisymm ?_ (csSup_le (h_Γ_ne.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    exact le_csSup (h_comp.image_of_continuousOn h_cont).bddAbove
      ⟨p, h_Γ_sub hp, rfl⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  set M := max (1 : ℝ) (sSup ((fun x : E n ↦ ‖x‖ ^ 2) '' closure Ω)) with hM_def
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl zero_lt_one)
  set ε := δ / M with hε_def
  have hε : 0 < ε := div_pos hδ hM_pos
  have h_norm_sq_le : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ M := fun x hx ↦
    (le_csSup (h_comp.image_of_continuousOn
      (continuous_norm.pow 2).continuousOn).bddAbove
      (Set.mem_image_of_mem _ hx)).trans (le_max_right 1 _)
  set v := fun x : E n ↦ u x + ε * ‖x‖ ^ 2 with hv_def
  have h_v_cont : ContinuousOn v (closure Ω) :=
    h_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x := fun x hx ↦
    (h_smooth x hx).add (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id))
  have hv_pos : ∀ x ∈ Ω, 0 < laplacian v x := by
    intro x hx
    have hc_norm : ContDiffAt ℝ 2 (fun x' : E n ↦ ε * ‖x'‖ ^ 2) x :=
      contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
    have h_lap : laplacian v x = laplacian u x + 2 * (n : ℝ) * ε := by
      rw [hv_def]
      rw [laplacian_add n _ _ x (h_smooth x hx) hc_norm, laplacian_norm_sq_smul]
    rw [h_lap]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have := h_sub x hx
    nlinarith
  obtain ⟨p, hp_mem, hp_max⟩ := h_comp.exists_isMaxOn h_cl_ne h_v_cont
  have hp_Γ : p ∈ closure Ω \ Ω := by
    refine ⟨hp_mem, fun hp_int ↦ ?_⟩
    have h_nhds : closure Ω ∈ 𝓝 p :=
      mem_of_superset (hΩ_open.mem_nhds hp_int) subset_closure
    exact elliptic_no_interior_max hv_smooth hv_pos p hp_int
      (hp_max.isLocalMax h_nhds)
  refine csSup_le (h_cl_ne.image _) <| by
    rintro y ⟨q, hq, rfl⟩
    calc u q
        ≤ v q := le_add_of_nonneg_right (by positivity)
      _ ≤ v p := hp_max hq
      _ = u p + ε * ‖p‖ ^ 2 := rfl
      _ ≤ sSup (u '' (closure Ω \ Ω)) + ε * M :=
          add_le_add (le_csSup h_Γbdd ⟨p, hp_Γ, rfl⟩)
            (mul_le_mul_of_nonneg_left (h_norm_sq_le p hp_mem) hε.le)
      _ = sSup (u '' (closure Ω \ Ω)) + δ := by
          rw [hε_def, div_mul_cancel₀ δ hM_pos.ne']

/-- **Weak minimum principle for superharmonic functions** (blueprint
`cor:laplace-min-principle-nd`): under the same domain/regularity
hypotheses, if `Δ u ≤ 0` on `Ω` then the infimum of `u` over `closure Ω`
equals its infimum over the boundary. Apply `elliptic_max_principle` to
`-u` (subharmonic by `laplacian_neg`) and negate. -/
theorem elliptic_min_principle
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, laplacian u x ≤ 0) :
    sInf (u '' closure Ω) = sInf (u '' (closure Ω \ Ω)) := by
  have h_max := elliptic_max_principle hn hΩ_open hΩ_bdd hΩ_ne
    (u := fun x ↦ -u x) h_cont.neg
    (fun x hx ↦ (h_smooth x hx).neg)
    (fun x hx ↦ by
      rw [laplacian_neg n u x]
      linarith [h_super x hx])
  have h_img : ∀ A : Set (E n), (fun x ↦ -u x) '' A = -(u '' A) := by
    intro A
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hy⟩; exact ⟨x, hx, by linarith⟩
  rw [h_img, h_img, Real.sSup_neg, Real.sSup_neg, neg_inj] at h_max
  exact h_max

/-- **Pointwise boundary upper bound** (blueprint
`cor:laplace-subharmonic-le-boundary`): a subharmonic function is bounded
on `closure Ω` by the supremum of its boundary values. -/
theorem subharmonic_le_boundary_sup
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ laplacian u x)
    {x : E n} (hx : x ∈ closure Ω) :
    u x ≤ sSup (u '' (closure Ω \ Ω)) := by
  have h_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have h_bdd : BddAbove (u '' closure Ω) :=
    (h_comp.image_of_continuousOn h_cont).bddAbove
  calc u x
      ≤ sSup (u '' closure Ω) := le_csSup h_bdd ⟨x, hx, rfl⟩
    _ = sSup (u '' (closure Ω \ Ω)) :=
        elliptic_max_principle hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_sub

/-- **Pointwise boundary lower bound** (blueprint
`cor:laplace-superharmonic-ge-boundary`): a superharmonic function is
bounded below on `closure Ω` by the infimum of its boundary values. -/
theorem superharmonic_ge_boundary_inf
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, laplacian u x ≤ 0)
    {x : E n} (hx : x ∈ closure Ω) :
    sInf (u '' (closure Ω \ Ω)) ≤ u x := by
  have h_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have h_bdd : BddBelow (u '' closure Ω) :=
    (h_comp.image_of_continuousOn h_cont).bddBelow
  calc sInf (u '' (closure Ω \ Ω))
      = sInf (u '' closure Ω) :=
        (elliptic_min_principle hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
          h_super).symm
    _ ≤ u x := csInf_le h_bdd ⟨x, hx, rfl⟩

/-! ## Strict superharmonicity, attained boundary minima, and a Liouville-type corollary -/

/-- **No interior minimum under strict superharmonicity**: if `v` is `C²` at every point of
`Ω` with `Δ v < 0` on `Ω`, then no point of `Ω` is a local minimum of `v`. -/
lemma elliptic_no_interior_min
    {n : ℕ} {Ω : Set (E n)} {v : E n → ℝ}
    (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hv_neg : ∀ x ∈ Ω, laplacian v x < 0) :
    ∀ x₀ ∈ Ω, ¬ IsLocalMin v x₀ := by
  intro x₀ hx₀ h_min
  refine elliptic_no_interior_max (v := fun x => -v x) (fun x hx => (hv_smooth x hx).neg)
    (fun x hx => ?_) x₀ hx₀ h_min.neg
  rw [laplacian_neg n v x]
  linarith [hv_neg x hx]

/-- The topological boundary `closure Ω \ Ω` of a bounded set is compact. -/
lemma isCompact_boundary
    {n : ℕ} {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompact (closure Ω \ Ω) :=
  hΩ_bdd.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff hΩ_open) sdiff_subset

/-- **The minimum of a superharmonic function is attained on the boundary**: there is a
boundary point `x₀ ∈ closure Ω \ Ω` with `u x₀ ≤ u y` for every `y ∈ closure Ω`. -/
theorem superharmonic_exists_boundary_min
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, laplacian u x ≤ 0) :
    ∃ x₀ ∈ closure Ω \ Ω, ∀ y ∈ closure Ω, u x₀ ≤ u y := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_boundary hΩ_open hΩ_bdd).exists_isMinOn
    (elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hΩ_ne) (h_cont.mono sdiff_subset)
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  have hinf : sInf (u '' (closure Ω \ Ω)) = u x₀ :=
    IsLeast.csInf_eq ⟨⟨x₀, hx₀, rfl⟩, fun _ ⟨z, hz, hz'⟩ => hz' ▸ hmin hz⟩
  rw [← hinf]
  exact superharmonic_ge_boundary_inf hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_super hy

/-- **The maximum of a subharmonic function is attained on the boundary**. -/
theorem subharmonic_exists_boundary_max
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ laplacian u x) :
    ∃ x₀ ∈ closure Ω \ Ω, ∀ y ∈ closure Ω, u y ≤ u x₀ := by
  obtain ⟨x₀, hx₀, h⟩ := superharmonic_exists_boundary_min hn hΩ_open hΩ_bdd hΩ_ne
    (u := fun x => -u x) h_cont.neg (fun x hx => (h_smooth x hx).neg)
    (fun x hx => by rw [laplacian_neg n u x]; linarith [h_sub x hx])
  exact ⟨x₀, hx₀, fun y hy => by linarith [h y hy]⟩

/-- **Strict boundary lower bound for strictly superharmonic functions**: if `Δ u < 0` on `Ω`,
then at interior points `u` is strictly above the infimum of its boundary values. -/
theorem strict_superharmonic_gt_boundary_inf
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, laplacian u x < 0)
    {x : E n} (hx : x ∈ Ω) :
    sInf (u '' (closure Ω \ Ω)) < u x := by
  have h_super' : ∀ x ∈ Ω, laplacian u x ≤ 0 := fun x hx => (h_super x hx).le
  refine lt_of_le_of_ne (superharmonic_ge_boundary_inf hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
    h_super' (subset_closure hx)) fun heq => ?_
  have h_min : IsLocalMin u x := by
    filter_upwards [hΩ_open.mem_nhds hx] with y hy
    rw [← heq]
    exact superharmonic_ge_boundary_inf hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_super'
      (subset_closure hy)
  exact elliptic_no_interior_min h_smooth h_super x hx h_min

/-- **Boundary bound for harmonic functions**: if `|u| ≤ M` on the boundary of the bounded open
set `Ω` and `u` is harmonic in `Ω`, then `|u| ≤ M` on `closure Ω`. -/
theorem harmonic_abs_le_boundary
    {n : ℕ} (hn : 0 < n)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty)
    {u : E n → ℝ}
    (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_harm : ∀ x ∈ Ω, laplacian u x = 0)
    {M : ℝ} (hM : ∀ y ∈ closure Ω \ Ω, |u y| ≤ M)
    {x : E n} (hx : x ∈ closure Ω) : |u x| ≤ M := by
  have h_ne : (u '' (closure Ω \ Ω)).Nonempty :=
    (elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hΩ_ne).image u
  rw [abs_le]
  constructor
  · calc -M ≤ sInf (u '' (closure Ω \ Ω)) :=
          le_csInf h_ne fun _ ⟨y, hy, hy'⟩ => hy' ▸ (abs_le.mp (hM y hy)).1
      _ ≤ u x := superharmonic_ge_boundary_inf hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
          (fun x hx => (h_harm x hx).le) hx
  · calc u x ≤ sSup (u '' (closure Ω \ Ω)) :=
          subharmonic_le_boundary_sup hn hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
            (fun x hx => (h_harm x hx).ge) hx
      _ ≤ M := csSup_le h_ne fun _ ⟨y, hy, hy'⟩ => hy' ▸ (abs_le.mp (hM y hy)).2

/-- Unpacking `Tendsto u (cocompact ℝⁿ) (𝓝 0)`: for every `ε > 0` there is a radius `R` such
that `|u y| < ε` whenever `R < ‖y‖`. -/
lemma exists_radius_of_tendsto_cocompact
    {n : ℕ} {u : E n → ℝ} (h_decay : Tendsto u (cocompact (E n)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ y : E n, R < ‖y‖ → |u y| < ε := by
  have hev : {y : E n | |u y| < ε} ∈ cocompact (E n) := by
    have := Metric.tendsto_nhds.mp h_decay ε hε
    exact this.mono fun y hy => by simpa [Real.dist_eq] using hy
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R, fun y hy => hKc fun hyK => ?_⟩
  have := hR hyK
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- **Liouville-type theorem for decaying harmonic functions**: a `C²` function on `ℝⁿ`
(`n ≥ 1`) that is harmonic everywhere and tends to `0` at infinity vanishes identically.
Proof: apply the maximum and minimum principles on large balls `B_R(0)`, on whose boundary
`|u| < ε`. -/
theorem harmonic_eq_zero_of_tendsto_cocompact
    {n : ℕ} (hn : 0 < n) {u : E n → ℝ}
    (h_smooth : ∀ x, ContDiffAt ℝ 2 u x)
    (h_harm : ∀ x, laplacian u x = 0)
    (h_decay : Tendsto u (cocompact (E n)) (𝓝 0)) :
    ∀ x, u x = 0 := by
  intro x
  have key : ∀ ε : ℝ, 0 < ε → |u x| ≤ ε := by
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := exists_radius_of_tendsto_cocompact h_decay hε
    set R : ℝ := max R₀ ‖x‖ + 1 with hR
    have hRpos : 0 < R := by
      have : 0 ≤ ‖x‖ := norm_nonneg x
      have : ‖x‖ ≤ max R₀ ‖x‖ := le_max_right _ _
      linarith
    have hxR : x ∈ Metric.ball (0 : E n) R := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [le_max_right R₀ ‖x‖]
    have hbdry : ∀ y ∈ closure (Metric.ball (0 : E n) R) \ Metric.ball (0 : E n) R, |u y| ≤ ε := by
      intro y ⟨hy₁, hy₂⟩
      have h₁ : ‖y‖ ≤ R := by
        have := Metric.closure_ball_subset_closedBall hy₁
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have h₂ : ¬ ‖y‖ < R := by
        rwa [Metric.mem_ball, dist_zero_right] at hy₂
      have hyR : ‖y‖ = R := le_antisymm h₁ (not_lt.mp h₂)
      exact (hR₀ y (by rw [hyR]; linarith [le_max_left R₀ ‖x‖])).le
    exact harmonic_abs_le_boundary hn Metric.isOpen_ball Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hRpos)
      (fun y _ => (h_smooth y).continuousAt.continuousWithinAt)
      (fun y _ => h_smooth y) (fun y _ => h_harm y) hbdry (subset_closure hxR)
  by_contra h
  have hpos : 0 < |u x| := abs_pos.mpr h
  linarith [key (|u x| / 2) (by positivity)]

/-! ## Equations with drift and a positive zeroth-order coefficient -/

/-- **No positive interior maximum** for `Δu − a u + ⟪b, ∇u⟫ = 0` with `a > 0`: at an interior
maximum point `x₀` of `u` over the open set `Ω`, `∇u(x₀) = 0` and `Δu(x₀) ≤ 0`, so the equation
gives `0 = Δu − a u ≤ −a u(x₀) < 0` if `u(x₀) > 0`. -/
theorem not_isMaxOn_of_drift_pos {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → ℝ}
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) {a : ℝ} (ha : 0 < a) {b : E n}
    (heq : ∀ x ∈ Ω, laplacian u x - a * u x + ⟪b, gradient u x⟫_ℝ = 0)
    {x₀ : E n} (hx₀ : x₀ ∈ Ω) (hpos : 0 < u x₀) : ¬ IsMaxOn u Ω x₀ := by
  intro hmax
  have hloc : IsLocalMax u x₀ := hmax.isLocalMax (hΩ.mem_nhds hx₀)
  have hlap := local_max_implies_laplacian_nonpos n (hu x₀ hx₀) hloc
  have hgrad : gradient u x₀ = 0 := by
    simp [gradient, hloc.fderiv_eq_zero]
  have h := heq x₀ hx₀
  rw [hgrad, inner_zero_right] at h
  nlinarith

/-- **No negative interior minimum** for `Δu − a u + ⟪b, ∇u⟫ = 0` with `a > 0`. -/
theorem not_isMinOn_of_drift_neg {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → ℝ}
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) {a : ℝ} (ha : 0 < a) {b : E n}
    (heq : ∀ x ∈ Ω, laplacian u x - a * u x + ⟪b, gradient u x⟫_ℝ = 0)
    {x₀ : E n} (hx₀ : x₀ ∈ Ω) (hneg : u x₀ < 0) : ¬ IsMinOn u Ω x₀ := by
  intro hmin
  have hloc : IsLocalMin u x₀ := hmin.isLocalMin (hΩ.mem_nhds hx₀)
  have hlap : 0 ≤ laplacian u x₀ := by
    have h := local_max_implies_laplacian_nonpos n (hu x₀ hx₀).neg hloc.neg
    rw [laplacian_neg n u x₀] at h
    linarith
  have hgrad : gradient u x₀ = 0 := by
    simp [gradient, hloc.fderiv_eq_zero]
  have h := heq x₀ hx₀
  rw [hgrad, inner_zero_right] at h
  nlinarith

/-! ## Quadratic barriers and the a priori sup bound for the Poisson problem -/

/-- Laplacian of the quadratic barrier `a + ε‖x‖²`: `Δ(a + ε‖x‖²) = 2nε`. -/
theorem laplacian_const_add_norm_sq_smul {n : ℕ} (a ε : ℝ) (x : E n) :
    laplacian (fun y : E n => a + ε * ‖y‖ ^ 2) x = 2 * (n : ℝ) * ε := by
  have hconst : laplacian (fun _ : E n => a) x = 0 := by
    unfold Heat.laplacian Heat.div_field
    have : gradient (fun _ : E n => a) = fun _ => (0 : E n) := by
      funext y; exact gradient_fun_const y a
    rw [this, fderiv_fun_const]
    simp
  rw [laplacian_add n (fun _ => a) (fun y => ε * ‖y‖ ^ 2) x contDiffAt_const
    (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)), hconst,
    laplacian_norm_sq_smul, zero_add]

/-- **One-sided barrier bound.** If `Δv ≥ −M` on the bounded open set `Ω ⊆ B(0,R)` (`M ≥ 0`),
`v` is continuous on `closure Ω`, and `v ≤ G` on `∂Ω`, then `v ≤ G + R²/(2n) · M` on `closure Ω`.
Proof: `w = v + (M/2n)‖x‖²` is subharmonic, so `w ≤ sup_∂Ω w ≤ G + (M/2n) R²`. -/
theorem le_boundary_add_source_of_laplacian_ge
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {R : ℝ} (hR : Ω ⊆ Metric.ball 0 R)
    {v : E n → ℝ} (h_cont : ContinuousOn v (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    {G M : ℝ} (hM0 : 0 ≤ M) (h_lap : ∀ x ∈ Ω, -M ≤ laplacian v x)
    (h_bd : ∀ y ∈ closure Ω \ Ω, v y ≤ G) {x : E n} (hx : x ∈ closure Ω) :
    v x ≤ G + R ^ 2 / (2 * n) * M := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ε : ℝ := M / (2 * n) with hε
  have hε0 : 0 ≤ ε := div_nonneg hM0 (by positivity)
  have hεlap : 2 * (n : ℝ) * ε = M := by rw [hε]; field_simp
  have hcl : closure Ω ⊆ Metric.closedBall 0 R :=
    (closure_mono hR).trans Metric.closure_ball_subset_closedBall
  have hnorm : ∀ y ∈ closure Ω, ‖y‖ ^ 2 ≤ R ^ 2 := fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hcl hy)) 2
  have hc_norm : ∀ y : E n, ContDiffAt ℝ 2 (fun x' : E n ↦ ε * ‖x'‖ ^ 2) y := fun _ =>
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have hcont_norm : Continuous (fun x' : E n ↦ ε * ‖x'‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  set w := fun y : E n => v y + ε * ‖y‖ ^ 2 with hw
  have hw_cont : ContinuousOn w (closure Ω) := h_cont.add hcont_norm.continuousOn
  have hw_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x := fun x hx => (h_smooth x hx).add (hc_norm x)
  have hw_sub : ∀ x ∈ Ω, 0 ≤ laplacian w x := by
    intro x hx
    rw [hw, laplacian_add n _ _ x (h_smooth x hx) (hc_norm x), laplacian_norm_sq_smul, hεlap]
    linarith [h_lap x hx]
  have h1 := subharmonic_le_boundary_sup hn hΩ_open hΩ_bdd hΩ_ne hw_cont hw_smooth hw_sub hx
  have h_ne : (w '' (closure Ω \ Ω)).Nonempty :=
    (elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hΩ_ne).image w
  have h2 : sSup (w '' (closure Ω \ Ω)) ≤ G + R ^ 2 / (2 * n) * M := by
    refine csSup_le h_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    have h3 : ε * ‖y‖ ^ 2 ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (hnorm y hy.1) hε0
    have h4 : ε * R ^ 2 = R ^ 2 / (2 * n) * M := by rw [hε]; ring
    simp only [hw]
    linarith [h_bd y hy]
  have h5 : v x ≤ w x := by
    simp only [hw]
    nlinarith [mul_nonneg hε0 (sq_nonneg ‖x‖)]
  linarith

/-- **A priori sup bound for the Poisson–Dirichlet problem** (quadratic barrier). Let `Ω ⊆ B(0,R)`
be open, bounded and nonempty, `u ∈ C²(Ω) ∩ C(closure Ω)` with `−Δu = f` in `Ω`, `|u| ≤ G` on
`∂Ω` and `|f| ≤ M` on `Ω`. Then `|u| ≤ G + R²/(2n) · M` on `closure Ω`. -/
theorem poisson_abs_le_boundary_add_source
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {R : ℝ} (hR : Ω ⊆ Metric.ball 0 R)
    {u f : E n → ℝ} (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hpde : ∀ x ∈ Ω, -laplacian u x = f x)
    {G M : ℝ} (hG : ∀ y ∈ closure Ω \ Ω, |u y| ≤ G) (hM : ∀ x ∈ Ω, |f x| ≤ M)
    {x : E n} (hx : x ∈ closure Ω) : |u x| ≤ G + R ^ 2 / (2 * n) * M := by
  obtain ⟨z, hz⟩ := hΩ_ne
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z hz)
  rw [abs_le]
  constructor
  · have := le_boundary_add_source_of_laplacian_ge hn hΩ_open hΩ_bdd ⟨z, hz⟩ hR
      (v := fun y => -u y) (G := G) h_cont.neg (fun x hx => (h_smooth x hx).neg) hM0
      (fun x hx => by
        rw [laplacian_neg n u x]
        linarith [hpde x hx, (abs_le.mp (hM x hx)).1])
      (fun y hy => by linarith [(abs_le.mp (hG y hy)).1]) hx
    linarith
  · exact le_boundary_add_source_of_laplacian_ge hn hΩ_open hΩ_bdd ⟨z, hz⟩ hR h_cont h_smooth hM0
      (fun x hx => by linarith [hpde x hx, (abs_le.mp (hM x hx)).2])
      (fun y hy => (abs_le.mp (hG y hy)).2) hx

/-- **Sign comparison for subharmonic functions**: `Δu ≥ 0` in `Ω` and `u ≤ 0` on `∂Ω` force
`u ≤ 0` on `closure Ω` (no nonemptiness hypothesis needed). -/
theorem subharmonic_nonpos_of_boundary_nonpos
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E n → ℝ} (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (h_sub : ∀ x ∈ Ω, 0 ≤ laplacian u x)
    (h_bc : ∀ x ∈ closure Ω \ Ω, u x ≤ 0) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  intro x hx
  by_cases hne : Ω.Nonempty
  · calc u x ≤ sSup (u '' (closure Ω \ Ω)) :=
          subharmonic_le_boundary_sup hn hΩ_open hΩ_bdd hne h_cont h_smooth h_sub hx
      _ ≤ 0 := csSup_le ((elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hne).image _)
          (by rintro _ ⟨y, hy, rfl⟩; exact h_bc y hy)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx
    exact hx.elim

/-- **Sign comparison for superharmonic functions**: `Δu ≤ 0` in `Ω` and `u ≥ 0` on `∂Ω` force
`u ≥ 0` on `closure Ω`. -/
theorem superharmonic_nonneg_of_boundary_nonneg
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E n → ℝ} (h_cont : ContinuousOn u (closure Ω))
    (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (h_super : ∀ x ∈ Ω, laplacian u x ≤ 0)
    (h_bc : ∀ x ∈ closure Ω \ Ω, 0 ≤ u x) : ∀ x ∈ closure Ω, 0 ≤ u x := by
  intro x hx
  by_cases hne : Ω.Nonempty
  · calc (0 : ℝ) ≤ sInf (u '' (closure Ω \ Ω)) :=
          le_csInf ((elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hne).image _)
            (by rintro _ ⟨y, hy, rfl⟩; exact h_bc y hy)
      _ ≤ u x := superharmonic_ge_boundary_inf hn hΩ_open hΩ_bdd hne h_cont h_smooth h_super hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx
    exact hx.elim

/-! ## Equations with variable drift and a negative zeroth-order coefficient -/

/-- **No positive interior maximum** for `Δu + ⟪b(x), ∇u⟫ + c(x) u = 0` at a point where
`c(x₀) < 0`: at an interior maximum `∇u(x₀) = 0` and `Δu(x₀) ≤ 0`, so `0 = Δu + c u ≤ c(x₀) u(x₀) < 0`
if `u(x₀) > 0`. -/
theorem not_isMaxOn_of_variable_drift_neg_coeff {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {u : E n → ℝ} (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) {b : E n → E n} {c : E n → ℝ}
    (heq : ∀ x ∈ Ω, laplacian u x + ⟪b x, gradient u x⟫_ℝ + c x * u x = 0)
    {x₀ : E n} (hx₀ : x₀ ∈ Ω) (hc : c x₀ < 0) (hpos : 0 < u x₀) : ¬ IsMaxOn u Ω x₀ := by
  intro hmax
  have hloc : IsLocalMax u x₀ := hmax.isLocalMax (hΩ.mem_nhds hx₀)
  have hlap := local_max_implies_laplacian_nonpos n (hu x₀ hx₀) hloc
  have hgrad : gradient u x₀ = 0 := by simp [gradient, hloc.fderiv_eq_zero]
  have h := heq x₀ hx₀
  rw [hgrad, inner_zero_right] at h
  have := mul_neg_of_neg_of_pos hc hpos
  linarith

/-- **Uniqueness for `Δu + ⟪b(x), ∇u⟫ + c(x) u = 0` with `c < 0`**: a solution `u ∈ C²(Ω) ∩ C(Ω̄)` on a
bounded open set with `u = 0` on `∂Ω` vanishes identically (no boundedness of `b` is needed). -/
theorem eq_zero_of_variable_drift_neg_coeff {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : E n → ℝ} (hcont : ContinuousOn u (closure Ω))
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) {b : E n → E n} {c : E n → ℝ} (hc : ∀ x ∈ Ω, c x < 0)
    (heq : ∀ x ∈ Ω, laplacian u x + ⟪b x, gradient u x⟫_ℝ + c x * u x = 0)
    (hbc : ∀ x ∈ closure Ω \ Ω, u x = 0) : ∀ x ∈ closure Ω, u x = 0 := by
  -- Step 1: show u x ≤ 0 on closure Ω
  have h_le : ∀ x ∈ closure Ω, u x ≤ 0 := by
    intro x hx
    have hK : IsCompact (closure Ω) := hb.isCompact_closure
    by_cases hne : (closure Ω).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hcont
      by_cases hpos : 0 < u x₀
      · have hx₀_int : x₀ ∈ Ω := by
          by_contra h
          have : x₀ ∈ closure Ω \ Ω := ⟨hx₀, h⟩
          linarith [hbc x₀ this]
        have hmax_Ω : IsMaxOn u Ω x₀ :=
          hmax.filter_mono (Filter.principal_mono.mpr subset_closure)
        exact absurd hmax_Ω
          (not_isMaxOn_of_variable_drift_neg_coeff hΩ hu heq hx₀_int (hc x₀ hx₀_int) hpos)
      · push_neg at hpos
        exact (hmax hx).trans hpos
    · rw [Set.not_nonempty_iff_eq_empty.mp hne] at hx; exact hx.elim
  -- Step 2: show 0 ≤ u x on closure Ω (same argument applied to -u)
  have h_ge : ∀ x ∈ closure Ω, 0 ≤ u x := by
    intro x hx
    have hK : IsCompact (closure Ω) := hb.isCompact_closure
    by_cases hne : (closure Ω).Nonempty
    · -- -u satisfies the same equation
      have hgrad_neg : ∀ y, gradient (fun z => -u z) y = -gradient u y := by
        intro y; unfold gradient; rw [fderiv_fun_neg, map_neg]
      have heq_neg : ∀ x ∈ Ω,
          laplacian (fun y => -u y) x + ⟪b x, gradient (fun y => -u y) x⟫_ℝ +
            c x * (-(u x)) = 0 := by
        intro x hx
        rw [laplacian_neg n u x, hgrad_neg, inner_neg_right, mul_neg]
        linarith [heq x hx]
      -- max of -u on closure Ω
      obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hcont.neg
      by_cases hpos : 0 < (-u) x₀
      · have hx₀_int : x₀ ∈ Ω := by
          by_contra h
          have hmem : x₀ ∈ closure Ω \ Ω := ⟨hx₀, h⟩
          simp [hbc x₀ hmem] at hpos
        have hmax_Ω : IsMaxOn (fun y => -u y) Ω x₀ :=
          hmax.filter_mono (Filter.principal_mono.mpr subset_closure)
        exact absurd hmax_Ω
          (not_isMaxOn_of_variable_drift_neg_coeff hΩ (fun x hx => (hu x hx).neg)
            heq_neg hx₀_int (hc x₀ hx₀_int) hpos)
      · push_neg at hpos
        have h1 : (-u) x ≤ (-u) x₀ := hmax hx
        change -(u x₀) ≤ 0 at hpos
        change -(u x) ≤ -(u x₀) at h1
        linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne] at hx; exact hx.elim
  -- Step 3: combine
  intro x hx
  exact le_antisymm (h_le x hx) (h_ge x hx)

/-! ## Barrier bounds for `−Δu = f` with a general ball or a strip -/

/-- Laplacian translation invariance: `Δ(g(· − c)) x = Δg(x − c)`. -/
private lemma laplacian_comp_sub {n : ℕ} (g : E n → ℝ) (c x : E n) :
    laplacian (fun y => g (y - c)) x = laplacian g (x - c) := by
  simp only [laplacian, div_field]
  have h_grad : gradient (fun z : E n => g (z - c)) = fun y => gradient g (y - c) :=
    funext fun y => by simp only [gradient]; rw [fderiv_comp_sub c]
  rw [h_grad, fderiv_comp_sub c]

/-- Laplacian of `ε‖· − c‖² = 2nε`. -/
private lemma laplacian_norm_sq_sub_smul {n : ℕ} {ε : ℝ} (c : E n) (x : E n) :
    laplacian (fun y : E n => ε * ‖y - c‖ ^ 2) x = 2 * (n : ℝ) * ε :=
  (laplacian_comp_sub (fun z : E n => ε * ‖z‖ ^ 2) c x).trans (laplacian_norm_sq_smul n (x - c))

/-- One-sided barrier bound for a ball centred at `x₀`. -/
private theorem le_boundary_add_source_of_laplacian_ge_ball
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {x₀ : E n} {R : ℝ} (hR : Ω ⊆ Metric.ball x₀ R)
    {v : E n → ℝ} (h_cont : ContinuousOn v (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    {G M : ℝ} (hM0 : 0 ≤ M) (h_lap : ∀ x ∈ Ω, -M ≤ laplacian v x)
    (h_bd : ∀ y ∈ closure Ω \ Ω, v y ≤ G) {x : E n} (hx : x ∈ closure Ω) :
    v x ≤ G + R ^ 2 / (2 * n) * M := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ε : ℝ := M / (2 * n) with hε
  have hε0 : 0 ≤ ε := div_nonneg hM0 (by positivity)
  have hεlap : 2 * (n : ℝ) * ε = M := by rw [hε]; field_simp
  have hcl : closure Ω ⊆ Metric.closedBall x₀ R :=
    (closure_mono hR).trans Metric.closure_ball_subset_closedBall
  have hnorm : ∀ y ∈ closure Ω, ‖y - x₀‖ ^ 2 ≤ R ^ 2 := fun y hy => by
    have h1 := Metric.mem_closedBall.mp (hcl hy); rw [dist_eq_norm] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hc_norm : ∀ y : E n, ContDiffAt ℝ 2 (fun x' : E n ↦ ε * ‖x' - x₀‖ ^ 2) y := fun _ =>
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hcont_norm : Continuous (fun x' : E n ↦ ε * ‖x' - x₀‖ ^ 2) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  set w := fun y : E n => v y + ε * ‖y - x₀‖ ^ 2 with hw
  have hw_cont : ContinuousOn w (closure Ω) := h_cont.add hcont_norm.continuousOn
  have hw_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x := fun x hx => (h_smooth x hx).add (hc_norm x)
  have hw_sub : ∀ x ∈ Ω, 0 ≤ laplacian w x := by
    intro x hx
    rw [hw, laplacian_add n _ _ x (h_smooth x hx) (hc_norm x), laplacian_norm_sq_sub_smul, hεlap]
    linarith [h_lap x hx]
  have h1 := subharmonic_le_boundary_sup hn hΩ_open hΩ_bdd hΩ_ne hw_cont hw_smooth hw_sub hx
  have h_ne : (w '' (closure Ω \ Ω)).Nonempty :=
    (elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hΩ_ne).image w
  have h2 : sSup (w '' (closure Ω \ Ω)) ≤ G + R ^ 2 / (2 * n) * M := by
    refine csSup_le h_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    have h3 : ε * ‖y - x₀‖ ^ 2 ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (hnorm y hy.1) hε0
    simp only [hw]; linarith [h_bd y hy, show ε * R ^ 2 = R ^ 2 / (2 * n) * M by rw [hε]; ring]
  have h5 : v x ≤ w x := by simp only [hw]; nlinarith [mul_nonneg hε0 (sq_nonneg ‖x - x₀‖)]
  linarith

/-- **Ball barrier with arbitrary centre**: if `Ω ⊆ B(x₀, R)`, `−Δu = f` in `Ω`, `|u| ≤ G` on `∂Ω`
and `|f| ≤ M` in `Ω`, then `|u| ≤ G + R²M/(2n)` on `Ω̄`. -/
theorem poisson_abs_le_boundary_add_source_of_ball
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {x₀ : E n} {R : ℝ} (hR : Ω ⊆ Metric.ball x₀ R)
    {u f : E n → ℝ} (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hpde : ∀ x ∈ Ω, -laplacian u x = f x)
    {G M : ℝ} (hG : ∀ y ∈ closure Ω \ Ω, |u y| ≤ G) (hM : ∀ x ∈ Ω, |f x| ≤ M)
    {x : E n} (hx : x ∈ closure Ω) : |u x| ≤ G + R ^ 2 / (2 * n) * M := by
  obtain ⟨z, hz⟩ := hΩ_ne
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM z hz)
  rw [abs_le]; constructor
  · have h_neg : (fun y : E n => -u y) x ≤ G + R ^ 2 / (2 * ↑n) * M :=
      le_boundary_add_source_of_laplacian_ge_ball hn hΩ_open hΩ_bdd ⟨z, hz⟩ hR
        (h_cont.neg) (fun x hx => (h_smooth x hx).neg) hM0
        (fun x hx => by
          show -M ≤ laplacian (fun y => -u y) x
          rw [laplacian_neg n u x]; linarith [hpde x hx, (abs_le.mp (hM x hx)).1])
        (fun y hy => by show -u y ≤ G; linarith [(abs_le.mp (hG y hy)).1]) hx
    linarith
  · exact le_boundary_add_source_of_laplacian_ge_ball hn hΩ_open hΩ_bdd ⟨z, hz⟩ hR h_cont h_smooth hM0
      (fun x hx => by linarith [hpde x hx, (abs_le.mp (hM x hx)).2])
      (fun y hy => (abs_le.mp (hG y hy)).2) hx

/-- Laplacian of `y₁(δ − y₁)` is `−2` (for the strip barrier). -/
private lemma laplacian_coord_barrier {n : ℕ} (hn : 0 < n) (δ : ℝ) (x : E n) :
    laplacian (fun y : E n => y ⟨0, hn⟩ * (δ - y ⟨0, hn⟩)) x = -2 := by
  set i₀ : Fin n := ⟨0, hn⟩
  have h1 : ContDiff ℝ 2 (fun y : E n => y i₀) := by fun_prop
  have hsm : ContDiffAt ℝ 2 (fun y : E n => y i₀ * (δ - y i₀)) x :=
    h1.contDiffAt.mul (contDiffAt_const.sub h1.contDiffAt)
  rw [laplacian_eq_sum_deriv n hsm]
  have hcomp : ∀ i : Fin n, ∀ s : ℝ,
    (x + s • (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ))) i₀ =
    x i₀ + s * if i = i₀ then 1 else 0 := fun i s => by simp [eq_comm]
  simp_rw [show ∀ i s, (x + s • (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ))) i₀ *
    (δ - (x + s • (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ))) i₀) =
    (x i₀ + s * if i = i₀ then 1 else 0) * (δ - (x i₀ + s * if i = i₀ then 1 else 0))
    from fun i s => by rw [hcomp]]
  have h_term : ∀ i : Fin n,
    deriv (fun t => deriv (fun s => (x i₀ + s * if i = i₀ then 1 else 0) *
      (δ - (x i₀ + s * if i = i₀ then 1 else 0))) t) 0 =
    if i = i₀ then -2 else 0 := by
    intro i; by_cases hi : i = i₀
    · subst hi; simp only [ite_true, mul_one]; set a := x i₀
      rw [show (fun s : ℝ => (a + s) * (δ - (a + s))) =
          (fun s => -s ^ 2 + (δ - 2 * a) * s + a * (δ - a)) from by ext s; ring,
        show (fun t => deriv (fun s => -s ^ 2 + (δ - 2 * a) * s + a * (δ - a)) t) =
          (fun t => -2 * t + (δ - 2 * a)) from by ext t; simp [mul_comm]]
      simp [mul_comm]
    · simp only [hi, ite_false, mul_zero, add_zero]; simp [deriv_const]
  simp_rw [h_term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `Δ(c · f) = c · Δf` for functions on `E n`. -/
private lemma laplacian_const_mul_n {n : ℕ} (c : ℝ) (f : E n → ℝ) (x : E n)
    (hf : ContDiffAt ℝ 2 f x) :
    laplacian (fun y => c * f y) x = c * laplacian f x := by
  unfold laplacian div_field
  have hgrad : (fun y => gradient (fun z => c * f z) y) =ᶠ[𝓝 x]
               (fun y => c • gradient f y) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact gradient_const_mul_scalar n (hy.differentiableAt (by norm_num))
  rw [hgrad.fderiv_eq]
  erw [fderiv_const_smul (differentiableAt_gradient_of_contDiffAt n f x hf) c]
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]

/-- **Strip barrier**: if `Ω ⊆ {0 < x₁ < δ}`, `−Δu = f` in `Ω`, `|u| ≤ G` on `∂Ω` and `|f| ≤ M` in
`Ω`, then `|u| ≤ G + δ²M/8` on `Ω̄` (barrier `x₁(δ − x₁)/2`, whose Laplacian is `−1`). -/
theorem poisson_abs_le_boundary_add_source_of_strip
    {n : ℕ} (hn : 0 < n) {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {δ : ℝ} (hstrip : ∀ x ∈ Ω, 0 < x ⟨0, hn⟩ ∧ x ⟨0, hn⟩ < δ)
    {u f : E n → ℝ} (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hpde : ∀ x ∈ Ω, -laplacian u x = f x)
    {G M : ℝ} (hG : ∀ y ∈ closure Ω \ Ω, |u y| ≤ G) (hM : ∀ x ∈ Ω, |f x| ≤ M)
    {x : E n} (hx : x ∈ closure Ω) : |u x| ≤ G + δ ^ 2 / 8 * M := by
  obtain ⟨z, hz⟩ := hΩ_ne
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM z hz)
  set i₀ : Fin n := ⟨0, hn⟩
  have h_coord_cont : Continuous (fun z : E n => z i₀) := by fun_prop
  have hstrip_lo : ∀ y ∈ closure Ω, 0 ≤ y i₀ :=
    closure_minimal (fun z hz => le_of_lt (hstrip z hz).1)
      (isClosed_le continuous_const h_coord_cont)
  have hstrip_hi : ∀ y ∈ closure Ω, y i₀ ≤ δ :=
    closure_minimal (fun z hz => le_of_lt (hstrip z hz).2)
      (isClosed_le h_coord_cont continuous_const)
  have h1 : ContDiff ℝ 2 (fun y : E n => y i₀) := by fun_prop
  have hbar_sm : ∀ y : E n, ContDiffAt ℝ 2 (fun z : E n => z i₀ * (δ - z i₀)) y := fun _ =>
    h1.contDiffAt.mul (contDiffAt_const.sub h1.contDiffAt)
  set φ : E n → ℝ := fun y => M / 2 * (y i₀ * (δ - y i₀))
  have hφ_smooth : ∀ y : E n, ContDiffAt ℝ 2 φ y := fun y => contDiffAt_const.mul (hbar_sm y)
  have hφ_cont : Continuous φ := continuous_const.mul (h_coord_cont.mul (continuous_const.sub h_coord_cont))
  have hφ_lap : ∀ y : E n, laplacian φ y = -M := by
    intro y; show laplacian (fun z => M / 2 * (z i₀ * (δ - z i₀))) y = -M
    rw [laplacian_const_mul_n, laplacian_coord_barrier hn]; ring
    exact hbar_sm y
  have hφ_nonneg : ∀ y ∈ closure Ω, 0 ≤ φ y := by
    intro y hy; show 0 ≤ M / 2 * (y i₀ * (δ - y i₀))
    exact mul_nonneg (div_nonneg hM0 (by norm_num))
      (mul_nonneg (hstrip_lo y hy) (by linarith [hstrip_hi y hy]))
  have hφ_bound : ∀ y ∈ closure Ω, φ y ≤ δ ^ 2 / 8 * M := by
    intro y hy; show M / 2 * (y i₀ * (δ - y i₀)) ≤ δ ^ 2 / 8 * M
    have ham_gm : y i₀ * (δ - y i₀) ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg (2 * y i₀ - δ)]
    nlinarith [div_nonneg hM0 (show (0:ℝ) ≤ 2 by norm_num)]
  -- Upper bound via subharmonic w = u − φ
  have h_upper : u x ≤ G + δ ^ 2 / 8 * M := by
    by_cases hne : Ω.Nonempty
    · set w := fun y => u y - φ y
      have hw_cont : ContinuousOn w (closure Ω) := h_cont.sub hφ_cont.continuousOn
      have hw_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x := fun x hx =>
        (h_smooth x hx).sub (hφ_smooth x)
      have hw_sub : ∀ x ∈ Ω, 0 ≤ laplacian w x := by
        intro x hx
        show 0 ≤ laplacian (fun y => u y - φ y) x
        rw [show (fun y : E n => u y - φ y) = (fun y => u y + (-1) * φ y) from by ext; ring]
        rw [laplacian_add n u (fun y => (-1) * φ y) x (h_smooth x hx)
            (contDiffAt_const.mul (hφ_smooth x))]
        rw [laplacian_const_mul_n (-1) φ x (hφ_smooth x), hφ_lap]
        linarith [hpde x hx, (abs_le.mp (hM x hx)).2]
      have hw_bound := subharmonic_le_boundary_sup hn hΩ_open hΩ_bdd hne hw_cont hw_smooth hw_sub hx
      have h_ne_bd : (w '' (closure Ω \ Ω)).Nonempty :=
        (elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hne).image w
      have h_sup : sSup (w '' (closure Ω \ Ω)) ≤ G := by
        refine csSup_le h_ne_bd ?_
        rintro _ ⟨y, hy, rfl⟩
        show u y - φ y ≤ G
        linarith [(abs_le.mp (hG y hy)).2, hφ_nonneg y hy.1]
      have : u x - φ x ≤ G := le_trans hw_bound h_sup
      linarith [hφ_bound x hx]
    · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx; exact hx.elim
  -- Lower bound via subharmonic w = −u − φ
  have h_lower : -(G + δ ^ 2 / 8 * M) ≤ u x := by
    by_cases hne : Ω.Nonempty
    · set w := fun y => -u y - φ y
      have hw_cont : ContinuousOn w (closure Ω) := h_cont.neg.sub hφ_cont.continuousOn
      have hw_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x := fun x hx =>
        (h_smooth x hx).neg.sub (hφ_smooth x)
      have hw_sub : ∀ x ∈ Ω, 0 ≤ laplacian w x := by
        intro x hx
        show 0 ≤ laplacian (fun y => -u y - φ y) x
        rw [show (fun y : E n => -u y - φ y) = (fun y => (-1) * u y + (-1) * φ y) from by ext; ring]
        rw [laplacian_add n (fun y => (-1) * u y) (fun y => (-1) * φ y) x
            (contDiffAt_const.mul (h_smooth x hx)) (contDiffAt_const.mul (hφ_smooth x))]
        rw [laplacian_const_mul_n (-1) u x (h_smooth x hx),
            laplacian_const_mul_n (-1) φ x (hφ_smooth x), hφ_lap]
        linarith [hpde x hx, (abs_le.mp (hM x hx)).1]
      have hw_bound := subharmonic_le_boundary_sup hn hΩ_open hΩ_bdd hne hw_cont hw_smooth hw_sub hx
      have h_ne_bd : (w '' (closure Ω \ Ω)).Nonempty :=
        (elliptic_boundary_nonempty hn hΩ_open hΩ_bdd hne).image w
      have h_sup : sSup (w '' (closure Ω \ Ω)) ≤ G := by
        refine csSup_le h_ne_bd ?_
        rintro _ ⟨y, hy, rfl⟩
        show -u y - φ y ≤ G
        linarith [(abs_le.mp (hG y hy)).1, hφ_nonneg y hy.1]
      have : -u x - φ x ≤ G := le_trans hw_bound h_sup
      linarith [hφ_bound x hx]
    · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx; exact hx.elim
  rw [abs_le]; exact ⟨h_lower, h_upper⟩

/-- **Laplacian translation invariance**: `Δ(g(· − c))(x) = (Δg)(x − c)`. -/
theorem laplacian_translate {n : ℕ} (g : E n → ℝ) (c x : E n) :
    laplacian (fun y => g (y - c)) x = laplacian g (x - c) :=
  laplacian_comp_sub g c x

/-- **Laplacian of shifted norm-squared**: `Δ(ε‖· − c‖²)(x) = 2nε`. -/
theorem laplacian_norm_sq_translate {n : ℕ} {ε : ℝ} (c : E n) (x : E n) :
    laplacian (fun y : E n => ε * ‖y - c‖ ^ 2) x = 2 * (n : ℝ) * ε :=
  laplacian_norm_sq_sub_smul c x

end Laplace
