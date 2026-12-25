import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weak Maximum Principle for Mathlib's Laplacian on a Finite-Dimensional Inner Product Space

The weak maximum/minimum principles for sub/superharmonic functions on a bounded open set
`Ω` of an arbitrary finite-dimensional real inner product space `E`, stated for Mathlib's
Laplacian `Δ` (`InnerProductSpace.instLaplacian`).  This is the coordinate-free version of
`PDE/Basics/Laplace/LaplaceMaximumPrincipleND.lean` (which is stated on
`EuclideanSpace ℝ (Fin n)` with the project's trace Laplacian `Heat.laplacian`), and it is
what the `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` divergence-theorem domains use
(their Laplacian agrees with `Δ` by `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`).

Main results:
* `Laplace.laplacian_nonpos_of_isLocalMax` — `Δu(x₀) ≤ 0` at an interior local maximum;
* `Laplace.laplacian_norm_sq` — `Δ(‖x‖²) = 2 · dim E`;
* `Laplace.exists_boundary_max_of_laplacian_nonneg` / `exists_boundary_min_of_laplacian_nonpos` —
  the maximum (minimum) of a sub(super)harmonic `u ∈ C²(Ω) ∩ C(Ω̄)` over `Ω̄` is attained on
  `∂Ω = closure Ω \ Ω`;
* `Laplace.le_boundary_sup_of_laplacian_nonneg`, `Laplace.boundary_inf_le_of_laplacian_nonpos`
  — the pointwise bounds by the boundary values.
-/

open InnerProductSpace Filter Set
open scoped Topology RealInnerProductSpace Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Second-order conditions at an interior maximum -/

/-- At a local maximum of a real function on `ℝ` (continuous at the point), the second
derivative `deriv (deriv g)` is nonpositive. -/
lemma deriv_deriv_nonpos_of_isLocalMax_zero {g : ℝ → ℝ} (hg : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra h
  push Not at h
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos h hg.deriv_eq_zero hc
  have heq : g =ᶠ[nhds (0 : ℝ)] fun _ => g 0 :=
    hg.mp (hmin.mono fun s h1 h2 => le_antisymm h2 h1)
  have hz : deriv (deriv g) 0 = 0 := by
    have h1 : deriv g =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      simpa using heq.deriv
    simpa using h1.deriv_eq
  linarith

omit [FiniteDimensional ℝ E] in
/-- **Second-order condition**: at an interior local maximum of a `C²` function on an inner
product space, the second derivative along any direction `ξ` is nonpositive. -/
lemma iteratedFDeriv_two_nonpos_of_isLocalMax {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsLocalMax u x₀) (ξ : E) :
    iteratedFDeriv ℝ 2 u x₀ ![ξ, ξ] ≤ 0 := by
  set ℓ : ℝ → E := fun s => x₀ + s • ξ with hℓdef
  have hℓ0 : ℓ 0 = x₀ := by simp [hℓdef]
  have hℓd : ∀ s : ℝ, HasDerivAt ℓ ξ s := fun s => by
    simpa [hℓdef] using ((hasDerivAt_id s).smul_const ξ).const_add x₀
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have htends : Tendsto ℓ (nhds 0) (nhds x₀) := by
    rw [← hℓ0]; exact hℓc.continuousAt
  set g : ℝ → ℝ := fun s => u (ℓ s) with hgdef
  have hg_max : IsLocalMax g 0 := by
    have h1 := htends.eventually hmax
    exact h1.mono fun s hs => by simpa [hgdef, hℓ0] using hs
  have hgc : ContinuousAt g 0 :=
    (hℓ0 ▸ hu.continuousAt : ContinuousAt u (ℓ 0)).comp hℓc.continuousAt
  have hev : ∀ᶠ y in nhds x₀, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hderiv_g : deriv g =ᶠ[nhds (0 : ℝ)] fun s => fderiv ℝ u (ℓ s) ξ := by
    filter_upwards [htends.eventually hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hℓd s)).deriv
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) x₀ := hu.fderiv_right (by norm_num)
  have hF : HasDerivAt (fun s => fderiv ℝ u (ℓ s)) (fderiv ℝ (fderiv ℝ u) x₀ ξ) 0 := by
    have h2 := (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hℓ0] at h2
    have h3 := h2.comp_hasDerivAt 0 (hℓd 0)
    exact hℓ0 ▸ h3
  have hFξ : HasDerivAt (fun s => fderiv ℝ u (ℓ s) ξ) (fderiv ℝ (fderiv ℝ u) x₀ ξ ξ) 0 := by
    simpa using hF.clm_apply (hasDerivAt_const (0 : ℝ) ξ)
  have hkey : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ u) x₀ ξ ξ := by
    rw [hderiv_g.deriv_eq, hFξ.deriv]
  have hle := deriv_deriv_nonpos_of_isLocalMax_zero hg_max hgc
  rw [iteratedFDeriv_two_apply]
  simpa [hkey] using hle

/-- **The Laplacian is nonpositive at an interior local maximum** of a `C²` function. -/
theorem laplacian_nonpos_of_isLocalMax {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsLocalMax u x₀) : Δ u x₀ ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonpos fun i _ => iteratedFDeriv_two_nonpos_of_isLocalMax hu hmax _

/-- **The Laplacian is nonnegative at an interior local minimum** of a `C²` function. -/
theorem laplacian_nonneg_of_isLocalMin {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (hmin : IsLocalMin u x₀) : 0 ≤ Δ u x₀ := by
  have h := laplacian_nonpos_of_isLocalMax hu.neg hmin.neg
  rw [show (fun x => -u x) = -u from rfl, laplacian_neg] at h
  simpa using h

/-! ## The quadratic barrier `‖x‖²` -/

/-- `Δ (‖·‖²) = 2 · dim E`. -/
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖ ^ 2)) x
      = (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    rw [fderiv_norm_sq]
    exact (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv
  simp only [iteratedFDeriv_two_apply, hfd2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ i, ((2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (stdOrthonormalBasis ℝ E i))
      (stdOrthonormalBasis ℝ E i) = 2 := by
    intro i
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1 i]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The weak maximum principle -/

/-- **No interior maximum under strict subharmonicity**: if `v` is `C²` at every point of `Ω`
with `Δ v > 0` on `Ω`, then no point of `Ω` is a local maximum of `v`. -/
lemma not_isLocalMax_of_laplacian_pos {Ω : Set E} {v : E → ℝ}
    (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x) (hv_pos : ∀ x ∈ Ω, 0 < Δ v x) :
    ∀ x₀ ∈ Ω, ¬ IsLocalMax v x₀ := fun x₀ hx₀ h_max =>
  absurd (laplacian_nonpos_of_isLocalMax (hv_smooth x₀ hx₀) h_max) (not_le.mpr (hv_pos x₀ hx₀))

omit [FiniteDimensional ℝ E] in
/-- A nonempty bounded open subset of a nontrivial finite-dimensional space has nonempty
topological boundary `closure Ω \ Ω`. -/
lemma boundary_nonempty_of_isBounded (hE : 0 < Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    (closure Ω \ Ω).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
  have h_cl : closure Ω = Ω := subset_antisymm h_empty subset_closure
  have h_clopen : IsClopen Ω := ⟨h_cl ▸ isClosed_closure, hΩ_open⟩
  have h_univ : Ω = Set.univ := h_clopen.eq_univ hΩ_ne
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  exact NormedSpace.unbounded_univ ℝ E (h_univ ▸ hΩ_bdd)

/-- The topological boundary `closure Ω \ Ω` of a bounded open set is compact. -/
lemma isCompact_closure_diff {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompact (closure Ω \ Ω) :=
  hΩ_bdd.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff hΩ_open) sdiff_subset

/-- **Weak maximum principle for subharmonic functions**: on a nonempty bounded open `Ω`, a
function `u ∈ C(Ω̄) ∩ C²(Ω)` with `Δu ≥ 0` in `Ω` has `sup_{Ω̄} u = sup_{∂Ω} u`. -/
theorem max_principle_general (hE : 0 < Module.finrank ℝ E) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) :
    sSup (u '' closure Ω) = sSup (u '' (closure Ω \ Ω)) := by
  have h_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have h_cl_ne : (closure Ω).Nonempty := hΩ_ne.closure
  have h_Γ_ne : (closure Ω \ Ω).Nonempty := boundary_nonempty_of_isBounded hE hΩ_open hΩ_bdd hΩ_ne
  have h_Γ_sub : closure Ω \ Ω ⊆ closure Ω := Set.sdiff_subset
  have h_Γ_comp : IsCompact (closure Ω \ Ω) := isCompact_closure_diff hΩ_open hΩ_bdd
  have h_Γbdd : BddAbove (u '' (closure Ω \ Ω)) :=
    (h_Γ_comp.image_of_continuousOn (h_cont.mono h_Γ_sub)).bddAbove
  refine le_antisymm ?_ (csSup_le (h_Γ_ne.image _) <| by
    rintro y ⟨p, hp, rfl⟩
    exact le_csSup (h_comp.image_of_continuousOn h_cont).bddAbove ⟨p, h_Γ_sub hp, rfl⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  set M := max (1 : ℝ) (sSup ((fun x : E ↦ ‖x‖ ^ 2) '' closure Ω)) with hM_def
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl zero_lt_one)
  set ε := δ / M with hε_def
  have hε : 0 < ε := div_pos hδ hM_pos
  have h_norm_sq_le : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ M := fun x hx ↦
    (le_csSup (h_comp.image_of_continuousOn (continuous_norm.pow 2).continuousOn).bddAbove
      (Set.mem_image_of_mem _ hx)).trans (le_max_right 1 _)
  have hq_smooth : ∀ x : E, ContDiffAt ℝ 2 (fun x' : E ↦ ε * ‖x'‖ ^ 2) x := fun _ =>
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have hq_lap : ∀ x : E, Δ (fun x' : E ↦ ε * ‖x'‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) * ε := by
    intro x
    have h1 : (fun x' : E ↦ ε * ‖x'‖ ^ 2) = ε • (fun x' : E ↦ ‖x'‖ ^ 2) := by
      funext x'; simp [smul_eq_mul]
    have hnq : ContDiffAt ℝ 2 (fun x' : E => ‖x'‖ ^ 2) x := ContDiffAt.norm_sq ℝ contDiffAt_id
    rw [h1, laplacian_smul ε hnq, laplacian_norm_sq, smul_eq_mul]
    ring
  set v := fun x : E ↦ u x + ε * ‖x‖ ^ 2 with hv_def
  have h_v_cont : ContinuousOn v (closure Ω) :=
    h_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x := fun x hx ↦ (h_smooth x hx).add (hq_smooth x)
  have hv_pos : ∀ x ∈ Ω, 0 < Δ v x := by
    intro x hx
    have h_lap : Δ v x = Δ u x + 2 * (Module.finrank ℝ E : ℝ) * ε := by
      have : v = u + fun x' : E ↦ ε * ‖x'‖ ^ 2 := by funext x'; simp [hv_def]
      rw [this, (h_smooth x hx).laplacian_add (hq_smooth x), hq_lap]
    rw [h_lap]
    have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hE
    have := h_sub x hx
    nlinarith
  obtain ⟨p, hp_mem, hp_max⟩ := h_comp.exists_isMaxOn h_cl_ne h_v_cont
  have hp_Γ : p ∈ closure Ω \ Ω := by
    refine ⟨hp_mem, fun hp_int ↦ ?_⟩
    have h_nhds : closure Ω ∈ 𝓝 p := mem_of_superset (hΩ_open.mem_nhds hp_int) subset_closure
    exact not_isLocalMax_of_laplacian_pos hv_smooth hv_pos p hp_int (hp_max.isLocalMax h_nhds)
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

/-- **Weak minimum principle for superharmonic functions**: `inf_{Ω̄} u = inf_{∂Ω} u` when
`Δu ≤ 0` in `Ω`. -/
theorem min_principle_general (hE : 0 < Module.finrank ℝ E) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x ≤ 0) :
    sInf (u '' closure Ω) = sInf (u '' (closure Ω \ Ω)) := by
  have h_max := max_principle_general hE hΩ_open hΩ_bdd hΩ_ne (u := fun x ↦ -u x) h_cont.neg
    (fun x hx ↦ (h_smooth x hx).neg)
    (fun x hx ↦ by
      rw [show (fun x => -u x) = -u from rfl, laplacian_neg]
      simpa using h_super x hx)
  have h_img : ∀ A : Set E, (fun x ↦ -u x) '' A = -(u '' A) := by
    intro A
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hy⟩; exact ⟨x, hx, by linarith⟩
  rw [h_img, h_img, Real.sSup_neg, Real.sSup_neg, neg_inj] at h_max
  exact h_max

/-- **Pointwise boundary upper bound** for subharmonic functions. -/
theorem le_boundary_sup_of_laplacian_nonneg (hE : 0 < Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) {x : E} (hx : x ∈ closure Ω) :
    u x ≤ sSup (u '' (closure Ω \ Ω)) := by
  have h_bdd : BddAbove (u '' closure Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn h_cont).bddAbove
  calc u x ≤ sSup (u '' closure Ω) := le_csSup h_bdd ⟨x, hx, rfl⟩
    _ = sSup (u '' (closure Ω \ Ω)) :=
        max_principle_general hE hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_sub

/-- **Pointwise boundary lower bound** for superharmonic functions. -/
theorem boundary_inf_le_of_laplacian_nonpos (hE : 0 < Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x ≤ 0) {x : E} (hx : x ∈ closure Ω) :
    sInf (u '' (closure Ω \ Ω)) ≤ u x := by
  have h_bdd : BddBelow (u '' closure Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn h_cont).bddBelow
  calc sInf (u '' (closure Ω \ Ω)) = sInf (u '' closure Ω) :=
        (min_principle_general hE hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_super).symm
    _ ≤ u x := csInf_le h_bdd ⟨x, hx, rfl⟩

/-- **The maximum of a subharmonic function is attained on the boundary**: there is
`x₀ ∈ closure Ω \ Ω` with `u y ≤ u x₀` for every `y ∈ closure Ω`. -/
theorem exists_boundary_max_of_laplacian_nonneg (hE : 0 < Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) :
    ∃ x₀ ∈ closure Ω \ Ω, ∀ y ∈ closure Ω, u y ≤ u x₀ := by
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closure_diff hΩ_open hΩ_bdd).exists_isMaxOn
    (boundary_nonempty_of_isBounded hE hΩ_open hΩ_bdd hΩ_ne) (h_cont.mono sdiff_subset)
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  have hsup : sSup (u '' (closure Ω \ Ω)) = u x₀ :=
    IsGreatest.csSup_eq ⟨⟨x₀, hx₀, rfl⟩, fun _ ⟨z, hz, hz'⟩ => hz' ▸ hmax hz⟩
  rw [← hsup]
  exact le_boundary_sup_of_laplacian_nonneg hE hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_sub hy

/-- **The minimum of a superharmonic function is attained on the boundary**. -/
theorem exists_boundary_min_of_laplacian_nonpos (hE : 0 < Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x ≤ 0) :
    ∃ x₀ ∈ closure Ω \ Ω, ∀ y ∈ closure Ω, u x₀ ≤ u y := by
  obtain ⟨x₀, hx₀, h⟩ := exists_boundary_max_of_laplacian_nonneg hE hΩ_open hΩ_bdd hΩ_ne
    (u := fun x => -u x) h_cont.neg (fun x hx => (h_smooth x hx).neg)
    (fun x hx => by
      rw [show (fun x => -u x) = -u from rfl, laplacian_neg]
      simpa using h_super x hx)
  exact ⟨x₀, hx₀, fun y hy => by linarith [h y hy]⟩

end Laplace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Sign comparison and the Laplacians of linear and quadratic forms -/

/-- **Sign comparison**: `Δu ≥ 0` in `Ω` and `u ≤ 0` on `∂Ω = closure Ω \ Ω` force `u ≤ 0` on
`closure Ω`. -/
theorem nonpos_of_laplacian_nonneg_of_boundary_nonpos (hE : 0 < Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) (h_bc : ∀ x ∈ closure Ω \ Ω, u x ≤ 0) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  intro x hx
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ :=
      exists_boundary_max_of_laplacian_nonneg hE hΩ_open hΩ_bdd hne h_cont h_smooth h_sub
    exact (hmax x hx).trans (h_bc x₀ hx₀)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx
    exact hx.elim

/-- The Laplacian of the linear form `x ↦ ⟪x, e⟫` vanishes. -/
theorem laplacian_inner_left (e x : E) : Δ (fun y : E => ⟪y, e⟫) x = 0 := by
  set L : E →L[ℝ] ℝ := innerSL ℝ e with hL
  have hfun : (fun y : E => ⟪y, e⟫) = fun y => L y := by
    funext y; rw [hL, innerSL_apply_apply, real_inner_comm]
  have hfderiv : fderiv ℝ (fun y : E => L y) = fun _ => L := funext fun y => L.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E => L y)) x = 0 := by
    rw [hfderiv]
    simp
  rw [hfun, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, hfd2, ContinuousLinearMap.zero_apply,
    Finset.sum_const_zero]

/-- The Laplacian of the quadratic form `x ↦ ⟪x, e⟫²` is `2‖e‖²`. -/
theorem laplacian_inner_left_sq (e x : E) : Δ (fun y : E => ⟪y, e⟫ ^ 2) x = 2 * ‖e‖ ^ 2 := by
  set L : E →L[ℝ] ℝ := innerSL ℝ e with hL
  have hLapp : ∀ y : E, L y = ⟪y, e⟫ := fun y => by rw [hL, innerSL_apply_apply, real_inner_comm]
  -- first derivative: `D(⟪·,e⟫²)(y) = (2⟪y,e⟫) • L`
  have hfd : ∀ y : E, HasFDerivAt (fun y : E => ⟪y, e⟫ ^ 2) ((2 * L y) • L) y := by
    intro y
    have h1 : HasFDerivAt (fun y : E => L y) L y := L.hasFDerivAt
    have h2 := h1.mul h1
    have h3 : HasFDerivAt (fun y : E => ⟪y, e⟫ ^ 2) (L y • L + L y • L) y := by
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_))
      simp only [hLapp, sq, Pi.mul_apply]
    refine h3.congr_fderiv ?_
    ext w; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hfderiv : fderiv ℝ (fun y : E => ⟪y, e⟫ ^ 2) = fun y => (2 * L y) • L :=
    funext fun y => (hfd y).fderiv
  -- second derivative: the constant bilinear map `(v, w) ↦ 2 (L v) (L w)`
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E => ⟪y, e⟫ ^ 2)) x = ((2 : ℝ) • L).smulRight L := by
    rw [hfderiv]
    have : (fun y : E => (2 * L y) • L) = ⇑(((2 : ℝ) • L).smulRight L) := by
      funext y
      simp [ContinuousLinearMap.smulRight_apply]
    rw [this]
    exact ContinuousLinearMap.fderiv _
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hterm : ∀ i, iteratedFDeriv ℝ 2 (fun y : E => ⟪y, e⟫ ^ 2) x
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
      = 2 * (⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, e⟫) := by
    intro i
    rw [iteratedFDeriv_two_apply, hfd2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hLapp]
    rw [real_inner_comm (stdOrthonormalBasis ℝ E i) e]
    ring
  simp only [hterm, ← Finset.mul_sum, (stdOrthonormalBasis ℝ E).sum_inner_mul_inner,
    real_inner_self_eq_norm_sq]

end Laplace

namespace Laplace

/-! ## Transport of the Laplacian along a linear isometry between two spaces -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Isometric invariance of the Laplacian between two spaces**: `Δ(u ∘ A)(x) = (Δu)(A x)` for a
linear isometry equivalence `A : E ≃ₗᵢ[ℝ] F` (the same-space version is
`Laplace.laplacian_comp_linearIsometryEquiv` in `LaplacianInvariance`). -/
theorem laplacian_comp_linearIsometryEquiv' (u : F → ℝ) (A : E ≃ₗᵢ[ℝ] F) (x : E) :
    Δ (u ∘ A) x = Δ u (A x) := by
  set b := stdOrthonormalBasis ℝ E with hb
  have h1 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ A) b) x
  have h2 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (b.map A)) (A x)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp := A.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (Set.mem_univ (A.toContinuousLinearEquiv x)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hcomp
  have hfun : (u ∘ A) = u ∘ A.toContinuousLinearEquiv := rfl
  rw [hfun, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j
  fin_cases j <;> simp [OrthonormalBasis.map_apply]

end Laplace
