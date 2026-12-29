import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Invariance
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The weak maximum principle for the Laplacian

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian. Throughout, `Ω ⊆ E` is a bounded open set with boundary `∂Ω = closure Ω \ Ω`, and
"`u ∈ C(Ω̄) ∩ C²(Ω)`" means `ContinuousOn u (closure Ω)` together with `ContDiffAt ℝ 2 u x` for
every `x ∈ Ω`. The statements about bounded open sets assume `Nontrivial E` (`n ≥ 1`).

## Main results

* `PDEResLib.Laplace.laplacian_nonpos_of_isLocalMax`,
  `PDEResLib.Laplace.laplacian_nonneg_of_isLocalMin`: the **second-order conditions**
  `Δu(x₀) ≤ 0` at an interior local maximum (`≥ 0` at a local minimum) of a `C²` function.
* `PDEResLib.Laplace.laplacian_norm_sq`, `PDEResLib.Laplace.laplacian_const_add_mul_norm_sub_sq`,
  `PDEResLib.Laplace.laplacian_inner_left`, `PDEResLib.Laplace.laplacian_inner_left_sq`: the
  Laplacians of the **quadratic barriers**, `Δ(a + c‖x − x₀‖²) = 2nc`, `Δ⟪x, e⟫ = 0`,
  `Δ⟪x, e⟫² = 2‖e‖²`.
* `PDEResLib.Laplace.exists_boundary_max_of_laplacian_nonneg`,
  `PDEResLib.Laplace.sSup_image_closure_eq_sSup_image_boundary`,
  `PDEResLib.Laplace.le_boundary_sup_of_laplacian_nonneg` and their superharmonic counterparts:
  the **weak maximum principle** `max_Ω̄ u = max_∂Ω u` for `Δu ≥ 0`;
  `PDEResLib.Laplace.boundary_inf_lt_of_laplacian_neg`: the strict form for `Δu < 0`;
  `PDEResLib.Laplace.abs_le_boundary_of_laplacian_eq_zero`: `|u| ≤ M` on `Ω̄` for harmonic `u`
  with `|u| ≤ M` on `∂Ω`.
* `PDEResLib.Laplace.le_of_laplacian_le_of_boundary_le`,
  `PDEResLib.Laplace.le_of_laplacian_eq_of_boundary_le`: the **comparison principle**, and
  `PDEResLib.Laplace.eq_of_laplacian_eq_of_boundary_eq`: **uniqueness for the Dirichlet problem**
  of Poisson's equation.
* `PDEResLib.Laplace.eq_zero_of_tendsto_cocompact`: a harmonic function on `E` tending to `0` at
  infinity vanishes.
* `PDEResLib.Laplace.not_isMaxOn_of_drift_neg_coeff`,
  `PDEResLib.Laplace.not_isMinOn_of_drift_neg_coeff`,
  `PDEResLib.Laplace.eq_zero_of_drift_neg_coeff`: the maximum principle and uniqueness for
  `Δu + ⟪b(x), ∇u⟫ + c(x) u = 0` with `c < 0`.
* `PDEResLib.Laplace.le_boundary_add_source_of_laplacian_ge`,
  `PDEResLib.Laplace.poisson_abs_le_boundary_add_source`,
  `PDEResLib.Laplace.poisson_abs_le_boundary_add_source_of_strip`: **a priori bounds** for
  `−Δu = f`, `|u| ≤ sup_∂Ω |u| + R²/(2n) sup_Ω |f|` for `Ω ⊆ B(x₀, R)` and
  `|u| ≤ sup_∂Ω |u| + δ²/8 sup_Ω |f|` for `Ω` in a slab of width `δ`.

## Implementation notes

The weak maximum principle is proved by the perturbation `v = u + ε‖x‖²`: `Δv ≥ 2nε > 0` in
`Ω`, so the maximum of `v` over the compact set `Ω̄` is not attained in `Ω`; this needs neither
the mean value property nor a measure on `E`. The strong maximum principle is
`PDEResLib.Laplace.eq_of_le_of_eq_of_isPreconnected` (`MeanValue/Subharmonic`).
-/

open InnerProductSpace Filter Set Module
open scoped Topology RealInnerProductSpace Laplacian Pointwise

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Second-order conditions at an interior extremum -/

section SecondOrder

/-- At a local maximum of a real function on `ℝ` (continuous at the point), the second
derivative `deriv (deriv g)` is nonpositive. -/
lemma deriv_deriv_nonpos_of_isLocalMax_zero {g : ℝ → ℝ} (hg : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra h
  push Not at h
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos h hg.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ g 0 :=
    hg.mp (hmin.mono fun s h1 h2 ↦ le_antisymm h2 h1)
  have hz : deriv (deriv g) 0 = 0 := by
    have h1 : deriv g =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      simpa using heq.deriv
    simpa using h1.deriv_eq
  linarith

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- **Second-order condition**: at an interior local maximum of a `C²` function on an inner
product space, the second derivative along any direction `ξ` is nonpositive. -/
lemma iteratedFDeriv_two_nonpos_of_isLocalMax [NormedSpace ℝ E]
    {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsLocalMax u x₀) (ξ : E) :
    iteratedFDeriv ℝ 2 u x₀ ![ξ, ξ] ≤ 0 := by
  set ℓ : ℝ → E := fun s ↦ x₀ + s • ξ with hℓdef
  have hℓ0 : ℓ 0 = x₀ := by simp [hℓdef]
  have hℓd : ∀ s : ℝ, HasDerivAt ℓ ξ s := fun s ↦ by
    simpa [hℓdef] using ((hasDerivAt_id s).smul_const ξ).const_add x₀
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have htends : Tendsto ℓ (𝓝 0) (𝓝 x₀) := by
    rw [← hℓ0]; exact hℓc.continuousAt
  set g : ℝ → ℝ := fun s ↦ u (ℓ s) with hgdef
  have hg_max : IsLocalMax g 0 := by
    have h1 := htends.eventually hmax
    exact h1.mono fun s hs ↦ by simpa [hgdef, hℓ0] using hs
  have hgc : ContinuousAt g 0 :=
    (hℓ0 ▸ hu.continuousAt : ContinuousAt u (ℓ 0)).comp hℓc.continuousAt
  have hev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hderiv_g : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ u (ℓ s) ξ := by
    filter_upwards [htends.eventually hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hℓd s)).deriv
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) x₀ := hu.fderiv_right (by norm_num)
  have hF : HasDerivAt (fun s ↦ fderiv ℝ u (ℓ s)) (fderiv ℝ (fderiv ℝ u) x₀ ξ) 0 := by
    have h2 := (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hℓ0] at h2
    have h3 := h2.comp_hasDerivAt 0 (hℓd 0)
    exact hℓ0 ▸ h3
  have hFξ : HasDerivAt (fun s ↦ fderiv ℝ u (ℓ s) ξ) (fderiv ℝ (fderiv ℝ u) x₀ ξ ξ) 0 := by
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
  exact Finset.sum_nonpos fun i _ ↦ iteratedFDeriv_two_nonpos_of_isLocalMax hu hmax _

/-- **The Laplacian is nonnegative at an interior local minimum** of a `C²` function. -/
theorem laplacian_nonneg_of_isLocalMin {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (hmin : IsLocalMin u x₀) : 0 ≤ Δ u x₀ := by
  have h := laplacian_nonpos_of_isLocalMax hu.neg hmin.neg
  rw [show (fun x ↦ -u x) = -u from rfl, laplacian_neg] at h
  simpa using h

/-- **No interior maximum under strict subharmonicity**: if `v` is `C²` at every point of `Ω`
with `Δv > 0` on `Ω`, then no point of `Ω` is a local maximum of `v`. -/
lemma not_isLocalMax_of_laplacian_pos {Ω : Set E} {v : E → ℝ}
    (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x) (hv_pos : ∀ x ∈ Ω, 0 < Δ v x) :
    ∀ x₀ ∈ Ω, ¬ IsLocalMax v x₀ := fun x₀ hx₀ h_max ↦
  absurd (laplacian_nonpos_of_isLocalMax (hv_smooth x₀ hx₀) h_max) (not_le.mpr (hv_pos x₀ hx₀))

/-- **No interior minimum under strict superharmonicity**: if `v` is `C²` at every point of `Ω`
with `Δv < 0` on `Ω`, then no point of `Ω` is a local minimum of `v`. -/
lemma not_isLocalMin_of_laplacian_neg {Ω : Set E} {v : E → ℝ}
    (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x) (hv_neg : ∀ x ∈ Ω, Δ v x < 0) :
    ∀ x₀ ∈ Ω, ¬ IsLocalMin v x₀ := fun x₀ hx₀ h_min ↦
  absurd (laplacian_nonneg_of_isLocalMin (hv_smooth x₀ hx₀) h_min) (not_le.mpr (hv_neg x₀ hx₀))

end SecondOrder

/-! ### Quadratic barriers -/

section Barriers

/-- `Δ(‖·‖²) = 2n`, `n = dim E`. -/
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E ↦ ‖y‖ ^ 2) x = 2 * (finrank ℝ E : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x
      = (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    rw [fderiv_norm_sq]
    exact (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv
  simp only [iteratedFDeriv_two_apply, hfd2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ i, ((2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (stdOrthonormalBasis ℝ E i))
      (stdOrthonormalBasis ℝ E i) = 2 := by
    intro i
    rw [smul_apply, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1 i]
    norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The quadratic barrier**: `Δ(a + c‖· − x₀‖²) = 2nc`, `n = dim E`. -/
theorem laplacian_const_add_mul_norm_sub_sq (a c : ℝ) (x₀ x : E) :
    Δ (fun y : E ↦ a + c * ‖y - x₀‖ ^ 2) x = 2 * (finrank ℝ E : ℝ) * c := by
  have hq : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) (x + -x₀) := (contDiff_norm_sq ℝ).contDiffAt
  have hfun : (fun z : E ↦ a + c * ‖z‖ ^ 2) = (fun _ ↦ a) + c • fun z : E ↦ ‖z‖ ^ 2 := by
    funext z; simp [smul_eq_mul]
  have h0 : Δ (fun z : E ↦ a + c * ‖z‖ ^ 2) (x + -x₀) = 2 * (finrank ℝ E : ℝ) * c := by
    have hcq : ContDiffAt ℝ 2 (c • fun z : E ↦ ‖z‖ ^ 2) (x + -x₀) := hq.const_smul c
    rw [hfun, contDiffAt_const.laplacian_add hcq, laplacian_const,
      laplacian_smul c hq, laplacian_norm_sq]
    simp only [Pi.zero_apply, smul_eq_mul]
    ring
  simpa [← sub_eq_add_neg] using (laplacian_comp_add_right (fun z : E ↦ a + c * ‖z‖ ^ 2) (-x₀)
    x).trans h0

/-- The Laplacian of the linear form `x ↦ ⟪x, e⟫` vanishes. -/
theorem laplacian_inner_left (e x : E) : Δ (fun y : E ↦ ⟪y, e⟫) x = 0 := by
  set L : E →L[ℝ] ℝ := innerSL ℝ e with hL
  have hfun : (fun y : E ↦ ⟪y, e⟫) = fun y ↦ L y := by
    funext y; rw [hL, innerSL_apply_apply, real_inner_comm]
  have hfderiv : fderiv ℝ (fun y : E ↦ L y) = fun _ ↦ L := funext fun y ↦ L.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ L y)) x = 0 := by
    rw [hfderiv]
    simp
  rw [hfun, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, hfd2, zero_apply,
    Finset.sum_const_zero]

/-- The Laplacian of the quadratic form `x ↦ ⟪x, e⟫²` is `2‖e‖²`. -/
theorem laplacian_inner_left_sq (e x : E) : Δ (fun y : E ↦ ⟪y, e⟫ ^ 2) x = 2 * ‖e‖ ^ 2 := by
  set L : E →L[ℝ] ℝ := innerSL ℝ e with hL
  have hLapp : ∀ y : E, L y = ⟪y, e⟫ := fun y ↦ by rw [hL, innerSL_apply_apply, real_inner_comm]
  -- first derivative: `D(⟪·,e⟫²)(y) = (2⟪y,e⟫) • L`
  have hfd : ∀ y : E, HasFDerivAt (fun y : E ↦ ⟪y, e⟫ ^ 2) ((2 * L y) • L) y := by
    intro y
    have h1 : HasFDerivAt (fun y : E ↦ L y) L y := L.hasFDerivAt
    have h2 := h1.mul h1
    have h3 : HasFDerivAt (fun y : E ↦ ⟪y, e⟫ ^ 2) (L y • L + L y • L) y := by
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_))
      simp only [hLapp, sq, Pi.mul_apply]
    refine h3.congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfderiv : fderiv ℝ (fun y : E ↦ ⟪y, e⟫ ^ 2) = fun y ↦ (2 * L y) • L :=
    funext fun y ↦ (hfd y).fderiv
  -- second derivative: the constant bilinear map `(v, w) ↦ 2 (L v) (L w)`
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ ⟪y, e⟫ ^ 2)) x = ((2 : ℝ) • L).smulRight L := by
    rw [hfderiv]
    have : (fun y : E ↦ (2 * L y) • L) = ⇑(((2 : ℝ) • L).smulRight L) := by
      funext y
      simp [ContinuousLinearMap.smulRight_apply]
    rw [this]
    exact ContinuousLinearMap.fderiv _
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hterm : ∀ i, iteratedFDeriv ℝ 2 (fun y : E ↦ ⟪y, e⟫ ^ 2) x
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
      = 2 * (⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E i, e⟫) := by
    intro i
    rw [iteratedFDeriv_two_apply, hfd2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hLapp]
    rw [real_inner_comm (stdOrthonormalBasis ℝ E i) e]
    ring
  simp only [hterm, ← Finset.mul_sum, (stdOrthonormalBasis ℝ E).sum_inner_mul_inner,
    real_inner_self_eq_norm_sq]

end Barriers

/-! ### The weak maximum principle -/

section WeakMaximumPrinciple

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- A nonempty bounded open subset of a nontrivial normed space has nonempty boundary
`closure Ω \ Ω`. -/
lemma boundary_nonempty_of_isBounded [NormedSpace ℝ E]
    [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) : (closure Ω \ Ω).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
  have h_cl : closure Ω = Ω := subset_antisymm h_empty subset_closure
  have h_clopen : IsClopen Ω := ⟨h_cl ▸ isClosed_closure, hΩ_open⟩
  have h_univ : Ω = Set.univ := h_clopen.eq_univ hΩ_ne
  exact NormedSpace.unbounded_univ ℝ E (h_univ ▸ hΩ_bdd)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The boundary `closure Ω \ Ω` of a bounded open set is compact. -/
lemma isCompact_closure_diff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompact (closure Ω \ Ω) :=
  hΩ_bdd.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff hΩ_open) sdiff_subset

/-- **Weak maximum principle for subharmonic functions**, supremum form: on a nonempty bounded
open set `Ω`, a function `u ∈ C(Ω̄) ∩ C²(Ω)` with `Δu ≥ 0` in `Ω` has `sup_Ω̄ u = sup_∂Ω u`. -/
theorem sSup_image_closure_eq_sSup_image_boundary [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) :
    sSup (u '' closure Ω) = sSup (u '' (closure Ω \ Ω)) := by
  have h_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have h_cl_ne : (closure Ω).Nonempty := hΩ_ne.closure
  have h_Γ_ne : (closure Ω \ Ω).Nonempty := boundary_nonempty_of_isBounded hΩ_open hΩ_bdd hΩ_ne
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
  have hq_smooth : ∀ x : E, ContDiffAt ℝ 2 (fun x' : E ↦ ε * ‖x'‖ ^ 2) x := fun _ ↦
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have hq_lap : ∀ x : E, Δ (fun x' : E ↦ ε * ‖x'‖ ^ 2) x = 2 * (finrank ℝ E : ℝ) * ε := by
    intro x
    simpa using laplacian_const_add_mul_norm_sub_sq 0 ε 0 x
  set v := fun x : E ↦ u x + ε * ‖x‖ ^ 2 with hv_def
  have h_v_cont : ContinuousOn v (closure Ω) :=
    h_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x := fun x hx ↦ (h_smooth x hx).add (hq_smooth x)
  have hv_pos : ∀ x ∈ Ω, 0 < Δ v x := by
    intro x hx
    have h_lap : Δ v x = Δ u x + 2 * (finrank ℝ E : ℝ) * ε := by
      have : v = u + fun x' : E ↦ ε * ‖x'‖ ^ 2 := by funext x'; simp [hv_def]
      rw [this, (h_smooth x hx).laplacian_add (hq_smooth x), hq_lap]
    rw [h_lap]
    have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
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

/-- **Weak minimum principle for superharmonic functions**, infimum form:
`inf_Ω̄ u = inf_∂Ω u` when `Δu ≤ 0` in `Ω`. -/
theorem sInf_image_closure_eq_sInf_image_boundary [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x ≤ 0) :
    sInf (u '' closure Ω) = sInf (u '' (closure Ω \ Ω)) := by
  have h_max := sSup_image_closure_eq_sSup_image_boundary hΩ_open hΩ_bdd hΩ_ne
    (u := fun x ↦ -u x) h_cont.neg (fun x hx ↦ (h_smooth x hx).neg)
    (fun x hx ↦ by
      rw [show (fun x ↦ -u x) = -u from rfl, laplacian_neg]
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

/-- **Pointwise boundary upper bound** for subharmonic functions: `u ≤ sup_∂Ω u` on `Ω̄`. -/
theorem le_boundary_sup_of_laplacian_nonneg [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) {x : E} (hx : x ∈ closure Ω) :
    u x ≤ sSup (u '' (closure Ω \ Ω)) := by
  have h_bdd : BddAbove (u '' closure Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn h_cont).bddAbove
  calc u x ≤ sSup (u '' closure Ω) := le_csSup h_bdd ⟨x, hx, rfl⟩
    _ = sSup (u '' (closure Ω \ Ω)) :=
        sSup_image_closure_eq_sSup_image_boundary hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_sub

/-- **Pointwise boundary lower bound** for superharmonic functions: `inf_∂Ω u ≤ u` on `Ω̄`. -/
theorem boundary_inf_le_of_laplacian_nonpos [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x ≤ 0) {x : E} (hx : x ∈ closure Ω) :
    sInf (u '' (closure Ω \ Ω)) ≤ u x := by
  have h_bdd : BddBelow (u '' closure Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn h_cont).bddBelow
  calc sInf (u '' (closure Ω \ Ω)) = sInf (u '' closure Ω) :=
        (sInf_image_closure_eq_sInf_image_boundary hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
          h_super).symm
    _ ≤ u x := csInf_le h_bdd ⟨x, hx, rfl⟩

/-- **The maximum of a subharmonic function is attained on the boundary**: there is
`x₀ ∈ closure Ω \ Ω` with `u y ≤ u x₀` for every `y ∈ closure Ω`. -/
theorem exists_boundary_max_of_laplacian_nonneg [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_sub : ∀ x ∈ Ω, 0 ≤ Δ u x) :
    ∃ x₀ ∈ closure Ω \ Ω, ∀ y ∈ closure Ω, u y ≤ u x₀ := by
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closure_diff hΩ_open hΩ_bdd).exists_isMaxOn
    (boundary_nonempty_of_isBounded hΩ_open hΩ_bdd hΩ_ne) (h_cont.mono sdiff_subset)
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  have hsup : sSup (u '' (closure Ω \ Ω)) = u x₀ :=
    IsGreatest.csSup_eq ⟨⟨x₀, hx₀, rfl⟩, fun _ ⟨z, hz, hz'⟩ ↦ hz' ▸ hmax hz⟩
  rw [← hsup]
  exact le_boundary_sup_of_laplacian_nonneg hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth h_sub hy

/-- **The minimum of a superharmonic function is attained on the boundary**. -/
theorem exists_boundary_min_of_laplacian_nonpos [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x ≤ 0) :
    ∃ x₀ ∈ closure Ω \ Ω, ∀ y ∈ closure Ω, u x₀ ≤ u y := by
  obtain ⟨x₀, hx₀, h⟩ := exists_boundary_max_of_laplacian_nonneg hΩ_open hΩ_bdd hΩ_ne
    (u := fun x ↦ -u x) h_cont.neg (fun x hx ↦ (h_smooth x hx).neg)
    (fun x hx ↦ by
      rw [show (fun x ↦ -u x) = -u from rfl, laplacian_neg]
      simpa using h_super x hx)
  exact ⟨x₀, hx₀, fun y hy ↦ by linarith [h y hy]⟩

/-- **Strict boundary lower bound for strictly superharmonic functions**: if `Δu < 0` in `Ω`,
then at interior points `u` is strictly above the infimum of its boundary values. -/
theorem boundary_inf_lt_of_laplacian_neg [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_super : ∀ x ∈ Ω, Δ u x < 0) {x : E} (hx : x ∈ Ω) :
    sInf (u '' (closure Ω \ Ω)) < u x := by
  have h_super' : ∀ x ∈ Ω, Δ u x ≤ 0 := fun x hx ↦ (h_super x hx).le
  refine lt_of_le_of_ne (boundary_inf_le_of_laplacian_nonpos hΩ_open hΩ_bdd ⟨x, hx⟩ h_cont
    h_smooth h_super' (subset_closure hx)) fun heq ↦ ?_
  have h_min : IsLocalMin u x := by
    filter_upwards [hΩ_open.mem_nhds hx] with y hy
    rw [← heq]
    exact boundary_inf_le_of_laplacian_nonpos hΩ_open hΩ_bdd ⟨x, hx⟩ h_cont h_smooth h_super'
      (subset_closure hy)
  exact not_isLocalMin_of_laplacian_neg h_smooth h_super x hx h_min

/-- **Boundary bound for harmonic functions**: if `|u| ≤ M` on `∂Ω = closure Ω \ Ω` for the
nonempty bounded open set `Ω` and `Δu = 0` in `Ω`, then `|u| ≤ M` on `closure Ω`. -/
theorem abs_le_boundary_of_laplacian_eq_zero [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) {u : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (h_harm : ∀ x ∈ Ω, Δ u x = 0) {M : ℝ} (hM : ∀ y ∈ closure Ω \ Ω, |u y| ≤ M) {x : E}
    (hx : x ∈ closure Ω) : |u x| ≤ M := by
  have h_ne : (u '' (closure Ω \ Ω)).Nonempty :=
    (boundary_nonempty_of_isBounded hΩ_open hΩ_bdd hΩ_ne).image u
  rw [abs_le]
  constructor
  · calc -M ≤ sInf (u '' (closure Ω \ Ω)) :=
          le_csInf h_ne fun _ ⟨y, hy, hy'⟩ ↦ hy' ▸ (abs_le.mp (hM y hy)).1
      _ ≤ u x := boundary_inf_le_of_laplacian_nonpos hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
          (fun x hx ↦ (h_harm x hx).le) hx
  · calc u x ≤ sSup (u '' (closure Ω \ Ω)) :=
          le_boundary_sup_of_laplacian_nonneg hΩ_open hΩ_bdd hΩ_ne h_cont h_smooth
            (fun x hx ↦ (h_harm x hx).ge) hx
      _ ≤ M := csSup_le h_ne fun _ ⟨y, hy, hy'⟩ ↦ hy' ▸ (abs_le.mp (hM y hy)).2

/-- **Harmonic functions vanishing at infinity vanish**: a `C²` function on `E` (`n ≥ 1`),
harmonic everywhere and tending to `0` at infinity, is identically `0`. Proof: the maximum
principle on large balls `B(0, R)`, on whose boundary `|u| < ε`. -/
theorem eq_zero_of_tendsto_cocompact [Nontrivial E] {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hdecay : Tendsto u (cocompact E) (𝓝 0)) : ∀ x, u x = 0 := by
  intro x
  have key : ∀ ε : ℝ, 0 < ε → |u x| ≤ ε := by
    intro ε hε
    obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp
      ((Metric.tendsto_nhds.mp hdecay ε hε).mono fun y hy ↦ by simpa [Real.dist_eq] using hy)
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
    set R : ℝ := max R₀ ‖x‖ + 1 with hR
    have hRpos : 0 < R := by
      have : 0 ≤ ‖x‖ := norm_nonneg x
      have : ‖x‖ ≤ max R₀ ‖x‖ := le_max_right _ _
      linarith
    have hxR : x ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [le_max_right R₀ ‖x‖]
    have hbdry : ∀ y ∈ closure (Metric.ball (0 : E) R) \ Metric.ball (0 : E) R, |u y| ≤ ε := by
      intro y ⟨hy₁, hy₂⟩
      have h₁ : ‖y‖ ≤ R := by
        have := Metric.closure_ball_subset_closedBall hy₁
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have h₂ : ¬ ‖y‖ < R := by
        rwa [Metric.mem_ball, dist_zero_right] at hy₂
      have hyK : y ∉ K := fun hyK ↦ by
        have := hR₀ hyK
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_max_left R₀ ‖x‖, not_lt.mp h₂]
      exact (show |u y| < ε from hKc hyK).le
    exact abs_le_boundary_of_laplacian_eq_zero Metric.isOpen_ball Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hRpos) hu.continuous.continuousOn
      (fun y _ ↦ hu.contDiffAt) (fun y _ ↦ hharm y) hbdry (subset_closure hxR)
  by_contra h
  have hpos : 0 < |u x| := abs_pos.mpr h
  linarith [key (|u x| / 2) (by positivity)]

end WeakMaximumPrinciple

/-! ### Comparison and uniqueness -/

section Comparison

/-- **Comparison principle.** If `Δu ≤ Δv` in the bounded open set `Ω` and `v ≤ u` on
`∂Ω = closure Ω \ Ω`, with `u, v ∈ C(Ω̄) ∩ C²(Ω)`, then `v ≤ u` on `closure Ω`.
(The difference `v − u` is subharmonic and nonpositive on the boundary.) -/
theorem le_of_laplacian_le_of_boundary_le [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hv_cont : ContinuousOn v (closure Ω)) (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (h_lap : ∀ x ∈ Ω, Δ u x ≤ Δ v x) (h_bc : ∀ x ∈ closure Ω \ Ω, v x ≤ u x) :
    ∀ x ∈ closure Ω, v x ≤ u x := by
  intro x hx
  obtain ⟨x₀, hx₀, hmax⟩ := exists_boundary_max_of_laplacian_nonneg hΩ_open hΩ_bdd
    (closure_nonempty_iff.mp ⟨x, hx⟩) (u := v - u) (hv_cont.sub hu_cont)
    (fun y hy ↦ (hv_smooth y hy).sub (hu_smooth y hy))
    (fun y hy ↦ by
      rw [(hv_smooth y hy).laplacian_sub (hu_smooth y hy)]
      linarith [h_lap y hy])
  have h1 := hmax x hx
  simp only [Pi.sub_apply] at h1
  linarith [h_bc x₀ hx₀]

/-- **Barrier comparison for Poisson's equation.** If `Δu = Δv` in the bounded open set `Ω`
(both solve `Δ· = f`) and `v ≤ u` on `∂Ω`, with `u, v ∈ C(Ω̄) ∩ C²(Ω)`, then `v ≤ u` on
`closure Ω`. -/
theorem le_of_laplacian_eq_of_boundary_le [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hv_cont : ContinuousOn v (closure Ω)) (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (h_lap : ∀ x ∈ Ω, Δ u x = Δ v x) (h_bc : ∀ x ∈ closure Ω \ Ω, v x ≤ u x) :
    ∀ x ∈ closure Ω, v x ≤ u x :=
  le_of_laplacian_le_of_boundary_le hΩ_open hΩ_bdd hu_cont hu_smooth hv_cont hv_smooth
    (fun x hx ↦ (h_lap x hx).le) h_bc

/-- **Uniqueness for the Dirichlet problem** on a bounded open set: two functions in
`C(Ω̄) ∩ C²(Ω)` with the same Laplacian in `Ω` and equal on `∂Ω = closure Ω \ Ω` coincide on
`closure Ω`. -/
theorem eq_of_laplacian_eq_of_boundary_eq [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hv_cont : ContinuousOn v (closure Ω)) (hv_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (h_lap : ∀ x ∈ Ω, Δ u x = Δ v x) (h_bc : ∀ x ∈ closure Ω \ Ω, u x = v x) :
    ∀ x ∈ closure Ω, u x = v x := fun x hx ↦
  le_antisymm
    (le_of_laplacian_eq_of_boundary_le hΩ_open hΩ_bdd hv_cont hv_smooth hu_cont hu_smooth
      (fun y hy ↦ (h_lap y hy).symm) (fun y hy ↦ (h_bc y hy).le) x hx)
    (le_of_laplacian_eq_of_boundary_le hΩ_open hΩ_bdd hu_cont hu_smooth hv_cont hv_smooth h_lap
      (fun y hy ↦ (h_bc y hy).ge) x hx)

end Comparison

/-! ### Drift and zeroth-order terms -/

section Drift

/-- **No positive interior maximum** for `Δu + ⟪b(x), ∇u⟫ + c(x) u = 0` at a point `x₀` with
`c(x₀) < 0`: at an interior maximum `∇u(x₀) = 0` and `Δu(x₀) ≤ 0`, so
`0 = Δu + c u ≤ c(x₀) u(x₀) < 0` if `u(x₀) > 0`. -/
theorem not_isMaxOn_of_drift_neg_coeff {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) {b : E → E} {c : E → ℝ}
    (heq : ∀ x ∈ Ω, Δ u x + ⟪b x, gradient u x⟫ + c x * u x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hc : c x₀ < 0) (hpos : 0 < u x₀) : ¬ IsMaxOn u Ω x₀ := by
  intro hmax
  have hloc : IsLocalMax u x₀ := hmax.isLocalMax (hΩ.mem_nhds hx₀)
  have hlap := laplacian_nonpos_of_isLocalMax (hu x₀ hx₀) hloc
  have hgrad : gradient u x₀ = 0 := by simp [gradient, hloc.fderiv_eq_zero]
  have h := heq x₀ hx₀
  rw [hgrad, inner_zero_right] at h
  nlinarith [mul_neg_of_neg_of_pos hc hpos]

/-- **No negative interior minimum** for `Δu + ⟪b(x), ∇u⟫ + c(x) u = 0` at a point `x₀` with
`c(x₀) < 0`. -/
theorem not_isMinOn_of_drift_neg_coeff {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) {b : E → E} {c : E → ℝ}
    (heq : ∀ x ∈ Ω, Δ u x + ⟪b x, gradient u x⟫ + c x * u x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hc : c x₀ < 0) (hneg : u x₀ < 0) : ¬ IsMinOn u Ω x₀ := by
  intro hmin
  have hloc : IsLocalMin u x₀ := hmin.isLocalMin (hΩ.mem_nhds hx₀)
  have hlap := laplacian_nonneg_of_isLocalMin (hu x₀ hx₀) hloc
  have hgrad : gradient u x₀ = 0 := by simp [gradient, hloc.fderiv_eq_zero]
  have h := heq x₀ hx₀
  rw [hgrad, inner_zero_right] at h
  nlinarith [mul_pos_of_neg_of_neg hc hneg]

/-- **Uniqueness for `Δu + ⟪b(x), ∇u⟫ + c(x) u = 0` with `c < 0`**: a solution
`u ∈ C(Ω̄) ∩ C²(Ω)` on a bounded open set with `u = 0` on `∂Ω` vanishes identically (no
boundedness of `b` is needed). -/
theorem eq_zero_of_drift_neg_coeff {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : E → ℝ} (hcont : ContinuousOn u (closure Ω)) (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    {b : E → E} {c : E → ℝ} (hc : ∀ x ∈ Ω, c x < 0)
    (heq : ∀ x ∈ Ω, Δ u x + ⟪b x, gradient u x⟫ + c x * u x = 0)
    (hbc : ∀ x ∈ closure Ω \ Ω, u x = 0) : ∀ x ∈ closure Ω, u x = 0 := by
  intro x hx
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hne : (closure Ω).Nonempty := ⟨x, hx⟩
  -- an extremum of `u` over `closure Ω` with `u ≠ 0` there lies in `Ω`
  have hint : ∀ y ∈ closure Ω, u y ≠ 0 → y ∈ Ω := fun y hy h ↦ by
    by_contra hyΩ
    exact h (hbc y ⟨hy, hyΩ⟩)
  have hmono : 𝓟 Ω ≤ 𝓟 (closure Ω) := principal_mono.mpr subset_closure
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn hne hcont
  obtain ⟨x₂, hx₂, hmin⟩ := hK.exists_isMinOn hne hcont
  have h_le : u x₁ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hx₁Ω := hint x₁ hx₁ hpos.ne'
    exact not_isMaxOn_of_drift_neg_coeff hΩ hu heq hx₁Ω (hc x₁ hx₁Ω) hpos
      (hmax.filter_mono hmono)
  have h_ge : 0 ≤ u x₂ := by
    by_contra hneg
    push Not at hneg
    have hx₂Ω := hint x₂ hx₂ hneg.ne
    exact not_isMinOn_of_drift_neg_coeff hΩ hu heq hx₂Ω (hc x₂ hx₂Ω) hneg
      (hmin.filter_mono hmono)
  exact le_antisymm ((hmax hx).trans h_le) (h_ge.trans (hmin hx))

end Drift

/-! ### A priori bounds for Poisson's equation -/

section Poisson

/-- **One-sided barrier bound.** If `Δv ≥ −M` in the open set `Ω ⊆ B(x₀, R)` (`M ≥ 0`),
`v ∈ C(Ω̄) ∩ C²(Ω)` and `v ≤ G` on `∂Ω`, then `v ≤ G + R²/(2n) · M` on `closure Ω`.
Proof: `w = v + (M/2n)‖x − x₀‖²` is subharmonic, so `w ≤ max_∂Ω w ≤ G + (M/2n) R²`. -/
theorem le_boundary_add_source_of_laplacian_ge [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    {x₀ : E} {R : ℝ} (hR : Ω ⊆ Metric.ball x₀ R) {v : E → ℝ}
    (h_cont : ContinuousOn v (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x) {G M : ℝ}
    (hM0 : 0 ≤ M) (h_lap : ∀ x ∈ Ω, -M ≤ Δ v x) (h_bd : ∀ y ∈ closure Ω \ Ω, v y ≤ G) {x : E}
    (hx : x ∈ closure Ω) : v x ≤ G + R ^ 2 / (2 * finrank ℝ E) * M := by
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  set ε : ℝ := M / (2 * finrank ℝ E) with hε
  have hε0 : 0 ≤ ε := div_nonneg hM0 (by positivity)
  have hεlap : 2 * (finrank ℝ E : ℝ) * ε = M := by rw [hε]; field_simp
  have hcl : closure Ω ⊆ Metric.closedBall x₀ R :=
    (closure_mono hR).trans Metric.closure_ball_subset_closedBall
  have hnorm : ∀ y ∈ closure Ω, ‖y - x₀‖ ^ 2 ≤ R ^ 2 := fun y hy ↦ by
    have h1 := Metric.mem_closedBall.mp (hcl hy)
    rw [dist_eq_norm] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hq : ∀ y : E, ContDiffAt ℝ 2 (fun x' : E ↦ ε * ‖x' - x₀‖ ^ 2) y := fun _ ↦
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hq_cont : Continuous (fun x' : E ↦ ε * ‖x' - x₀‖ ^ 2) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hq_lap : ∀ y : E, Δ (fun x' : E ↦ ε * ‖x' - x₀‖ ^ 2) y = M := fun y ↦ by
    rw [← hεlap]
    simpa using laplacian_const_add_mul_norm_sub_sq 0 ε x₀ y
  set w := fun y : E ↦ v y + ε * ‖y - x₀‖ ^ 2 with hw
  have hw_sub : ∀ y ∈ Ω, 0 ≤ Δ w y := fun y hy ↦ by
    change 0 ≤ Δ (v + fun x' : E ↦ ε * ‖x' - x₀‖ ^ 2) y
    rw [(h_smooth y hy).laplacian_add (hq y), hq_lap]
    linarith [h_lap y hy]
  obtain ⟨y₀, hy₀, hmax⟩ := exists_boundary_max_of_laplacian_nonneg hΩ_open
    (Metric.isBounded_ball.subset hR) (closure_nonempty_iff.mp ⟨x, hx⟩)
    (h_cont.add hq_cont.continuousOn) (fun y hy ↦ (h_smooth y hy).add (hq y)) hw_sub
  have h1 : w x ≤ w y₀ := hmax x hx
  have h2 : ε * ‖y₀ - x₀‖ ^ 2 ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (hnorm y₀ hy₀.1) hε0
  have h3 : ε * R ^ 2 = R ^ 2 / (2 * finrank ℝ E) * M := by rw [hε]; ring
  simp only [hw] at h1
  nlinarith [mul_nonneg hε0 (sq_nonneg ‖x - x₀‖), h_bd y₀ hy₀]

/-- **A priori bound for the Poisson–Dirichlet problem** (quadratic barrier). Let `Ω ⊆ B(x₀, R)`
be open, `u ∈ C(Ω̄) ∩ C²(Ω)` with `−Δu = f` in `Ω`, `|u| ≤ G` on `∂Ω` and `|f| ≤ M` in `Ω`.
Then `|u| ≤ G + R²/(2n) · M` on `closure Ω`. -/
theorem poisson_abs_le_boundary_add_source [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    {x₀ : E} {R : ℝ} (hR : Ω ⊆ Metric.ball x₀ R) {u f : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hpde : ∀ x ∈ Ω, -Δ u x = f x) {G M : ℝ} (hG : ∀ y ∈ closure Ω \ Ω, |u y| ≤ G)
    (hM : ∀ x ∈ Ω, |f x| ≤ M) {x : E} (hx : x ∈ closure Ω) :
    |u x| ≤ G + R ^ 2 / (2 * finrank ℝ E) * M := by
  obtain ⟨z, hz⟩ := closure_nonempty_iff.mp ⟨x, hx⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z hz)
  rw [abs_le]
  constructor
  · have := le_boundary_add_source_of_laplacian_ge hΩ_open hR (v := fun y ↦ -u y) (G := G)
      h_cont.neg (fun x hx ↦ (h_smooth x hx).neg) hM0
      (fun x hx ↦ by
        rw [show (fun y ↦ -u y) = -u from rfl, laplacian_neg, Pi.neg_apply]
        linarith [hpde x hx, (abs_le.mp (hM x hx)).1])
      (fun y hy ↦ by linarith [(abs_le.mp (hG y hy)).1]) hx
    linarith
  · exact le_boundary_add_source_of_laplacian_ge hΩ_open hR h_cont h_smooth hM0
      (fun x hx ↦ by linarith [hpde x hx, (abs_le.mp (hM x hx)).2])
      (fun y hy ↦ (abs_le.mp (hG y hy)).2) hx

/-- **A priori bound for the Poisson–Dirichlet problem in a slab** of width `δ`. If `‖e‖ = 1`,
`0 < ⟪x, e⟫ < δ` on the bounded open set `Ω`, `u ∈ C(Ω̄) ∩ C²(Ω)` with `−Δu = f` in `Ω`,
`|u| ≤ G` on `∂Ω` and `|f| ≤ M` in `Ω`, then `|u| ≤ G + δ²/8 · M` on `closure Ω` (barrier
`(M/2) ⟪x, e⟫ (δ − ⟪x, e⟫)`, whose Laplacian is `−M`). -/
theorem poisson_abs_le_boundary_add_source_of_strip {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {e : E} (he : ‖e‖ = 1) {δ : ℝ}
    (hstrip : ∀ x ∈ Ω, 0 < ⟪x, e⟫ ∧ ⟪x, e⟫ < δ) {u f : E → ℝ}
    (h_cont : ContinuousOn u (closure Ω)) (h_smooth : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hpde : ∀ x ∈ Ω, -Δ u x = f x) {G M : ℝ} (hG : ∀ y ∈ closure Ω \ Ω, |u y| ≤ G)
    (hM : ∀ x ∈ Ω, |f x| ≤ M) {x : E} (hx : x ∈ closure Ω) : |u x| ≤ G + δ ^ 2 / 8 * M := by
  have : Nontrivial E := nontrivial_of_ne e 0 (by rintro rfl; simp at he)
  have hne : Ω.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hne
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z hz)
  have hL : Continuous fun y : E ↦ ⟪y, e⟫ := continuous_id.inner continuous_const
  have hlo : ∀ y ∈ closure Ω, 0 ≤ ⟪y, e⟫ :=
    closure_minimal (fun z hz ↦ (hstrip z hz).1.le) (isClosed_le continuous_const hL)
  have hhi : ∀ y ∈ closure Ω, ⟪y, e⟫ ≤ δ :=
    closure_minimal (fun z hz ↦ (hstrip z hz).2.le) (isClosed_le hL continuous_const)
  -- the barrier `φ = (M/2) ⟪·, e⟫ (δ − ⟪·, e⟫)`, with `Δφ = −M`
  set φ : E → ℝ := fun y ↦ M / 2 * (⟪y, e⟫ * (δ - ⟪y, e⟫)) with hφ
  have hL2 : ContDiff ℝ 2 fun y : E ↦ ⟪y, e⟫ := contDiff_id.inner ℝ contDiff_const
  have hLsq : ContDiff ℝ 2 fun y : E ↦ ⟪y, e⟫ ^ 2 := hL2.pow 2
  have hφ_smooth : ContDiff ℝ 2 φ := contDiff_const.mul (hL2.mul (contDiff_const.sub hL2))
  have hφ_lap : ∀ y : E, Δ φ y = -M := fun y ↦ by
    have hfun : φ = (M / 2 * δ) • (fun y : E ↦ ⟪y, e⟫) - (M / 2) • fun y : E ↦ ⟪y, e⟫ ^ 2 := by
      funext y; simp only [hφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 : ContDiffAt ℝ 2 ((M / 2 * δ) • fun y : E ↦ ⟪y, e⟫) y :=
      hL2.contDiffAt.const_smul (M / 2 * δ)
    have h2 : ContDiffAt ℝ 2 ((M / 2) • fun y : E ↦ ⟪y, e⟫ ^ 2) y :=
      hLsq.contDiffAt.const_smul (M / 2)
    rw [hfun, h1.laplacian_sub h2,
      laplacian_smul _ hL2.contDiffAt, laplacian_smul _ hLsq.contDiffAt,
      laplacian_inner_left, laplacian_inner_left_sq, he]
    simp only [smul_eq_mul]
    ring
  have hφ_nonneg : ∀ y ∈ closure Ω, 0 ≤ φ y := fun y hy ↦
    mul_nonneg (by positivity) (mul_nonneg (hlo y hy) (by linarith [hhi y hy]))
  have hφ_bound : ∀ y ∈ closure Ω, φ y ≤ δ ^ 2 / 8 * M := fun y hy ↦ by
    have : ⟪y, e⟫ * (δ - ⟪y, e⟫) ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg (2 * ⟪y, e⟫ - δ)]
    simp only [hφ]
    nlinarith
  -- `±u − φ` is subharmonic
  have hsub : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ y ∈ closure Ω, s * u y ≤ G + δ ^ 2 / 8 * M := by
    intro s hs y hy
    have hs2 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    set w : E → ℝ := s • u - φ with hw
    have hw_smooth : ∀ y ∈ Ω, ContDiffAt ℝ 2 w y := fun y hy ↦
      ((h_smooth y hy).const_smul s).sub hφ_smooth.contDiffAt
    have hw_sub : ∀ y ∈ Ω, 0 ≤ Δ w y := fun y hy ↦ by
      have h1 : ContDiffAt ℝ 2 (s • u) y := (h_smooth y hy).const_smul s
      rw [hw, h1.laplacian_sub hφ_smooth.contDiffAt,
        laplacian_smul _ (h_smooth y hy), hφ_lap, smul_eq_mul]
      have h1 := hpde y hy
      have h2 := abs_le.mp (hM y hy)
      rcases hs with rfl | rfl <;> nlinarith
    obtain ⟨y₀, hy₀, hmax⟩ := exists_boundary_max_of_laplacian_nonneg hΩ_open hΩ_bdd ⟨z, hz⟩
      ((h_cont.const_smul s).sub hφ_smooth.continuous.continuousOn) hw_smooth hw_sub
    have h1 : s * u y - φ y ≤ s * u y₀ - φ y₀ := by simpa [hw] using hmax y hy
    have h2 : s * u y₀ ≤ G := by
      have := abs_le.mp (hG y₀ hy₀)
      rcases hs with rfl | rfl <;> linarith
    linarith [hφ_nonneg y₀ hy₀.1, hφ_bound y hy]
  rw [abs_le]
  constructor
  · linarith [hsub (-1) (Or.inr rfl) x hx]
  · linarith [hsub 1 (Or.inl rfl) x hx]

end Poisson

end PDEResLib.Laplace
