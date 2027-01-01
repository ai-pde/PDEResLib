import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatClassicalSolutions
import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.GlobalEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lipschitz

/-!
# Regularity up to the boundary

Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`. Classical solutions of
`tr(A D²u) + b·∇u = f` in `Ω` which are in `H¹₀(Ω)` are bounded in `C^{2,α}(Ω)` and tend to zero at
the boundary, if `A` is of class `C^{1,α}` and `b` and `f` are of class `C^α`.

## Main results

* `contDiffHolderOn_one_comp`: compositions of maps in `C^{1,α}_loc` with maps in `C^{2,α}_loc`.
* `BoundaryChart.contDiffHolderOn_matrix`: the regularity of the matrix on the flat side.
* `BoundaryChart.exists_holderTwoBound_of_memWkpZero`: the regularity near a boundary point.
* `IsClassicalSolution.exists_holderTwoBound_nhds`: the regularity near a point of the domain.
* `IsClassicalSolution.exists_holderTwoBound_of_memWkpZero`: the regularity in `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open Metric Set Filter Bornology TopologicalSpace MeasureTheory
open scoped Topology NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ} {α lam M N : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- Compositions of maps in `C^{1,α}_loc` with maps in `C^{2,α}_loc`. -/
theorem contDiffHolderOn_one_comp {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace E] [ProperSpace E'] (hα : 0 < α) (hα1 : α ≤ 1) {f : E' → F} {Φ : E → E'}
    (hf : ContDiffHolderOn 1 α f univ) (hΦ : ContDiffHolderOn 2 α Φ univ) :
    ContDiffHolderOn 1 α (f ∘ Φ) univ := by
  obtain ⟨hf1, hf2⟩ := (contDiffHolderOn_one_iff isOpen_univ hα).1 hf
  obtain ⟨hΦ1, hΦ2⟩ := (contDiffHolderOn_one_iff isOpen_univ hα).1 (hΦ.of_succ isOpen_univ hα1)
  rw [contDiffOn_univ] at hf1 hΦ1
  refine (contDiffHolderOn_one_iff isOpen_univ hα).2 ⟨(hf1.comp hΦ1).contDiffOn, fun x _ ↦ ?_⟩
  have hb : IsBounded (Φ '' ball x 1) :=
    ((isCompact_closedBall x 1).image hΦ1.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hΦ2.exists_holderBound_of_isBounded hα (isBounded_ball (x := x) (r := 1))
  obtain ⟨N, hN⟩ := hf2.exists_holderBound_of_isBounded hα hb
  obtain ⟨L, hL, hΦL⟩ := exists_lipschitz_of_isBounded hΦ1 (isBounded_ball (x := x) (r := 1))
  have h1 := (hN.comp_of_lipschitz hα.le (mapsTo_image Φ (ball x 1)) hL hΦL).comp_clm hM
  refine (h1.congr fun y _ ↦ ?_).locHolderOn isOpen_ball x (mem_ball_self one_pos)
  exact fderiv_comp y (hf1.differentiable one_ne_zero (Φ y)) (hΦ1.differentiable one_ne_zero y)

/-- The adjoint as a continuous linear map. -/
def adjointCLM (d : ℕ) : ((𝔼 d) →L[ℝ] 𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] 𝔼 d :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ContinuousLinearMap.adjoint T
      map_add' := fun S T ↦ map_add _ S T
      map_smul' := fun c T ↦ by simp } 1 fun T ↦ by
    rw [one_mul]
    exact (LinearIsometryEquiv.norm_map _ T).le

/-- **The matrix on the flat side** of a chart is of class `C^{1,α}` if `A` is. -/
theorem BoundaryChart.contDiffHolderOn_matrix {Ω : Set (𝔼 d)} {x₀ : 𝔼 d}
    (Φ : BoundaryChart α Ω x₀) (hα : 0 < α) (hα1 : α ≤ 1) {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
    (hA : ContDiffHolderOn 1 α A univ) : ContDiffHolderOn 1 α (Φ.matrix A) univ := by
  have h1 : ContDiffHolderOn 1 α (fderiv ℝ Φ.toFun ∘ Φ.invFun) univ :=
    contDiffHolderOn_one_comp hα hα1
      ((contDiffHolderOn_succ_iff isOpen_univ).1 Φ.contDiffHolderOn_toFun).2
      Φ.contDiffHolderOn_invFun
  have h2 := contDiffHolderOn_one_comp hα hα1 hA Φ.contDiffHolderOn_invFun
  exact ContDiffHolderOn.bilin isOpen_univ hα hα1 1 (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) (𝔼 d))
    h1 (ContDiffHolderOn.bilin isOpen_univ hα hα1 1
      (ContinuousLinearMap.compL ℝ (𝔼 d) (𝔼 d) (𝔼 d)) h2 (h1.clm_comp (adjointCLM d) isOpen_univ))

/-- The extension by zero of functions in `H¹₀(Ω)`, on the flat side of a chart. -/
theorem BoundaryChart.memWkp_indicator_comp_invFun {Ω : Opens (𝔼 d)} {x₀ : 𝔼 d}
    (Φ : BoundaryChart α Ω x₀) (hα : 0 < α) (hα1 : α ≤ 1) {u : (𝔼 d) → ℝ}
    (hu : MemWkpZero volume Ω 2 1 u) :
    MemWkp volume ⟨ball (Φ.toFun x₀) Φ.radius, isOpen_ball⟩ 2 1
      ((Φ.halfSpace : Set (𝔼 d)).indicator (u ∘ Φ.invFun)) := by
  obtain ⟨M, L, -, hL, -, -, hΦL, hΨL⟩ := Φ.exists_bounds hα hα1 Φ.radius
  have h1 := (hu.memWkp_indicator (Ω' := ⊤) le_top).mono_set
    (Ω' := ⟨Φ.nbhd Φ.radius, Φ.isOpen_nbhd _⟩) (subset_univ _)
  have h2 := h1.comp_lipschitzOnWith_of_leftInvOn (T := Φ.invFun) (S := Φ.toFun)
    (L := L.toNNReal) (L' := L.toNNReal) (U := ⟨ball (Φ.toFun x₀) Φ.radius, isOpen_ball⟩)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ hL]; exact hΨL x hx y hy)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ hL]; exact hΦL x hx y hy)
    (fun y hy ↦ by
      change Φ.toFun (Φ.invFun y) ∈ ball (Φ.toFun x₀) Φ.radius
      rw [Φ.right_inv]
      exact hy) fun y _ ↦ Φ.right_inv y
  refine h2.congr_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun y hy ↦ ?_)
  have h3 : Φ.invFun y ∈ (Ω : Set (𝔼 d)) ↔ y ∈ (Φ.halfSpace : Set (𝔼 d)) := Φ.invFun_mem_iff y hy
  simp only [Function.comp_apply, indicator]
  congr 1
  exact propext h3

variable {Ω : Opens (𝔼 d)} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {f u : (𝔼 d) → ℝ}

/-- Regularity near a boundary point of classical solutions in `H¹₀(Ω)`, on the flat side of a
chart. -/
theorem BoundaryChart.exists_holderTwoBound_comp_invFun_of_memWkpZero {x₀ : 𝔼 d}
    (Φ : BoundaryChart α (Ω : Set (𝔼 d)) x₀) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (h : IsClassicalSolution Ω A b 0 f u) (hu : MemWkpZero volume Ω 2 1 u)
    (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : ContDiffHolderOn 1 α A univ) (hb : HolderBound α M b Ω) (hf : HolderBound α N f Ω) :
    Tendsto (u ∘ Φ.invFun) (𝓝[Φ.halfSpace] (Φ.toFun x₀)) (𝓝 0) ∧
      ∃ K, HolderTwoBound α K (u ∘ Φ.invFun) (Φ.flatBall (Φ.radius / 8) ∩ Φ.halfSpace) := by
  have hr := Φ.radius_pos
  have hs : Φ.nbhd Φ.radius ∩ Ω ⊆ (Ω : Set (𝔼 d)) := inter_subset_right
  obtain ⟨M₁, hA1⟩ := ((contDiffHolderOn_zero_iff hα).1
    (hA.of_succ isOpen_univ hα1.le)).exists_holderBound_of_isBounded hα
      (Φ.isBounded_nbhd Φ.radius)
  obtain ⟨-, L, -, hL, -, -, hΨL⟩ := Φ.exists_bounds_inter hα hα1.le
  obtain ⟨lam', M', hlam', hco⟩ := Φ.exists_coeff_bounds hα hα1.le hlam (max M₁ M)
  have h0 : HolderBound α (max M₁ M) (0 : (𝔼 d) → ℝ) (Φ.nbhd Φ.radius ∩ Ω) :=
    holderBound_const_of_le (v := (0 : ℝ))
      (norm_zero.trans_le (hA1.nonneg.trans (le_max_left _ _))) _
  obtain ⟨g1, g2, g3, g4, -⟩ := hco A b 0 (fun x hx ↦ hlow x hx.2) (fun x hx ↦ hsym x hx.2)
    (hA1.mono inter_subset_left (le_max_left _ _)) (hb.mono hs (le_max_right _ _)) h0
  obtain ⟨hm1, hm2⟩ := (contDiffHolderOn_one_iff isOpen_univ hα).1
    (Φ.contDiffHolderOn_matrix hα hα1.le hA)
  obtain ⟨N₁, hN₁⟩ := hm2.exists_holderBound_of_isBounded hα
    (isBounded_ball (x := Φ.toFun x₀) (r := Φ.radius))
  have hf' := (hf.mono hs le_rfl).comp_of_lipschitz hα.le (Φ.mapsTo_invFun le_rfl) hL hΨL
  have hw : IsClassicalSolution (Φ.flatBall Φ.radius ∩ Φ.halfSpace) (Φ.matrix A) (Φ.drift A b) 0
      (f ∘ Φ.invFun) (u ∘ Φ.invFun) := (h.mono hs).comp_invFun Φ Ω.isOpen le_rfl
  have h1 := hw.exists_holderTwoBound_halfSpace Φ.form_ne_zero hα hα1 hlam' hr Φ.radius_le_one g1
    g2 g3 (hm1.mono (subset_univ _)) (hN₁.mono inter_subset_left le_rfl) g4 hf'
    (Φ.memWkp_indicator_comp_invFun hα hα1.le hu)
  exact ⟨h1.1 (Φ.toFun x₀) (mem_ball_self (half_pos hr)) rfl, h1.2⟩

/-- **Regularity near a boundary point** of classical solutions in `H¹₀(Ω)`. -/
theorem BoundaryChart.exists_holderTwoBound_of_memWkpZero {x₀ : 𝔼 d}
    (Φ : BoundaryChart α (Ω : Set (𝔼 d)) x₀) (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (h : IsClassicalSolution Ω A b 0 f u) (hu : MemWkpZero volume Ω 2 1 u)
    (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : ContDiffHolderOn 1 α A univ) (hb : HolderBound α M b Ω) (hf : HolderBound α N f Ω) :
    Tendsto u (𝓝[Ω] x₀) (𝓝 0) ∧
      ∃ K, HolderTwoBound α K u (Φ.nbhd (Φ.radius / 8) ∩ Ω) := by
  have hr := Φ.radius_pos
  have hrr : Φ.radius / 8 ≤ Φ.radius := by linarith
  obtain ⟨h1, K, h2⟩ :=
    Φ.exists_holderTwoBound_comp_invFun_of_memWkpZero hα hα1 hlam h hu hlow hsym hA hb hf
  constructor
  · have h4 : Tendsto Φ.toFun (𝓝[Ω] x₀) (𝓝[Φ.halfSpace] (Φ.toFun x₀)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(Φ.contDiff_toFun.continuous.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Φ.nbhd_mem_nhds hr)]
        with x hx hx1 using (Φ.mapsTo_toFun le_rfl ⟨hx1, hx⟩).2
    have h5 := h1.comp h4
    rwa [Φ.comp_invFun_comp_toFun] at h5
  · obtain ⟨M₂, L, -, hL, hΦ, -, hΦL, -⟩ := Φ.exists_bounds hα hα1.le (Φ.radius / 8)
    obtain ⟨C, -, hC⟩ := exists_holderTwoBound_comp (F := ℝ) hα.le
      ((Φ.isOpen_nbhd (Φ.radius / 8)).inter Ω.isOpen) (Φ.isOpen_flat _) (Φ.mapsTo_toFun hrr)
      Φ.contDiff_toFun.contDiffOn (hΦ.mono inter_subset_left le_rfl) hL
      fun x hx y hy ↦ hΦL x hx.1 y hy.1
    have h5 := hC (u ∘ Φ.invFun) K (h.contDiffOn.comp Φ.contDiff_invFun.contDiffOn
      fun y hy ↦ (Φ.mapsTo_invFun hrr hy).2) h2
    rw [Φ.comp_invFun_comp_toFun] at h5
    exact ⟨_, h5⟩

/-- **Regularity near a point of the domain** of classical solutions for coefficients which are
bounded in `C^α`, where `A` is of class `C^{1,α}`. -/
theorem IsClassicalSolution.exists_holderTwoBound_nhds (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (h : IsClassicalSolution Ω A b 0 f u) (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffHolderOn 1 α A univ) (hb : HolderBound α M b Ω) (hf : HolderBound α N f Ω)
    {x : 𝔼 d} (hx : x ∈ Ω) : ∃ V ∈ 𝓝 x, ∃ K, HolderTwoBound α K u (V ∩ Ω) := by
  obtain ⟨r, hrΩ, hr, hr1⟩ := (((eventually_closedBall_subset (Ω.isOpen.mem_nhds hx)).filter_mono
    nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  have hs : ball x r ⊆ Ω := ball_subset_closedBall.trans hrΩ
  obtain ⟨P, hP⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (h.contDiffOn.continuousOn.mono hrΩ)
  obtain ⟨M₁, hA1⟩ := ((contDiffHolderOn_zero_iff hα).1
    (hA.of_succ isOpen_univ hα1.le)).exists_holderBound_of_isBounded hα
    (isBounded_ball (x := x) (r := r))
  obtain ⟨C, -, hC⟩ := exists_holderTwoBound_ball d hα hα1 hlam (max M₁ M) hr hr1
  exact ⟨ball x (r / 2), ball_mem_nhds _ (half_pos hr), _,
    (hC x A b 0 f u (max N P) (fun y hy ↦ hlow y (hs hy)) (hA1.mono Subset.rfl (le_max_left _ _))
      (hb.mono hs (le_max_right _ _)) (holderBound_const_of_le (v := (0 : ℝ))
        (norm_zero.trans_le (hA1.nonneg.trans (le_max_left _ _))) _)
      (h.mono hs) (hf.mono hs (le_max_left _ _))
      fun y hy ↦ (hP y (ball_subset_closedBall hy)).trans (le_max_right _ _)).mono
        inter_subset_left le_rfl⟩

/-- **Regularity up to the boundary.** Let `Ω` be a bounded open set with a boundary of class
`C^{2,α}`, `α ∈ (0, 1)`. Classical solutions `u ∈ H¹₀(Ω)` of `tr(A D²u) + b·∇u = f`, with a
symmetric and elliptic matrix `A` of class `C^{1,α}` and with `b` and `f` in `C^α(Ω)`, tend to zero
at the boundary and are bounded in `C^{2,α}(Ω)`. -/
theorem IsClassicalSolution.exists_holderTwoBound_of_memWkpZero (hα : 0 < α) (hα1 : α < 1)
    (hΩb : IsBounded (Ω : Set (𝔼 d))) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d)))
    (hlam : 0 < lam) (h : IsClassicalSolution Ω A b 0 f u) (hu : MemWkpZero volume Ω 2 1 u)
    (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : ContDiffHolderOn 1 α A univ) (hb : HolderBound α M b Ω) (hf : HolderBound α N f Ω) :
    (∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto u (𝓝[Ω] x) (𝓝 0)) ∧
      ∃ K, HolderTwoBound α K u Ω := by
  have hΩ : IsOpen (Ω : Set (𝔼 d)) := Ω.isOpen
  have hbdy : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto u (𝓝[Ω] x) (𝓝 0) ∧
      ∃ V ∈ 𝓝 x, ∃ K, HolderTwoBound α K u (V ∩ Ω) := fun x hx ↦ by
    obtain ⟨Φ⟩ := hbd.nonempty_boundaryChart hα hα1.le hΩ hx
    obtain ⟨h1, K, h2⟩ :=
      Φ.exists_holderTwoBound_of_memWkpZero hα hα1 hlam h hu hlow hsym hA hb hf
    exact ⟨h1, _, Φ.nbhd_mem_nhds (by linarith [Φ.radius_pos]), K, h2⟩
  refine ⟨fun x hx ↦ (hbdy x hx).1, ?_⟩
  have hloc : ∀ x ∈ closure (Ω : Set (𝔼 d)), ∃ V ∈ 𝓝 x, ∃ K, HolderTwoBound α K u (V ∩ Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ (Ω : Set (𝔼 d))
    · exact h.exists_holderTwoBound_nhds hα hα1 hlam hlow hA hb hf hxΩ
    · exact (hbdy x (by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩)).2
  choose! V hV K hK using hloc
  obtain ⟨C₀, -, hC₀⟩ := exists_holderTwoBound_of_cover (E := 𝔼 d) (F := ℝ) hΩb.isCompact_closure
    subset_closure hα.le hV K
  exact ⟨_, hC₀ u 1 zero_le_one fun x hx ↦ by simpa using hK x hx⟩

end EllipticRegularity
