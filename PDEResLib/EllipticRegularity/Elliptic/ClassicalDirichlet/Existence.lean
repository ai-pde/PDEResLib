import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.BoundaryRegularity
import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.MaximumPrinciple
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.HolderSolution
import PDEResLib.EllipticRegularity.Elliptic.Schauder.DivergenceFormRegularity
import PDEResLib.Toolkit.FunctionalAnalysis.Operators.MethodOfContinuity
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderFunctions

/-!
# Classical solutions of the Dirichlet problem

Let `Ω` be a bounded open set with a boundary of class `C^{2,α}`, `α ∈ (0, 1)`, and let `A`, `b`,
`c` and `f` be of class `C^α(Ω)`, where `A` is symmetric and elliptic and `c ≤ 0`. For every
`g ∈ C^{2,α}(Ω)` there is a unique solution of `tr(A D²u) + b·∇u + c u = f` with `u = g` on the
boundary, and `u` is bounded in `C^{2,α}(Ω)`.

The solutions for the Laplace operator are weak solutions, which are regular up to the boundary. The
method of continuity gives the solutions for all other operators, by the global estimate.

## Main definitions

* `ellipticOperator A b c u`: the operator `tr(A D²u) + b·∇u + c u`.

## Main results

* `exists_dirichlet_estimate`: the bound of the solution by the data.
* `exists_isClassicalSolution_laplace`: the Dirichlet problem for the Laplace operator.
* `exists_isClassicalSolution_of_zero_boundary`: solutions with zero boundary values.
* `existsUnique_dirichlet`: **existence and uniqueness** for general boundary values.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open Metric Set Filter Bornology TopologicalSpace MeasureTheory
open scoped Topology NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

section Operator

variable {d : ℕ} {α M K : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Set (𝔼 d)} {A A' : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b b' : (𝔼 d) → 𝔼 d}
  {c c' u v : (𝔼 d) → ℝ}

/-- The **elliptic operator** `tr(A D²u) + b·∇u + c u` in non-divergence form. -/
def ellipticOperator (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c u : (𝔼 d) → ℝ)
    (x : 𝔼 d) : ℝ :=
  hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) + c x * u x

/-- The operator is additive on `C²(Ω)`. -/
theorem ellipticOperator_add (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    {x : 𝔼 d} (hx : x ∈ Ω) : ellipticOperator A b c (fun x ↦ u x + v x) x =
      ellipticOperator A b c u x + ellipticOperator A b c v x := by
  have h1 : fderiv ℝ (fun x ↦ u x + v x) x = fderiv ℝ u x + fderiv ℝ v x := fderiv_fun_add
    ((hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero)
    ((hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero)
  simp only [ellipticOperator]
  rw [fderiv_fderiv_add hΩ hu hv hx, hessianTrace_add, h1, add_apply]
  ring

/-- The operator is homogeneous. -/
theorem ellipticOperator_smul (k : ℝ) (u : (𝔼 d) → ℝ) (x : 𝔼 d) :
    ellipticOperator A b c (fun x ↦ k • u x) x = k • ellipticOperator A b c u x := by
  have h1 : fderiv ℝ (fun x ↦ k • u x) x = k • fderiv ℝ u x :=
    congrFun (fderiv_const_smul_fun k u) x
  simp only [ellipticOperator]
  rw [fderiv_fderiv_const_smul, hessianTrace_smul, h1, smul_apply]
  simp only [smul_eq_mul]
  ring

/-- The operator with interpolated coefficients. -/
theorem ellipticOperator_interpolate (t : ℝ) (u : (𝔼 d) → ℝ) (x : 𝔼 d) :
    ellipticOperator (fun x ↦ (1 - t) • A x + t • A' x) (fun x ↦ (1 - t) • b x + t • b' x)
      (fun x ↦ (1 - t) • c x + t • c' x) u x = ellipticOperator A b c u x +
        t * (ellipticOperator A' b' c' u x - ellipticOperator A b c u x) := by
  simp only [ellipticOperator, hessianTrace, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The operator maps `C^{2,α}` to `C^α`.** -/
theorem holderBound_ellipticOperator (hA : HolderBound α M A Ω) (hb : HolderBound α M b Ω)
    (hc : HolderBound α M c Ω) (hu : HolderTwoBound α K u Ω) :
    HolderBound α ((2 * d + 4) * M * K) (ellipticOperator A b c u) Ω := by
  refine (((HolderBound.hessianTrace hA hu.two).add (hu.one.clm_apply hb)).add
    ((hc.bilin (ContinuousLinearMap.mul ℝ ℝ) hu.zero))).mono Subset.rfl ?_
  have h1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h2 : 0 ≤ M * K := mul_nonneg hA.nonneg hu.zero.nonneg
  nlinarith

end Operator

variable {d : ℕ+} {α lam : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Opens (𝔼 d)}

/-- **The estimate for the Dirichlet problem** with zero boundary values and `c ≤ 0`: the solution
is bounded in `C^{2,α}(Ω)` by the norm of `f` in `C^α(Ω)`. -/
theorem exists_dirichlet_estimate (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α) (hα1 : α < 1)
    (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ) (N K : ℝ),
      (∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A Ω → HolderBound α M b Ω → HolderBound α M c Ω → (∀ x ∈ Ω, c x ≤ 0) →
      IsClassicalSolution Ω A b c f u → HolderTwoBound α K u Ω →
      (∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto u (𝓝[Ω] x) (𝓝 0)) → HolderBound α N f Ω →
      HolderTwoBound α (C * N) u Ω := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_abs_le_of_isClassicalSolution Ω.isOpen hΩb hlam M
  obtain ⟨C₁, hC₁, h1⟩ :=
    exists_holderTwoBound_of_isClassicalSolution Ω.isOpen hΩb hα hα1 hbd hlam M
  refine ⟨C₁ * (1 + C₀), by positivity,
    fun A b c f u N K hlow hsym hA hb hc hc0 hu hK hu0 hf ↦ ?_⟩
  have hN := hf.nonneg
  have h2 := h0 A b c f u N hN hlow hb.norm_le hc0 hu hf.norm_le hu0
  have h3 : C₀ * N ≤ (1 + C₀) * N := by linarith
  rw [mul_assoc]
  exact h1 A b c f u _ K hlow hsym hA hb hc hu hK hu0
    (hf.mono Subset.rfl (by nlinarith)) fun x hx ↦ (h2 x hx).trans h3

/-- **The Dirichlet problem for the Laplace operator** with zero boundary values. -/
theorem exists_isClassicalSolution_laplace (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) {f : (𝔼 d) → ℝ} {N : ℝ}
    (hf : HolderBound α N f Ω) :
    ∃ u, IsClassicalSolution Ω (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 0 f u ∧
      (∃ K, HolderTwoBound α K u Ω) ∧
      ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto u (𝓝[Ω] x) (𝓝 0) := by
  have hlow : ∀ x ∈ Ω, ∀ ξ : 𝔼 d,
      1 * ‖ξ‖ ^ 2 ≤ inner ℝ (ContinuousLinearMap.id ℝ (𝔼 d) ξ) ξ := fun x _ ξ ↦ by
    rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hell : IsEllipticCoeff Ω 1 1 fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d) :=
    ⟨one_pos, aestronglyMeasurable_const,
      (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ hlow),
      ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩
  have hfl : LocHolderOn α (fun x ↦ -f x) Ω := hf.neg.locHolderOn Ω.isOpen
  have hfc : ContinuousOn (fun x ↦ -f x) Ω := fun x hx ↦
    (hfl.continuousAt hα hx).continuousWithinAt
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (𝔼 d))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast d.2
  obtain ⟨_, _, h1⟩ := exists_holder_isWeakSolution_dirichlet d (q := d + 1) (s := d + 2)
    (lt_add_of_pos_left _ (by exact_mod_cast d.2)) (by push_cast; linarith)
    (le_add_of_nonneg_left (by positivity)) (by push_cast; linarith) one_pos 1
  obtain ⟨u, hu, hu0, -⟩ := h1 Ω hΩb _ 0 0 (fun x ↦ -f x) 0 0 hell aestronglyMeasurable_zero
    (ae_of_all _ fun x ↦ by simp)
    (MemLp.of_bound (hfc.aestronglyMeasurable Ω.isOpen.measurableSet) N
      ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x hx ↦ by
        rw [norm_neg]; exact hf.norm_le x hx))) MemLp.zero
    memWkp_zero
  have hconst : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (k : ℕ) (g : G)
      (U : Set (𝔼 d)), IsOpen U → ContDiffHolderOn k α (fun _ : 𝔼 d ↦ g) U := fun k g U hU ↦
    contDiffOn_const.contDiffHolderOn hU hα1.le
  obtain ⟨v, huv, -, hv⟩ := hu.exists_contDiffHolderOn_add_two (k := 0) hα hα1
    (fun x hx ↦ ⟨1, one_pos, hlow x hx⟩) (hconst _ _ _ Ω.isOpen) (hconst _ 0 _ Ω.isOpen)
    (hconst _ 0 _ Ω.isOpen) ((contDiffHolderOn_zero_iff hα).2 hfl)
  have hv' : IsClassicalSolution Ω (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 0 f v := by
    refine ⟨hv.contDiffOn, fun x hx ↦ ?_⟩
    have h2 := hv.equation x hx
    have h3 : fderiv ℝ (0 : (𝔼 d) → 𝔼 d) x = 0 := fderiv_const_apply 0
    simpa [matrixDiv, vectorDiv, h3] using h2
  have hv0 : MemWkpZero volume Ω 2 1 v := by
    refine hu0.congr_ae ?_
    filter_upwards [huv] with x hx
    simp [hx]
  have h2 := hv'.exists_holderTwoBound_of_memWkpZero hα hα1 hΩb hbd one_pos hv0 hlow
    (fun x _ ξ η ↦ rfl) (hconst _ _ _ isOpen_univ) (M := 0)
    ⟨le_rfl, fun x _ ↦ by simp, fun x _ y _ ↦ by simp⟩ hf
  exact ⟨v, hv', h2.2, h2.1⟩

/-- The functions in `C^{2,α}(Ω)` with zero boundary values. -/
def dirichletSpace (α : ℝ) (Ω : Opens (𝔼 d)) : Submodule ℝ ((𝔼 d) → ℝ) where
  carrier := {u | ContDiffOn ℝ 2 u Ω ∧ (∃ K, HolderTwoBound α K u Ω) ∧
    ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto u (𝓝[Ω] x) (𝓝 0)}
  add_mem' := fun ⟨hu, ⟨_, hK⟩, hu0⟩ ⟨hv, ⟨_, hL⟩, hv0⟩ ↦
    ⟨hu.add hv, ⟨_, hK.add Ω.isOpen hu hv hL⟩, fun x hx ↦ by
      have h1 := (hu0 x hx).add (hv0 x hx)
      rwa [add_zero] at h1⟩
  zero_mem' := by
    refine ⟨contDiffOn_const, ⟨0, ?_⟩, fun x _ ↦ tendsto_const_nhds⟩
    have h1 : fderiv ℝ (0 : (𝔼 d) → ℝ) = 0 := funext fun x ↦ fderiv_const_apply 0
    have h2 : fderiv ℝ (0 : (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) = 0 := funext fun x ↦ fderiv_const_apply 0
    have h3 : ∀ x, ‖fderiv ℝ (0 : (𝔼 d) → ℝ) x‖ = 0 := fun x ↦ by
      rw [h1]; exact ContinuousLinearMap.opNorm_zero
    have h4 : ∀ x, ‖fderiv ℝ (fderiv ℝ (0 : (𝔼 d) → ℝ)) x‖ = 0 := fun x ↦ by
      rw [h1, h2]; exact ContinuousLinearMap.opNorm_zero
    refine ⟨⟨le_rfl, fun x _ ↦ by simp, fun x _ y _ ↦ by simp⟩,
      ⟨le_rfl, fun x _ ↦ (h3 x).le, fun x _ y _ ↦ by simp [h1]⟩,
      ⟨le_rfl, fun x _ ↦ (h4 x).le, fun x _ y _ ↦ by
        rw [zero_mul, h1, h2]
        exact ((congrArg norm (sub_self _)).trans ContinuousLinearMap.opNorm_zero).le⟩⟩
  smul_mem' := fun k u ⟨hu, ⟨_, hK⟩, hu0⟩ ↦
    ⟨contDiffOn_const.smul hu, ⟨_, hK.const_smul k⟩, fun x hx ↦ by
      have h1 := (hu0 x hx).const_smul k
      rwa [smul_zero] at h1⟩

/-- The operator from the functions in `C^{2,α}(Ω)` with zero boundary values to `C^α(Ω)`. -/
def dirichletOperator {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c : (𝔼 d) → ℝ} {M : ℝ}
    (hA : HolderBound α M A Ω) (hb : HolderBound α M b Ω) (hc : HolderBound α M c Ω) :
    dirichletSpace α Ω →ₗ[ℝ] HolderFunctions α (Ω : Set (𝔼 d)) ℝ where
  toFun u := HolderFunctions.mk (fun x ↦ ellipticOperator A b c u x)
    (holderBound_restrict_iff.2 (holderBound_ellipticOperator hA hb hc u.2.2.1.choose_spec))
  map_add' u v := HolderFunctions.ext fun x ↦ ellipticOperator_add Ω.isOpen u.2.1 v.2.1 x.2
  map_smul' k u := HolderFunctions.ext fun x ↦ ellipticOperator_smul k u.1 x

/-- **Existence for zero boundary values**, by the method of continuity. -/
theorem exists_isClassicalSolution_of_zero_boundary (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam) {M N : ℝ}
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c f : (𝔼 d) → ℝ}
    (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A Ω) (hb : HolderBound α M b Ω) (hc : HolderBound α M c Ω)
    (hc0 : ∀ x ∈ Ω, c x ≤ 0) (hf : HolderBound α N f Ω) :
    ∃ u, IsClassicalSolution Ω A b c f u ∧ (∃ K, HolderTwoBound α K u Ω) ∧
      ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto u (𝓝[Ω] x) (𝓝 0) := by
  set I : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d := fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d) with hI
  have hM := hA.nonneg
  have hI1 : HolderBound α 1 I Ω := (holderBound_const _).mono Subset.rfl
    ContinuousLinearMap.norm_id_le
  have h01 : HolderBound α 1 (0 : (𝔼 d) → 𝔼 d) Ω :=
    ⟨zero_le_one, fun x _ ↦ by simp, fun x _ y _ ↦ by simp; positivity⟩
  have h02 : HolderBound α 1 (0 : (𝔼 d) → ℝ) Ω :=
    ⟨zero_le_one, fun x _ ↦ by simp, fun x _ y _ ↦ by simp; positivity⟩
  set L₀ := dirichletOperator hI1 h01 h02 with hL₀
  set L₁ := dirichletOperator hA hb hc with hL₁
  obtain ⟨C, hC, hest⟩ := exists_dirichlet_estimate hΩb hα hα1 hbd (lt_min one_pos hlam) (1 + M)
  have hsurj₀ : Function.Surjective L₀ := fun g ↦ by
    classical
    have hg : HolderBound α ‖g‖ (fun x ↦ if hx : x ∈ (Ω : Set (𝔼 d)) then g ⟨x, hx⟩ else 0) Ω :=
      holderBound_restrict_iff.1 (g.holderBound.congr fun x _ ↦ by simp)
    obtain ⟨u, hu, hK, hu0⟩ := exists_isClassicalSolution_laplace hΩb hα hα1 hbd hg
    refine ⟨⟨u, hu.contDiffOn, hK, hu0⟩, HolderFunctions.ext fun x ↦ ?_⟩
    exact (hu.equation x x.2).trans (by simp)
  have hsurj : Function.Surjective (L₀ + (L₁ - L₀)) := by
    refine surjective_of_continuity_method
      (K := 2 * ((2 * d + 4) * (1 + M) * C)) (fun t ht u ↦ ?_) hsurj₀
    set g := (L₀ + t • (L₁ - L₀)) u with hg
    -- the interpolated operator
    set A' : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d := fun x ↦ (1 - t) • I x + t • A x with hA'
    set b' : (𝔼 d) → 𝔼 d := fun x ↦ (1 - t) • (0 : (𝔼 d) → 𝔼 d) x + t • b x with hb'
    set c' : (𝔼 d) → ℝ := fun x ↦ (1 - t) • (0 : (𝔼 d) → ℝ) x + t • c x with hc'
    have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hbound : |1 - t| * 1 + |t| * M ≤ 1 + M := by
      rw [abs_of_nonneg ht0, abs_of_nonneg ht.1]
      nlinarith [ht.1, ht.2]
    have hgx : ∀ x : (Ω : Set (𝔼 d)), ellipticOperator A' b' c' u x = g x := fun x ↦
      ellipticOperator_interpolate t u.1 x
    have hgb : HolderBound α ‖g‖ (ellipticOperator A' b' c' u) Ω :=
      holderBound_restrict_iff.1 (g.holderBound.congr fun x _ ↦ hgx x)
    obtain ⟨K, hK⟩ := u.2.2.1
    have hu2 : HolderTwoBound α (C * ‖g‖) (u : (𝔼 d) → ℝ) (Ω : Set (𝔼 d)) := by
      refine hest A' b' c' _ u.1 ‖g‖ K (fun x hx ξ ↦ ?_) (fun x hx ξ η ↦ ?_)
        (((hI1.const_smul _).add (hA.const_smul _)).mono Subset.rfl hbound)
        (((h01.const_smul _).add (hb.const_smul _)).mono Subset.rfl hbound)
        (((h02.const_smul _).add (hc.const_smul _)).mono Subset.rfl hbound) (fun x hx ↦ ?_)
        ⟨u.2.1, fun x _ ↦ rfl⟩ hK u.2.2.2 hgb
      · have h1 : inner ℝ (A' x ξ) ξ = (1 - t) * ‖ξ‖ ^ 2 + t * inner ℝ (A x ξ) ξ := by
          rw [← real_inner_self_eq_norm_sq]
          simp [hA', hI, inner_add_left, inner_smul_left]
        have h2 : min 1 lam * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
          mul_le_of_le_one_left (by positivity) (min_le_left _ _)
        have h3 : min 1 lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hlow x hx ξ)
        rw [h1]
        nlinarith [mul_le_mul_of_nonneg_left h2 ht0, mul_le_mul_of_nonneg_left h3 ht.1]
      · have h1 := hsym x hx ξ η
        simp [hA', hI, inner_add_left, inner_smul_left, inner_add_right, inner_smul_right, h1]
      · have := mul_nonpos_of_nonneg_of_nonpos ht.1 (hc0 x hx)
        simpa [hc'] using this
    -- the difference of the operators
    have h1 := holderBound_ellipticOperator (hI1.mono Subset.rfl (le_add_of_nonneg_right hM))
      (h01.mono Subset.rfl (le_add_of_nonneg_right hM))
      (h02.mono Subset.rfl (le_add_of_nonneg_right hM)) hu2
    have hM1 : M ≤ 1 + M := le_add_of_nonneg_left zero_le_one
    have h2 := holderBound_ellipticOperator (hA.mono Subset.rfl hM1) (hb.mono Subset.rfl hM1)
      (hc.mono Subset.rfl hM1) hu2
    refine (HolderFunctions.norm_le (f := (L₁ - L₀) u)
      (holderBound_restrict_iff.2 (h2.sub h1))).trans (le_of_eq (by ring))
  rw [add_sub_cancel] at hsurj
  obtain ⟨u, hu⟩ := hsurj (HolderFunctions.mk (fun x ↦ f x) (holderBound_restrict_iff.2 hf))
  refine ⟨u, ⟨u.2.1, fun x hx ↦ ?_⟩, u.2.2.1, u.2.2.2⟩
  exact congrArg (fun k : HolderFunctions α (Ω : Set (𝔼 d)) ℝ ↦ k ⟨x, hx⟩) hu

/-- **Existence and uniqueness for the Dirichlet problem.** Let `Ω` be a bounded open set with a
boundary of class `C^{2,α}`, `α ∈ (0, 1)`, let `A`, `b`, `c` and `f` be bounded in `C^α(Ω)`, where
`A` is symmetric and elliptic and `c ≤ 0`, and let `g` be bounded in `C^{2,α}(Ω)`. There is a
solution of `tr(A D²u) + b·∇u + c u = f` in `Ω` which is bounded in `C^{2,α}(Ω)` and for which
`u − g` tends to zero at the boundary. It is unique among all classical solutions. -/
theorem existsUnique_dirichlet (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) (hlam : 0 < lam) {M N K : ℝ}
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c f g : (𝔼 d) → ℝ}
    (hlow : ∀ x ∈ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hsym : ∀ x ∈ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η))
    (hA : HolderBound α M A Ω) (hb : HolderBound α M b Ω) (hc : HolderBound α M c Ω)
    (hc0 : ∀ x ∈ Ω, c x ≤ 0) (hf : HolderBound α N f Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hgK : HolderTwoBound α K g Ω) :
    ∃ u, IsClassicalSolution Ω A b c f u ∧ (∃ K', HolderTwoBound α K' u Ω) ∧
      (∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun y ↦ u y - g y) (𝓝[Ω] x) (𝓝 0)) ∧
      ∀ v, IsClassicalSolution Ω A b c f v →
        (∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto (fun y ↦ v y - g y) (𝓝[Ω] x) (𝓝 0)) →
          EqOn v u Ω := by
  obtain ⟨w, hw, ⟨K', hK'⟩, hw0⟩ := exists_isClassicalSolution_of_zero_boundary hΩb hα hα1 hbd hlam
    hlow hsym hA hb hc hc0 (hf.sub (holderBound_ellipticOperator hA hb hc hgK))
  have hu : IsClassicalSolution Ω A b c f fun x ↦ w x + g x := by
    refine ⟨hw.contDiffOn.add hg, fun x hx ↦ ?_⟩
    have h1 : ellipticOperator A b c w x = f x - ellipticOperator A b c g x := hw.equation x hx
    exact (ellipticOperator_add Ω.isOpen hw.contDiffOn hg hx).trans (by rw [h1]; ring)
  refine ⟨_, hu, ⟨_, hK'.add Ω.isOpen hw.contDiffOn hg hgK⟩, fun x hx ↦ by simpa using hw0 x hx,
    fun v hv hv0 ↦ hv.eqOn Ω.isOpen hΩb hlam hlow hb.norm_le hc0 hu fun x hx ↦ ?_⟩
  have h1 := (hv0 x hx).sub (hw0 x hx)
  rw [sub_zero] at h1
  exact h1.congr fun y ↦ by ring

end EllipticRegularity
