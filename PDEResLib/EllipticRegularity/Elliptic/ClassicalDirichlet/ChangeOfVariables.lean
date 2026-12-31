import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.BoundaryChart
import PDEResLib.EllipticRegularity.Elliptic.Schauder.DifferenceQuotients

/-!
# Elliptic operators under changes of variables

If `u = w ∘ Φ`, then `tr(A D²u) + b·∇u + c u` at `x` is the operator with the matrix `T A Tᵀ`,
`T = DΦ(x)`, and the drift `T b + ∑_i D²Φ(e_i, A e_i)`, applied to `w` at `Φ(x)`.

## Main definitions

* `pushMatrix T A`: the matrix `T A Tᵀ`.
* `pushDrift Φ A b`: the drift of the transformed operator.
* `BoundaryChart.matrix`, `BoundaryChart.drift`: the coefficients on the flat side of a chart.

## Main results

* `operator_comp`: the change of variables.
* `IsClassicalSolution.comp_invFun`: classical solutions on the flat side of a chart.
* `BoundaryChart.exists_coeff_bounds`: the bounds of the coefficients on the flat side.
-/

open Metric Set Filter TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The matrix `T A Tᵀ`. -/
def pushMatrix (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp (ContinuousLinearMap.adjoint T))

/-- The quadratic form of the transformed matrix. -/
theorem inner_pushMatrix (T A : E →L[ℝ] E) (x y : E) : inner ℝ (pushMatrix T A x) y =
    inner ℝ (A (ContinuousLinearMap.adjoint T x)) (ContinuousLinearMap.adjoint T y) :=
  (ContinuousLinearMap.adjoint_inner_right T _ _).symm

/-- The trace with the transformed matrix. -/
theorem hessianTrace_pushMatrix (T A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    hessianTrace (pushMatrix T A) B = ∑ i, B (T (stdOrthonormalBasis ℝ E i))
      (T (A (stdOrthonormalBasis ℝ E i))) := by
  set e := stdOrthonormalBasis ℝ E with he
  have h1 : ∀ i, B (T (e i)) (T (A (e i))) =
      ∑ j, inner ℝ (e j) (T (e i)) * B (e j) (T (A (e i))) := fun i ↦ by
    conv_lhs => rw [← e.sum_repr' (T (e i))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm, hessianTrace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : ContinuousLinearMap.adjoint T (e j) = ∑ i, inner ℝ (e j) (T (e i)) • e i := by
    conv_lhs => rw [← e.sum_repr' (ContinuousLinearMap.adjoint T (e j))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  change B (e j) (T (A (ContinuousLinearMap.adjoint T (e j)))) = _
  rw [h2]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The drift `DΦ b + ∑_i D²Φ(e_i, A e_i)` of the transformed operator. -/
def pushDrift (Φ : E → E) (A : E → E →L[ℝ] E) (b : E → E) (x : E) : E :=
  fderiv ℝ Φ x (b x) + ∑ i, fderiv ℝ (fderiv ℝ Φ) x (stdOrthonormalBasis ℝ E i)
    (A x (stdOrthonormalBasis ℝ E i))

/-- **The change of variables** for operators in non-divergence form. -/
theorem operator_comp {Φ : E → E} {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w (Φ x))
    (hΦ : ContDiffAt ℝ 2 Φ x) (A : E → E →L[ℝ] E) (b : E → E) :
    hessianTrace (A x) (fderiv ℝ (fderiv ℝ (w ∘ Φ)) x) + fderiv ℝ (w ∘ Φ) x (b x) =
      hessianTrace (pushMatrix (fderiv ℝ Φ x) (A x)) (fderiv ℝ (fderiv ℝ w) (Φ x)) +
        fderiv ℝ w (Φ x) (pushDrift Φ A b x) := by
  rw [hessianTrace_pushMatrix, hessianTrace, pushDrift,
    fderiv_comp x (hw.differentiableAt two_ne_zero) (hΦ.differentiableAt two_ne_zero)]
  simp only [fderiv_fderiv_comp_apply hw hΦ, Finset.sum_add_distrib, map_add, map_sum,
    ContinuousLinearMap.comp_apply]
  ring

end Operator

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ} {Ω : Set (𝔼 d)} {x₀ : 𝔼 d} (Φ : BoundaryChart α Ω x₀)
  {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c f u : (𝔼 d) → ℝ}

namespace BoundaryChart

/-- The matrix on the flat side of a chart. -/
def matrix (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (y : 𝔼 d) : (𝔼 d) →L[ℝ] 𝔼 d :=
  pushMatrix (fderiv ℝ Φ.toFun (Φ.invFun y)) (A (Φ.invFun y))

/-- The drift on the flat side of a chart. -/
def drift (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (y : 𝔼 d) : 𝔼 d :=
  pushDrift Φ.toFun A b (Φ.invFun y)

/-- A function is the composition of its transform with the chart. -/
theorem comp_invFun_comp_toFun {F : Type*} (u : (𝔼 d) → F) :
    (u ∘ Φ.invFun) ∘ Φ.toFun = u := funext fun x ↦ congrArg u (Φ.left_inv x)

end BoundaryChart

/-- **Classical solutions on the flat side of a chart.** -/
theorem IsClassicalSolution.comp_invFun (hΩ : IsOpen Ω) {r : ℝ} (hr : r ≤ Φ.radius)
    (h : IsClassicalSolution (Φ.nbhd r ∩ Ω) A b c f u) :
    IsClassicalSolution (Φ.flatBall r ∩ Φ.halfSpace) (Φ.matrix A) (Φ.drift A b)
      (c ∘ Φ.invFun) (f ∘ Φ.invFun) (u ∘ Φ.invFun) := by
  have hopen : IsOpen (Φ.nbhd r ∩ Ω) := (Φ.isOpen_nbhd r).inter hΩ
  have hw : ContDiffOn ℝ 2 (u ∘ Φ.invFun) (Φ.flatBall r ∩ Φ.halfSpace) :=
    h.contDiffOn.comp Φ.contDiff_invFun.contDiffOn (Φ.mapsTo_invFun hr)
  refine ⟨hw, fun y hy ↦ ?_⟩
  have hy' := Φ.right_inv y
  have hwy : ContDiffAt ℝ 2 (u ∘ Φ.invFun) (Φ.toFun (Φ.invFun y)) := by
    rw [hy']
    exact hw.contDiffAt ((Φ.isOpen_flat r).mem_nhds hy)
  have h1 := operator_comp hwy Φ.contDiff_toFun.contDiffAt A b
  rw [Φ.comp_invFun_comp_toFun, hy'] at h1
  have h2 := h.equation _ (Φ.mapsTo_invFun hr hy)
  rw [h1] at h2
  exact h2

/-- **The bounds of the coefficients on the flat side** depend only on the chart and on the bounds
of the coefficients. -/
theorem BoundaryChart.exists_coeff_bounds (hα : 0 < α) (hα1 : α ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (M : ℝ) :
    ∃ lam' M', 0 < lam' ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c : (𝔼 d) → ℝ),
      (∀ x ∈ Φ.nbhd Φ.radius ∩ Ω, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ) →
      (∀ x ∈ Φ.nbhd Φ.radius ∩ Ω, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      HolderBound α M A (Φ.nbhd Φ.radius ∩ Ω) → HolderBound α M b (Φ.nbhd Φ.radius ∩ Ω) →
      HolderBound α M c (Φ.nbhd Φ.radius ∩ Ω) →
      (∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, ∀ ξ,
        lam' * ‖ξ‖ ^ 2 ≤ inner ℝ (Φ.matrix A y ξ) ξ) ∧
      (∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, ∀ ξ η,
        inner ℝ (Φ.matrix A y ξ) η = inner ℝ ξ (Φ.matrix A y η)) ∧
      HolderBound α M' (Φ.matrix A) (Φ.flatBall Φ.radius ∩ Φ.halfSpace) ∧
      HolderBound α M' (Φ.drift A b) (Φ.flatBall Φ.radius ∩ Φ.halfSpace) ∧
      HolderBound α M' (c ∘ Φ.invFun) (Φ.flatBall Φ.radius ∩ Φ.halfSpace) := by
  obtain ⟨M₁, L, hM₁, hL, hΦ, hΨ, -, hΨL⟩ := Φ.exists_bounds hα hα1 Φ.radius
  have hmaps := Φ.mapsTo_invFun le_rfl
  have hL' : ∀ x ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, ∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace,
      dist (Φ.invFun x) (Φ.invFun y) ≤ L * dist x y := fun x hx y hy ↦ hΨL x hx.1 y hy.1
  set K := 1 + L ^ α with hK
  have hK0 : 0 ≤ K := by positivity
  have e1 := (hΦ.one.mono (inter_subset_left (t := Ω)) le_rfl).comp_of_lipschitz hα.le hmaps hL hL'
  have e2 := (hΦ.two.mono (inter_subset_left (t := Ω)) le_rfl).comp_of_lipschitz hα.le hmaps hL hL'
  have e3 : HolderBound α (K * M₁) (fun y ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ Φ.toFun (Φ.invFun y))) (Φ.flatBall Φ.radius ∩ Φ.halfSpace) := by
    refine ⟨e1.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact e1.norm_le x hx
    · rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact e1.norm_sub_le x hx y hy
  set e := stdOrthonormalBasis ℝ (𝔼 d) with he
  set C₁ := 2 * (K * M₁ * (2 * (K * M * (K * M₁)))) with hC₁
  set C₂ := 2 * (K * M₁ * (K * M)) + ∑ i, 2 * (K * M₁ * ‖e i‖ * (K * M * ‖e i‖)) with hC₂
  refine ⟨lam / (M₁ + 1) ^ 2, |C₁| + |C₂| + |K * M|, by positivity,
    fun A b c hlow hsym hA hb hc ↦ ?_⟩
  have a1 := hA.comp_of_lipschitz hα.le hmaps hL hL'
  have a2 := hb.comp_of_lipschitz hα.le hmaps hL hL'
  have a3 := hc.comp_of_lipschitz hα.le hmaps hL hL'
  refine ⟨fun y hy ξ ↦ ?_, fun y hy ξ η ↦ ?_, ?_, ?_, ?_⟩
  · have hy1 := hmaps hy
    rw [BoundaryChart.matrix, inner_pushMatrix]
    refine le_trans ?_ (hlow _ hy1 _)
    set T := fderiv ℝ Φ.toFun (Φ.invFun y) with hT
    set T' := fderiv ℝ Φ.invFun y with hT'
    have h1 : T.comp T' = ContinuousLinearMap.id ℝ (𝔼 d) := by
      have h2 := fderiv_comp y (Φ.contDiff_toFun.differentiable two_ne_zero (Φ.invFun y))
        (Φ.contDiff_invFun.differentiable two_ne_zero y)
      rw [show Φ.toFun ∘ Φ.invFun = id from funext Φ.right_inv, fderiv_id] at h2
      exact h2.symm
    have h3 : ‖ξ‖ ≤ (M₁ + 1) * ‖ContinuousLinearMap.adjoint T ξ‖ := by
      have h4 : ContinuousLinearMap.adjoint T' (ContinuousLinearMap.adjoint T ξ) = ξ := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, h1,
          ContinuousLinearMap.adjoint_id]
        rfl
      calc ‖ξ‖ = ‖ContinuousLinearMap.adjoint T' (ContinuousLinearMap.adjoint T ξ)‖ := by rw [h4]
        _ ≤ ‖T'‖ * ‖ContinuousLinearMap.adjoint T ξ‖ := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ _ := by
            gcongr
            exact (hΨ.one.norm_le y hy.1).trans (by linarith)
    calc lam / (M₁ + 1) ^ 2 * ‖ξ‖ ^ 2 ≤
          lam / (M₁ + 1) ^ 2 * ((M₁ + 1) * ‖ContinuousLinearMap.adjoint T ξ‖) ^ 2 := by gcongr
      _ = _ := by field_simp
  · rw [BoundaryChart.matrix, inner_pushMatrix, hsym _ (hmaps hy), real_inner_comm,
      ← inner_pushMatrix, real_inner_comm]
  · refine (e1.comp_clm (a1.comp_clm e3)).mono Subset.rfl ?_
    linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg (K * M)]
  · refine ((e1.clm_apply a2).add (HolderBound.sum Finset.univ fun i _ ↦
      (e2.clm_apply_const (e i)).clm_apply (a1.clm_apply_const (e i)))).mono Subset.rfl ?_
    linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg (K * M)]
  · refine a3.mono Subset.rfl ?_
    linarith [le_abs_self (K * M), abs_nonneg C₁, abs_nonneg C₂]

end EllipticRegularity
