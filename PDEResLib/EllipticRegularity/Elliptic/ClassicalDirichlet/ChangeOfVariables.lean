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

/-- **The Hölder bounds of the transformed coefficients** `T A Tᵀ` and `T b + ∑_i D(e_i, A e_i)` on
a metric space, from the bounds `P` of `T` and `D` and the bounds `Q` of `A`, `b` and `c`. -/
theorem exists_holderBound_push {X : Type*} [PseudoMetricSpace X] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (α P Q : ℝ) :
    ∃ M', ∀ (S : Set X) (T A : X → E →L[ℝ] E) (D : X → E →L[ℝ] E →L[ℝ] E) (b : X → E) (c : X → ℝ),
      HolderBound α P T S → HolderBound α P D S → HolderBound α Q A S → HolderBound α Q b S →
      HolderBound α Q c S → HolderBound α M' (fun x ↦ pushMatrix (T x) (A x)) S ∧
      HolderBound α M' (fun x ↦ T x (b x) + ∑ i, D x (stdOrthonormalBasis ℝ E i)
        (A x (stdOrthonormalBasis ℝ E i))) S ∧ HolderBound α M' c S := by
  set e := stdOrthonormalBasis ℝ E with he
  set C₁ := 2 * (P * (2 * (Q * P))) with hC₁
  set C₂ := 2 * (P * Q) + ∑ i, 2 * (P * ‖e i‖ * (Q * ‖e i‖)) with hC₂
  refine ⟨|C₁| + |C₂| + |Q|, fun S T A D b c hT hD hA hb hc ↦ ⟨?_, ?_, hc.mono Subset.rfl ?_⟩⟩
  · have hT' : HolderBound α P (fun x ↦ ContinuousLinearMap.adjoint (T x)) S := by
      refine ⟨hT.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · rw [LinearIsometryEquiv.norm_map]
        exact hT.norm_le x hx
      · rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact hT.norm_sub_le x hx y hy
    exact (hT.comp_clm (hA.comp_clm hT')).mono Subset.rfl
      (by linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg Q])
  · exact ((hT.clm_apply hb).add (HolderBound.sum Finset.univ fun i _ ↦
      (hD.clm_apply_const (e i)).clm_apply (hA.clm_apply_const (e i)))).mono Subset.rfl
        (by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg Q])
  · linarith [le_abs_self Q, abs_nonneg C₁, abs_nonneg C₂]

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

/-- The bounds of the maps of a chart on the two sides, inside the domain. -/
theorem BoundaryChart.exists_bounds_inter (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧ HolderTwoBound α M Φ.toFun (Φ.nbhd Φ.radius ∩ Ω) ∧
      HolderTwoBound α M Φ.invFun (Φ.flatBall Φ.radius ∩ Φ.halfSpace) ∧
      ∀ x ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace, ∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace,
        dist (Φ.invFun x) (Φ.invFun y) ≤ L * dist x y := by
  obtain ⟨M, L, hM, hL, hΦ, hΨ, -, h⟩ := Φ.exists_bounds hα hα1 Φ.radius
  exact ⟨M, L, hM, hL, hΦ.mono inter_subset_left le_rfl, hΨ.mono inter_subset_left le_rfl,
    fun x hx y hy ↦ h x hx.1 y hy.1⟩

/-- The matrix on the flat side is symmetric. -/
theorem BoundaryChart.inner_matrix_comm {y : 𝔼 d}
    (h : ∀ ξ η, inner ℝ (A (Φ.invFun y) ξ) η = inner ℝ ξ (A (Φ.invFun y) η)) (ξ η : 𝔼 d) :
    inner ℝ (Φ.matrix A y ξ) η = inner ℝ ξ (Φ.matrix A y η) := by
  rw [BoundaryChart.matrix, inner_pushMatrix, h, real_inner_comm, ← inner_pushMatrix,
    real_inner_comm]

/-- **The ellipticity of the matrix on the flat side.** -/
theorem BoundaryChart.exists_matrix_lower (hα : 0 < α) (hα1 : α ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    ∃ lam', 0 < lam' ∧ ∀ (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d), ∀ y ∈ Φ.flatBall Φ.radius ∩ Φ.halfSpace,
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A (Φ.invFun y) ξ) ξ) →
        ∀ ξ, lam' * ‖ξ‖ ^ 2 ≤ inner ℝ (Φ.matrix A y ξ) ξ := by
  obtain ⟨M₁, L, hM₁, -, -, hΨ, -⟩ := Φ.exists_bounds_inter hα hα1
  refine ⟨lam / (M₁ + 1) ^ 2, by positivity, fun A y hy hlow ξ ↦ ?_⟩
  rw [BoundaryChart.matrix, inner_pushMatrix]
  refine le_trans ?_ (hlow _)
  set T := fderiv ℝ Φ.toFun (Φ.invFun y) with hT
  set T' := fderiv ℝ Φ.invFun y with hT'
  have h3 : ‖ξ‖ ≤ (M₁ + 1) * ‖ContinuousLinearMap.adjoint T ξ‖ := by
    have h4 : ContinuousLinearMap.adjoint T' (ContinuousLinearMap.adjoint T ξ) = ξ := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        Φ.fderiv_comp_fderiv_invFun, ContinuousLinearMap.adjoint_id]
      rfl
    conv_lhs => rw [← h4]
    refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
    rw [LinearIsometryEquiv.norm_map]
    exact (hΨ.one.norm_le y hy).trans (by linarith)
  calc lam / (M₁ + 1) ^ 2 * ‖ξ‖ ^ 2 ≤
        lam / (M₁ + 1) ^ 2 * ((M₁ + 1) * ‖ContinuousLinearMap.adjoint T ξ‖) ^ 2 := by gcongr
    _ = _ := by field_simp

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
  obtain ⟨M₁, L, hM₁, hL, hΦ, -, hΨL⟩ := Φ.exists_bounds_inter hα hα1
  obtain ⟨lam', hlam', hlow'⟩ := Φ.exists_matrix_lower hα hα1 hlam
  obtain ⟨M', hM'⟩ := exists_holderBound_push (X := 𝔼 d) (𝔼 d) α ((1 + L ^ α) * M₁)
    ((1 + L ^ α) * M)
  have hmaps := Φ.mapsTo_invFun le_rfl
  exact ⟨lam', M', hlam', fun A b c hlow hsym hA hb hc ↦
    ⟨fun y hy ↦ hlow' A y hy (hlow _ (hmaps hy)),
      fun y hy ↦ Φ.inner_matrix_comm (hsym _ (hmaps hy)),
      hM' _ _ _ _ _ _ (hΦ.one.comp_of_lipschitz hα.le hmaps hL hΨL)
        (hΦ.two.comp_of_lipschitz hα.le hmaps hL hΨL) (hA.comp_of_lipschitz hα.le hmaps hL hΨL)
        (hb.comp_of_lipschitz hα.le hmaps hL hΨL) (hc.comp_of_lipschitz hα.le hmaps hL hΨL)⟩⟩

end EllipticRegularity
