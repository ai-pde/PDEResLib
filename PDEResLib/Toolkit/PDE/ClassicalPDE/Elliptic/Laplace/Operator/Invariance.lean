import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Invariance of the Laplacian under isometries, translations and similarities

For Mathlib's Laplacian `Δ` on finite-dimensional real inner product spaces, with values in an
arbitrary real normed space `F` where possible.

## Main results

* `PDEResLib.Laplace.laplacian_comp_linearIsometryEquiv`: `Δ(u ∘ A)(x) = (Δu)(A x)` for a linear
  isometry equivalence `A : E' ≃ₗᵢ[ℝ] E` (orthogonal invariance), unconditionally;
  `PDEResLib.Laplace.laplacian_comp_linearIsometryEquiv_eq_zero`,
  `PDEResLib.Laplace.harmonicAt_comp_linearIsometryEquiv`: linear isometries carry harmonic
  functions to harmonic functions;
* `PDEResLib.Laplace.laplacian_comp_add_right`: translation invariance
  `Δ(u(· + a))(x) = (Δu)(x + a)`, and `PDEResLib.Laplace.laplacian_comp_sub_left`: reflection
  invariance `Δ(u(x − ·))(t) = (Δu)(x − t)`, unconditionally;
* `PDEResLib.Laplace.laplacian_comp_const_smul`: the dilation rule `Δ(u(c •))(x) = c² Δu(c • x)`
  (`c ≠ 0`);
* `PDEResLib.Laplace.laplacian_comp_const_smul_linearIsometryEquiv`: the similarity rule
  `Δ(u(c • A ·))(x) = c² Δu(c • A x)`, and the harmonicity transfer
  `PDEResLib.Laplace.laplacian_comp_const_smul_linearIsometryEquiv_eq_zero`;
* pull-back of the "closure-form" Dirichlet hypotheses (`C²` and harmonic in `D`, bounded in `D`,
  continuous on `closure D \ V`) along a similarity: `contDiffOn_comp_preimage`,
  `laplacian_comp_const_smul_linearIsometryEquiv_eq_zero_on`, `bounded_comp_preimage`,
  `continuousOn_comp_closure_preimage_diff`.

The dilation `y ↦ c • y` is Mathlib's `ContinuousLinearEquiv.smulLeft` at the unit `c`.
-/

namespace PDEResLib.Laplace

section Isometry

open InnerProductSpace Laplacian

variable {E E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Orthogonal invariance of the Laplacian:** `Δ(u ∘ A)(x) = (Δu)(A x)` for a linear isometry
equivalence `A` (unconditionally). -/
theorem laplacian_comp_linearIsometryEquiv (u : E → F) (A : E' ≃ₗᵢ[ℝ] E) (x : E') :
    Δ (u ∘ A) x = Δ u (A x) := by
  set b := stdOrthonormalBasis ℝ E' with hb
  have h1 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ A) b) x
  have h2 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (b.map A)) (A x)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp := A.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (Set.mem_univ (A.toContinuousLinearEquiv x)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hcomp
  have hfun : (u ∘ A) = u ∘ A.toContinuousLinearEquiv := rfl
  rw [hfun, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j
  fin_cases j <;> simp [OrthonormalBasis.map_apply]

/-- Linear isometries carry harmonic points to harmonic points: `Δu(A x) = 0` gives
`Δ(u ∘ A)(x) = 0`. -/
theorem laplacian_comp_linearIsometryEquiv_eq_zero {u : E → F} (A : E' ≃ₗᵢ[ℝ] E) {x : E'}
    (h : Δ u (A x) = 0) : Δ (u ∘ A) x = 0 := by
  rw [laplacian_comp_linearIsometryEquiv, h]

/-- Harmonicity is preserved by composition with a linear isometry on the right. -/
theorem harmonicAt_comp_linearIsometryEquiv {u : E → F} (A : E' ≃ₗᵢ[ℝ] E) {x : E'}
    (hu : HarmonicAt u (A x)) : HarmonicAt (u ∘ A) x := by
  refine ⟨hu.1.comp x A.contDiff.contDiffAt, ?_⟩
  filter_upwards [A.continuous.continuousAt.eventually hu.2] with y hy
  rw [laplacian_comp_linearIsometryEquiv]
  exact hy

/-- **Translation invariance of the Laplacian:** `Δ(u(· + a))(x) = (Δu)(x + a)`
(unconditionally). -/
theorem laplacian_comp_add_right (u : E → F) (a x : E) :
    Δ (fun y ↦ u (y + a)) x = Δ u (x + a) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (fun y ↦ u (y + a))) x,
    congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u) (x + a)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_comp_add_right]

/-- The Laplacian commutes with the reflection `s ↦ x − s`: `Δ(u(x − ·))(t) = (Δu)(x − t)`
(unconditionally). -/
theorem laplacian_comp_sub_left (u : E → F) (x t : E) :
    Δ (fun s ↦ u (x - s)) t = Δ u (x - t) := by
  have h : (fun s ↦ u (x - s)) = fun s ↦ (u ∘ LinearIsometryEquiv.neg ℝ) (s + -x) := by
    funext s
    change u (x - s) = u (-(s + -x))
    rw [neg_add_rev, neg_neg, sub_eq_add_neg]
  rw [h, laplacian_comp_add_right, laplacian_comp_linearIsometryEquiv]
  change Δ u (-(t + -x)) = Δ u (x - t)
  rw [neg_add_rev, neg_neg, sub_eq_add_neg]

end Isometry

section Similarity

open InnerProductSpace Laplacian Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Dilation rule** for the Laplacian: `Δ(u(c •))(x) = c² Δu(c • x)` for `c ≠ 0`. -/
theorem laplacian_comp_const_smul (u : E → ℝ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    Δ (fun y ↦ u (c • y)) x = c ^ 2 * Δ u (c • x) := by
  set b := stdOrthonormalBasis ℝ E with hb
  have h1 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ u (c • y)) b) x
  have h2 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) (c • x)
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc) with hL
  have hLy : ∀ y, L y = c • y := fun y ↦ by simp [hL]
  have hcomp := L.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (Set.mem_univ (L x)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hcomp
  have hfun : (fun y ↦ u (c • y)) = u ∘ L := funext fun y ↦ by simp [hLy]
  rw [hfun, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : (fun j ↦ (L : E →L[ℝ] E) (![b i, b i] j)) = fun j ↦ c • ![b i, b i] j := by
    ext j
    exact hLy _
  rw [hv, ContinuousMultilinearMap.map_smul_univ, hLy]
  simp [sq]

/-- **Similarity rule** for the Laplacian: for a linear isometry `A` and a ratio `c ≠ 0`,
`Δ(u(c • A ·))(x) = c² Δu(c • A x)`. -/
theorem laplacian_comp_const_smul_linearIsometryEquiv (u : E → ℝ) {c : ℝ} (hc : c ≠ 0)
    (A : E ≃ₗᵢ[ℝ] E) (x : E) :
    Δ (fun y ↦ u (c • A y)) x = c ^ 2 * Δ u (c • A x) := by
  have hfun : (fun y ↦ u (c • A y)) = fun y ↦ (u ∘ A) (c • y) := by
    funext y
    simp [Function.comp]
  rw [hfun, laplacian_comp_const_smul (u ∘ A) hc, laplacian_comp_linearIsometryEquiv,
    LinearIsometryEquiv.map_smul]

/-- Harmonic functions are carried to harmonic functions by similarities. -/
theorem laplacian_comp_const_smul_linearIsometryEquiv_eq_zero {u : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    (A : E ≃ₗᵢ[ℝ] E) {x : E} (h : Δ u (c • A x) = 0) : Δ (fun y ↦ u (c • A y)) x = 0 := by
  rw [laplacian_comp_const_smul_linearIsometryEquiv u hc A, h, mul_zero]

/-- Harmonicity in `D` pulls back to harmonicity in the preimage of `D` under a similarity. -/
theorem laplacian_comp_const_smul_linearIsometryEquiv_eq_zero_on {u : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    (A : E ≃ₗᵢ[ℝ] E) {D : Set E} (h : ∀ p ∈ D, Δ u p = 0) :
    ∀ p ∈ (fun y ↦ c • A y) ⁻¹' D, Δ (fun y ↦ u (c • A y)) p = 0 :=
  fun _ hp ↦ laplacian_comp_const_smul_linearIsometryEquiv_eq_zero hc A (h _ hp)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The similarity `y ↦ c • A y` is smooth. -/
theorem contDiff_const_smul_linearIsometryEquiv [NormedSpace ℝ E]
    (c : ℝ) (A : E ≃ₗᵢ[ℝ] E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : E ↦ c • A y) :=
  A.toContinuousLinearEquiv.contDiff.const_smul c

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The similarity `y ↦ c • A y` is continuous. -/
theorem continuous_const_smul_linearIsometryEquiv [NormedSpace ℝ E] (c : ℝ) (A : E ≃ₗᵢ[ℝ] E) :
    Continuous (fun y : E ↦ c • A y) :=
  A.continuous.const_smul c

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- `C²` regularity in `D` pulls back along a smooth map to its preimage. -/
theorem contDiffOn_comp_preimage [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F → E} (hT : ContDiff ℝ 2 T) {u : E → ℝ} {D : Set E}
    (hu : ContDiffOn ℝ 2 u D) : ContDiffOn ℝ 2 (u ∘ T) (T ⁻¹' D) :=
  hu.comp hT.contDiffOn (mapsTo_preimage T D)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Boundedness on `D` pulls back to the preimage of `D`. -/
theorem bounded_comp_preimage {F : Type*} (T : F → E) {u : E → ℝ} {D : Set E}
    (hu : ∃ M : ℝ, ∀ p ∈ D, |u p| ≤ M) : ∃ M : ℝ, ∀ p ∈ T ⁻¹' D, |(u ∘ T) p| ≤ M := by
  obtain ⟨M, hM⟩ := hu
  exact ⟨M, fun p hp ↦ hM _ hp⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Continuity on `closure D \ V` pulls back along a continuous map to
`closure (T⁻¹ D) \ T⁻¹ V`. -/
theorem continuousOn_comp_closure_preimage_diff {F : Type*} [TopologicalSpace F] {T : F → E}
    (hT : Continuous T) {u : E → ℝ} {D V : Set E} (hu : ContinuousOn u (closure D \ V)) :
    ContinuousOn (u ∘ T) (closure (T ⁻¹' D) \ T ⁻¹' V) := by
  refine hu.comp hT.continuousOn ?_
  rintro p ⟨hp, hpV⟩
  exact ⟨hT.closure_preimage_subset D hp, hpV⟩

end Similarity

end PDEResLib.Laplace
