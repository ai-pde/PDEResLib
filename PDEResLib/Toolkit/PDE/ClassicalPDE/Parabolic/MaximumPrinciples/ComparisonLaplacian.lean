import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.MaximumPrinciples.WeakMaximumPrinciple
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Invariance

/-!
# The parabolic comparison principle in Mathlib's `Δ`, on any finite-dimensional inner product space

The parabolic maximum-principle layer
(`PDE/Equations/Parabolic/MaximumPrinciples/WeakMaximumPrinciple.lean`) is stated on
`EuclideanSpace ℝ (Fin n)` with the coordinate Laplacian `Parabolic.spatialLaplacian` (the trace
`Σᵢ ∂ᵢᵢ` spelled through `Elliptic.hessianEntry`).  This file

* describes second derivatives, closures and frontiers under linear equivalences;
* states the comparison principle with equal lateral values for the heat equation `u_t = Δ u` on an
  arbitrary finite-dimensional real inner product space (`Parabolic.comparison_laplacian`). The weak
  maximum principle and the general comparison principle on such a space
  (`Parabolic.weak_max_principle_laplacian`, `Parabolic.comparison_le_laplacian`) are proved
  directly in `WeakMaximumPrinciple.lean`.
-/

open Real Set Filter InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

/-! ### Second derivatives and the Laplacian under linear equivalences -/

section Transport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Precomposition with a continuous linear equivalence: the iterated derivative of `f ∘ g` is the
iterated derivative of `f` at `g x`, composed with `g` in every slot (unconditionally). -/
theorem ContinuousLinearEquiv.iteratedFDeriv_comp_right' (g : G ≃L[𝕜] E) (f : E → F) (x : G)
    (i : ℕ) :
    iteratedFDeriv 𝕜 i (f ∘ g) x =
      (iteratedFDeriv 𝕜 i f (g x)).compContinuousLinearMap fun _ ↦ (g : G →L[𝕜] E) := by
  have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g x)) i
  simpa [iteratedFDerivWithin_univ] using h

/-- The second derivative of `f ∘ g` evaluated on a pair of vectors. -/
theorem ContinuousLinearEquiv.iteratedFDeriv_two_comp_right_apply (g : G ≃L[𝕜] E) (f : E → F)
    (x : G) (h k : G) :
    iteratedFDeriv 𝕜 2 (f ∘ g) x ![h, k] = iteratedFDeriv 𝕜 2 f (g x) ![g h, g k] := by
  rw [g.iteratedFDeriv_comp_right' f x 2, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

end Transport

namespace Parabolic

/-! ### Linear isometries and the comparison principle -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Membership in the closure of the image of a set under a linear isometry equivalence. -/
theorem mem_closure_image_linearIsometryEquiv_iff [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E')
    {U : Set E} {y : E'} : y ∈ closure (e '' U) ↔ e.symm y ∈ closure U := by
  have h : e '' closure U = closure (e '' U) := e.toHomeomorph.image_closure U
  rw [← h]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨e.symm y, h, by simp⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Membership in the frontier of the image of a set under a linear isometry equivalence. -/
theorem mem_frontier_image_linearIsometryEquiv_iff [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E')
    {U : Set E} {y : E'} : y ∈ frontier (e '' U) ↔ e.symm y ∈ frontier U := by
  have h : e '' frontier U = frontier (e '' U) := e.toHomeomorph.image_frontier U
  rw [← h]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨e.symm y, h, by simp⟩

/-- **Comparison principle** (equal lateral values) for `u_t = Δu` in Mathlib's `Δ`. -/
theorem comparison_laplacian {U : Set E}
    (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T) {u₁ u₂ : E → ℝ → ℝ}
    (h₁_cont : ContinuousOn (fun p : E × ℝ ↦ u₁ p.1 p.2) (closure U ×ˢ Icc 0 T))
    (h₂_cont : ContinuousOn (fun p : E × ℝ ↦ u₂ p.1 p.2) (closure U ×ˢ Icc 0 T))
    (h₁_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (h₂_space : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y ↦ u₂ y t) x)
    (h₁_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₁ x) (Δ (fun y ↦ u₁ y t) x) t)
    (h₂_heat : ∀ x ∈ U, ∀ t ∈ Ioc 0 T, HasDerivAt (u₂ x) (Δ (fun y ↦ u₂ y t) x) t)
    (hinit : ∀ x ∈ closure U, u₁ x 0 ≤ u₂ x 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t) :
    ∀ x ∈ closure U, ∀ t ∈ Icc 0 T, u₁ x t ≤ u₂ x t :=
  comparison_le_laplacian hUopen hUbdd hUne hT h₁_cont h₂_cont h₁_space h₂_space h₁_heat h₂_heat
    hinit (fun x hx t ht ↦ le_of_eq (hlat x hx t ht))

end General

end Parabolic
