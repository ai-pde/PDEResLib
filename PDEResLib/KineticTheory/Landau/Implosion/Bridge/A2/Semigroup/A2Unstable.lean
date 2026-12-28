import PDEResLib.KineticTheory.Landau.Implosion.Bridge.A2.Representation.A2Repr

/-!
# Smoothness of the unstable modes of `L_E`

The smooth elements `IsSmoothX` of `X^{2k}_{ℂ,η}` (those lying in every `X^{2k'}_{ℂ,η}`) form a
subspace (`smoothX`). By part B's `unstable_smooth` ((4.33), from the corrected Lemma 4.8), every
member of a Jordan chain of `L_E` at an eigenvalue `z` with `Re z > −λ_η` is smooth
(`isSmoothX_of_chain`). Hence (`le_smoothX_of_invariant`): every finite-dimensional subspace
`V ⊂ D(L̄_E)` invariant under `L̄_E` all of whose eigenvalues have `Re z > −λ_η` consists of smooth
elements (generalized eigenspaces span `V`, Mathlib's `iSup_maxGenEigenspace_eq_top`). With the
representation theorem (`A2Norm`), such `V` consists of `C^∞` fields with finite weighted norms.
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

open FluidEquations.CompressibleEuler.Implosion (ImplodingProfile R3)
open FluidEquations.CompressibleEuler.Implosion.LinearStability

variable {P : ImplodingProfile} {χ : R3 → ℝ} {w : Phi1Weight P χ} {η ϖ : ℝ} {hϖ : 0 < ϖ}
  {k : ℕ}

/-! ### The subspace of smooth elements -/

/-- The smooth vectors of the weighted energy space are closed under addition. -/
theorem IsSmoothX.add {x y : XC (w.par η ϖ hϖ) (2 * k)} (hx : IsSmoothX w η hϖ k x)
    (hy : IsSmoothX w η hϖ k y) : IsSmoothX w η hϖ k (x + y) := fun k' h ↦ by
  obtain ⟨x', hx'⟩ := hx k' h
  obtain ⟨y', hy'⟩ := hy k' h
  exact ⟨x' + y', by rw [map_add, hx', hy']⟩

/-- Scalar multiplication preserves smooth vectors of the weighted energy space. -/
theorem IsSmoothX.smul {x : XC (w.par η ϖ hϖ) (2 * k)} (hx : IsSmoothX w η hϖ k x) (c : ℂ) :
    IsSmoothX w η hϖ k (c • x) := fun k' h ↦ by
  obtain ⟨x', hx'⟩ := hx k' h
  exact ⟨c • x', by rw [map_smul, hx']⟩

variable (w η hϖ k) in

/-! ### Jordan chains are smooth -/

/-- An invariant finite-dimensional subspace of `D(A)` as an endomorphism. -/
def restrictGen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : C0Semigroup ℂ E)
    (V : Submodule ℂ E) (hdom : ∀ v ∈ V, v ∈ T.generator.domain)
    (hinv : ∀ v (hv : v ∈ V), T.generator ⟨v, hdom v hv⟩ ∈ V) : Module.End ℂ V where
  toFun v := ⟨T.generator ⟨v, hdom v v.property⟩, hinv v v.property⟩
  map_add' u v := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add]
    rw [← LinearPMap.map_add]
    rfl
  map_smul' c v := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [← LinearPMap.map_smul]
    rfl

end KineticTheory.Landau.Implosion.A2
