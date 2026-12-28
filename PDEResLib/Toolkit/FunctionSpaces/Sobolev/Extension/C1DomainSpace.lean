import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.CkDomainSpace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Basic

/-!
# The bounded extension operator `W^{1,p}(Ω) → W^{1,p}(E)` on bounded `C¹` domains

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`, `F` a
real Banach space and `1 ≤ p ≤ ∞`. For a bounded open set `Ω` with `C¹` boundary and an open
`V ⊇ closure Ω`, there are a continuous linear map `T : W^{1,p}(Ω; F) →L[ℝ] W^{1,p}(E; F)` with
`(T u)|_Ω = u` (Evans §5.4, Thm 1). This file is the case `k = n = 1` of
`Sobolev/Extension/CkDomainSpace.lean` (`WkpSpace.exists_extensions_of_hasCkBoundary`).

## Main results

* `PDEResLib.WkpSpace.exists_extension_of_hasCkBoundary`: there are a continuous linear
  `T : W^{1,p}(Ω; F) →L[ℝ] W^{1,p}(E; F)` and a compact `K ⊆ V` with `(T u)|_Ω = u` and
  `T u = 0` a.e. off `K`. In particular `‖T u‖ ≤ ‖T‖ ‖u‖`.
* `PDEResLib.WkpSpace.exists_extension_ball`: the case of a Euclidean ball (`C^∞` boundary,
  `hasCkBoundary_ball`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace Bornology Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extension of `W^{1,p}` from bounded `C¹` domains** (Evans §5.4, Thm 1), bundled form: for
a bounded open `Ω` with `C¹` boundary, an open `V ⊇ closure Ω` and `1 ≤ p ≤ ∞`, there are a
continuous linear operator `T : W^{1,p}(Ω; F) →L[ℝ] W^{1,p}(E; F)` and a compact `K ⊆ V` such
that `T u` restricts to `u` on `Ω` and vanishes a.e. outside `K`. -/
theorem WkpSpace.exists_extension_of_hasCkBoundary (hC : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {V : Set E} (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : WkpSpace μ Ω p 1 F →L[ℝ] WkpSpace μ ⊤ p 1 F) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      ∀ u, WkpSpace.restrict p 1 F le_top (T u) = u ∧ ∀ᵐ x ∂μ, x ∉ K → T u x = 0 := by
  have hC1 : HasCkBoundary ((1 : ℕ) : ℕ∞) (Ω : Set E) := by exact_mod_cast hC
  obtain ⟨T, K, hK, hKV, hT, -⟩ :=
    WkpSpace.exists_extensions_of_hasCkBoundary (μ := μ) (F := F) (p := p) hC1 hb hV hΩV
  exact ⟨T 1 le_rfl, K, hK, hKV, hT 1 le_rfl⟩

/-- **Extension of `W^{1,p}` from a ball**: for a Euclidean ball `B = ball c r` and `1 ≤ p ≤ ∞`
there are a continuous linear `T : W^{1,p}(B; F) →L[ℝ] W^{1,p}(E; F)` and a compact `K` with
`(T u)|_B = u` and `T u = 0` a.e. off `K`. -/
theorem WkpSpace.exists_extension_ball (c : E) (r : ℝ) :
    ∃ (T : WkpSpace μ ⟨ball c r, isOpen_ball⟩ p 1 F →L[ℝ] WkpSpace μ ⊤ p 1 F) (K : Set E),
      IsCompact K ∧ ∀ u, WkpSpace.restrict p 1 F le_top (T u) = u ∧
        ∀ᵐ x ∂μ, x ∉ K → T u x = 0 := by
  obtain ⟨T, K, hK, -, hT⟩ := WkpSpace.exists_extension_of_hasCkBoundary (μ := μ) (F := F)
    (p := p) (Ω := ⟨ball c r, isOpen_ball⟩) (hasCkBoundary_ball c r 1) isBounded_ball
    isOpen_univ (subset_univ _)
  exact ⟨T, K, hK, hT⟩

end PDEResLib
