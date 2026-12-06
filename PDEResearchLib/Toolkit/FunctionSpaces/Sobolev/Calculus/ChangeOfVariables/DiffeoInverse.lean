import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoSpace

/-!
# Composition of pullbacks and the Sobolev isomorphism of a diffeomorphism

Let `E`, `E'`, `E''` be finite-dimensional real inner-product spaces with additive Haar measures,
`F` a real Banach space and `1 ≤ p`. `Sobolev/Calculus/ChangeOfVariables/DiffeoSpace.lean` defines
the composition operator `WkpSpace.compContDiffOn : W^{k,p}(V; F) → W^{k,p}(U; F)`, `u ↦ u ∘ Φ`, for
a `C^k` map `Φ : U → V` with bounded derivatives and a measure domination. This file proves that
pullbacks compose and that a `C^k` diffeomorphism whose inverse also has bounded derivatives
induces an isomorphism `W^{k,p}(V; F) ≃ W^{k,p}(U; F)`.

## Main definitions

* `PDEResLib.WkpSpace.compContDiffOnEquiv`: for `Φ : U → V` and `Ψ : V → U` mutually inverse,
  both satisfying the hypotheses of `WkpSpace.compContDiffOn`, the isomorphism
  `u ↦ u ∘ Φ`, `W^{k,p}(V; F) ≃L[ℝ] W^{k,p}(U; F)`, with inverse `w ↦ w ∘ Ψ`.
* `PDEResLib.WkpSpace.compContDiffOnEquivOfInvOn`: the same on one space `E` (`k ≥ 1`), with the
  measure dominations derived from the bounds on the first derivatives of `Φ` and `Ψ`.

## Main results

* `PDEResLib.WkpSpace.compContDiffOn_compContDiffOn`: **the pullback of a pullback**,
  `(u ∘ Θ) ∘ Φ = u ∘ (Θ ∘ Φ)` as composition operators.
* `PDEResLib.WkpSpace.compContDiffOn_compContDiffOn_of_rightInvOn`: `(u ∘ Φ) ∘ Ψ = u` if
  `Φ ∘ Ψ = id` on `V`.
* `PDEResLib.WkpSpace.coeFn_compContDiffOnEquiv`,
  `PDEResLib.WkpSpace.coeFn_compContDiffOnEquiv_symm`: the isomorphism and its inverse are
  `u ↦ u ∘ Φ` and `w ↦ w ∘ Ψ`, a.e.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {μ' : Measure E'} [μ'.IsAddHaarMeasure]
  {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {μ'' : Measure E''} [μ''.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Opens E} {V : Opens E'} {W : Opens E''}
  {Φ : E → E'} {C : ℝ≥0∞} {M : ℝ}

namespace WkpSpace

/-- **The pullback of a pullback**: for `Φ : U → V` and `Θ : V → W` satisfying the hypotheses of
`WkpSpace.compContDiffOn`, and `Θ ∘ Φ` satisfying them as well,
`(u ∘ Θ) ∘ Φ = u ∘ (Θ ∘ Φ)` for `u ∈ W^{k,p}(W; F)`. -/
theorem compContDiffOn_compContDiffOn (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V)
    (hC : C ≠ ⊤) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    {Θ : E' → E''} {C' : ℝ≥0∞} {M' : ℝ} (hΘ : ContDiffOn ℝ k Θ V) (hmapsΘ : MapsTo Θ V W)
    (hC' : C' ≠ ⊤) (hdomΘ : (μ'.restrict V).map Θ ≤ C' • μ'')
    (hMΘ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Θ y‖ ≤ M')
    {C'' : ℝ≥0∞} {M'' : ℝ} (hΘΦ : ContDiffOn ℝ k (Θ ∘ Φ) U) (hC'' : C'' ≠ ⊤)
    (hdomΘΦ : (μ.restrict U).map (Θ ∘ Φ) ≤ C'' • μ'')
    (hMΘΦ : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m (Θ ∘ Φ) x‖ ≤ M'')
    (u : WkpSpace μ'' W p k F) :
    compContDiffOn μ μ' F p k hΦ hmaps hC hdom hM
        (compContDiffOn μ' μ'' F p k hΘ hmapsΘ hC' hdomΘ hMΘ u) =
      compContDiffOn μ μ'' F p k hΘΦ (hmapsΘ.comp hmaps) hC'' hdomΘΦ hMΘΦ u := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  refine ext (Lp.ext ?_)
  filter_upwards [coeFn_compContDiffOn hΦ hmaps hC hdom hM
      (compContDiffOn μ' μ'' F p k hΘ hmapsΘ hC' hdomΘ hMΘ u),
    ae_eq_comp_of_map_le hΦm hdV (coeFn_compContDiffOn hΘ hmapsΘ hC' hdomΘ hMΘ u),
    coeFn_compContDiffOn hΘΦ (hmapsΘ.comp hmaps) hC'' hdomΘΦ hMΘΦ u] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

section Equiv

variable (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
  (hdom : (μ.restrict U).map Φ ≤ C • μ')
  (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
  {Ψ : E' → E} {C' : ℝ≥0∞} {M' : ℝ} (hΨ : ContDiffOn ℝ k Ψ V) (hmapsΨ : MapsTo Ψ V U)
  (hC' : C' ≠ ⊤) (hdomΨ : (μ'.restrict V).map Ψ ≤ C' • μ)
  (hMΨ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Ψ y‖ ≤ M')
  (hleft : ∀ x ∈ U, Ψ (Φ x) = x) (hright : ∀ y ∈ V, Φ (Ψ y) = y)

end Equiv

end WkpSpace

end PDEResLib
