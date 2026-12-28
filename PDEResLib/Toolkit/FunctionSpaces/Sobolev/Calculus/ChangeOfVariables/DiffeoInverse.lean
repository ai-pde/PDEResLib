import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoSpace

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

/-- **Pullback along a right inverse**: for `Φ : U → V` and `Ψ : V → U` satisfying the hypotheses
of `WkpSpace.compContDiffOn`, with `Φ ∘ Ψ = id` on `V`, `(u ∘ Φ) ∘ Ψ = u` for
`u ∈ W^{k,p}(V; F)`. -/
theorem compContDiffOn_compContDiffOn_of_rightInvOn (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    {Ψ : E' → E} {C' : ℝ≥0∞} {M' : ℝ} (hΨ : ContDiffOn ℝ k Ψ V) (hmapsΨ : MapsTo Ψ V U)
    (hC' : C' ≠ ⊤) (hdomΨ : (μ'.restrict V).map Ψ ≤ C' • μ)
    (hMΨ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Ψ y‖ ≤ M')
    (hright : ∀ y ∈ V, Φ (Ψ y) = y) (u : WkpSpace μ' V p k F) :
    compContDiffOn μ' μ F p k hΨ hmapsΨ hC' hdomΨ hMΨ
        (compContDiffOn μ μ' F p k hΦ hmaps hC hdom hM u) = u := by
  have hΨm : AEMeasurable Ψ (μ'.restrict V) := hΨ.continuousOn.aemeasurable V.isOpen.measurableSet
  have hdU := map_restrict_le_smul_restrict_of_mapsTo V.isOpen.measurableSet
    U.isOpen.measurableSet hΨm hmapsΨ hdomΨ
  refine ext (Lp.ext ?_)
  filter_upwards [coeFn_compContDiffOn hΨ hmapsΨ hC' hdomΨ hMΨ
      (compContDiffOn μ μ' F p k hΦ hmaps hC hdom hM u),
    ae_eq_comp_of_map_le hΨm hdU (coeFn_compContDiffOn hΦ hmaps hC hdom hM u),
    ae_restrict_mem V.isOpen.measurableSet] with y h1 h2 hy
  refine h1.trans (h2.trans ?_)
  simp only [Function.comp_apply, hright y hy]

variable (μ μ' F p k) in
/-- **The Sobolev isomorphism of a diffeomorphism**: let `Φ : U → V` and `Ψ : V → U` be mutually
inverse (`Ψ ∘ Φ = id` on `U`, `Φ ∘ Ψ = id` on `V`), both of class `C^k` with bounded derivatives
of orders `1, …, k` and with the measure dominations `(μ.restrict U).map Φ ≤ C • μ'`,
`(μ'.restrict V).map Ψ ≤ C' • μ`. Then `u ↦ u ∘ Φ` is an isomorphism
`W^{k,p}(V; F) ≃L[ℝ] W^{k,p}(U; F)` with inverse `w ↦ w ∘ Ψ`. -/
def compContDiffOnEquiv (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    {Ψ : E' → E} {C' : ℝ≥0∞} {M' : ℝ} (hΨ : ContDiffOn ℝ k Ψ V) (hmapsΨ : MapsTo Ψ V U)
    (hC' : C' ≠ ⊤) (hdomΨ : (μ'.restrict V).map Ψ ≤ C' • μ)
    (hMΨ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Ψ y‖ ≤ M')
    (hleft : ∀ x ∈ U, Ψ (Φ x) = x) (hright : ∀ y ∈ V, Φ (Ψ y) = y) :
    WkpSpace μ' V p k F ≃L[ℝ] WkpSpace μ U p k F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (compContDiffOn μ μ' F p k hΦ hmaps hC hdom hM)
    (compContDiffOn μ' μ F p k hΨ hmapsΨ hC' hdomΨ hMΨ)
    (ContinuousLinearMap.ext <| compContDiffOn_compContDiffOn_of_rightInvOn
      hΨ hmapsΨ hC' hdomΨ hMΨ hΦ hmaps hC hdom hM hleft)
    (ContinuousLinearMap.ext <| compContDiffOn_compContDiffOn_of_rightInvOn
      hΦ hmaps hC hdom hM hΨ hmapsΨ hC' hdomΨ hMΨ hright)

section Equiv

variable (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
  (hdom : (μ.restrict U).map Φ ≤ C • μ')
  (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
  {Ψ : E' → E} {C' : ℝ≥0∞} {M' : ℝ} (hΨ : ContDiffOn ℝ k Ψ V) (hmapsΨ : MapsTo Ψ V U)
  (hC' : C' ≠ ⊤) (hdomΨ : (μ'.restrict V).map Ψ ≤ C' • μ)
  (hMΨ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Ψ y‖ ≤ M')
  (hleft : ∀ x ∈ U, Ψ (Φ x) = x) (hright : ∀ y ∈ V, Φ (Ψ y) = y)

/-- The isomorphism `compContDiffOnEquiv` is `u ↦ u ∘ Φ`, a.e. on `U`. -/
theorem coeFn_compContDiffOnEquiv (u : WkpSpace μ' V p k F) :
    (compContDiffOnEquiv μ μ' F p k hΦ hmaps hC hdom hM hΨ hmapsΨ hC' hdomΨ hMΨ hleft hright u :
      E → F) =ᵐ[μ.restrict U] u ∘ Φ :=
  coeFn_compContDiffOn hΦ hmaps hC hdom hM u

/-- The inverse of `compContDiffOnEquiv` is `w ↦ w ∘ Ψ`, a.e. on `V`. -/
theorem coeFn_compContDiffOnEquiv_symm (w : WkpSpace μ U p k F) :
    ((compContDiffOnEquiv μ μ' F p k hΦ hmaps hC hdom hM hΨ hmapsΨ hC' hdomΨ hMΨ hleft
      hright).symm w : E' → F) =ᵐ[μ'.restrict V] w ∘ Ψ :=
  coeFn_compContDiffOn hΨ hmapsΨ hC' hdomΨ hMΨ w

end Equiv

/-- For `Φ` of class `C^k`, `k ≥ 1`, on `U` with `Φ(U) ⊆ V` and a left inverse `Ψ` of class `C^k`
on `V` with `‖D^m Ψ‖ ≤ M'` there (only `m = 1` is used):
`(μ.restrict U).map Φ ≤ (max M' 1)^{dim E} • μ`. -/
theorem _root_.PDEResLib.map_restrict_le_of_leftInvOn_of_contDiffOn {U V : Opens E}
    {Φ Ψ : E → E} (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hΨ : ContDiffOn ℝ k Ψ V)
    (hleft : ∀ x ∈ U, Ψ (Φ x) = x) {M' : ℝ}
    (hMΨ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Ψ y‖ ≤ M') :
    (μ.restrict U).map Φ ≤ ENNReal.ofReal (max M' 1 ^ finrank ℝ E) • μ := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine (map_restrict_le_of_leftInvOn (μ := μ) U.isOpen (fun x hx ↦
    (hΦ.differentiableOn hk0).differentiableAt (U.isOpen.mem_nhds hx)) hmaps
    (fun y hy ↦ (hΨ.differentiableOn hk0).differentiableAt (V.isOpen.mem_nhds hy)) hleft
    fun y hy ↦ ?_).trans (by gcongr; exact Measure.restrict_le_self)
  rw [← norm_iteratedFDeriv_one]
  exact hMΨ 1 le_rfl hk y hy

variable (μ F p k) in
/-- **The Sobolev isomorphism of a diffeomorphism with bounded derivatives**, on one space `E`:
let `k ≥ 1` and let `Φ : U → V`, `Ψ : V → U` be mutually inverse maps of class `C^k` whose
derivatives of orders `1, …, k` are bounded. Then `u ↦ u ∘ Φ` is an isomorphism
`W^{k,p}(V; F) ≃L[ℝ] W^{k,p}(U; F)` with inverse `w ↦ w ∘ Ψ` (the measure dominations follow
from the bounds on `DΦ` and `DΨ`). -/
def compContDiffOnEquivOfInvOn {U V : Opens E} {Φ Ψ : E → E} (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V)
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    (hΨ : ContDiffOn ℝ k Ψ V) (hmapsΨ : MapsTo Ψ V U) {M' : ℝ}
    (hMΨ : ∀ m, 1 ≤ m → m ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ m Ψ y‖ ≤ M')
    (hleft : ∀ x ∈ U, Ψ (Φ x) = x) (hright : ∀ y ∈ V, Φ (Ψ y) = y) :
    WkpSpace μ V p k F ≃L[ℝ] WkpSpace μ U p k F :=
  compContDiffOnEquiv μ μ F p k hΦ hmaps ENNReal.ofReal_ne_top
    (map_restrict_le_of_leftInvOn_of_contDiffOn hk hΦ hmaps hΨ hleft hMΨ) hM hΨ hmapsΨ
    ENNReal.ofReal_ne_top (map_restrict_le_of_leftInvOn_of_contDiffOn hk hΨ hmapsΨ hΦ hright hM)
    hMΨ hleft hright

end WkpSpace

end PDEResLib
