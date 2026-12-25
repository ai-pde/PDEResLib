import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.LowerOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Poincare
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.RellichLq

/-!
# Rellich–Kondrachov, Ehrling and Poincaré–Wirtinger on bounded `C^m` domains, `m ≥ 1`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set with `C^m` boundary (`PDEResLib.HasCkBoundary m Ω`), `m ≥ 1`, and `F` a
finite-dimensional real normed space. A `C^m` boundary with `m ≥ 1` is a Lipschitz boundary
(`PDEResLib.HasCkBoundary.hasLipschitzBoundary`), so the compactness theorems on bounded
Lipschitz domains apply. This file states them for `C^m` domains (Evans §5.7, Theorem 1, and
§5.8.1, Theorem 1).

## Main results

* `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_hasCkBoundary`: **Rellich–Kondrachov**,
  `W^{1,p}(Ω; F) ↪ Lᵖ(Ω; F)` is compact, `1 ≤ p ≤ ∞` (inner-product space `E`).
* `PDEResLib.WkpSpace.exists_isCompactOperator_of_hasCkBoundary_of_lt`: `W^{1,p}(Ω; F) ↪ L^q(Ω; F)`
  is compact for `1 ≤ p < ∞` and `1 ≤ q < ∞` with `1/p - 1/n < 1/q` (`q < p*`).
* `PDEResLib.WkpSpace.exists_norm_inclusion_le_of_hasCkBoundary` and its `Lᵖ` form
  `PDEResLib.WkpSpace.exists_norm_inclusion_le_toLp_of_hasCkBoundary`: **Ehrling's inequality**
  `‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖u‖_{Lᵖ}`, `k < k'`.
* `PDEResLib.exists_eLpNorm_sub_setAverage_le_of_hasCkBoundary`: the **Poincaré–Wirtinger
  inequality** `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` on connected `Ω`, `1 ≤ p ≤ ∞`.
-/

open MeasureTheory TopologicalSpace Module
open scoped ENNReal NNReal

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ∞}

/-- **The Poincaré–Wirtinger inequality on bounded connected `C^m` domains**, `m ≥ 1`: for
`1 ≤ p ≤ ∞` and `F` finite-dimensional there is `C ≥ 0` with
`‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)`. -/
theorem exists_eLpNorm_sub_setAverage_le_of_hasCkBoundary (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm (fun x => f x - ⨍ y in Ω, f y ∂μ) p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary (hΩ.hasLipschitzBoundary hm) hΩb hΩc

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ∞}

namespace WkpSpace

/-- **Rellich–Kondrachov on bounded `C^m` domains**, `m ≥ 1`: for `1 ≤ p ≤ ∞` and `F`
finite-dimensional, the inclusion `W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem isCompactOperator_toLpCLM_of_hasCkBoundary (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toLpCLM ℝ μ Ω p 1 F) :=
  isCompactOperator_toLpCLM_of_hasLipschitzBoundary (hΩ.hasLipschitzBoundary hm) hΩb

/-- **Rellich–Kondrachov in `L^q` on bounded `C^m` domains**, `m ≥ 1`: for `1 ≤ p < ∞`, `F`
finite-dimensional and `1 ≤ q < ∞` with `1/p - 1/n < 1/q` (`n = dim E`), there is a compact
operator `T : W^{1,p}(Ω; F) → L^q(Ω; F)` with `T u = u` a.e. on `Ω`. -/
theorem exists_isCompactOperator_of_hasCkBoundary_of_lt [Fact (1 ≤ q)] (hp : p ≠ ∞)
    (hm : 1 ≤ m) (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hq : q ≠ ∞) (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) :
    ∃ T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F q (μ.restrict Ω),
      (∀ u, T u =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T :=
  exists_isCompactOperator_of_hasLipschitzBoundary_of_lt hp (hΩ.hasLipschitzBoundary hm) hΩb hq
    hpqn

variable {k k' : ℕ}

/-- **Ehrling's inequality on bounded `C^m` domains**, `m ≥ 1`: for `1 ≤ p ≤ ∞`, `F`
finite-dimensional, `k < k'` and an injective bounded operator `J : W^{k,p}(Ω; F) → Z`, for every
`ε > 0` there is `C ≥ 0` with `‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖J u‖_Z` for all
`u ∈ W^{k',p}(Ω; F)`. -/
theorem exists_norm_inclusion_le_of_hasCkBoundary {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hm : 1 ≤ m) (hΩ : HasCkBoundary m (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k') (J : WkpSpace μ Ω p k F →L[ℝ] Z)
    (hJ : Function.Injective J) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace μ Ω p k' F,
      ‖inclusion ℝ μ Ω p F h.le u‖ ≤ ε * ‖u‖ + C * ‖J (inclusion ℝ μ Ω p F h.le u)‖ :=
  exists_norm_inclusion_le_of_hasLipschitzBoundary (hΩ.hasLipschitzBoundary hm) hΩb h J hJ hε

/-- **Ehrling's inequality with the `Lᵖ` norm on bounded `C^m` domains**, `m ≥ 1`: for
`1 ≤ p ≤ ∞`, `F` finite-dimensional, `k < k'` and `ε > 0` there is `C ≥ 0` with
`‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖u‖_{Lᵖ}` for all `u ∈ W^{k',p}(Ω; F)`. -/
theorem exists_norm_inclusion_le_toLp_of_hasCkBoundary (hm : 1 ≤ m)
    (hΩ : HasCkBoundary m (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace μ Ω p k' F,
      ‖inclusion ℝ μ Ω p F h.le u‖ ≤ ε * ‖u‖ + C * ‖u.toLp‖ :=
  exists_norm_inclusion_le_toLp_of_hasLipschitzBoundary (hΩ.hasLipschitzBoundary hm) hΩb h hε

end WkpSpace

end Bundled

end PDEResLib
