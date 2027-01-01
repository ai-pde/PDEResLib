import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Criteria.LowerOrder
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.EhrlingLemma

/-!
# `W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded Lipschitz domains, `1 ≤ p ≤ ∞`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set with Lipschitz boundary, `F` a finite-dimensional real normed space,
`1 ≤ p ≤ ∞` and `k < k'`. The inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)` is compact: each
differential `D^j f`, `j ≤ k`, of `f ∈ W^{k',p}` lies in `W^{1,p}`, and the Rellich–Kondrachov
theorem on bounded Lipschitz domains (`Sobolev/Compactness/Lipschitz/Rellich.lean`) applies
to it.

## Main results

* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary_of_lt`: the
  `Lᵖ(Ω)`-classes of `D^j f`, `j < k`, for `f` in a bounded set of `W^{k,p}(Ω; F)`, form a totally
  bounded set.
* Bundled (inner-product space `E`):
  `PDEResLib.WkpSpace.totallyBounded_inclusion_image_of_hasLipschitzBoundary`,
  `PDEResLib.WkpSpace.isCompactOperator_inclusion_of_hasLipschitzBoundary` (**compact
  operator**), `PDEResLib.WkpSpace.exists_subseq_tendsto_inclusion_of_hasLipschitzBoundary`
  (sequence form; `p = 2` is `H^{k'}(Ω) ⋐ H^k(Ω)`).
* **Ehrling's inequality**: `PDEResLib.WkpSpace.exists_norm_inclusion_le_of_hasLipschitzBoundary`
  and its `Lᵖ` form `PDEResLib.WkpSpace.exists_norm_inclusion_le_toLp_of_hasLipschitzBoundary`.

## Implementation notes

All statements are instances of the domain-independent reductions of
`Sobolev/Compactness/Criteria/LowerOrder.lean`, with
`PDEResLib.totallyBounded_setOf_memWkp_of_hasLipschitzBoundary`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j k : ℕ}

/-- **Rellich–Kondrachov for the differentials** on bounded Lipschitz domains: for `Ω` bounded
and open with Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional, `j < k` and `M : ℝ`, the
`Lᵖ(Ω)`-classes of the weak differentials `D^j f` of the `f ∈ W^{k,p}(Ω; F)` with
`‖D^i f‖_{Lᵖ(Ω)} ≤ M` for all `i ≤ k` form a totally bounded subset of
`Lᵖ(Ω; E [×j]→L[ℝ] F)`. -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary_of_lt
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ)
    (hj : j < k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} :=
  totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded_of_lt
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb M) hj

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}

namespace WkpSpace

/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded Lipschitz domains, total boundedness**: for `Ω`
bounded and open with Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional and `k < k'`, the
image in `W^{k,p}(Ω; F)` of the ball of radius `R` of `W^{k',p}(Ω; F)` is totally bounded. -/
theorem totallyBounded_inclusion_image_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k')
    (R : ℝ) :
    TotallyBounded (inclusion ℝ μ Ω p F h.le '' closedBall (0 : WkpSpace μ Ω p k' F) R) :=
  totallyBounded_inclusion_image_of_totallyBounded h.le fun _ hj ↦
    totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary_of_lt hL hΩb R (hj.trans_lt h)

/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded Lipschitz domains**: for `Ω` bounded and open with
Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional and `k < k'`, the inclusion
`W^{k',p}(Ω; F) → W^{k,p}(Ω; F)` is a compact operator. -/
theorem isCompactOperator_inclusion_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (h : k < k') :
    IsCompactOperator (inclusion ℝ μ Ω p F h.le) :=
  isCompactOperator_inclusion_of_totallyBounded h.le
    (totallyBounded_inclusion_image_of_hasLipschitzBoundary hL hΩb h)

/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded Lipschitz domains, sequence form**: for `Ω` bounded
and open with Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional and `k < k'`, every bounded
sequence of `W^{k',p}(Ω; F)` has a subsequence converging in `W^{k,p}(Ω; F)`. For `p = 2`:
`H^{k'}(Ω) ⋐ H^k(Ω)`. -/
theorem exists_subseq_tendsto_inclusion_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k')
    (u : ℕ → WkpSpace μ Ω p k' F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p k F), StrictMono φ ∧
      Tendsto (fun n ↦ inclusion ℝ μ Ω p F h.le (u (φ n))) atTop (𝓝 a) :=
  exists_subseq_tendsto_inclusion_of_totallyBounded h.le
    (totallyBounded_inclusion_image_of_hasLipschitzBoundary hL hΩb h) u hC

/-- **Ehrling's inequality** on bounded Lipschitz domains: let `Ω` be bounded and open with
Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional, `k < k'` and `J : W^{k,p}(Ω; F) → Z` an
injective bounded operator. For every `ε > 0` there is `C ≥ 0` (not explicit) with
`‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖J u‖_Z` for all `u ∈ W^{k',p}(Ω; F)`. -/
theorem exists_norm_inclusion_le_of_hasLipschitzBoundary {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k') (J : WkpSpace μ Ω p k F →L[ℝ] Z)
    (hJ : Function.Injective J) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace μ Ω p k' F,
      ‖inclusion ℝ μ Ω p F h.le u‖ ≤ ε * ‖u‖ + C * ‖J (inclusion ℝ μ Ω p F h.le u)‖ :=
  (isCompactOperator_inclusion_of_hasLipschitzBoundary (μ := μ) (F := F) hL hΩb h)
    |>.exists_norm_le_mul_add_mul_norm_comp J hJ hε

/-- **Ehrling's inequality with the `Lᵖ` norm** on bounded Lipschitz domains: for `Ω` bounded and
open with Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional, `k < k'` and `ε > 0` there is
`C ≥ 0` (not explicit) with `‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖u‖_{Lᵖ}` for all
`u ∈ W^{k',p}(Ω; F)`. -/
theorem exists_norm_inclusion_le_toLp_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace μ Ω p k' F,
      ‖inclusion ℝ μ Ω p F h.le u‖ ≤ ε * ‖u‖ + C * ‖u.toLp‖ :=
  exists_norm_inclusion_le_of_hasLipschitzBoundary hL hΩb h (toLpCLM ℝ μ Ω p k F)
    (fun _ _ huv ↦ toLp_injective huv) hε

end WkpSpace

end Bundled

end PDEResLib
