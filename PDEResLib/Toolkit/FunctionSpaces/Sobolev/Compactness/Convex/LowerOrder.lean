import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Criteria.LowerOrder
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.EhrlingLemma

/-!
# Compactness of `W^{k',p}(Ω) → W^{k,p}(Ω)` on bounded convex sets and Ehrling's inequality

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. For
`k < k'` the inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)` is a compact operator, and Ehrling's
inequality `‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C_ε ‖u‖_{Lᵖ}` holds.

## Main results

* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_convex_of_lt`: for `j < k`, the
  `Lᵖ(Ω)`-classes of the differentials `D^j f` of the `f ∈ W^{k,p}(Ω; F)` with
  `‖D^i f‖_{Lᵖ(Ω)} ≤ M`, `i ≤ k`, form a totally bounded set.
* **Bundled forms** (inner-product space `E`): `WkpSpace.totallyBounded_inclusion_image_of_convex`
  (images of bounded sets), `WkpSpace.isCompactOperator_inclusion_of_convex` (the inclusion
  `W^{k',p} → W^{k,p}`, `k < k'`, is a compact operator),
  `WkpSpace.exists_subseq_tendsto_inclusion_of_convex` (sequence form).
* **Ehrling's inequality**: `WkpSpace.exists_norm_inclusion_le_of_convex` (for any injective
  bounded operator out of `W^{k,p}`) and `WkpSpace.exists_norm_inclusion_le_toLp_of_convex`
  (`‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C_ε ‖u‖_{Lᵖ}`).

## Implementation notes

For `j < k` the differential `D^j f` lies in `W^{1,p}(Ω; E [×j]→L[ℝ] F)` with
`‖D (D^j f)‖_{Lᵖ} = ‖D^{j+1} f‖_{Lᵖ}`, so the Rellich–Kondrachov theorem on convex sets
(`PDEResLib.totallyBounded_setOf_memWkp_of_convex`) applies to it. The bundled statements follow
from the domain-independent reductions of `Sobolev/Compactness/Criteria/LowerOrder.lean`. Ehrling's
inequality is the abstract `IsCompactOperator.exists_norm_le_mul_add_mul_norm_comp` for the compact
inclusion.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j k : ℕ}

/-- **Rellich–Kondrachov for the differentials** on bounded convex sets: for `Ω` bounded, convex
and open, `1 ≤ p < ∞`, `F` finite-dimensional, `j < k` and `M : ℝ`, the `Lᵖ(Ω)`-classes of the
weak differentials `D^j f` of the `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ M` for all `i ≤ k`
form a totally bounded subset of `Lᵖ(Ω; E [×j]→L[ℝ] F)`. -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_convex_of_lt (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) (hj : j < k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} :=
  totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded_of_lt
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb M) hj

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}

namespace WkpSpace

/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded convex sets, total boundedness**: for `Ω` bounded,
convex and open, `1 ≤ p < ∞`, `F` finite-dimensional and `k < k'`, the image in `W^{k,p}(Ω; F)`
of the ball of radius `R` of `W^{k',p}(Ω; F)` is totally bounded. -/
theorem totallyBounded_inclusion_image_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k') (R : ℝ) :
    TotallyBounded (inclusion ℝ μ Ω p F h.le '' closedBall (0 : WkpSpace μ Ω p k' F) R) :=
  totallyBounded_inclusion_image_of_totallyBounded h.le fun _ hj ↦
    totallyBounded_setOf_weakIteratedFDeriv_of_convex_of_lt hp hΩc hΩb R (hj.trans_lt h)

/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded convex sets**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞`, `F` finite-dimensional and `k < k'`, the inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)`
is a compact operator. -/
theorem isCompactOperator_inclusion_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k') :
    IsCompactOperator (inclusion ℝ μ Ω p F h.le) :=
  isCompactOperator_inclusion_of_totallyBounded h.le
    (totallyBounded_inclusion_image_of_convex hp hΩc hΩb h)

/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` on bounded convex sets, sequence form**: for `Ω` bounded, convex
and open, `1 ≤ p < ∞`, `F` finite-dimensional and `k < k'`, every bounded sequence of
`W^{k',p}(Ω; F)` has a subsequence converging in `W^{k,p}(Ω; F)`. -/
theorem exists_subseq_tendsto_inclusion_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k') (u : ℕ → WkpSpace μ Ω p k' F) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p k F), StrictMono φ ∧
      Tendsto (fun n ↦ inclusion ℝ μ Ω p F h.le (u (φ n))) atTop (𝓝 a) :=
  exists_subseq_tendsto_inclusion_of_totallyBounded h.le
    (totallyBounded_inclusion_image_of_convex hp hΩc hΩb h) u hC

/-- **Ehrling's inequality** on bounded convex sets: let `Ω` be bounded, convex and open,
`1 ≤ p < ∞`, `F` finite-dimensional, `k < k'` and `J : W^{k,p}(Ω; F) → Z` an injective bounded
operator. For every `ε > 0` there is `C ≥ 0` with
`‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖J u‖_Z` for all `u ∈ W^{k',p}(Ω; F)`. -/
theorem exists_norm_inclusion_le_of_convex {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (h : k < k') (J : WkpSpace μ Ω p k F →L[ℝ] Z) (hJ : Function.Injective J) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace μ Ω p k' F,
      ‖inclusion ℝ μ Ω p F h.le u‖ ≤ ε * ‖u‖ + C * ‖J (inclusion ℝ μ Ω p F h.le u)‖ :=
  (isCompactOperator_inclusion_of_convex (μ := μ) (F := F) hp hΩc hΩb h)
    |>.exists_norm_le_mul_add_mul_norm_comp J hJ hε

/-- **Ehrling's inequality with the `Lᵖ` norm** on bounded convex sets: for `Ω` bounded, convex
and open, `1 ≤ p < ∞`, `F` finite-dimensional, `k < k'` and `ε > 0` there is `C ≥ 0` with
`‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C ‖u‖_{Lᵖ}` for all `u ∈ W^{k',p}(Ω; F)`. -/
theorem exists_norm_inclusion_le_toLp_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (h : k < k') {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace μ Ω p k' F,
      ‖inclusion ℝ μ Ω p F h.le u‖ ≤ ε * ‖u‖ + C * ‖u.toLp‖ :=
  exists_norm_inclusion_le_of_convex hp hΩc hΩb h (toLpCLM ℝ μ Ω p k F)
    (fun _ _ huv ↦ toLp_injective huv) hε

end WkpSpace

end Bundled

end PDEResLib
