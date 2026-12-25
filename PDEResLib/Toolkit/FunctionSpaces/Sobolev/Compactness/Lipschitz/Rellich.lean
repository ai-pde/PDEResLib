import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Criteria
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzDomain

/-!
# The Rellich–Kondrachov theorem on bounded Lipschitz domains, `1 ≤ p ≤ ∞`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set with Lipschitz boundary (`PDEResLib.HasLipschitzBoundary`), `F` a
finite-dimensional real normed space and `1 ≤ p ≤ ∞`. Bounded subsets of `W^{1,p}(Ω; F)` are
relatively compact in `Lᵖ(Ω; F)`.

## Main results

* `PDEResLib.totallyBounded_setOf_memWkp_of_hasLipschitzBoundary`: the `Lᵖ(Ω)`-classes of the
  `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded
  subset of `Lᵖ(Ω; F)`.
* **Sequence form**: `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary`.
* **Operator form** (inner-product space `E`, bundled spaces):
  `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_hasLipschitzBoundary` and the bundled sequence
  form `PDEResLib.WkpSpace.exists_subseq_tendsto_toLp_of_hasLipschitzBoundary`.
* **Weak implies strong**: `PDEResLib.WkpSpace.tendsto_toLp_of_hasLipschitzBoundary_of_weak`,
  `PDEResLib.WkpSpace.tendsto_toLp_of_hasLipschitzBoundary_of_forall_dual` and the Hilbert form
  `PDEResLib.WkpSpace.tendsto_toLp_of_hasLipschitzBoundary_of_inner`.

## Implementation notes

* `p < ∞`: bounded Lipschitz domains have the cone condition
  (`PDEResLib.HasLipschitzBoundary.hasConeCondition`), so this is the cone-condition theorem
  (`Sobolev/Compactness/Cone/Rellich.lean`) when `E` is nontrivial. In the trivial space
  every set is convex, and the theorem on bounded convex sets applies. Hence no `[Nontrivial E]`.
* `p = ∞`: the functions of a bounded set of `W^{1,∞}(Ω; F)` have uniformly bounded and locally
  uniformly Lipschitz representatives
  (`PDEResLib.HasLipschitzBoundary.exists_lipschitz_ae_eq_top_of_dist_lt`), and the discrete
  Arzelà–Ascoli lemma `PDEResLib.totallyBounded_setOf_ae_eq_of_lipschitzOn_of_dist_lt` applies.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The case `p = ∞` of `PDEResLib.totallyBounded_setOf_memWkp_of_hasLipschitzBoundary`. -/
private theorem totallyBounded_setOf_memWkp_top_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F ∞ (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω ∞ 1 f ∧
      eLpNorm f ∞ (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) ∞ (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  obtain ⟨Λ, r₀, hΛ, hr₀, hrep⟩ := hL.exists_lipschitz_ae_eq_top_of_dist_lt (μ := μ) (F := F) hΩb
  set M' := max M 0
  have hM' : ENNReal.ofReal M ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  set S : Set (E → F) := {g | (∀ x ∈ (Ω : Set E), ‖g x‖ ≤ M') ∧ ∀ x ∈ (Ω : Set E),
    ∀ y ∈ (Ω : Set E), dist x y < r₀ → dist (g x) (g y) ≤ Λ * M' * dist x y}
  refine (totallyBounded_setOf_ae_eq_of_lipschitzOn_of_dist_lt (μ := μ) (p := ∞)
    (hΩb.isCompact_closure.totallyBounded.subset subset_closure) Ω.isOpen.measurableSet
    hΩb.measure_lt_top.ne hr₀ S (fun g hg => hg.1) (fun g hg => hg.2)).subset ?_
  rintro u ⟨f, hf, hfM, hDfM, hu⟩
  obtain ⟨g, -, hgf, hgB, hgL⟩ := hrep f hf
  refine ⟨g, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, hu.trans hgf.symm⟩
  · have h := (hgB x hx).trans (hfM.trans hM')
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h
  · have h := (hgL x hx y hy hxy).trans
      (mul_le_mul_left (mul_le_mul_right (hDfM.trans hM') _) _)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)] at h
    rw [dist_eq_norm, dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **Rellich–Kondrachov on bounded Lipschitz domains, total boundedness**: for `Ω` bounded and
open with Lipschitz boundary, `1 ≤ p ≤ ∞`, `F` finite-dimensional and `M : ℝ`, the
`Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a
totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact totallyBounded_setOf_memWkp_top_of_hasLipschitzBoundary hL hΩb M
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact totallyBounded_setOf_memWkp_of_convex hp (subsingleton_of_subsingleton.convex) hΩb M
  · exact totallyBounded_setOf_memWkp_of_hasConeCondition hp (hL.hasConeCondition hΩb) hΩb M

/-- **Rellich–Kondrachov on bounded Lipschitz domains, sequence form**: for `Ω` bounded and open
with Lipschitz boundary, `1 ≤ p ≤ ∞` and `F` finite-dimensional, a sequence
`fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence
converging in `Lᵖ(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary (μ := μ) (F := F) hL hΩb M)
    (fun n => (hf n).memLp) fun n => ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

end Unbundled

/-! ### The bundled spaces -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded Lipschitz domains, operator form**: for `Ω` bounded and open
with Lipschitz boundary, `1 ≤ p ≤ ∞` and `F` finite-dimensional, the inclusion
`W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WkpSpace.isCompactOperator_toLpCLM_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F) :=
  WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb)

/-- **Rellich–Kondrachov on bounded Lipschitz domains, bundled sequence form**: for `Ω` bounded
and open with Lipschitz boundary, `1 ≤ p ≤ ∞` and `F` finite-dimensional, every bounded sequence
of `W^{1,p}(Ω; F)` has a subsequence whose classes converge in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.exists_subseq_tendsto_toLp_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).toLp) atTop (𝓝 a) :=
  WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb) u hC

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W^{1,p}` is strong** on bounded
Lipschitz domains: for `1 ≤ p ≤ ∞` and `F` finite-dimensional, a bounded sequence of
`W^{1,p}(Ω; F)` whose classes converge to `a` weakly in `Lᵖ(Ω; F)` converges to `a` in
`Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasLipschitzBoundary_of_forall_dual
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n => ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb) u hC a hweak

/-- **Weak convergence in `W^{1,p}(Ω)` implies strong convergence in `Lᵖ(Ω)`** on bounded
Lipschitz domains: for `1 ≤ p ≤ ∞` and `F` finite-dimensional, if `ℓ (uₙ) → ℓ (v)` for every
continuous linear functional `ℓ` on `W^{1,p}(Ω; F)`, then `uₙ → v` in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasLipschitzBoundary_of_weak
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) (v : WkpSpace μ Ω p 1 F)
    (hweak : ∀ ℓ : StrongDual ℝ (WkpSpace μ Ω p 1 F),
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 v.toLp) :=
  WkpSpace.tendsto_toLp_of_weak_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb) u v hweak

end Bundled

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- **Weak convergence in `L²` of a bounded sequence of `H¹` is strong** on bounded Lipschitz
domains: for a finite-dimensional inner-product space `F`, a bounded sequence `uₙ` of `H¹(Ω; F)`
with `⟪uₙ, g⟫_{L²} → ⟪a, g⟫_{L²}` for every `g ∈ L²(Ω; F)` converges to `a` in `L²(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_hasLipschitzBoundary_of_inner
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω 2 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F 2 (μ.restrict Ω))
    (hweak : ∀ g : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n => inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb) u hC a hweak

end Hilbert

end PDEResLib
