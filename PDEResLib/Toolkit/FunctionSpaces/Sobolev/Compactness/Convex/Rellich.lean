import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.Rellich

/-!
# The Rellich–Kondrachov theorem on bounded convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. Bounded
subsets of the full Sobolev space `W^{1,p}(Ω; F)` (no boundary condition) are relatively compact
in `Lᵖ(Ω; F)`. This covers every ball (of any norm on `E`) and every box, and more generally every
affine image of a bounded convex open set.

## Main results

* `PDEResLib.totallyBounded_setOf_memWkp_of_convex`: the `Lᵖ(Ω)`-classes of the
  `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset
  of `Lᵖ(Ω; F)`.
* **Sequence form**: `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`.
* **Operator form** (inner-product space `E`, bundled spaces):
  `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_convex` (`W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is
  compact), its sequence form `PDEResLib.WkpSpace.exists_subseq_tendsto_toLp_of_convex`, and the
  case of balls `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_ball`.
* **Weak implies strong**: `PDEResLib.WkpSpace.tendsto_toLp_of_convex_of_forall_dual` (a bounded
  sequence of `W^{1,p}(Ω; F)` converging weakly in `Lᵖ(Ω; F)` converges strongly) and its Hilbert
  form `PDEResLib.WkpSpace.tendsto_toLp_of_convex_of_inner` (`p = 2`, pairings with `L²`).

## Implementation notes

* In positive dimension a nonempty bounded convex open set has the cone condition
  (`Convex.hasConeCondition`), so the theorem is
  `PDEResLib.totallyBounded_setOf_memWkp_of_hasConeCondition` (`Cone/Rellich.lean`). In dimension
  `0` the space `Lᵖ(Ω; F)` is finite-dimensional. No extension operator is used.
* The bundled forms follow from the domain-independent reductions of
  `Sobolev/Compactness/Criteria/Rellich.lean`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded convex sets, total boundedness**: for `Ω` bounded, convex and
open, `1 ≤ p < ∞`, `F` finite-dimensional and `M : ℝ`, the `Lᵖ(Ω)`-classes of the
`f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset
of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | hne
  · refine (Set.Subsingleton.finite fun u _ v _ ↦ Lp.ext
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)).totallyBounded
    rw [hΩe] at hx
    exact hx.elim
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` the classes are constant, so `Lᵖ(Ω; F)` is finite-dimensional
    have : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have : FiniteDimensional ℝ (Lp F p (μ.restrict Ω)) :=
      FiniteDimensional.of_surjective (Lp.constₗ p (μ.restrict Ω) ℝ : F →ₗ[ℝ] _) fun u ↦
        ⟨u 0, Lp.ext ((Lp.coeFn_const ..).trans (Eventually.of_forall fun x ↦ by
          simp [Subsingleton.elim x 0]))⟩
    have : ProperSpace (Lp F p (μ.restrict Ω)) := FiniteDimensional.proper_real _
    refine (isCompact_closedBall (0 : Lp F p (μ.restrict Ω)) (max M 0)).totallyBounded.subset ?_
    rintro u ⟨f, -, hf, -, hu⟩
    rw [mem_closedBall_zero_iff, Lp.norm_def, eLpNorm_congr_ae hu]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hf.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · exact totallyBounded_setOf_memWkp_of_hasConeCondition hp (hΩc.hasConeCondition hΩb
      (by rwa [Ω.isOpen.interior_eq])) hΩb M

/-- **Rellich–Kondrachov on bounded convex sets, sequence form**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞` and `F` finite-dimensional, a sequence `fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M`
and `‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_convex (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex (μ := μ) (F := F) hp hΩc hΩb M)
    (fun n ↦ (hf n).memLp) fun n ↦ ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

end Unbundled

/-! ### The bundled spaces -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on bounded convex sets, operator form**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞` and `F` finite-dimensional, the inclusion `W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact
operator. -/
theorem WkpSpace.isCompactOperator_toLpCLM_of_convex (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F) :=
  WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb)

/-- **Rellich–Kondrachov on bounded convex sets, bundled sequence form**: for `Ω` bounded, convex
and open, `1 ≤ p < ∞` and `F` finite-dimensional, every bounded sequence of `W^{1,p}(Ω; F)` has a
subsequence whose classes converge in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.exists_subseq_tendsto_toLp_of_convex (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n ↦ (u (φ n)).toLp) atTop (𝓝 a) :=
  WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb) u hC

/-- **Rellich–Kondrachov on balls**: for every ball `B(x₀, r)` of the norm of `E`, `1 ≤ p < ∞` and
`F` finite-dimensional, the inclusion `W^{1,p}(B(x₀, r); F) → Lᵖ(B(x₀, r); F)` is compact. -/
theorem WkpSpace.isCompactOperator_toLpCLM_ball (hp : p ≠ ∞) (x₀ : E) (r : ℝ) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ ⟨ball x₀ r, isOpen_ball⟩ p 1 F) :=
  WkpSpace.isCompactOperator_toLpCLM_of_convex hp (convex_ball x₀ r) isBounded_ball

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W^{1,p}` is strong** on bounded convex
sets: for `1 ≤ p < ∞` and `F` finite-dimensional, a bounded sequence of `W^{1,p}(Ω; F)` whose
classes converge to `a` weakly in `Lᵖ(Ω; F)` converges to `a` in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_convex_of_forall_dual (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n ↦ ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb) u hC a hweak

end Bundled

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- **Weak convergence in `L²` of a bounded sequence of `H¹` is strong** on bounded convex sets:
for a finite-dimensional inner-product space `F`, a bounded sequence `uₙ` of `H¹(Ω; F)` with
`⟪uₙ, g⟫_{L²} → ⟪a, g⟫_{L²}` for every `g ∈ L²(Ω; F)` converges to `a` in `L²(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_convex_of_inner (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : ℕ → WkpSpace μ Ω 2 1 F) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F 2 (μ.restrict Ω))
    (hweak : ∀ g : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n ↦ inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex ENNReal.ofNat_ne_top hΩc hΩb) u hC a hweak

end Hilbert

end PDEResLib
