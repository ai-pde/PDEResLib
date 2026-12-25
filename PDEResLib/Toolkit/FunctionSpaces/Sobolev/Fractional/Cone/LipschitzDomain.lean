import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.Compactness
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.Embedding
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.LipschitzCone
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Rellich

/-!
# Fractional Rellich theorem and `W^{s,p} ↪ L^q` on bounded Lipschitz domains

A bounded set with Lipschitz boundary satisfies the cone condition
(`HasLipschitzBoundary.hasConeCondition`), hence the uniform interior shift property, hence the
fractional Rellich theorem `W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` holds on it when it is measurable. The
higher-order and bundled Rellich theorems and the embedding `W^{s,p}(Ω) ↪ L^q(Ω)` of the
cone-condition files (`Compactness.lean`, `Embedding.lean`) are specialized here.

## Main results

* `PDEResLib.HasLipschitzBoundary.hasUniformInteriorShift`: bounded sets with Lipschitz boundary
  in a proper space have the uniform interior shift property.
* `PDEResLib.totallyBounded_setOf_fracDiffENorm_le_of_hasLipschitzBoundary`,
  `PDEResLib.exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_hasLipschitzBoundary`: the
  fractional Rellich theorem on bounded measurable sets with Lipschitz boundary.
* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary`,
  `MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_hasLipschitzBoundary`:
  **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded open sets with Lipschitz boundary**.
* **Bundled forms** (inner-product space `E`, noninteger `s`):
  `WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_hasLipschitzBoundary`,
  `WspSpace.isCompactOperator_toWkpSpaceCLM_of_hasLipschitzBoundary` (`W^{s,p} ⋐ W^{⌊s⌋₊,p}`),
  `WspSpace.isCompactOperator_toLpCLM_of_hasLipschitzBoundary` (`W^{s,p} ⋐ Lᵖ`),
  `WspSpace.exists_subseq_tendsto_toWkpSpace_of_hasLipschitzBoundary` and
  `WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_hasLipschitzBoundary` (sequence forms;
  the latter with `s = 2 + ε`, `k = p = 2` is `H^{2+ε}(Ω) ⋐ H²(Ω)`).
* `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_fracDiffENorm`: **`W^{s,p}(Ω) ↪ L^q(Ω)`**,
  `‖g‖_{L^q(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{s,p}(Ω)})` for `1 ≤ p < ∞`, `p ≤ q ≤ ∞`,
  `1/p - s/n < 1/q`.

## Implementation notes

* Openness is not assumed; measurability replaces it (a set with Lipschitz boundary differs from
  its interior by a null set, but need not be Borel).
* The trivial space is handled separately: there every set has the interior shift property,
  although `univ` has no cone, and every Gagliardo seminorm vanishes, so the `W^{1,p}` Rellich
  theorem needed for the higher-order statements follows from the fractional one. Hence no
  `[Nontrivial E]` hypothesis appears.
-/

open MeasureTheory Metric Filter TopologicalSpace
open scoped ENNReal Topology

namespace PDEResLib

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- **Bounded sets with Lipschitz boundary have the uniform interior shift property** (in a
proper, e.g. finite-dimensional, space). No openness is assumed. -/
theorem HasLipschitzBoundary.hasUniformInteriorShift [ProperSpace E]
    (hL : HasLipschitzBoundary Ω) (hb : Bornology.IsBounded Ω) : HasUniformInteriorShift Ω := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, 1, one_pos, fun _ _ _ x hx =>
      ⟨x, fun z _ => Subsingleton.elim x z ▸ hx, by simp⟩⟩
  · exact (hL.hasConeCondition hb).hasUniformInteriorShift

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ}

/-- **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded Lipschitz domains, total boundedness**: for `Ω` bounded,
measurable and with Lipschitz boundary, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional and
`M : ℝ`, the `Lᵖ(Ω)`-classes of the functions `f` with `‖f‖_{Lᵖ(Ω)} ≤ M` and
`[f]_{W^{σ,p}(Ω)} ≤ M` form a totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_fracDiffENorm_le_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    (hσ : 0 < σ) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      fracDiffENorm μ Ω p σ f ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] f} :=
  totallyBounded_setOf_fracDiffENorm_le hp hΩm hΩb (hL.hasUniformInteriorShift hΩb) hσ M

/-- **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded Lipschitz domains, sequence form**: for `Ω` bounded,
measurable and with Lipschitz boundary, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional, a
sequence `fₙ ∈ Lᵖ(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `[fₙ]_{W^{σ,p}(Ω)} ≤ M` has a subsequence
converging in `Lᵖ(Ω; F)`. -/
theorem exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    (hσ : 0 < σ) {f : ℕ → E → F} (hf : ∀ n, MemLp (f n) p (μ.restrict Ω)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (f n) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le hp hΩm hΩb (hL.hasUniformInteriorShift hΩb)
    hσ hf hfM hsM

end Order

/-! ### Higher order: `W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` -/

section HigherOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ} {k j : ℕ}

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded Lipschitz domains, total boundedness**: let `Ω` be
bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional, `M : ℝ`
and `j ≤ k`. For the `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and
`[D^k f]_{W^{σ,p}(Ω)} ≤ M`, the `Lᵖ(Ω)`-classes of `D^j f` form a totally bounded subset of
`Lᵖ(Ω; E [×j]→L[ℝ] F)` (operator norms). -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hσ : 0 < σ)
    (M : ℝ) (hj : j ≤ k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} :=
  totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded
    (fun _ _ => totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb M)
    (totallyBounded_setOf_fracDiffENorm_le_of_hasLipschitzBoundary hp Ω.isOpen.measurableSet hΩb
      hL hσ M) hj

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded Lipschitz domains, sequence form**: let `Ω` be
bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional. A
sequence `fₙ ∈ W^{k,p}(Ω; F)` with `‖D^i fₙ‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and
`[D^k fₙ]_{W^{σ,p}(Ω)} ≤ M` has a subsequence along which every `D^j fₙ`, `j ≤ k`, converges in
`Lᵖ(Ω)`. -/
theorem MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hσ : 0 < σ)
    {f : ℕ → E → F} (hf : ∀ n, MemWkp μ Ω p k (f n)) {M : ℝ}
    (hfM : ∀ n, ∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i (f n)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k (f n)) ≤ ENNReal.ofReal M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j ≤ k, ∃ g : E → E [×j]→L[ℝ] F,
      MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (weakIteratedFDeriv μ Ω j (f (φ n)) - g) p (μ.restrict Ω))
        atTop (𝓝 0) :=
  MemWkp.exists_subseq_tendsto_of_totallyBounded (P := fun f =>
    (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M) (fun _ hj =>
    (totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary hp hL hΩb hσ M hj).subset
      fun _ ⟨f, hf, hP, hu⟩ => ⟨f, hf, hP.1, hP.2, hu⟩) hf fun n => ⟨hfM n, hsM n⟩

end HigherOrder

/-! ### Bundled forms -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded Lipschitz domains, total boundedness**: for `Ω`
bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, noninteger `s`, `F` finite-dimensional and
`R : ℝ`, the image of the ball of radius `R` of `W^{s,p}(Ω; F)` in `W^{⌊s⌋₊,p}(Ω; F)` is totally
bounded. -/
theorem WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (R : ℝ) :
    TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R) :=
  totallyBounded_toWkpSpace_image_closedBall_of_totallyBounded hs fun _ hj =>
    totallyBounded_setOf_weakIteratedFDeriv_of_hasLipschitzBoundary hp hL hΩb
      ((Int.fract_nonneg s).lt_of_ne' hs) R hj

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded Lipschitz domains**: for `Ω` bounded and open with
Lipschitz boundary, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, the inclusion
`W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` is a compact operator. -/
theorem WspSpace.isCompactOperator_toWkpSpaceCLM_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toWkpSpaceCLM ℝ μ Ω p s F) :=
  isCompactOperator_toWkpSpaceCLM_of_totallyBounded
    (totallyBounded_toWkpSpace_image_closedBall_of_hasLipschitzBoundary hp hs hL hΩb)

/-- **`W^{s,p}(Ω) ⋐ Lᵖ(Ω)` on bounded Lipschitz domains**: for `Ω` bounded and open with
Lipschitz boundary, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, the inclusion
`W^{s,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WspSpace.isCompactOperator_toLpCLM_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toLpCLM ℝ μ Ω p s F) :=
  (isCompactOperator_toWkpSpaceCLM_of_hasLipschitzBoundary (μ := μ) (F := F) hp hs hL
    hΩb).clm_comp (WkpSpace.toLpCLM ℝ μ Ω p ⌊s⌋₊ F)

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded Lipschitz domains, sequence form**: for `Ω` bounded
and open with Lipschitz boundary, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, every
bounded sequence of `W^{s,p}(Ω; F)` has a subsequence converging in `W^{⌊s⌋₊,p}(Ω; F)`. -/
theorem WspSpace.exists_subseq_tendsto_toWkpSpace_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : ℕ → WspSpace μ Ω p s F) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p ⌊s⌋₊ F), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).toWkpSpace) atTop (𝓝 a) :=
  exists_subseq_tendsto_toWkpSpace_of_totallyBounded
    (totallyBounded_toWkpSpace_image_closedBall_of_hasLipschitzBoundary hp hs hL hΩb) u hC

/-- **`W^{s,p}(Ω) ⋐ W^{k,p}(Ω)`, `k ≤ ⌊s⌋₊`, on bounded Lipschitz domains, sequence form**: for
`Ω` bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, noninteger `s`, `k ≤ ⌊s⌋₊` and `F`
finite-dimensional, every bounded sequence of `W^{s,p}(Ω; F)` has a subsequence converging in
`W^{k,p}(Ω; F)`. For `s = 2 + ε`, `0 < ε < 1`, `k = 2`, `p = 2`: `H^{2+ε}(Ω) ⋐ H²(Ω)`. -/
theorem WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_hasLipschitzBoundary (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) {k : ℕ} (hk : k ≤ ⌊s⌋₊)
    (u : ℕ → WspSpace μ Ω p s F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p k F), StrictMono φ ∧
      Tendsto (fun n => WkpSpace.inclusion ℝ μ Ω p F hk (u (φ n)).toWkpSpace) atTop (𝓝 a) :=
  exists_subseq_tendsto_inclusion_toWkpSpace_of_totallyBounded hk
    (totallyBounded_toWkpSpace_image_closedBall_of_hasLipschitzBoundary hp hs hL hΩb) u hC

end Bundled

/-! ### `W^{s,p}(Ω) ↪ L^q(Ω)` -/

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **`W^{s,p}(Ω) ↪ L^q(Ω)` on bounded Lipschitz domains**: for `Ω` bounded and measurable with
Lipschitz boundary, `1 ≤ p < ∞`, `p ≤ q ≤ ∞` and `1/p - s/n < 1/q` (`n = dim E`), there is
`C < ∞` with `‖g‖_{L^q(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{s,p}(Ω)})` for every `g ∈ Lᵖ(Ω; F)`. -/
theorem HasLipschitzBoundary.exists_eLpNorm_le_fracDiffENorm {Ω : Set E}
    (hL : HasLipschitzBoundary Ω) (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hpq : p ≤ q) {s : ℝ}
    (hpqs : 1 / p.toReal - s / Module.finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ g : E → F, MemLp g p (μ.restrict Ω) →
      eLpNorm g q (μ.restrict Ω) ≤ C * (eLpNorm g p (μ.restrict Ω) + fracDiffENorm μ Ω p s g) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in the trivial space the exponent condition fails
    have hn := (pos_of_one_div_sub_div_lt_one_div hp1 hp hpq (Nat.cast_nonneg _) hpqs).2
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero] at hn
    exact absurd hn (lt_irrefl 0)
  · exact (hL.hasConeCondition hΩb).exists_eLpNorm_le_fracDiffENorm μ F hΩm hp1 hp hpq hpqs

end Embedding

end PDEResLib
