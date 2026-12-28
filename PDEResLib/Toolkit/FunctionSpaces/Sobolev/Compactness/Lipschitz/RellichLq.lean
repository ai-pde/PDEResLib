import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.RellichLq
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.LipschitzCone

/-!
# The Rellich–Kondrachov theorem into `L^q` on bounded Lipschitz domains

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, `Ω ⊆ E`
a bounded open set with Lipschitz boundary, `F` a finite-dimensional real normed space and
`1 ≤ p < ∞`. For every `q < ∞` with `1/p - 1/n < 1/q` (that is `q < p* = np/(n - p)` if `p < n`,
and every `q < ∞` if `p ≥ n`), bounded sets of `W^{1,p}(Ω; F)` are relatively compact in
`L^q(Ω; F)`.

## Main results

* `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary_of_lt`: sequence form.
* `PDEResLib.totallyBounded_setOf_memWkp_of_hasLipschitzBoundary_of_lt`: total boundedness of
  the `L^q(Ω)`-classes of a bounded set of `W^{1,p}(Ω; F)`.
* `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_enorm_of_isBounded`: the bundled embedding
  `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for all `q` with `1/p - 1/n < 1/q` (also `q < p` and
  `q = ∞`).
* `PDEResLib.WkpSpace.exists_isCompactOperator_of_hasLipschitzBoundary_of_lt`: **operator form**:
  there is a compact operator `T : W^{1,p}(Ω; F) → L^q(Ω; F)` with `T u = u` a.e.

## Implementation notes

Bounded Lipschitz domains have the cone condition
(`PDEResLib.HasLipschitzBoundary.hasConeCondition`), so these are the cone-condition theorems
(`Sobolev/Compactness/Cone/RellichLq.lean`) when `E` is nontrivial. In the trivial space
(`n = 0`, so the condition reads `q < p`) every set is convex and the theorems on bounded convex
sets (`Sobolev/Compactness/Convex/RellichLq.lean`) apply; for the bundled bound, `q < p` there and
Hölder's inequality applies (`PDEResLib.WkpSpace.exists_eLpNorm_le_enorm_of_le`). Hence no
`[Nontrivial E]`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Module
open scoped ENNReal NNReal

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov in `L^q` on bounded Lipschitz domains, sequence form**: let `Ω` be
bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, `F` finite-dimensional, and `q < ∞` with
`1/p - 1/n < 1/q`, `n = dim E`. A sequence `fₙ ∈ W^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and
`‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `L^q(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary_of_lt (hp : p ≠ ∞)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g q (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) q (μ.restrict Ω)) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact MemWkp.exists_subseq_tendsto_eLpNorm_of_convex_of_lt hp
      subsingleton_of_subsingleton.convex hΩb hq hpqn hf hfM hDfM
  · exact MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition_of_lt hp
      (hL.hasConeCondition hΩb) hΩb hq hpqn hf hfM hDfM

/-- **Rellich–Kondrachov in `L^q` on bounded Lipschitz domains, total boundedness**: for `Ω`
bounded and open with Lipschitz boundary, `1 ≤ p < ∞`, `F` finite-dimensional, `1 ≤ q < ∞` with
`1/p - 1/n < 1/q` (`n = dim E`) and `M : ℝ`, the `L^q(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with
`‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset of `L^q(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_hasLipschitzBoundary_of_lt [Fact (1 ≤ q)] (hp : p ≠ ∞)
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) (M : ℝ) :
    TotallyBounded {u : Lp F q (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact totallyBounded_setOf_memWkp_of_convex_of_lt hp subsingleton_of_subsingleton.convex hΩb
      hq hpqn M
  · exact totallyBounded_setOf_memWkp_of_hasConeCondition_of_lt hp (hL.hasConeCondition hΩb) hΩb
      hq hpqn M

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p}(Ω) ↪ L^q(Ω)` on bounded Lipschitz domains, bundled**: for `Ω` bounded and open
with Lipschitz boundary, `1 ≤ p < ∞`, `F` a Banach space and `q ≤ ∞` with `1/p - 1/n < 1/q`
(`n = dim E`; `q < p` is allowed), there is `C < ∞` with `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem HasLipschitzBoundary.exists_eLpNorm_le_enorm_of_isBounded {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hp : p ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p 1 F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  rcases le_total q p with hqp | hpq
  · exact WkpSpace.exists_eLpNorm_le_enorm_of_le hΩb.measure_lt_top.ne hqp
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- `n = 0`: the condition reads `q < p`
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, inv_zero, sub_zero] at hpqn
    have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rcases eq_or_ne q ∞ with rfl | hq
    · rw [ENNReal.toReal_top, inv_zero] at hpqn
      exact absurd hpqn (inv_pos.2 hP).not_gt
    · exact absurd hpqn (inv_anti₀ hP (ENNReal.toReal_mono hq hpq)).not_gt
  · exact (hL.hasConeCondition hΩb).exists_eLpNorm_le_enorm μ hp hpq
      (by simpa only [one_div] using hpqn) le_rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Rellich–Kondrachov in `L^q` on bounded Lipschitz domains, operator form**: for `Ω` bounded
and open with Lipschitz boundary, `1 ≤ p < ∞`, `F` finite-dimensional and `1 ≤ q < ∞` with
`1/p - 1/n < 1/q` (`n = dim E`), there is a compact operator `T : W^{1,p}(Ω; F) → L^q(Ω; F)`
with `T u = u` a.e. on `Ω` (the Sobolev embedding). -/
theorem WkpSpace.exists_isCompactOperator_of_hasLipschitzBoundary_of_lt [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hq : q ≠ ∞) (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) :
    ∃ T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F q (μ.restrict Ω),
      (∀ u, T u =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T :=
  WkpSpace.exists_isCompactOperator_of_totallyBounded
    (hL.exists_eLpNorm_le_enorm_of_isBounded hΩb hp hpqn)
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary_of_lt hp hL hΩb hq hpqn)

end Bundled

end PDEResLib
