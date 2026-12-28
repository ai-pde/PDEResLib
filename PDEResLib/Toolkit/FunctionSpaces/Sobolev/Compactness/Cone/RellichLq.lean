import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.RellichLq

/-!
# The Rellich–Kondrachov theorem into `L^q` on domains with the cone condition

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, `Ω ⊆ E`
a bounded open set with the cone condition, `F` a finite-dimensional real normed space and
`1 ≤ p < ∞`. For every `q < ∞` with `1/p - 1/n < 1/q` (that is `q < p* = np/(n - p)` if `p < n`,
and every `q < ∞` if `p ≥ n`), bounded sets of `W^{1,p}(Ω; F)` are relatively compact in
`L^q(Ω; F)`.

## Main results

* `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition_of_lt`: sequence form.
* `PDEResLib.totallyBounded_setOf_memWkp_of_hasConeCondition_of_lt`: total boundedness of the
  `L^q(Ω)`-classes of a bounded set of `W^{1,p}(Ω; F)`.
* `PDEResLib.HasConeCondition.exists_eLpNorm_le_enorm_of_isBounded`: the bundled embedding
  `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for all `q` with `1/p - 1/n < 1/q` (also `q < p`).
* `PDEResLib.WkpSpace.exists_isCompactOperator_of_hasConeCondition_of_lt`: **operator form**:
  there is a compact operator `T : W^{1,p}(Ω; F) → L^q(Ω; F)` with `T u = u` a.e.

## Implementation notes

* The sequence form is an instance of
  `PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_compact_of_lt`
  (`Sobolev/Compactness/Convex/RellichLq.lean`), which interpolates the `Lᵖ` convergence of a
  subsequence (`Sobolev/Compactness/Cone/Rellich.lean`) with a uniform bound in `Lˢ`,
  `q < s`, here from the Sobolev embedding on cone-condition domains
  (`PDEResLib.HasConeCondition.exists_eLpNorm_le`). For `q ≤ p` it is Hölder's inequality.
* The case `q = ∞` (for `p > n`) is not covered: interpolation does not reach it.
* The operator form is stated as an existence statement: Core has no named embedding operator
  `W^{1,p}(Ω) → L^q(Ω)`, and this file does not introduce one.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov in `L^q` on bounded domains with the cone condition, sequence form**:
let `Ω` be bounded and open with the cone condition, `1 ≤ p < ∞`, `F` finite-dimensional, and
`q < ∞` with `1/p - 1/n < 1/q`, `n = dim E`. A sequence `fₙ ∈ W^{1,p}(Ω; F)` with
`‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `L^q(Ω; F)`. -/
theorem MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition_of_lt (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) {f : ℕ → E → F}
    (hf : ∀ n, MemWkp μ Ω p 1 (f n)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g q (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) q (μ.restrict Ω)) atTop (𝓝 0) :=
  MemWkp.exists_subseq_tendsto_eLpNorm_of_compact_of_lt hp hΩb.measure_lt_top.ne
    (fun _ hf _ hfM hDfM ↦ MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition hp hΩ hΩb hf
      hfM hDfM)
    (fun _ hps _ hsn ↦ by
      obtain ⟨C, hC, hCb⟩ := hΩ.exists_eLpNorm_le μ F Fact.out hp hps (by simpa only [one_div])
      exact ⟨C, hC.ne, fun f hf ↦ by simpa only [eLpNorm_weakFDeriv] using hCb f hf⟩)
    hq hpqn hf hfM hDfM

/-- **Rellich–Kondrachov in `L^q` on bounded domains with the cone condition, total
boundedness**: for `Ω` bounded and open with the cone condition, `1 ≤ p < ∞`, `F`
finite-dimensional, `1 ≤ q < ∞` with `1/p - 1/n < 1/q` (`n = dim E`) and `M : ℝ`, the
`L^q(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form
a totally bounded subset of `L^q(Ω; F)`. -/
theorem totallyBounded_setOf_memWkp_of_hasConeCondition_of_lt [Fact (1 ≤ q)] (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hq : q ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) (M : ℝ) :
    TotallyBounded {u : Lp F q (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} :=
  totallyBounded_setOf_memWkp_of_exists_subseq_tendsto fun _ hf hfM hDfM ↦
    MemWkp.exists_subseq_tendsto_eLpNorm_of_hasConeCondition_of_lt hp hΩ hΩb hq hpqn hf hfM hDfM

end Unbundled

/-! ### The bundled spaces -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p}(Ω) ↪ L^q(Ω)` on bounded domains with the cone condition, bundled**: for `Ω`
bounded and open with the cone condition, `1 ≤ p < ∞`, `F` a Banach space and `q ≤ ∞` with
`1/p - 1/n < 1/q` (`n = dim E`; `q < p` is allowed), there is `C < ∞` with
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem HasConeCondition.exists_eLpNorm_le_enorm_of_isBounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (hp : p ≠ ∞)
    (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : WkpSpace μ Ω p 1 F, eLpNorm u q (μ.restrict Ω) ≤ C * ‖u‖ₑ := by
  rcases le_total p q with hpq | hqp
  · exact hΩ.exists_eLpNorm_le_enorm μ hp hpq (by simpa only [one_div] using hpqn) le_rfl
  · exact WkpSpace.exists_eLpNorm_le_enorm_of_le hΩb.measure_lt_top.ne hqp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Rellich–Kondrachov in `L^q` on bounded domains with the cone condition, operator form**:
for `Ω` bounded and open with the cone condition, `1 ≤ p < ∞`, `F` finite-dimensional and
`1 ≤ q < ∞` with `1/p - 1/n < 1/q` (`n = dim E`), there is a compact operator
`T : W^{1,p}(Ω; F) → L^q(Ω; F)` with `T u = u` a.e. on `Ω` (the Sobolev embedding). -/
theorem WkpSpace.exists_isCompactOperator_of_hasConeCondition_of_lt [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hq : q ≠ ∞) (hpqn : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ < q.toReal⁻¹) :
    ∃ T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F q (μ.restrict Ω),
      (∀ u, T u =ᵐ[μ.restrict Ω] u) ∧ IsCompactOperator T :=
  WkpSpace.exists_isCompactOperator_of_totallyBounded
    (hΩ.exists_eLpNorm_le_enorm_of_isBounded hΩb hp hpqn)
    (totallyBounded_setOf_memWkp_of_hasConeCondition_of_lt hp hΩ hΩb hq hpqn)

end Bundled

end PDEResLib
