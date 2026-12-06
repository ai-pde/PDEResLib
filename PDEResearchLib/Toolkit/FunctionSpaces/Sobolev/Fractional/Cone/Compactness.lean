import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.RellichSpace
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.Rellich

/-!
# Fractional Rellich theorem on cone-condition domains

A set with the cone condition has the uniform interior shift property: shrinking the cone at a
point `x` to height `4ρ/θ` gives a ball of radius `2ρ` inside `Ω` whose centre is at distance
`2ρ/θ` from `x`. Hence the fractional Rellich theorem `W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` holds on every bounded
measurable set with the cone condition.

## Main results

* `PDEResLib.HasConeCondition.hasUniformInteriorShift`: the cone condition (height `h`, aperture
  `θ`) implies the uniform interior shift property with `R = 2/θ` and `ρ₀ = hθ/4`.
* `PDEResLib.totallyBounded_setOf_fracDiffENorm_le_of_hasConeCondition`,
  `PDEResLib.exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_hasConeCondition`: the
  fractional Rellich theorem on bounded measurable sets with the cone condition.
* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_hasConeCondition`,
  `MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_hasConeCondition`:
  **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded open sets with the cone condition**: for `f` bounded in
  `W^{k,p}(Ω)` with `[D^k f]_{W^{σ,p}(Ω)}` bounded, every `D^j f`, `j ≤ k`, ranges in a totally
  bounded subset of `Lᵖ(Ω)`, and a sequence has a subsequence along which all `D^j fₙ` converge.
* **Bundled forms** (inner-product space `E`, noninteger `s`):
  `WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_hasConeCondition` (images of balls),
  `WspSpace.isCompactOperator_toWkpSpaceCLM_of_hasConeCondition` (`W^{s,p} ⋐ W^{⌊s⌋₊,p}`),
  `WspSpace.isCompactOperator_toLpCLM_of_hasConeCondition` (`W^{s,p} ⋐ Lᵖ`),
  `WspSpace.exists_subseq_tendsto_toWkpSpace_of_hasConeCondition` (sequence form) and
  `WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_hasConeCondition` (convergence in
  `W^{k,p}`, `k ≤ ⌊s⌋₊`).

## Implementation notes

* Domain hypotheses for the fractional results follow `Sobolev/Design-Note/FRACTIONAL-DESIGN.md` §9
  (decided 24 Nov 2026): the cone condition for Rellich and the embeddings. It covers bounded
  Lipschitz domains, bounded convex sets with nonempty interior and slit domains. The sharp
  hypothesis is boundedness plus measure density.
* The higher-order and bundled statements are instances of the domain-independent reductions of
  `Sobolev/Fractional/Compactness/Rellich.lean` and
  `Sobolev/Fractional/Compactness/RellichSpace.lean`, fed with the `W^{1,p}` Rellich theorem on
  cone-condition domains (`PDEResLib.totallyBounded_setOf_memWkp_of_hasConeCondition`) and the
  fractional one.
-/

open MeasureTheory Metric Filter TopologicalSpace
open scoped ENNReal Topology

namespace PDEResLib

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- **The cone condition implies the uniform interior shift property.** If every point of `Ω` is
the vertex of a cone of height `h` and aperture `θ` inside `Ω`, then for `0 < ρ ≤ hθ/4` every
`x ∈ Ω` lies within `(2/θ) ρ` of the centre of a closed ball of radius `ρ` inside `Ω`. -/
theorem HasConeCondition.hasUniformInteriorShift (hΩ : HasConeCondition Ω) :
    HasUniformInteriorShift Ω := by
  obtain ⟨h, θ, hh, hθ, hcone⟩ := hΩ
  refine ⟨2 / θ, h * θ / 4, by positivity, fun ρ hρ hρ₀ x hx => ?_⟩
  obtain ⟨d, hd, hsub⟩ := hcone x hx
  -- the cone of height `h' = 4ρ/θ ≤ h` contains `ball (x + (h'/2) • d) (2ρ)`
  set h' : ℝ := 4 * ρ / θ with hh'_def
  have hh' : 0 < h' := by positivity
  have hh'h : h' ≤ h := by
    rw [hh'_def, div_le_iff₀ hθ]
    linarith
  refine ⟨x + (h' / 2) • d, fun y hy => ?_, ?_⟩
  · refine hsub (finiteCone_mono hh'h le_rfl (ball_subset_finiteCone hh' ?_))
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have : h' / 2 * θ = 2 * ρ := by
      rw [hh'_def]
      field_simp
      ring
    rw [this]
    linarith
  · rw [sub_add_cancel_left, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity),
      hh'_def]
    apply le_of_eq
    field_simp
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ}

end Order

/-! ### Higher order: `W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` -/

section HigherOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ} {k j : ℕ}

end HigherOrder

/-! ### Bundled forms -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

end Bundled

end PDEResLib
