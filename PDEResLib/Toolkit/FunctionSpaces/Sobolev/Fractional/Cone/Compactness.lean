import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.RellichSpace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Cone.Rellich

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

/-- **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded cone-condition sets, total boundedness**: for `Ω` bounded,
measurable and with the cone condition, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional and
`M : ℝ`, the `Lᵖ(Ω)`-classes of the functions `f` with `‖f‖_{Lᵖ(Ω)} ≤ M` and
`[f]_{W^{σ,p}(Ω)} ≤ M` form a totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_fracDiffENorm_le_of_hasConeCondition (hp : p ≠ ∞)
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩ : HasConeCondition Ω) (hσ : 0 < σ)
    (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      fracDiffENorm μ Ω p σ f ≤ ENNReal.ofReal M ∧ u =ᵐ[μ.restrict Ω] f} :=
  totallyBounded_setOf_fracDiffENorm_le hp hΩm hΩb hΩ.hasUniformInteriorShift hσ M

/-- **`W^{σ,p}(Ω) ⋐ Lᵖ(Ω)` on bounded cone-condition sets, sequence form**: for `Ω` bounded,
measurable and with the cone condition, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional, a
sequence `fₙ ∈ Lᵖ(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and `[fₙ]_{W^{σ,p}(Ω)} ≤ M` has a subsequence
converging in `Lᵖ(Ω; F)`. -/
theorem exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le_of_hasConeCondition (hp : p ≠ ∞)
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩ : HasConeCondition Ω) (hσ : 0 < σ)
    {f : ℕ → E → F} (hf : ∀ n, MemLp (f n) p (μ.restrict Ω)) {M : ℝ}
    (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hsM : ∀ n, fracDiffENorm μ Ω p σ (f n) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_fracDiffENorm_le hp hΩm hΩb hΩ.hasUniformInteriorShift hσ hf
    hfM hsM

end Order

/-! ### Higher order: `W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` -/

section HigherOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ} {k j : ℕ}

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded cone-condition domains, total boundedness**: let `Ω`
be bounded and open with the cone condition, `1 ≤ p < ∞`, `σ > 0`, `F` finite-dimensional,
`M : ℝ` and `j ≤ k`. For the `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and
`[D^k f]_{W^{σ,p}(Ω)} ≤ M`, the `Lᵖ(Ω)`-classes of `D^j f` form a totally bounded subset of
`Lᵖ(Ω; E [×j]→L[ℝ] F)` (operator norms). -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_hasConeCondition (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hσ : 0 < σ)
    (M : ℝ) (hj : j ≤ k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} :=
  totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded
    (fun _ _ => totallyBounded_setOf_memWkp_of_hasConeCondition hp hΩ hΩb M)
    (totallyBounded_setOf_fracDiffENorm_le_of_hasConeCondition hp Ω.isOpen.measurableSet hΩb hΩ
      hσ M) hj

/-- **`W^{k+σ,p}(Ω) ⋐ W^{k,p}(Ω)` on bounded cone-condition domains, sequence form**: let `Ω` be
bounded and open with the cone condition, `1 ≤ p < ∞`, `σ > 0` and `F` finite-dimensional. A
sequence `fₙ ∈ W^{k,p}(Ω; F)` with `‖D^i fₙ‖_{Lᵖ(Ω)} ≤ M` for `i ≤ k` and
`[D^k fₙ]_{W^{σ,p}(Ω)} ≤ M` has a subsequence along which every `D^j fₙ`, `j ≤ k`, converges in
`Lᵖ(Ω)`. -/
theorem MemWkp.exists_subseq_tendsto_of_fracDiffENorm_le_of_hasConeCondition (hp : p ≠ ∞)
    (hΩ : HasConeCondition (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (hσ : 0 < σ)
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
    (totallyBounded_setOf_weakIteratedFDeriv_of_hasConeCondition hp hΩ hΩb hσ M hj).subset
      fun _ ⟨f, hf, hP, hu⟩ => ⟨f, hf, hP.1, hP.2, hu⟩) hf fun n => ⟨hfM n, hsM n⟩

end HigherOrder

/-! ### Bundled forms -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded cone-condition domains, total boundedness**: for
`Ω` bounded and open with the cone condition, `1 ≤ p < ∞`, noninteger `s`, `F` finite-dimensional
and `R : ℝ`, the image of the ball of radius `R` of `W^{s,p}(Ω; F)` in `W^{⌊s⌋₊,p}(Ω; F)` is
totally bounded. -/
theorem WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_hasConeCondition (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (R : ℝ) :
    TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R) :=
  totallyBounded_toWkpSpace_image_closedBall_of_totallyBounded hs fun _ hj =>
    totallyBounded_setOf_weakIteratedFDeriv_of_hasConeCondition hp hΩ hΩb
      ((Int.fract_nonneg s).lt_of_ne' hs) R hj

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded cone-condition domains**: for `Ω` bounded and open
with the cone condition, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, the inclusion
`W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` is a compact operator. -/
theorem WspSpace.isCompactOperator_toWkpSpaceCLM_of_hasConeCondition (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toWkpSpaceCLM ℝ μ Ω p s F) :=
  isCompactOperator_toWkpSpaceCLM_of_totallyBounded
    (totallyBounded_toWkpSpace_image_closedBall_of_hasConeCondition hp hs hΩ hΩb)

/-- **`W^{s,p}(Ω) ⋐ Lᵖ(Ω)` on bounded cone-condition domains**: for `Ω` bounded and open with the
cone condition, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, the inclusion
`W^{s,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WspSpace.isCompactOperator_toLpCLM_of_hasConeCondition (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toLpCLM ℝ μ Ω p s F) :=
  (isCompactOperator_toWkpSpaceCLM_of_hasConeCondition (μ := μ) (F := F) hp hs hΩ hΩb).clm_comp
    (WkpSpace.toLpCLM ℝ μ Ω p ⌊s⌋₊ F)

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded cone-condition domains, sequence form**: for `Ω`
bounded and open with the cone condition, `1 ≤ p < ∞`, noninteger `s` and `F`
finite-dimensional, every bounded sequence of `W^{s,p}(Ω; F)` has a subsequence converging in
`W^{⌊s⌋₊,p}(Ω; F)`. -/
theorem WspSpace.exists_subseq_tendsto_toWkpSpace_of_hasConeCondition (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : ℕ → WspSpace μ Ω p s F) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p ⌊s⌋₊ F), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).toWkpSpace) atTop (𝓝 a) :=
  exists_subseq_tendsto_toWkpSpace_of_totallyBounded
    (totallyBounded_toWkpSpace_image_closedBall_of_hasConeCondition hp hs hΩ hΩb) u hC

/-- **`W^{s,p}(Ω) ⋐ W^{k,p}(Ω)`, `k ≤ ⌊s⌋₊`, on bounded cone-condition domains, sequence form**:
for `Ω` bounded and open with the cone condition, `1 ≤ p < ∞`, noninteger `s`, `k ≤ ⌊s⌋₊` and
`F` finite-dimensional, every bounded sequence of `W^{s,p}(Ω; F)` has a subsequence converging in
`W^{k,p}(Ω; F)`. For `s = 2 + ε`, `0 < ε < 1`, `k = 2`, `p = 2`: `H^{2+ε}(Ω) ⋐ H²(Ω)`. -/
theorem WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_hasConeCondition (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hΩ : HasConeCondition (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) {k : ℕ} (hk : k ≤ ⌊s⌋₊)
    (u : ℕ → WspSpace μ Ω p s F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p k F), StrictMono φ ∧
      Tendsto (fun n => WkpSpace.inclusion ℝ μ Ω p F hk (u (φ n)).toWkpSpace) atTop (𝓝 a) :=
  exists_subseq_tendsto_inclusion_toWkpSpace_of_totallyBounded hk
    (totallyBounded_toWkpSpace_image_closedBall_of_hasConeCondition hp hs hΩ hΩb) u hC

end Bundled

end PDEResLib
