import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# Compactness of `W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` on bounded convex sets

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` a bounded convex open set, `F` a finite-dimensional real normed space, `1 ≤ p < ∞` and
`s` a real order which is not an integer. This file bundles the fractional Rellich theorem of
`Sobolev/Fractional/Compactness/Rellich.lean`: the inclusion `W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` is a
compact operator.

## Main results

* `WkpSpace.totallyBounded_of_forall_derivLp`: a subset of `W^{k,p}(Ω; F)` is totally bounded if
  its images under `u ↦ D^j u ∈ Lᵖ(Ω)` are, for every `j ≤ k`.
* **Domain-independent reductions**:
  `WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_totallyBounded` (the unbundled
  higher-order Rellich theorem gives total boundedness of the images of balls), and from it
  `WspSpace.isCompactOperator_toWkpSpaceCLM_of_totallyBounded`,
  `WspSpace.exists_subseq_tendsto_toWkpSpace_of_totallyBounded`,
  `WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_totallyBounded` (convergence in
  `W^{k,p}`, `k ≤ ⌊s⌋₊`). The cone-condition and Lipschitz instances are in
  `Sobolev/Fractional/Cone/Compactness.lean` and `Sobolev/Fractional/Cone/LipschitzDomain.lean`.
* `WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_convex`: the image of every ball of
  `W^{s,p}(Ω; F)` in `W^{⌊s⌋₊,p}(Ω; F)` is totally bounded.
* `WspSpace.isCompactOperator_toWkpSpaceCLM_of_convex`: **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)`**, the
  inclusion is a compact operator; `WspSpace.isCompactOperator_toLpCLM_of_convex`:
  `W^{s,p}(Ω) ⋐ Lᵖ(Ω)`; `WspSpace.exists_subseq_tendsto_toWkpSpace_of_convex`: every bounded
  sequence of `W^{s,p}(Ω; F)` has a subsequence converging in `W^{⌊s⌋₊,p}(Ω; F)`.

## Implementation notes

* The norm of `W^{k,p}` is induced by the isometry `WkpSpace.toPiLp` into a finite product of
  `Lᵖ` spaces, so total boundedness reduces to the components `D^j u`; these are handled by
  `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_convex` (operator norms) and transported
  to the Frobenius norms of `WkpSpace.derivLp` by the continuous linear equivalence
  `FrobeniusMultilinear.continuousLinearEquiv`.
* For integer `s` the inclusion is an isometric isomorphism (`WspSpace.equivWkpSpace`), so the
  hypothesis `Int.fract s ≠ 0` is necessary.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section WkpSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Total boundedness in `W^{k,p}` through the differentials**: a subset `S` of
`W^{k,p}(Ω; F)` is totally bounded if, for every `j ≤ k`, the set of the
`D^j u ∈ Lᵖ(Ω; FrobeniusMultilinear E F j)`, `u ∈ S`, is totally bounded. -/
theorem WkpSpace.totallyBounded_of_forall_derivLp {S : Set (WkpSpace μ Ω p k F)}
    (h : ∀ j (hj : j ≤ k), TotallyBounded (derivLp j hj '' S)) : TotallyBounded S := by
  have hpi : TotallyBounded
      ((fun u (j : Fin (k + 1)) => derivLp j (Nat.lt_succ_iff.1 j.2) u) '' S) := by
    refine totallyBounded_pi_of_forall fun j => ?_
    rw [image_image]
    exact h j (Nat.lt_succ_iff.1 j.2)
  have hS : TotallyBounded (toPiLp μ Ω p k F '' S) := by
    have h' := hpi.image (PiLp.uniformContinuous_toLp p
      (fun j : Fin (k + 1) => Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)))
    rw [image_image] at h'
    exact h'
  exact (totallyBounded_preimage (toPiLpₗᵢ μ Ω p k F).isometry.isUniformInducing hS).subset
    (subset_preimage_image _ _)

end WkpSpace

section WspSpaceGeneric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [IsLocallyFiniteMeasure μ] in
/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` from the unbundled theorem, total boundedness**: let `s` be
noninteger, `k = ⌊s⌋₊`, `σ = Int.fract s` and `R : ℝ`. If for every `j ≤ k` the
`Lᵖ(Ω)`-classes of the `D^j f` (operator norms), `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ R`
for `i ≤ k` and `[D^k f]_{W^{σ,p}(Ω)} ≤ R`, form a totally bounded set, then the image of the
ball of radius `R` of `W^{s,p}(Ω; F)` in `W^{k,p}(Ω; F)` is totally bounded. -/
theorem WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_totallyBounded
    (hs : Int.fract s ≠ 0) {R : ℝ}
    (hT : ∀ j ≤ ⌊s⌋₊, TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ f : E → F, MemWkp μ Ω p ⌊s⌋₊ f ∧
      (∀ i ≤ ⌊s⌋₊, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal R) ∧
      fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω ⌊s⌋₊ f) ≤ ENNReal.ofReal R ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f}) :
    TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R) := by
  refine WkpSpace.totallyBounded_of_forall_derivLp fun j hj => ?_
  set L : (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j :=
    ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm :
      (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j) with hL
  refine ((hT j hj).image (L.compLpL p (μ.restrict Ω)).uniformContinuous).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  set v := u.toWkpSpace with hv
  have hvR : ‖v‖ ≤ R := (norm_toWkpSpace_le u).trans hu
  -- the operator norm of `D^i v` is bounded by its Frobenius norm
  have hD : ∀ i (hi : i ≤ ⌊s⌋₊), eLpNorm (weakIteratedFDeriv μ Ω i v) p (μ.restrict Ω) ≤
      ENNReal.ofReal R := fun i hi => by
    calc eLpNorm (weakIteratedFDeriv μ Ω i v) p (μ.restrict Ω)
        ≤ ‖WkpSpace.derivLp i hi v‖ₑ := by
          rw [WkpSpace.enorm_derivLp]
          exact eLpNorm_mono (v.memWkp.memLp_weakIteratedFDeriv hi).aestronglyMeasurable fun x =>
            FrobeniusMultilinear.norm_le_norm_toFrobenius _
      _ ≤ ENNReal.ofReal R := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_derivLp_le i hi v).trans hvR)
  -- the seminorm of `D^k v` in operator norm is bounded by the homogeneous seminorm
  have hfrac : fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω ⌊s⌋₊ v) ≤
      ENNReal.ofReal R := by
    calc fracDiffENorm μ Ω p (Int.fract s) (weakIteratedFDeriv μ Ω ⌊s⌋₊ v)
        ≤ (1 : ℝ≥0) * fracDiffENorm μ Ω p (Int.fract s)
            (fun x => FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ v x)) := by
          refine fracDiffENorm_le_mul_of_norm_sub_le
            ((v.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.fracDiffQuot _ _)
            fun x y => ?_
          rw [NNReal.coe_one, one_mul, ← FrobeniusMultilinear.toFrobenius_sub]
          exact FrobeniusMultilinear.norm_le_norm_toFrobenius _
      _ = homogeneousWspENorm μ Ω p s u := by
          rw [ENNReal.coe_one, one_mul,
            fracDiffENorm_congr_ae (WkpSpace.coeFn_derivLp ⌊s⌋₊ le_rfl v).symm,
            ← WkpSpace.homogeneousWspENorm_eq_fracDiffENorm_derivLp v hs]
          rfl
      _ ≤ ‖u‖ₑ := homogeneousWspENorm_le_enorm hs u
      _ ≤ ENNReal.ofReal R := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hu
  refine ⟨(v.memWkp.memLp_weakIteratedFDeriv hj).toLp _,
    ⟨v, v.memWkp, hD, hfrac, MemLp.coeFn_toLp _⟩, ?_⟩
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := p) (μ := μ.restrict Ω)
    ((v.memWkp.memLp_weakIteratedFDeriv hj).toLp _), MemLp.coeFn_toLp
    (v.memWkp.memLp_weakIteratedFDeriv hj), WkpSpace.coeFn_derivLp j hj v] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, hL]
  rfl

/-- **A compact inclusion `W^{s,p}(Ω) → W^{⌊s⌋₊,p}(Ω)`** if the images of all balls are totally
bounded. -/
theorem WspSpace.isCompactOperator_toWkpSpaceCLM_of_totallyBounded
    (h : ∀ R, TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R)) :
    IsCompactOperator (toWkpSpaceCLM ℝ μ Ω p s F) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall
    (toWkpSpaceCLM ℝ μ Ω p s F).toLinearMap one_pos).2
      ((h 1).closure.isCompact_of_isClosed isClosed_closure)

/-- **Bounded sequences of `W^{s,p}(Ω)` subconverge in `W^{⌊s⌋₊,p}(Ω)`** if the images of all
balls in `W^{⌊s⌋₊,p}(Ω; F)` are totally bounded. -/
theorem WspSpace.exists_subseq_tendsto_toWkpSpace_of_totallyBounded
    (h : ∀ R, TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R))
    (u : ℕ → WspSpace μ Ω p s F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p ⌊s⌋₊ F), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).toWkpSpace) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := ((h C).closure.isCompact_of_isClosed isClosed_closure
    ).tendsto_subseq fun n => subset_closure ⟨u n, mem_closedBall_zero_iff.2 (hC n), rfl⟩
  exact ⟨φ, a, hφ, hlim⟩

/-- **Bounded sequences of `W^{s,p}(Ω)` subconverge in `W^{k,p}(Ω)`, `k ≤ ⌊s⌋₊`**, if the images
of all balls in `W^{⌊s⌋₊,p}(Ω; F)` are totally bounded. -/
theorem WspSpace.exists_subseq_tendsto_inclusion_toWkpSpace_of_totallyBounded {k : ℕ}
    (hk : k ≤ ⌊s⌋₊)
    (h : ∀ R, TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R))
    (u : ℕ → WspSpace μ Ω p s F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p k F), StrictMono φ ∧
      Tendsto (fun n => WkpSpace.inclusion ℝ μ Ω p F hk (u (φ n)).toWkpSpace) atTop (𝓝 a) := by
  obtain ⟨φ, a, hφ, hlim⟩ := exists_subseq_tendsto_toWkpSpace_of_totallyBounded h u hC
  exact ⟨φ, _, hφ, ((WkpSpace.inclusion ℝ μ Ω p F hk).continuous.tendsto a).comp hlim⟩

end WspSpaceGeneric

section WspSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded convex open sets, total boundedness**: for `Ω`
bounded, convex and open, `1 ≤ p < ∞`, noninteger `s`, `F` finite-dimensional and `R : ℝ`, the
image of the ball of radius `R` of `W^{s,p}(Ω; F)` in `W^{⌊s⌋₊,p}(Ω; F)` is totally bounded. -/
theorem WspSpace.totallyBounded_toWkpSpace_image_closedBall_of_convex (hp : p ≠ ∞)
    (hs : Int.fract s ≠ 0) (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (R : ℝ) :
    TotallyBounded (toWkpSpace '' closedBall (0 : WspSpace μ Ω p s F) R) :=
  totallyBounded_toWkpSpace_image_closedBall_of_totallyBounded hs fun _ hj =>
    totallyBounded_setOf_weakIteratedFDeriv_of_convex hp hΩc hΩb
      ((Int.fract_nonneg s).lt_of_ne' hs) R hj

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded convex open sets**: for `Ω` bounded, convex and
open, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, the inclusion
`W^{s,p}(Ω; F) → W^{⌊s⌋₊,p}(Ω; F)` is a compact operator. -/
theorem WspSpace.isCompactOperator_toWkpSpaceCLM_of_convex (hp : p ≠ ∞) (hs : Int.fract s ≠ 0)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toWkpSpaceCLM ℝ μ Ω p s F) :=
  isCompactOperator_toWkpSpaceCLM_of_totallyBounded
    (totallyBounded_toWkpSpace_image_closedBall_of_convex hp hs hΩc hΩb)

/-- **`W^{s,p}(Ω) ⋐ Lᵖ(Ω)` on bounded convex open sets**: for `Ω` bounded, convex and open,
`1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, the inclusion
`W^{s,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WspSpace.isCompactOperator_toLpCLM_of_convex (hp : p ≠ ∞) (hs : Int.fract s ≠ 0)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toLpCLM ℝ μ Ω p s F) :=
  (isCompactOperator_toWkpSpaceCLM_of_convex (μ := μ) (F := F) hp hs hΩc hΩb).clm_comp
    (WkpSpace.toLpCLM ℝ μ Ω p ⌊s⌋₊ F)

/-- **`W^{s,p}(Ω) ⋐ W^{⌊s⌋₊,p}(Ω)` on bounded convex open sets, sequence form**: for `Ω` bounded,
convex and open, `1 ≤ p < ∞`, noninteger `s` and `F` finite-dimensional, every bounded sequence of
`W^{s,p}(Ω; F)` has a subsequence converging in `W^{⌊s⌋₊,p}(Ω; F)`. -/
theorem WspSpace.exists_subseq_tendsto_toWkpSpace_of_convex (hp : p ≠ ∞) (hs : Int.fract s ≠ 0)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WspSpace μ Ω p s F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p ⌊s⌋₊ F), StrictMono φ ∧
      Tendsto (fun n => (u (φ n)).toWkpSpace) atTop (𝓝 a) :=
  exists_subseq_tendsto_toWkpSpace_of_totallyBounded
    (totallyBounded_toWkpSpace_image_closedBall_of_convex hp hs hΩc hΩb) u hC

end WspSpace

end PDEResLib
