import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Compactness.RellichSpace
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.EhrlingLemma

/-!
# Compactness of `W^{k',p}(Ω) → W^{k,p}(Ω)` on bounded convex sets and Ehrling's inequality

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. For
`k < k'` the inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)` is a compact operator, and Ehrling's
inequality `‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C_ε ‖u‖_{Lᵖ}` holds.

## Main results

* **Domain-independent reductions**:
  `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded_of_lt` (the `W^{1,p}`
  Rellich theorem for the values `E [×j]→L[ℝ] F` gives total boundedness of the `D^j f`),
  `WkpSpace.totallyBounded_inclusion_image_of_totallyBounded` (images of balls), and from it
  `WkpSpace.isCompactOperator_inclusion_of_totallyBounded`,
  `WkpSpace.exists_subseq_tendsto_inclusion_of_totallyBounded`. The cone-condition and Lipschitz
  instances are in `Cone/LowerOrder.lean` and `Lipschitz/LowerOrder.lean`.
* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_convex_of_lt`: for `j < k`, the
  `Lᵖ(Ω)`-classes of the differentials `D^j f` of the `f ∈ W^{k,p}(Ω; F)` with
  `‖D^i f‖_{Lᵖ(Ω)} ≤ M`, `i ≤ k`, form a totally bounded set.
* **Bundled forms** (inner-product space `E`): `WkpSpace.totallyBounded_inclusion_image_of_convex`
  (images of bounded sets), `WkpSpace.isCompactOperator_inclusion_of_convex` (the inclusion
  `W^{k',p} → W^{k,p}`, `k < k'`, is a compact operator),
  `WkpSpace.exists_subseq_tendsto_inclusion_of_convex` (sequence form),
  `WkpSpace.inclusion_injective`.
* **Ehrling's inequality**: `WkpSpace.exists_norm_inclusion_le_of_convex` (for any injective
  bounded operator out of `W^{k,p}`) and `WkpSpace.exists_norm_inclusion_le_toLp_of_convex`
  (`‖u‖_{W^{k,p}} ≤ ε ‖u‖_{W^{k',p}} + C_ε ‖u‖_{Lᵖ}`).

## Implementation notes

For `j < k` the differential `D^j f` lies in `W^{1,p}(Ω; E [×j]→L[ℝ] F)` with
`‖D (D^j f)‖_{Lᵖ} = ‖D^{j+1} f‖_{Lᵖ}`, so the Rellich–Kondrachov theorem on convex sets
(`PDEResLib.totallyBounded_setOf_memWkp_of_convex`) applies to it. The bundled statements reduce
to the differentials through `WkpSpace.totallyBounded_of_forall_derivLp`. Ehrling's inequality
is the abstract `IsCompactOperator.exists_norm_le_mul_add_mul_norm_comp` for the compact inclusion.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section UnbundledGeneric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j k : ℕ}

/-- **Rellich–Kondrachov for the differentials from the `W^{1,p}` theorem**: let `M : ℝ` and
`j < k`. If the `Lᵖ(Ω)`-classes of the `g ∈ W^{1,p}(Ω; E [×j]→L[ℝ] F)` with
`‖g‖_{Lᵖ(Ω)}, ‖Dg‖_{Lᵖ(Ω)} ≤ M` form a totally bounded set, then so do the `Lᵖ(Ω)`-classes of the
weak differentials `D^j f` of the `f ∈ W^{k,p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ M` for all
`i ≤ k`. -/
theorem totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded_of_lt {M : ℝ}
    (hT : TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ g : E → E [×j]→L[ℝ] F, MemWkp μ Ω p 1 g ∧
        eLpNorm g p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
        eLpNorm (weakIteratedFDeriv μ Ω 1 g) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
        u =ᵐ[μ.restrict Ω] g})
    (hj : j < k) :
    TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p k f ∧
      (∀ i ≤ k, eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal M) ∧
      u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f} := by
  refine hT.subset ?_
  rintro u ⟨f, hf, hM, hu⟩
  exact ⟨_, hf.weakIteratedFDeriv_memWkp (k := 1) (by omega), hM j hj.le,
    (hf.eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv hj).trans_le (hM (j + 1) hj), hu⟩

end UnbundledGeneric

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

section BundledGeneric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}

namespace WkpSpace

omit [IsLocallyFiniteMeasure μ] in
/-- **`W^{k',p}(Ω) ⋐ W^{k,p}(Ω)` from the unbundled theorem, total boundedness**: let `k ≤ k'`
and `R : ℝ`. If for every `j ≤ k` the `Lᵖ(Ω)`-classes of the `D^j f` (operator norms),
`f ∈ W^{k',p}(Ω; F)` with `‖D^i f‖_{Lᵖ(Ω)} ≤ R` for `i ≤ k'`, form a totally bounded set, then
the image in `W^{k,p}(Ω; F)` of the ball of radius `R` of `W^{k',p}(Ω; F)` is totally bounded. -/
theorem totallyBounded_inclusion_image_of_totallyBounded (h : k ≤ k') {R : ℝ}
    (hT : ∀ j ≤ k, TotallyBounded {u : Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω) |
      ∃ f : E → F, MemWkp μ Ω p k' f ∧
        (∀ i ≤ k', eLpNorm (weakIteratedFDeriv μ Ω i f) p (μ.restrict Ω) ≤ ENNReal.ofReal R) ∧
        u =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j f}) :
    TotallyBounded (inclusion ℝ μ Ω p F h '' closedBall (0 : WkpSpace μ Ω p k' F) R) := by
  refine totallyBounded_of_forall_derivLp fun j hj ↦ ?_
  set L : (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j :=
    ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm :
      (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j) with hL
  refine ((hT j hj).image (L.compLpL p (μ.restrict Ω)).uniformContinuous).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  have hD : ∀ i (hi : i ≤ k'), eLpNorm (weakIteratedFDeriv μ Ω i u) p (μ.restrict Ω) ≤
      ENNReal.ofReal R := fun i hi ↦ by
    calc eLpNorm (weakIteratedFDeriv μ Ω i u) p (μ.restrict Ω)
        ≤ ‖derivLp i hi u‖ₑ := by
          rw [enorm_derivLp]
          exact eLpNorm_mono
            (u.memWkp.memLp_weakIteratedFDeriv hi).aestronglyMeasurable fun x ↦
            FrobeniusMultilinear.norm_le_norm_toFrobenius _
      _ ≤ ENNReal.ofReal R := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((norm_derivLp_le i hi u).trans hu)
  have hjk : j ≤ k' := hj.trans h
  refine ⟨(u.memWkp.memLp_weakIteratedFDeriv hjk).toLp _,
    ⟨u, u.memWkp, hD, MemLp.coeFn_toLp _⟩, ?_⟩
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := p) (μ := μ.restrict Ω)
    ((u.memWkp.memLp_weakIteratedFDeriv hjk).toLp _), MemLp.coeFn_toLp
    (u.memWkp.memLp_weakIteratedFDeriv hjk), coeFn_derivLp j hjk u] with x h₁ h₂ h₃
  have hinc : derivLp j hj (inclusion ℝ μ Ω p F h u) = derivLp j hjk u := rfl
  rw [hinc, h₁, h₂, h₃, hL]
  rfl

/-- **A compact inclusion `W^{k',p}(Ω) → W^{k,p}(Ω)`** if the images of all balls are totally
bounded. -/
theorem isCompactOperator_inclusion_of_totallyBounded (h : k ≤ k')
    (hT : ∀ R : ℝ,
      TotallyBounded (inclusion ℝ μ Ω p F h '' closedBall (0 : WkpSpace μ Ω p k' F) R)) :
    IsCompactOperator (inclusion ℝ μ Ω p F h) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall (inclusion ℝ μ Ω p F h).toLinearMap
    one_pos).2 ((hT 1).closure.isCompact_of_isClosed isClosed_closure)

/-- **Bounded sequences of `W^{k',p}(Ω)` subconverge in `W^{k,p}(Ω)`** if the images of all balls
of `W^{k',p}(Ω; F)` in `W^{k,p}(Ω; F)` are totally bounded. -/
theorem exists_subseq_tendsto_inclusion_of_totallyBounded (h : k ≤ k')
    (hT : ∀ R : ℝ, TotallyBounded (inclusion ℝ μ Ω p F h '' closedBall (0 : WkpSpace μ Ω p k' F) R))
    (u : ℕ → WkpSpace μ Ω p k' F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : WkpSpace μ Ω p k F), StrictMono φ ∧
      Tendsto (fun n ↦ inclusion ℝ μ Ω p F h (u (φ n))) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := ((hT C).closure.isCompact_of_isClosed isClosed_closure
    ).tendsto_subseq fun n ↦ subset_closure ⟨u n, mem_closedBall_zero_iff.2 (hC n), rfl⟩
  exact ⟨φ, a, hφ, hlim⟩

end WkpSpace

end BundledGeneric

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}

namespace WkpSpace

omit [μ.IsAddHaarMeasure] in
/-- The inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)`, `k ≤ k'`, is injective. -/
theorem inclusion_injective (h : k ≤ k') :
    Function.Injective (inclusion ℝ μ Ω p F h) := fun u v huv ↦
  toLp_injective (by rw [← toLp_inclusion (𝕜 := ℝ) h u, ← toLp_inclusion (𝕜 := ℝ) h v, huv])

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
