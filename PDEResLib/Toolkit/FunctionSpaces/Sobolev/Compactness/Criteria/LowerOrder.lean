import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Criteria.TotallyBounded

/-!
# Compact inclusions `W^{k',p}(Ω) → W^{k,p}(Ω)` from total boundedness

Let `E` be a finite-dimensional real normed space, `Ω ⊆ E` open, `F` a real Banach space and
`1 ≤ p`. A Rellich–Kondrachov theorem `W^{1,p}(Ω) ⋐ Lᵖ(Ω)` on a class of domains gives the
compactness of `W^{k',p}(Ω) → W^{k,p}(Ω)`, `k < k'`, by applying it to the differentials. This file
contains that reduction, for every open set. It is applied in `Convex/LowerOrder.lean`,
`Cone/LowerOrder.lean` and `Lipschitz/LowerOrder.lean`.

## Main results

* `PDEResLib.totallyBounded_setOf_weakIteratedFDeriv_of_totallyBounded_of_lt`: the `W^{1,p}`
  theorem for the values `E [×j]→L[ℝ] F` gives total boundedness of the `D^j f`, `j < k`.
* `WkpSpace.totallyBounded_of_forall_ae_eq`: the same criterion for the classes of the `D^j u` in
  the operator norm.
* `WkpSpace.totallyBounded_of_forall_derivLp`: a subset of `W^{k,p}(Ω; F)` is totally bounded if
  its images under `u ↦ D^j u ∈ Lᵖ(Ω)` are, for every `j ≤ k`.
* `WkpSpace.totallyBounded_inclusion_image_of_totallyBounded`: the images of balls of `W^{k',p}`
  are totally bounded in `W^{k,p}`; `WkpSpace.isCompactOperator_inclusion_of_totallyBounded` and
  `WkpSpace.exists_subseq_tendsto_inclusion_of_totallyBounded`: the operator and sequence forms.
* `WkpSpace.inclusion_injective`: the inclusion is injective.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd edition, Academic Press, 2003, Chapter 6.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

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

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}

namespace WkpSpace

omit [IsLocallyFiniteMeasure μ] in
/-- **Total boundedness in `W^{k,p}` through the differentials**: a subset `S` of
`W^{k,p}(Ω; F)` is totally bounded if, for every `j ≤ k`, the set of the
`D^j u ∈ Lᵖ(Ω; FrobeniusMultilinear E F j)`, `u ∈ S`, is totally bounded. -/
theorem totallyBounded_of_forall_derivLp {S : Set (WkpSpace μ Ω p k F)}
    (h : ∀ j (hj : j ≤ k), TotallyBounded (derivLp j hj '' S)) : TotallyBounded S := by
  have hpi : TotallyBounded
      ((fun u (j : Fin (k + 1)) ↦ derivLp j (Nat.lt_succ_iff.1 j.isLt) u) '' S) := by
    refine totallyBounded_pi_of_forall fun j ↦ ?_
    simpa [image_image] using h j (Nat.lt_succ_iff.1 j.isLt)
  have hS : TotallyBounded (toPiLp μ Ω p k F '' S) := by
    have h' := hpi.image (PiLp.uniformContinuous_toLp p
      (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)))
    rw [image_image] at h'
    exact h'
  exact (totallyBounded_preimage (toPiLpₗᵢ μ Ω p k F).isometry.isUniformInducing hS).subset
    (subset_preimage_image _ _)

omit [IsLocallyFiniteMeasure μ] in
/-- **Total boundedness in `W^{k,p}` from classes in the operator norm**: a subset `S` of
`W^{k,p}(Ω; F)` is totally bounded if, for every `j ≤ k`, the `Lᵖ(Ω; E [×j]→L[ℝ] F)`-classes of
the `D^j u`, `u ∈ S`, lie in a totally bounded set. -/
theorem totallyBounded_of_forall_ae_eq {S : Set (WkpSpace μ Ω p k F)}
    (h : ∀ j ≤ k, ∃ T : Set (Lp (E [×j]→L[ℝ] F) p (μ.restrict Ω)), TotallyBounded T ∧
      ∀ u ∈ S, ∃ w ∈ T, w =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ Ω j u) : TotallyBounded S := by
  refine totallyBounded_of_forall_derivLp fun j hj ↦ ?_
  obtain ⟨T, hT, hST⟩ := h j hj
  set L : (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j :=
    ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm :
      (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j)
  refine (hT.image (L.compLpL p (μ.restrict Ω)).uniformContinuous).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwu⟩ := hST u hu
  refine ⟨w, hw, Lp.ext ?_⟩
  filter_upwards [L.coeFn_compLpL w, hwu, coeFn_derivLp j hj u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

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
  refine totallyBounded_of_forall_ae_eq fun j hj ↦ ⟨_, hT j hj, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  exact ⟨(u.memWkp.memLp_weakIteratedFDeriv (hj.trans h)).toLp _,
    ⟨u, u.memWkp, fun i ↦ eLpNorm_weakIteratedFDeriv_le_ofReal hu, MemLp.coeFn_toLp _⟩,
    MemLp.coeFn_toLp _⟩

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

omit [IsLocallyFiniteMeasure μ] in
/-- The inclusion `W^{k',p}(Ω; F) → W^{k,p}(Ω; F)`, `k ≤ k'`, is injective. -/
theorem inclusion_injective (h : k ≤ k') :
    Function.Injective (inclusion ℝ μ Ω p F h) := fun u v huv ↦
  toLp_injective (by rw [← toLp_inclusion (𝕜 := ℝ) h u, ← toLp_inclusion (𝕜 := ℝ) h v, huv])

end WkpSpace

end Bundled

end PDEResLib
