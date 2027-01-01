import Mathlib.Analysis.Normed.Module.DoubleDual
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich

/-!
# Compact inclusions `W^{1,p}(Ω) → Lᵖ(Ω)` from total boundedness

Let `E` be a finite-dimensional real inner-product space, `Ω ⊆ E` open, `F` a real Banach space and
`1 ≤ p`. The Rellich–Kondrachov theorem on a class of domains says that, for every `R`, the
`Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)}, ‖Df‖_{Lᵖ(Ω)} ≤ R` form a totally
bounded set. This file derives the statements on the bundled spaces from that property, for every
open set. They are applied to convex sets, to domains with the cone condition and to Lipschitz
domains in `Sobolev/Compactness/Convex/`, `Cone/` and `Lipschitz/`.

## Main results

* `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`: the inclusion is a compact
  operator; `PDEResLib.WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded`: its sequence form.
* **Weak implies strong**: `PDEResLib.WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded`
  (bounded in `W^{1,p}`, weakly convergent in `Lᵖ`), its Hilbert form
  `PDEResLib.WkpSpace.tendsto_toLp_of_inner_of_totallyBounded`, and
  `PDEResLib.WkpSpace.tendsto_toLp_of_weak_of_totallyBounded` (weakly convergent in `W^{1,p}`).
* `PDEResLib.exists_norm_le_of_forall_tendsto_dual`: a sequence of a real normed space along
  which every continuous linear functional converges is bounded (uniform boundedness).

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd edition, Academic Press, 2003, Chapter 6.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Sections 3.2 and 9.3.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-- **Weakly convergent sequences are bounded**: if `ℓ (x n)` converges for every continuous
linear functional `ℓ` on a real normed space `X`, then `(‖x n‖)` is bounded. -/
theorem exists_norm_le_of_forall_tendsto_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X}
    (h : ∀ ℓ : StrongDual ℝ X, ∃ a : ℝ, Tendsto (fun n ↦ ℓ (x n)) atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
  set g : ℕ → StrongDual ℝ (StrongDual ℝ X) := fun n ↦
    NormedSpace.inclusionInDoubleDual ℝ X (x n) with hg_def
  have hg : ∀ ℓ : StrongDual ℝ X, ∃ C, ∀ n, ‖g n ℓ‖ ≤ C := fun ℓ ↦ by
    obtain ⟨a, ha⟩ := h ℓ
    obtain ⟨C, hC⟩ := ha.norm.bddAbove_range
    exact ⟨C, fun n ↦ by simpa [g, NormedSpace.dual_def] using hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hg
  exact ⟨C, fun n ↦ by
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (x n)]
    exact hC n⟩

section Banach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The image of the ball of radius `R` of `W^{1,p}(Ω; F)` in `Lᵖ(Ω; F)` lies in the set of
`Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ}, ‖Df‖_{Lᵖ} ≤ R`. -/
theorem WkpSpace.toLp_mem_setOf_memWkp {R : ℝ} {u : WkpSpace μ Ω p 1 F} (hu : ‖u‖ ≤ R) :
    u.toLp ∈ {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f} := by
  refine ⟨u, u.memWkp, ?_, ?_, EventuallyEq.rfl⟩
  · rw [WkpSpace.coeFn_def, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_toLp_le u).trans hu)
  · calc eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω)
        ≤ ‖WkpSpace.derivLp 1 le_rfl u‖ₑ := by
          rw [WkpSpace.enorm_derivLp]
          exact eLpNorm_mono (u.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
            fun x ↦ FrobeniusMultilinear.norm_le_norm_toFrobenius _
      _ ≤ ENNReal.ofReal R := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_derivLp_le 1 le_rfl u).trans hu)

/-- **A compact inclusion `W^{1,p}(Ω) → Lᵖ(Ω)` from total boundedness**: if, for every `R`, the
`Lᵖ(Ω)`-classes of the `f ∈ W^{1,p}(Ω; F)` with `‖f‖_{Lᵖ(Ω)}, ‖Df‖_{Lᵖ(Ω)} ≤ R` form a totally
bounded set, then the inclusion `W^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f}) :
    IsCompactOperator (WkpSpace.toLpCLM ℝ μ Ω p 1 F) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (WkpSpace.toLpCLM ℝ μ Ω p 1 F).toLinearMap one_pos).2 ?_
  refine ((hT 1).subset ?_).closure.isCompact_of_isClosed isClosed_closure
  rintro _ ⟨u, hu, rfl⟩
  exact WkpSpace.toLp_mem_setOf_memWkp (mem_closedBall_zero_iff.1 hu)

/-- **Bounded sequences of `W^{1,p}(Ω)` subconverge in `Lᵖ(Ω)`** under the total boundedness
hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`. -/
theorem WkpSpace.exists_subseq_tendsto_toLp_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n ↦ (u (φ n)).toLp) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := ((hT C).closure.isCompact_of_isClosed isClosed_closure
    ).tendsto_subseq fun n ↦ subset_closure (WkpSpace.toLp_mem_setOf_memWkp (hC n))
  exact ⟨φ, a, hφ, hlim⟩

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W^{1,p}` is strong** under the total
boundedness hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`. -/
theorem WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n ↦ ℓ (u n).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) :=
  tendsto_of_totallyBounded_of_forall_dual (hT C)
    (fun n ↦ WkpSpace.toLp_mem_setOf_memWkp (hC n)) hweak

/-- **Weak convergence in `W^{1,p}(Ω)` implies strong convergence in `Lᵖ(Ω)`** under the total
boundedness hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`: if
`ℓ (uₙ) → ℓ (v)` for every continuous linear functional `ℓ` on `W^{1,p}(Ω; F)`, then `uₙ → v` in
`Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_weak_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω p 1 F) (v : WkpSpace μ Ω p 1 F)
    (hweak : ∀ ℓ : StrongDual ℝ (WkpSpace μ Ω p 1 F),
      Tendsto (fun n ↦ ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 v.toLp) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_forall_tendsto_dual fun ℓ ↦ ⟨ℓ v, hweak ℓ⟩
  exact WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded hT u hC v.toLp
    fun ℓ ↦ hweak (ℓ.comp (WkpSpace.toLpCLM ℝ μ Ω p 1 F))

end Banach

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

/-- **Weak convergence in `L²` of a bounded sequence of `H¹` is strong** under the total
boundedness hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`
(`p = 2`): a bounded sequence `uₙ` of `H¹(Ω; F)` with `⟪uₙ, g⟫_{L²} → ⟪a, g⟫_{L²}` for every
`g ∈ L²(Ω; F)` converges to `a` in `L²(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_inner_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F 2 (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω 2 1 f ∧
      eLpNorm f 2 (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) 2 (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω 2 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F 2 (μ.restrict Ω))
    (hweak : ∀ g : Lp F 2 (μ.restrict Ω),
      Tendsto (fun n ↦ inner ℝ (u n).toLp g) atTop (𝓝 (inner ℝ a g))) :
    Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 a) := by
  refine WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded hT u hC a fun ℓ ↦ ?_
  set g := (InnerProductSpace.toDual ℝ (Lp F 2 (μ.restrict Ω))).symm ℓ
  have h : ∀ v, ℓ v = inner ℝ v g := fun v ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp_rw [h]
  exact hweak g

end Hilbert

end PDEResLib
