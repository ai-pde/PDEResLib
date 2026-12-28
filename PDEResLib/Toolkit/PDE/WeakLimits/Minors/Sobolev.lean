import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Local
import PDEResLib.Toolkit.PDE.WeakLimits.Minors.WeakContinuity

/-!
# Minors of weakly convergent sequences in `W^{1,p}`

If `uₖ ⇀ u` in `W^{1,p}(Ω)`, then `uₖ → u` in `Lᵖ(A)` for every compact `A ⊆ Ω`, without any
assumption on the open set `Ω`. This is
`PDEResLib.WkpSpace.tendsto_eLpNorm_restrict_of_weakTendsto`. With the weak continuity
of minors it gives the usual statement: the minors of order `m ≤ p` of the gradients converge in the
sense of distributions.

## Main results

* `PDEResLib.WkpSpace.tendsto_integral_mul_minor`: **weak continuity of minors** along weakly
  convergent sequences of `W^{1,p}(Ω)`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set WeakConv
open scoped ENNReal NNReal Distributions ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace WkpSpace

/-- **Weak continuity of minors in `W^{1,p}`**: let `m ≤ p`, `1 ≤ p < ∞`, and `uₖⁱ ⇀ uⁱ` in
`W^{1,p}(Ω)` for `i < m`. Then `∫_Ω φ det (Duₖⁱ(aⱼ)) → ∫_Ω φ det (Duⁱ(aⱼ))` for all test functions
`φ`. No assumption is made on the open set `Ω`. -/
theorem tendsto_integral_mul_minor (hp : p ≠ ⊤) {m : ℕ} (hmp : (m : ℝ≥0∞) ≤ p)
    {u : ℕ → Fin m → WkpSpace μ Ω p 1 ℝ} {u₀ : Fin m → WkpSpace μ Ω p 1 ℝ}
    (h : ∀ i, WeakTendsto (fun k ↦ u k i) (u₀ i)) (a : Fin m → E) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * minor (fun i ↦ weakFDeriv μ Ω (u k i) x) a ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * minor (fun i ↦ weakFDeriv μ Ω (u₀ i) x) a ∂μ)) := by
  choose C hC using fun i ↦ exists_norm_le_of_weakTendsto (h i)
  have hle {A : Set E} (hA : A ⊆ Ω) : μ.restrict A ≤ μ.restrict Ω := Measure.restrict_mono hA le_rfl
  refine tendsto_integral_mul_minor_local hmp
    (fun k i ↦ (u k i).memWkp.hasWeakFDeriv_weakFDeriv le_rfl)
    (fun i ↦ (u₀ i).memWkp.hasWeakFDeriv_weakFDeriv le_rfl)
    (fun A hA _ k i ↦ (u k i).memWkp.memLp.mono_measure (hle hA))
    (fun A hA _ i ↦ (u₀ i).memWkp.memLp.mono_measure (hle hA))
    (fun A hA _ i ↦ ((u₀ i).memWkp.memLp_weakFDeriv le_rfl).mono_measure (hle hA))
    (fun A hA _ ↦ ⟨∑ i, (C i).toNNReal, fun k i ↦ ?_⟩)
    (fun A hA hAc i ↦ tendsto_eLpNorm_restrict_of_weakTendsto hp (h i) hAc hA) a φ
  refine (eLpNorm_mono_measure _ (hle hA)).trans ?_
  rw [eLpNorm_weakFDeriv]
  have h1 : (C i).toNNReal ≤ ∑ i, (C i).toNNReal :=
    Finset.single_le_sum (f := fun i ↦ (C i).toNNReal) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  refine le_trans ?_ (ENNReal.coe_le_coe.2 h1)
  have h2 : eLpNorm (weakIteratedFDeriv μ Ω 1 (u k i)) p (μ.restrict Ω) ≤
      ‖derivLp 1 le_rfl (u k i)‖ₑ := by
    rw [enorm_derivLp]
    refine eLpNorm_mono_ae ((u k i).memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    exact FrobeniusMultilinear.norm_ofFrobenius_le
      (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 1 (u k i) x))
  refine h2.trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_derivLp_le 1 le_rfl (u k i)).trans (hC i k))

end WkpSpace

end PDEResLib
