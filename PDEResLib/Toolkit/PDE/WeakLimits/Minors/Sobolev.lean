import Mathlib.Analysis.Normed.Module.DoubleDual
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Lemma
import PDEResLib.Toolkit.PDE.WeakLimits.Minors.WeakContinuity

/-!
# Minors of weakly convergent sequences in `W^{1,p}`

If `uₖ ⇀ u` in `W^{1,p}(Ω)`, then `uₖ → u` in `Lᵖ(A)` for every compact `A ⊆ Ω`, without any
assumption on the open set `Ω`. With the weak continuity of minors this gives the usual
statement: the minors of order `m ≤ p` of the gradients converge in the sense of distributions.

## Main results

* `PDEResLib.WkpSpace.tendsto_eLpNorm_restrict_of_weakTendsto`: **local Rellich theorem** for weakly
  convergent sequences.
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

/-- A weakly convergent sequence in a normed space is bounded. -/
theorem exists_norm_le_of_weakTendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} {x₀ : X} (h : WeakTendsto x x₀) : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k ↦ NormedSpace.inclusionInDoubleDual ℝ X (x k))
    (fun ℓ ↦ by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (h ℓ))
      exact ⟨C, fun k ↦ hC _ (mem_range_self k)⟩)
  refine ⟨C, fun k ↦ ?_⟩
  exact ((NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map (x k)).symm.trans_le (hC k)

namespace WkpSpace

/-- **Local Rellich theorem**: if `uₖ ⇀ u` in `W^{1,p}(Ω)`, `1 ≤ p < ∞`, then `uₖ → u` in `Lᵖ(A)`
for every compact `A ⊆ Ω`. -/
theorem tendsto_eLpNorm_restrict_of_weakTendsto (hp : p ≠ ⊤) {u : ℕ → WkpSpace μ Ω p 1 ℝ}
    {u₀ : WkpSpace μ Ω p 1 ℝ} (h : WeakTendsto u u₀) {A : Set E} (hA : IsCompact A)
    (hAΩ : A ⊆ Ω) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - u₀ x) p (μ.restrict A)) atTop (𝓝 0) := by
  obtain ⟨V, hVo, hAV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hA Ω.isOpen hAΩ
  let W : Opens E := ⟨V, hVo⟩
  have hWΩ : W ≤ Ω := subset_closure.trans hVΩ
  have hWb : Bornology.IsBounded (W : Set E) := hVc.isBounded.subset subset_closure
  obtain ⟨χ, hχ1, -⟩ := exists_testFunction_eq_one_on (Ω := W) hA hAV
  have hχ : ContDiffOn ℝ (1 : ℕ) χ W := (χ.contDiff.of_le (by simp)).contDiffOn
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ≤ 1, ∀ x ∈ W, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := by
    have h1 (i : ℕ) := (χ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (χ.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
    choose N hN using h1
    refine ⟨max (N 0) (N 1), fun i hi x _ ↦ ?_⟩
    interval_cases i
    · exact (hN 0 x).trans (le_max_left _ _)
    · exact (hN 1 x).trans (le_max_right _ _)
  let S : WkpSpace μ Ω p 1 ℝ →L[ℝ] WkpSpace μ W p 1 ℝ :=
    (smulCLM μ W p 1 ℝ hχ hM).comp (restrict p 1 ℝ hWΩ)
  have hS (v : WkpSpace μ Ω p 1 ℝ) : (S v : E → ℝ) =ᵐ[μ.restrict W] fun x ↦ χ x • v x := by
    filter_upwards [coeFn_smulCLM (μ := μ) hχ hM (restrict p 1 ℝ hWΩ v),
      coeFn_restrict (μ := μ) hWΩ v] with x h1 h2
    exact h1.trans (by rw [h2])
  have hS0 (v : WkpSpace μ Ω p 1 ℝ) : S v ∈ WkpZero μ W p 1 ℝ := by
    refine mem_WkpZero_iff.2 (((restrict p 1 ℝ hWΩ v).memWkp.memWkpZero_contDiffOn_smul
      Fact.out hp hχ χ.hasCompactSupport χ.tsupport_subset).congr_ae ?_)
    exact (coeFn_smulCLM (μ := μ) hχ hM (restrict p 1 ℝ hWΩ v)).symm
  obtain ⟨C, hC⟩ := exists_norm_le_of_weakTendsto h
  have h1 := WkpZero.tendsto_toLp_of_forall_dual hp hWb (fun k ↦ ⟨S (u k), hS0 (u k)⟩)
    (C := ‖S‖ * C) (fun k ↦ (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC k)
      (norm_nonneg _))) (S u₀).toLp
    ((h.map S).map (toLpCLM ℝ μ W p 1 ℝ))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  have hAW : μ.restrict A ≤ μ.restrict W := Measure.restrict_mono hAV le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun k ↦ ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ hAW)
  have hle := ae_mono hAW
  filter_upwards [hle (hS (u k)), hle (hS u₀), ae_restrict_mem hA.measurableSet] with x h2 h3 hx
  change _ = (S (u k) : E → ℝ) x - (S u₀ : E → ℝ) x
  rw [h2, h3, hχ1 x hx, one_smul, one_smul]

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
