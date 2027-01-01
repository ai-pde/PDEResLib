import Mathlib.Analysis.Normed.Module.DoubleDual
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert

/-!
# Cutoffs and the local Rellich theorem in `W^{1,p}`

Multiplication by a test function `χ ∈ 𝓓(W)`, `W ⊆ Ω`, is a bounded operator from `W^{1,p}(Ω)` to
`W₀^{1,p}(W)`. With the Rellich–Kondrachov theorem in `W₀^{1,p}` this gives: if `uₖ ⇀ u` in
`W^{1,p}(Ω)`, then `uₖ → u` in `Lᵖ(A)` for every compact `A ⊆ Ω`. No assumption is made on the open
set `Ω`.

## Main definitions

* `PDEResLib.WkpZero.testMul`: `v ↦ χ v` from `W^{1,p}(Ω)` to `W₀^{1,p}(W)`.

## Main results

* `PDEResLib.exists_norm_le_of_weakTendsto`: a weakly convergent sequence is bounded.
* `PDEResLib.WkpZero.weakFDeriv_testMul`: the Leibniz rule for `χ v`.
* `PDEResLib.WkpSpace.tendsto_eLpNorm_restrict_of_weakTendsto`: **local Rellich theorem** for weakly
  convergent sequences.
-/

open MeasureTheory TopologicalSpace Filter Topology Set WeakConv
open scoped ENNReal NNReal Distributions ContDiff

noncomputable section

namespace PDEResLib

/-- A weakly convergent sequence in a normed space is bounded. -/
theorem exists_norm_le_of_weakTendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} {x₀ : X} (h : WeakTendsto x x₀) : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k ↦ NormedSpace.inclusionInDoubleDual ℝ X (x k))
    (fun ℓ ↦ by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (h ℓ))
      exact ⟨C, fun k ↦ hC _ (mem_range_self k)⟩)
  refine ⟨C, fun k ↦ ?_⟩
  exact ((NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map (x k)).symm.trans_le (hC k)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω W : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Multiplication by a test function -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- A test function is `C¹` with bounded derivatives. -/
private theorem exists_bound_testFunction [NormedSpace ℝ E] (χ : 𝓓(W, ℝ)) :
    ∃ M, ∀ i ≤ 1, ∀ x ∈ W, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := by
  have h1 (i : ℕ) := (χ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (χ.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
  choose N hN using h1
  refine ⟨max (N 0) (N 1), fun i hi x _ ↦ ?_⟩
  interval_cases i
  · exact (hN 0 x).trans (le_max_left _ _)
  · exact (hN 1 x).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- A test function is `C¹` on its open set. -/
private theorem contDiffOn_testFunction [NormedSpace ℝ E]
    (χ : 𝓓(W, ℝ)) : ContDiffOn ℝ (1 : ℕ) χ W :=
  (χ.contDiff.of_le (by simp)).contDiffOn

namespace WkpZero

variable (μ p) in
omit [μ.IsAddHaarMeasure] in
/-- `v ↦ χ v` as an operator from `W^{1,p}(Ω)` to `W^{1,p}(W)`. -/
private def testMulAux (hW : W ≤ Ω) (χ : 𝓓(W, ℝ)) :
    WkpSpace μ Ω p 1 ℝ →L[ℝ] WkpSpace μ W p 1 ℝ :=
  (WkpSpace.smulCLM μ W p 1 ℝ (contDiffOn_testFunction χ)
    (exists_bound_testFunction χ).choose_spec).comp (WkpSpace.restrict p 1 ℝ hW)

/-- Multiplication by a test function has values in `W₀^{1,p}`. -/
private theorem testMulAux_mem (hp : p ≠ ⊤) (hW : W ≤ Ω) (χ : 𝓓(W, ℝ)) (v : WkpSpace μ Ω p 1 ℝ) :
    testMulAux μ p hW χ v ∈ WkpZero μ W p 1 ℝ := by
  refine mem_WkpZero_iff.2 (((WkpSpace.restrict p 1 ℝ hW v).memWkp.memWkpZero_contDiffOn_smul
    Fact.out hp (contDiffOn_testFunction χ) χ.hasCompactSupport χ.tsupport_subset).congr_ae ?_)
  exact (WkpSpace.coeFn_smulCLM (μ := μ) (contDiffOn_testFunction χ)
    (exists_bound_testFunction χ).choose_spec (WkpSpace.restrict p 1 ℝ hW v)).symm

variable (μ) in
/-- **Multiplication by a test function** `χ ∈ 𝓓(W)`, `W ⊆ Ω`: the bounded operator `v ↦ χ v` from
`W^{1,p}(Ω)` to `W₀^{1,p}(W)`. -/
def testMul (hp : p ≠ ⊤) (hW : W ≤ Ω) (χ : 𝓓(W, ℝ)) :
    WkpSpace μ Ω p 1 ℝ →L[ℝ] WkpZero μ W p 1 ℝ :=
  (testMulAux μ p hW χ).codRestrict _ (testMulAux_mem hp hW χ)

/-- `testMul χ v = χ v` almost everywhere on `W`. -/
theorem coeFn_testMul (hp : p ≠ ⊤) (hW : W ≤ Ω) (χ : 𝓓(W, ℝ)) (v : WkpSpace μ Ω p 1 ℝ) :
    ((testMul μ hp hW χ v : WkpSpace μ W p 1 ℝ) : E → ℝ) =ᵐ[μ.restrict W]
      fun x ↦ χ x * v x := by
  filter_upwards [WkpSpace.coeFn_smulCLM (μ := μ) (contDiffOn_testFunction χ)
    (exists_bound_testFunction χ).choose_spec (WkpSpace.restrict p 1 ℝ hW v),
    WkpSpace.coeFn_restrict (μ := μ) hW v] with x h1 h2
  exact h1.trans (by rw [h2, smul_eq_mul])

/-- **Leibniz rule**: `D(χ v) = v Dχ + χ Dv` almost everywhere on `W`. -/
theorem weakFDeriv_testMul (hp : p ≠ ⊤) (hW : W ≤ Ω) (χ : 𝓓(W, ℝ)) (v : WkpSpace μ Ω p 1 ℝ) :
    ∀ᵐ x ∂μ.restrict W, ∀ a : E,
      weakFDeriv μ W (testMul μ hp hW χ v : WkpSpace μ W p 1 ℝ) x a =
        v x * fderiv ℝ χ x a + χ x * weakFDeriv μ Ω v x a := by
  have h1 := ((v.memWkp.hasWeakFDeriv_weakFDeriv le_rfl).mono hW).contDiff_smul χ.contDiff
  have h2 := h1.weakFDeriv_ae_eq
  have h3 := weakFDeriv_congr_ae (coeFn_testMul (μ := μ) hp hW χ v)
  filter_upwards [h2, h3] with x h4 h5 a
  simp only [smul_eq_mul] at h4
  rw [h5, h4]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end WkpZero

/-! ### The local Rellich theorem -/

/-- **Local Rellich theorem**: if `uₖ ⇀ u` in `W^{1,p}(Ω)`, `1 ≤ p < ∞`, then `uₖ → u` in `Lᵖ(A)`
for every compact `A ⊆ Ω`. -/
theorem WkpSpace.tendsto_eLpNorm_restrict_of_weakTendsto (hp : p ≠ ⊤)
    {u : ℕ → WkpSpace μ Ω p 1 ℝ} {u₀ : WkpSpace μ Ω p 1 ℝ} (h : WeakTendsto u u₀) {A : Set E}
    (hA : IsCompact A) (hAΩ : A ⊆ Ω) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - u₀ x) p (μ.restrict A)) atTop (𝓝 0) := by
  obtain ⟨V, hVo, hAV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hA Ω.isOpen hAΩ
  obtain ⟨V', hV'o, hAV', hV'V, hV'c⟩ := exists_open_between_and_isCompact_closure hA hVo hAV
  let W : Opens E := ⟨V, hVo⟩
  have hWΩ : W ≤ Ω := subset_closure.trans hVΩ
  have hWb : Bornology.IsBounded (W : Set E) := hVc.isBounded.subset subset_closure
  obtain ⟨χ', hχ, -, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV'o hA.isClosed hAV'
  have hs : tsupport χ' = closure V' := by rw [tsupport, hχs]
  let χ : 𝓓(W, ℝ) := ⟨χ', hχ, by rwa [HasCompactSupport, hs], by rwa [hs]⟩
  let S := WkpZero.testMul μ hp hWΩ χ
  obtain ⟨C, hC⟩ := exists_norm_le_of_weakTendsto h
  have h1 := WkpZero.tendsto_toLp_of_forall_dual hp hWb (fun k ↦ S (u k)) (C := ‖S‖ * C)
    (fun k ↦ (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)))
    (S u₀ : WkpSpace μ W p 1 ℝ).toLp
    (((h.map S).map (WkpZero μ W p 1 ℝ).subtypeL).map (toLpCLM ℝ μ W p 1 ℝ))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  have hAW : μ.restrict A ≤ μ.restrict W := Measure.restrict_mono hAV le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun k ↦ ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ hAW)
  have hle := ae_mono hAW
  filter_upwards [hle (WkpZero.coeFn_testMul hp hWΩ χ (u k)),
    hle (WkpZero.coeFn_testMul hp hWΩ χ u₀), ae_restrict_mem hA.measurableSet] with x h2 h3 hx
  have h4 : χ x = 1 := (hχ1 x).1 hx
  change _ = ((S (u k) : WkpSpace μ W p 1 ℝ) : E → ℝ) x - ((S u₀ : WkpSpace μ W p 1 ℝ) : E → ℝ) x
  rw [h2, h3, h4, one_mul, one_mul]

end PDEResLib
