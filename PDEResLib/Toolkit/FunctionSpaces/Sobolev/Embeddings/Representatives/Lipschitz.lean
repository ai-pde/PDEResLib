import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder

/-!
# Functions with bounded weak differential are Lipschitz

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `F` a real
Banach space. A function `f : E → F` with a weak differential `Df` on `E` with `‖Df‖ ≤ L` a.e.
(operator norm) agrees a.e. with an `L`-Lipschitz function. In particular every
`f ∈ W^{1,∞}(E; F)` has a Lipschitz representative, with Lipschitz constant `‖Df‖_{L^∞}` and
sup norm `‖f‖_{L^∞}` (Evans §5.8, Theorem 4).

## Main results

* `PDEResLib.norm_normed_convolution_le_of_ae_le`: `‖ρ ⋆ g‖ ≤ L` for `‖g‖ ≤ L` a.e.
* `PDEResLib.enorm_le_eLpNorm_top_of_continuousOn`: a function continuous on `Ω` is bounded at
  every point of `Ω` by its essential supremum over `Ω`.
* `PDEResLib.HasWeakFDeriv.exists_lipschitzWith_ae_eq`: the Lipschitz representative, with the sharp
  constant `L`.
* `PDEResLib.MemWkp.exists_lipschitzWith_ae_eq_top`: for `f ∈ W^{1,∞}(E; F)`, a representative
  which is Lipschitz with constant `‖Df‖_{L^∞}` and bounded by `‖f‖_{L^∞}`.

## Implementation notes

The mollifications `ρₙ ⋆ f` are smooth with derivative `ρₙ ⋆ Df`, bounded by `L`, hence
`L`-Lipschitz (mean value inequality), and converge to `f` a.e. (Lebesgue differentiation,
`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`). So `f` is `L`-Lipschitz on a
set of full measure, which is dense, and extends to an `L`-Lipschitz function on `E`
(`PDEResLib.exists_holderOnWith_closure_eqOn` with exponent `1`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- Mollifications preserve a.e. bounds: if `‖g‖ ≤ L` a.e., then `‖(ρ ⋆ g) x‖ ≤ L` for every `x`,
`ρ = φ.normed μ`. -/
theorem norm_normed_convolution_le_of_ae_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : ContDiffBump (0 : E)) {g : E → G} {L : ℝ} (hg : ∀ᵐ y ∂μ, ‖g y‖ ≤ L) (x : E) :
    ‖(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ ≤ L := by
  have hae : ∀ᵐ t ∂μ, ‖g (x - t)‖ ≤ L :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae hg
  rw [convolution_def]
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed μ t) (g (x - t)) ∂μ‖
      ≤ ∫ t, φ.normed μ t * L ∂μ := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const L) ?_
        filter_upwards [hae] with t ht
        rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left ht (φ.nonneg_normed t)
    _ = L := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- **Lipschitz representative**: if `f : E → F` has a weak differential `Df` on `E` with
`‖Df‖ ≤ L` a.e., then `f` agrees a.e. with an `L`-Lipschitz function. -/
theorem HasWeakFDeriv.exists_lipschitzWith_ae_eq {f : E → F} {Df : E → E →L[ℝ] F}
    (h : HasWeakFDeriv μ ⊤ f Df) {L : ℝ≥0} (hL : ∀ᵐ x ∂μ, ‖Df x‖ ≤ L) :
    ∃ g : E → F, LipschitzWith L g ∧ g =ᵐ[μ] f := by
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_bumpOfRadius_one_div_rOut E
  have hloc : LocallyIntegrable f μ := by
    have := (h.2 0).1
    rwa [TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ] at this
  -- the mollifications are `L`-Lipschitz
  have hlip : ∀ n, LipschitzWith L ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
    intro n
    have hcd := contDiffOn_normed_convolution (μ := μ) (φ n) (h.2 0).1
    rw [shrinkOpens_top, TopologicalSpace.Opens.coe_top] at hcd
    have hdiff : Differentiable ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
      (contDiffOn_univ.1 hcd).differentiable (by simp)
    refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
    rw [h.fderiv_normed_convolution (φ n) (by simp), ← NNReal.coe_le_coe, coe_nnNorm]
    exact norm_normed_convolution_le_of_ae_le (φ n) hL x
  -- a.e. convergence
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) (K := 2)
    (φ := φ) (l := atTop) hφ
    (Eventually.of_forall fun _ ↦ (bumpOfRadius_rOut_eq_two_mul_rIn _).le) hloc
  set A := {x | Tendsto (fun n ↦ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)
    atTop (𝓝 (f x))}
  have hA : LipschitzOnWith L f A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    exact le_of_tendsto_of_tendsto' (hx.dist hy) tendsto_const_nhds fun n ↦
      (hlip n).dist_le_mul x y
  obtain ⟨g, hgA, hg⟩ := exists_holderOnWith_closure_eqOn one_pos
    ((holderOnWith_one (C := L)).2 hA)
  rw [(Measure.dense_of_ae (μ := μ) hae : Dense A).closure_eq] at hg
  exact ⟨g, lipschitzOnWith_univ.1 (holderOnWith_one.1 hg), hae.mono fun _ hx ↦ hgA hx⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
omit [μ.IsAddHaarMeasure] in
/-- A function continuous on an open set `Ω` is bounded at every point of `Ω` by its essential
supremum over `Ω`. -/
theorem enorm_le_eLpNorm_top_of_continuousOn [μ.IsOpenPosMeasure] {Ω : TopologicalSpace.Opens E}
    {g : E → F}
    (hgc : ContinuousOn g Ω) {x : E} (hx : x ∈ Ω) :
    ‖g x‖ₑ ≤ eLpNorm g ⊤ (μ.restrict Ω) := by
  by_cases hgm : AEStronglyMeasurable g (μ.restrict Ω)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hgm]
    exact le_top
  rw [eLpNorm_exponent_top hgm]
  by_contra h
  rw [not_le] at h
  set U := (Ω : Set E) ∩ g ⁻¹' {z | eLpNormEssSup g (μ.restrict Ω) < ‖z‖ₑ}
  have hU : IsOpen U := hgc.isOpen_inter_preimage Ω.isOpen
    (isOpen_lt continuous_const continuous_eNorm)
  have hpos : 0 < μ U := hU.measure_pos μ ⟨x, hx, h⟩
  have hae := ae_le_eLpNormEssSup (f := g) (μ := μ.restrict Ω)
  have h0 : μ.restrict Ω U = 0 :=
    measure_mono_null (fun y hy ↦ not_le.2 hy.2) (ae_iff.1 hae)
  rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.2 inter_subset_left] at h0
  exact hpos.ne' h0

/-- **`W^{1,∞}(E; F)` functions are Lipschitz**: every `f ∈ W^{1,∞}(E; F)` agrees a.e. with a
function which is Lipschitz with constant `‖Df‖_{L^∞}` and bounded by `‖f‖_{L^∞}` everywhere. -/
theorem MemWkp.exists_lipschitzWith_ae_eq_top {f : E → F} (hf : MemWkp μ ⊤ ⊤ 1 f) :
    ∃ g : E → F, LipschitzWith (eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) ⊤ μ).toNNReal g ∧
      g =ᵐ[μ] f ∧ ∀ x, ‖g x‖ₑ ≤ eLpNorm f ⊤ μ := by
  have hD : MemLp (weakFDeriv μ ⊤ f) ⊤ μ := by
    simpa only [restrict_top_eq] using hf.memLp_weakFDeriv le_rfl
  have hbound : ∀ᵐ x ∂μ, ‖weakFDeriv μ ⊤ f x‖ ≤
      ((eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) ⊤ μ).toNNReal : ℝ) := by
    rw [← eLpNorm_weakFDeriv, ENNReal.coe_toNNReal_eq_toReal,
      eLpNorm_exponent_top hD.aestronglyMeasurable]
    filter_upwards [ae_le_eLpNormEssSup (f := weakFDeriv μ ⊤ f) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hD.aestronglyMeasurable] at hx ⊢
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hD.eLpNorm_ne_top hx
  obtain ⟨g, hg, hgf⟩ := (hf.hasWeakFDeriv_weakFDeriv le_rfl).exists_lipschitzWith_ae_eq hbound
  refine ⟨g, hg, hgf, fun x ↦ ?_⟩
  have h := enorm_le_eLpNorm_top_of_continuousOn (μ := μ) (Ω := ⊤) hg.continuous.continuousOn
    (mem_univ x)
  rwa [restrict_top_eq, eLpNorm_congr_ae hgf] at h

end PDEResLib
