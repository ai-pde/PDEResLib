import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Local
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Lipschitz

/-!
# `W^{1,∞}(Ω; F)` functions are Lipschitz along segments in `Ω`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
(no boundedness or regularity) and `F` a real Banach space. Every `f ∈ W^{1,∞}(Ω; F)` has a
representative `g` which is continuous on `Ω`, bounded on `Ω` by `‖f‖_{L^∞(Ω)}`, and satisfies

  `‖g x - g y‖ ≤ ‖Df‖_{L^∞(Ω)} ‖x - y‖`   whenever the segment `[x, y]` lies in `Ω`,

with `Df` measured pointwise in the operator norm. This is the analytic input for Lipschitz
representatives on Lipschitz domains, where nearby points are joined by short polygonal paths
inside the domain. On `Ω = E` it is `PDEResLib.MemWkp.exists_lipschitzWith_ae_eq_top`.

## Main results

* `PDEResLib.enorm_le_eLpNorm_top_of_continuousOn`: a function continuous on `Ω` is bounded at
  every point of `Ω` by its essential supremum over `Ω`.
* `PDEResLib.MemWkp.enorm_sub_le_of_segment_subset`: every representative continuous on `Ω`
  satisfies the segment Lipschitz bound.
* `PDEResLib.MemWkp.exists_segment_lipschitz_ae_eq`: the representative, with both bounds.

## Implementation notes

The representative continuous on `Ω` is the one of the local Morrey inequality
(`PDEResLib.MemWkp.exists_continuousOn_ae_eq`, with `p = ∞`). For a segment `[x, y] ⊆ Ω` the
mollifications `ρₙ ⋆ f` are smooth near `[x, y]` for large `n`, with derivative `ρₙ ⋆ Df` bounded
by `‖Df‖_{L^∞(Ω)}`, so the mean value inequality bounds `‖(ρₙ ⋆ f) x - (ρₙ ⋆ f) y‖`; and
`(ρₙ ⋆ f) x = (ρₙ ⋆ g) x → g x` by continuity of `g` at `x`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f : E → F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
omit [μ.IsAddHaarMeasure] in
/-- A function continuous on an open set `Ω` is bounded at every point of `Ω` by its essential
supremum over `Ω`. -/
theorem enorm_le_eLpNorm_top_of_continuousOn [μ.IsOpenPosMeasure] {g : E → F}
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

/-- **Segment Lipschitz bound on `W^{1,∞}(Ω; F)`**, any open `Ω`: every representative `g`
continuous on `Ω` satisfies `‖g x - g y‖ ≤ ‖Df‖_{L^∞(Ω)} ‖x - y‖` whenever `[x, y] ⊆ Ω`. -/
theorem MemWkp.enorm_sub_le_of_segment_subset (hf : MemWkp μ Ω ⊤ 1 f) {g : E → F}
    (hgc : ContinuousOn g Ω) (hgf : g =ᵐ[μ.restrict Ω] f) {x y : E}
    (hseg : segment ℝ x y ⊆ Ω) :
    ‖g x - g y‖ₑ ≤ eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) * ‖x - y‖ₑ := by
  set Df := weakFDeriv μ Ω f
  have hDfw : HasWeakFDeriv μ Ω f Df := hf.hasWeakFDeriv_weakFDeriv le_rfl
  have hDf : MemLp Df ⊤ (μ.restrict Ω) := hf.memLp_weakFDeriv le_rfl
  set L := (eLpNorm Df ⊤ (μ.restrict Ω)).toReal
  have hΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hL : ∀ᵐ z ∂μ, ‖(Ω : Set E).indicator Df z‖ ≤ L := by
    have h1 : ∀ᵐ z ∂μ.restrict Ω, ‖Df z‖ ≤ L := by
      filter_upwards [ae_le_eLpNormEssSup (f := Df) (μ := μ.restrict Ω)] with z hz
      rw [← eLpNorm_exponent_top hDf.aestronglyMeasurable] at hz
      have := ENNReal.toReal_mono hDf.eLpNorm_ne_top hz
      rwa [toReal_eNorm] at this
    rw [ae_restrict_iff' hΩ] at h1
    filter_upwards [h1] with z hz
    by_cases hzΩ : z ∈ (Ω : Set E)
    · rw [indicator_of_mem hzΩ]; exact hz hzΩ
    · rw [indicator_of_notMem hzΩ, norm_zero]; exact ENNReal.toReal_nonneg
  have hcpt : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδΩ⟩ := hcpt.exists_cthickening_subset_open Ω.isOpen hseg
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set u : ℕ → E → F := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hfl : LocallyIntegrableOn f Ω μ := (hDfw.2 0).1
  -- the mollifications are `L`-Lipschitz along the segment
  have hlip : ∀ᶠ n in atTop, ‖u n y - u n x‖ ≤ L * ‖y - x‖ := by
    filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with n hn
    have hsub : segment ℝ x y ⊆ shrinkOpens Ω (φ n).rOut := fun z hz ↦
      mem_shrinkOpens.2 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono hn.le _).trans hδΩ))
    have hdiff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ (u n) z := fun z hz ↦
      ((contDiffOn_normed_convolution (φ n) hfl).contDiffAt
        ((shrinkOpens Ω _).isOpen.mem_nhds (hsub hz))).differentiableAt (by simp)
    have hbd : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (u n) z‖ ≤ L := fun z hz ↦ by
      rw [hDfw.fderiv_normed_convolution (φ n) (hsub hz),
        convolution_eq_of_eqOn (ContinuousLinearMap.lsmul ℝ ℝ)
          (support_normed_subset_closedBall (φ n)) (g := (Ω : Set E).indicator Df)
          (fun w hw ↦ (indicator_of_mem ((mem_shrinkOpens.1 (hsub hz)) hw) Df).symm)]
      exact norm_normed_convolution_le_of_ae_le (φ n) hL z
    exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  -- the mollifications converge to `g` at every point of `Ω`
  have hconv : ∀ z ∈ (Ω : Set E), Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := by
    intro z hz
    set g' := (Ω : Set E).indicator g
    have hg'f : g' =ᵐ[μ] (Ω : Set E).indicator f := by
      filter_upwards [(ae_restrict_iff' hΩ).1 hgf] with w hw
      by_cases hwΩ : w ∈ (Ω : Set E)
      · simp only [g', indicator_of_mem hwΩ, hw hwΩ]
      · simp only [g', indicator_of_notMem hwΩ]
    have hg'm : AEStronglyMeasurable g' μ :=
      (aestronglyMeasurable_indicator_iff hΩ).2 (hf.memLp.aestronglyMeasurable.congr hgf.symm)
    have hg'c : Tendsto g' (𝓝 z) (𝓝 (g z)) := by
      refine (hgc.continuousAt (Ω.isOpen.mem_nhds hz)).tendsto.congr' ?_
      filter_upwards [Ω.isOpen.mem_nhds hz] with w hw
      exact (indicator_of_mem hw g).symm
    have h1 := ContDiffBump.convolution_tendsto_right (μ := μ) (g := fun _ : ℕ ↦ g')
      (k := fun _ ↦ z) hφ (Eventually.of_forall fun _ ↦ hg'm)
      (hg'c.comp tendsto_snd) tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [hφ.eventually (eventually_mem_shrinkOpens hz)] with n hn
    calc ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g') z
        = ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator f) z := by
          rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl hg'f]
      _ = u n z := convolution_eq_of_eqOn (ContinuousLinearMap.lsmul ℝ ℝ)
          (support_normed_subset_closedBall (φ n))
          (fun w hw ↦ indicator_of_mem ((mem_shrinkOpens.1 hn) hw) f)
  have hlim := ((hconv y (hseg (right_mem_segment ℝ x y))).sub
    (hconv x (hseg (left_mem_segment ℝ x y)))).norm
  have hle : ‖g y - g x‖ ≤ L * ‖y - x‖ := le_of_tendsto hlim hlip
  rw [← ofReal_norm, norm_sub_rev, ← ofReal_norm, norm_sub_rev x y,
    ← ENNReal.ofReal_toReal hDf.eLpNorm_ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Lipschitz representative along segments of `W^{1,∞}(Ω; F)`**, any open `Ω`: every
`f ∈ W^{1,∞}(Ω; F)` agrees a.e. on `Ω` with a function `g` continuous on `Ω`, bounded on `Ω` by
`‖f‖_{L^∞(Ω)}`, and with `‖g x - g y‖ ≤ ‖Df‖_{L^∞(Ω)} ‖x - y‖` whenever `[x, y] ⊆ Ω`. -/
theorem MemWkp.exists_segment_lipschitz_ae_eq (hf : MemWkp μ Ω ⊤ 1 f) :
    ∃ g : E → F, ContinuousOn g Ω ∧ g =ᵐ[μ.restrict Ω] f ∧
      (∀ x ∈ Ω, ‖g x‖ₑ ≤ eLpNorm f ⊤ (μ.restrict Ω)) ∧
      ∀ x y, segment ℝ x y ⊆ Ω →
        ‖g x - g y‖ₑ ≤ eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) * ‖x - y‖ₑ := by
  obtain ⟨g, hgc, hgf⟩ := hf.exists_continuousOn_ae_eq le_top (by simp)
  refine ⟨g, hgc, hgf, fun x hx ↦ ?_, fun x y hseg ↦
    hf.enorm_sub_le_of_segment_subset hgc hgf hseg⟩
  rw [← eLpNorm_congr_ae hgf]
  exact (enorm_le_eLpNorm_top_of_continuousOn hgc hx).trans le_rfl

end PDEResLib
