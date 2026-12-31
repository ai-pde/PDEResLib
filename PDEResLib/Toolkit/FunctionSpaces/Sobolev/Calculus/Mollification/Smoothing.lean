import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# Smoothing estimates for compactness

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `F` a real
Banach space. This file proves the two quantitative facts about mollification on which the
compactness theorems of `Sobolev/Compactness/` rest:

* mollification at scale `r` moves a `C¹` function by at most `r ‖Dψ‖_{Lᵖ}` in `Lᵖ`, and
* the mollification of an integrable function is bounded and Lipschitz, with constants
  controlled by `‖g‖_{L¹}` and the kernel only.

## Main results

* `PDEResLib.enorm_sub_le_lintegral_enorm_fderiv`: the fundamental theorem of calculus along a
  segment, `‖ψ (x - t) - ψ x‖ ≤ ‖t‖ ∫₀¹ ‖Dψ (x - s t)‖ ds`, for `ψ ∈ C¹(U)` and the segment in the
  open set `U`.
* `PDEResLib.eLpNorm_le_eLpNorm_sub_add`: `‖A‖_p ≤ ‖A - D‖_p + ‖D‖_p`.
* `PDEResLib.lintegral_enorm_normed_eq_one`: `φ.normed μ` is a probability weight.
* `PDEResLib.eLpNorm_normed_convolution_indicator_sub_le`: **local smoothing estimate**. If `ψ` is
  `C¹` on an open set `U` containing a compact set `K ⊇ cthickening r Ω`, and `ρ` is a normalized
  bump function of radius `r`, then `‖ρ ⋆ (1_K ψ) - ψ‖_{Lᵖ(Ω)} ≤ r ‖Dψ‖_{Lᵖ(K)}` for
  `1 ≤ p < ∞` (operator norm of `Dψ`).
* `PDEResLib.norm_normed_convolution_le`,
  `PDEResLib.dist_normed_convolution_le_of_lipschitzWith`:
  `‖(ρ ⋆ g) x‖ ≤ C ‖g‖_{L¹}` if `ρ ≤ C`, and `ρ ⋆ g` is `L ‖g‖_{L¹}`-Lipschitz if `ρ` is
  `L`-Lipschitz.

## Implementation notes

* The smoothing estimate is local: only the values of `ψ` on `K` enter, so it applies to functions
  which are smooth near `Ω` only (mollifications of Sobolev functions on a larger open set, or
  dilations of such). Convolving `1_K ψ` instead of `ψ` makes the convolution integral genuine
  without any assumption on `ψ` outside `K`.
* The proof writes `ρ ⋆ g (x) - ψ x = ∫ ρ(t) (ψ(x - t) - ψ x) dt`, bounds the integrand by the
  fundamental theorem of calculus, applies Jensen's inequality (`PDEResLib.lintegral_mul_rpow_le`)
  for the probability measures `ρ μ` and `ds` on `[0, 1]`, and integrates in `x` with Tonelli and
  translation invariance.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### The fundamental theorem of calculus along a segment -/

section FTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Fundamental theorem of calculus along a segment**: if `ψ` is `C¹` on an open set `U`
containing the segment `{x - s t | s ∈ [0, 1]}`, then
`‖ψ (x - t) - ψ x‖ ≤ ‖t‖ ∫₀¹ ‖Dψ (x - s t)‖ ds` (operator norm). -/
theorem enorm_sub_le_lintegral_enorm_fderiv {ψ : E → F} {U : Set E} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {x t : E} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, x - s • t ∈ U) :
    ‖ψ (x - t) - ψ x‖ₑ ≤ ‖t‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (x - s • t)‖ₑ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ ψ (x - s • t))
      (fderiv ℝ ψ (x - s • t) (-t)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : DifferentiableAt ℝ ψ (x - s • t) :=
      (hψ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg s hs))
    have h2 : HasDerivAt (fun u : ℝ ↦ x - u • t) (-t) s := by
      simpa using ((hasDerivAt_id s).smul_const t).const_sub x
    exact h1.hasFDerivAt.comp_hasDerivAt s h2
  have hc : ContinuousOn (fun s : ℝ ↦ fderiv ℝ ψ (x - s • t) (-t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
      fun s hs ↦ hseg s hs).clm_apply continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simp only [one_smul, zero_smul, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
  calc ‖∫ s in Ioc (0 : ℝ) 1, fderiv ℝ ψ (x - s • t) (-t)‖ₑ
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ ψ (x - s • t) (-t)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (x - s • t)‖ₑ * ‖t‖ₑ :=
        (lintegral_mono fun s ↦ by
          simpa using ContinuousLinearMap.le_opENorm (fderiv ℝ ψ (x - s • t)) (-t)).trans
          (lintegral_mono_set Ioc_subset_Icc_self)
    _ = _ := by rw [lintegral_mul_const' _ _ eNorm_ne_top, mul_comm]

end FTC

/-! ### The triangle inequality in `Lᵖ` -/

/-- The triangle inequality in the form `‖A‖_p ≤ ‖A - D‖_p + ‖D‖_p` (stated for a general normed
group, so that it applies without elaboration overhead to spaces of multilinear maps). -/
theorem eLpNorm_le_eLpNorm_sub_add {α G : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] {p : ℝ≥0∞} {A D : α → G}
    (hp1 : 1 ≤ p) :
    eLpNorm A p ν ≤ eLpNorm (A - D) p ν + eLpNorm D p ν :=
  calc eLpNorm A p ν = eLpNorm (A - D + D) p ν := by rw [sub_add_cancel]
    _ ≤ _ := eLpNorm_add_le hp1

/-! ### Mollification of `C¹` functions -/

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

omit [μ.IsAddHaarMeasure] in
/-- The normalized bump function `φ.normed μ` has total mass `1` as a weight. -/
theorem lintegral_enorm_normed_eq_one [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (φ : ContDiffBump (0 : E)) :
    ∫⁻ t, ‖φ.normed μ t‖ₑ ∂μ = 1 := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm φ.integrable_normed]
  simp_rw [Real.norm_of_nonneg (φ.nonneg_normed _), φ.integral_normed, ENNReal.ofReal_one]

omit [μ.IsAddHaarMeasure] in
/-- The weighted integral of `P` over all segments from `x` to `x - t` is the product of the
integrals of `W` and `P`. -/
private theorem lintegral_weighted_segment [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (P W : E → ℝ≥0∞) (hP : Measurable P)
    (hW : Measurable W) :
    (∫⁻ x, ∫⁻ t, W t * (∫⁻ s in Icc (0 : ℝ) 1, P (x - s • t)) ∂μ ∂μ) =
      (∫⁻ t, W t ∂μ) * ∫⁻ y, P y ∂μ := by
  let I : Measure ℝ := volume.restrict (Icc 0 1)
  let H (x t : E) := ∫⁻ s, P (x - s • t) ∂I
  have hF : Measurable (fun z : (E × E) × ℝ ↦ P (z.1.1 - z.2 • z.1.2)) :=
    hP.comp (measurable_fst.fst.sub (measurable_snd.smul measurable_fst.snd))
  have hH : Measurable (fun z : E × E ↦ H z.1 z.2) := hF.lintegral_prod_right'
  have hcol (t : E) : (∫⁻ x, H x t ∂μ) = ∫⁻ y, P y ∂μ := by
    have hslice : Measurable (fun z : E × ℝ ↦ P (z.1 - z.2 • t)) :=
      hP.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
    change (∫⁻ x, ∫⁻ s, P (x - s • t) ∂I ∂μ) = _
    rw [lintegral_lintegral_swap hslice.aemeasurable]
    simp_rw [lintegral_sub_right_eq_self P]
    rw [lintegral_const, show I Set.univ = 1 by simp [I], mul_one]
  change (∫⁻ x, ∫⁻ t, W t * H x t ∂μ ∂μ) = _
  have hprod : AEMeasurable (Function.uncurry fun x t ↦ W t * H x t) (μ.prod μ) :=
    ((hW.comp measurable_snd).mul hH).aemeasurable
  rw [lintegral_lintegral_swap hprod]
  calc (∫⁻ t, ∫⁻ x, W t * H x t ∂μ ∂μ) =
      ∫⁻ t, W t * (∫⁻ y, P y ∂μ) ∂μ := by
        refine lintegral_congr fun t ↦ ?_
        have hm : Measurable (fun x : E ↦ H x t) :=
          hH.comp (measurable_id.prodMk (measurable_const (a := t)))
        exact (lintegral_const_mul (μ := μ) (W t) hm).trans (congrArg (W t * ·) (hcol t))
    _ = _ := lintegral_mul_const _ hW

/-- **Local smoothing estimate**: let `ψ` be `C¹` on an open set `U` containing a compact set
`K ⊇ cthickening r Ω`, `r = φ.rOut`. Then the mollification of `1_K ψ` by the normalized bump
function `φ.normed μ` satisfies `‖ρ ⋆ (1_K ψ) - ψ‖_{Lᵖ(Ω)} ≤ r ‖Dψ‖_{Lᵖ(K)}` for `1 ≤ p < ∞`. -/
theorem eLpNorm_normed_convolution_indicator_sub_le (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {Ω K U : Set E} (hΩ : MeasurableSet Ω) (hK : IsCompact K)
    (hΩK : cthickening φ.rOut Ω ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U) {ψ : E → F}
    (hψ : ContDiffOn ℝ 1 ψ U) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ - ψ) p
        (μ.restrict Ω) ≤ ENNReal.ofReal φ.rOut * eLpNorm (fderiv ℝ ψ) p (μ.restrict K) := by
  set r := φ.rOut
  set ρ := φ.normed μ
  set g := K.indicator ψ
  set q := p.toReal with hq_def
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ q := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set G : E → ℝ≥0∞ := K.indicator fun y ↦ ‖fderiv ℝ ψ y‖ₑ with hG_def
  have hG : Measurable G := (measurable_fderiv ℝ ψ).eNorm.indicator hKm
  set w : E → ℝ≥0∞ := fun t ↦ ‖ρ t‖ₑ with hw_def
  have hw : Measurable w := φ.continuous_normed.measurable.eNorm
  have hw1 : ∫⁻ t, w t ∂μ = 1 := lintegral_enorm_normed_eq_one φ
  set I : Set ℝ := Icc 0 1
  have hI1 : ∫⁻ _s in I, (1 : ℝ≥0∞) = 1 := by simp [I]
  have hgi : Integrable g μ :=
    (integrable_indicator_iff hKm).2 ((hψ.mono hKU).continuousOn.integrableOn_compact hK)
  -- the segments from `x ∈ Ω` in the support of the kernel stay in `K`
  have hseg : ∀ x ∈ Ω, ∀ t, w t ≠ 0 → ‖t‖ < r ∧ ∀ s ∈ I, x - s • t ∈ K := by
    intro x hx t ht
    have hts : t ∈ Function.support ρ := fun h ↦ ht (by simp [hw_def, h])
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at hts
    refine ⟨hts, fun s hs ↦ hΩK (mem_cthickening_of_dist_le _ x r Ω hx ?_)⟩
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [norm_nonneg t, hs.2]
  -- pointwise bound
  have hpt : ∀ x ∈ Ω, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - ψ x‖ₑ ≤
      ENNReal.ofReal r * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t)) ∂μ := by
    intro x hx
    have hint : Integrable (fun t ↦ ρ t • g (x - t)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed hgi.locallyIntegrable x
    have hconv : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - ψ x =
        ∫ t, ρ t • (g (x - t) - ψ x) ∂μ := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_sub]
      rw [integral_sub hint ((φ.integrable_normed).smul_const _), integral_smul_const,
        φ.integral_normed, one_smul]
    rw [hconv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
    rw [eNorm_smul]
    by_cases ht : w t = 0
    · rw [show ‖ρ t‖ₑ = 0 from ht, zero_mul]
      exact bot_le
    obtain ⟨htr, hmem⟩ := hseg x hx t ht
    have hgx : g (x - t) = ψ (x - t) :=
      indicator_of_mem (by simpa using hmem 1 ⟨zero_le_one, le_rfl⟩) _
    rw [hgx, mul_left_comm]
    gcongr
    calc ‖ψ (x - t) - ψ x‖ₑ ≤ ‖t‖ₑ * ∫⁻ s in I, ‖fderiv ℝ ψ (x - s • t)‖ₑ :=
          enorm_sub_le_lintegral_enorm_fderiv hU hψ fun s hs ↦ hKU (hmem s hs)
      _ ≤ ENNReal.ofReal r * ∫⁻ s in I, G (x - s • t) := by
          gcongr ?_ * ?_
          · rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal htr.le
          · refine le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
            simp only [hG_def]
            rw [indicator_of_mem (hmem s hs)]
  -- measurability of the integrands
  have hH : ∀ x, Measurable fun t ↦ ∫⁻ s in I, G (x - s • t) := fun x ↦
    ((hG.comp ((measurable_const.sub (measurable_snd.smul measurable_fst)))).lintegral_prod_right'
      (ν := volume.restrict I))
  -- the pointwise bound after Jensen's inequality, twice
  have hpt' : ∀ x ∈ Ω, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - ψ) x‖ₑ ^ q ≤
      ENNReal.ofReal r ^ q * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t) ^ q) ∂μ := by
    intro x hx
    calc ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - ψ) x‖ₑ ^ q
        ≤ (ENNReal.ofReal r * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t)) ∂μ) ^ q :=
          ENNReal.rpow_le_rpow (hpt x hx) hq0.le
      _ = ENNReal.ofReal r ^ q * (∫⁻ t, w t * (∫⁻ s in I, G (x - s • t)) ∂μ) ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      _ ≤ ENNReal.ofReal r ^ q * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t)) ^ q ∂μ := by
          gcongr
          exact lintegral_mul_rpow_le hw (hH x) hw1 hq
      _ ≤ ENNReal.ofReal r ^ q * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t) ^ q) ∂μ := by
          gcongr with t
          have h := lintegral_mul_rpow_le (μ := volume.restrict I)
            (w := fun _ ↦ 1) (h := fun s ↦ G (x - s • t)) measurable_const
            (hG.comp (measurable_const.sub (measurable_id.smul measurable_const))) hI1 hq
          simpa only [one_mul] using h
  -- integration in `x`
  have hlin : ∫⁻ x in Ω, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - ψ) x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal r ^ q * ∫⁻ y in K, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ := by
    calc ∫⁻ x in Ω, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - ψ) x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x in Ω, ENNReal.ofReal r ^ q * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t) ^ q) ∂μ ∂μ :=
          setLIntegral_mono' hΩ hpt'
      _ ≤ ∫⁻ x, ENNReal.ofReal r ^ q * ∫⁻ t, w t * (∫⁻ s in I, G (x - s • t) ^ q) ∂μ ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal r ^ q * (∫⁻ y, G y ^ q ∂μ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
          have hh := lintegral_weighted_segment (μ := μ) (fun y ↦ G y ^ q) w (hG.pow_const q) hw
          rw [hh, hw1, one_mul]
      _ = ENNReal.ofReal r ^ q * ∫⁻ y in K, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ := by
          refine congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal r ^ q * z) ?_
          rw [← lintegral_indicator hKm]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ K
          · simp [hG_def, hy]
          · simp [hG_def, hy, ENNReal.zero_rpow_of_pos hq0]
  have hψΩ : AEStronglyMeasurable ψ (μ.restrict Ω) :=
    (hψ.continuousOn.mono ((self_subset_cthickening Ω).trans (hΩK.trans hKU))).aestronglyMeasurable
      hΩ
  have hconv : AEStronglyMeasurable (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) μ :=
    φ.continuous_normed.aestronglyMeasurable.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hgi.aestronglyMeasurable
  have hder : AEStronglyMeasurable (fderiv ℝ ψ) (μ.restrict K) :=
    ((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).aestronglyMeasurable hKm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'
      ((hconv.mono_measure Measure.restrict_le_self).sub hψΩ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hder]
  calc (∫⁻ x in Ω, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - ψ) x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (ENNReal.ofReal r ^ q * ∫⁻ y in K, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hlin (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

omit [CompleteSpace F] in
/-- The mollification of an integrable function is bounded by `C ‖g‖_{L¹}` if the kernel is
bounded by `C`. -/
theorem norm_normed_convolution_le (φ : ContDiffBump (0 : E)) {g : E → F}
    (hg : Integrable g μ) {C : ℝ} (hC : ∀ y, φ.normed μ y ≤ C) (x : E) :
    ‖(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ ≤ C * ∫ y, ‖g y‖ ∂μ := by
  rw [convolution_eq_swap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul C) (Eventually.of_forall fun y ↦ ?_)
  rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed _)]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

omit [CompleteSpace F] in
/-- The mollification of an integrable function by an `L`-Lipschitz kernel is
`L ‖g‖_{L¹}`-Lipschitz. -/
theorem dist_normed_convolution_le_of_lipschitzWith (φ : ContDiffBump (0 : E))
    {g : E → F} (hg : Integrable g μ) {L : ℝ≥0} (hL : LipschitzWith L (φ.normed μ)) (x x' : E) :
    dist ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x)
        ((φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x') ≤
      L * dist x x' * ∫ y, ‖g y‖ ∂μ := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous
    (φ.continuous_normed (μ := μ))
  have hi : ∀ z, Integrable (fun y ↦ φ.normed μ (z - y) • g y) μ := fun z ↦
    hg.bdd_smul C
      (φ.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hC _)
  rw [convolution_eq_swap, convolution_eq_swap, dist_eq_norm]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub (hi x) (hi x'), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (Eventually.of_forall fun y ↦ ?_)
  rw [← sub_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← dist_eq_norm]
  simpa [dist_sub_right] using hL.dist_le_mul (x - y) (x' - y)

end Smoothing

end PDEResLib
