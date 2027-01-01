import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality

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
* `PDEResLib.lintegral_enorm_sub_rpow_le_of_segments`, `PDEResLib.eLpNorm_sub_le_of_segments`:
  **increments along a family of segments**. The `Lᵖ` norm of `ψ (b x - d x) - ψ (b x)` is at most
  `sup ‖d‖` times that of `Dψ`, up to the distortion of the maps `x ↦ b x - s • d x`. The
  translation, dilation and mollification estimates are special cases.
* `PDEResLib.MemWkp.eLpNorm_comp_sub_le_of_contDiffOn`: an estimate of `ψ ∘ T - ψ` by `Dψ` for
  `C¹` functions passes to `W^{1,p}`.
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
* The segment estimate bounds the increment by the fundamental theorem of calculus, applies Jensen's
  inequality (`PDEResLib.lintegral_mul_rpow_le`) on `[0, 1]` and integrates in `x` with Tonelli.
* The smoothing estimate writes `ρ ⋆ g (x) - ψ x = ∫ ρ(t) (ψ(x - t) - ψ x) dt`, applies Minkowski's
  integral inequality and the segment estimate for each translation `t`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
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

/-! ### Integration over segments -/

section Segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Increments along a family of segments**, integrated form: let `ψ` be `C¹` on an open set
`U ⊇ K`, and let the segments from `b x` to `b x - d x`, `‖d x‖ ≤ r`, lie in `K`. If each map
`x ↦ b x - s • d x`, `s ∈ [0, 1]`, increases integrals at most by the factor `c`, then
`∫ ‖ψ (b x - d x) - ψ (b x)‖^q dν ≤ r^q c ∫_K ‖Dψ‖^q dμ` for `q ≥ 1`. -/
theorem lintegral_enorm_sub_rpow_le_of_segments {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] {ψ : E → F} {U K : Set E} (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hK : MeasurableSet K) (hKU : K ⊆ U) {b d : α → E} (hb : Measurable b) (hd : Measurable d)
    {r c : ℝ≥0∞} (hdr : ∀ᵐ x ∂ν, ‖d x‖ₑ ≤ r)
    (hseg : ∀ᵐ x ∂ν, ∀ s ∈ Icc (0 : ℝ) 1, b x - s • d x ∈ K)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ P : E → ℝ≥0∞, Measurable P →
      ∫⁻ x, P (b x - s • d x) ∂ν ≤ c * ∫⁻ y, P y ∂μ) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, ‖ψ (b x - d x) - ψ (b x)‖ₑ ^ q ∂ν ≤
      r ^ q * (c * ∫⁻ y in K, ‖fderiv ℝ ψ y‖ₑ ^ q ∂μ) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  set G : E → ℝ≥0∞ := K.indicator fun y ↦ ‖fderiv ℝ ψ y‖ₑ ^ q
  have hG : Measurable G := ((measurable_fderiv ℝ ψ).eNorm.pow_const q).indicator hK
  have hGm : Measurable fun z : α × ℝ ↦ G (b z.1 - z.2 • d z.1) := hG.comp (by fun_prop)
  calc _ ≤ ∫⁻ x, r ^ q * (∫⁻ s in Icc (0 : ℝ) 1, G (b x - s • d x)) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hdr, hseg] with x hx hs
        calc _ ≤ (r * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (b x - s • d x)‖ₑ) ^ q := by
              gcongr
              exact (enorm_sub_le_lintegral_enorm_fderiv hU hψ fun s h ↦ hKU (hs s h)).trans
                (by gcongr)
          _ ≤ r ^ q * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (b x - s • d x)‖ₑ ^ q := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
              gcongr
              simpa using lintegral_mul_rpow_le (μ := volume.restrict (Icc (0 : ℝ) 1))
                (w := fun _ ↦ 1)
                (h := fun s ↦ ‖fderiv ℝ ψ (b x - s • d x)‖ₑ) measurable_const
                ((measurable_fderiv ℝ ψ).eNorm.comp (by fun_prop)) (by simp) hq
          _ = _ := by
              congr 1
              exact setLIntegral_congr_fun measurableSet_Icc fun s h ↦
                (indicator_of_mem (hs s h) fun y ↦ ‖fderiv ℝ ψ y‖ₑ ^ q).symm
    _ = r ^ q * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x, G (b x - s • d x) ∂ν := by
        rw [lintegral_const_mul _ hGm.lintegral_prod_right',
          lintegral_lintegral_swap hGm.aemeasurable]
    _ ≤ r ^ q * ∫⁻ _s in Icc (0 : ℝ) 1, c * ∫⁻ y, G y ∂μ := by
        gcongr _ * ?_
        exact setLIntegral_mono' measurableSet_Icc fun s hs ↦ hc s hs G hG
    _ = _ := by simp [G, lintegral_indicator hK]

/-- **Increments along a family of segments** in `Lᵖ`, `1 ≤ p < ∞`: under the hypotheses of
`PDEResLib.lintegral_enorm_sub_rpow_le_of_segments`,
`‖ψ (b · - d ·) - ψ (b ·)‖_{Lᵖ(ν)} ≤ r c^{1/p} ‖Dψ‖_{Lᵖ(K)}` (operator norm). -/
theorem eLpNorm_sub_le_of_segments {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] {ψ : E → F} {U K : Set E} (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hK : MeasurableSet K) (hKU : K ⊆ U) {b d : α → E} (hb : Measurable b) (hd : Measurable d)
    (hm : AEStronglyMeasurable (fun x ↦ ψ (b x - d x) - ψ (b x)) ν)
    {r c : ℝ≥0∞} (hdr : ∀ᵐ x ∂ν, ‖d x‖ₑ ≤ r)
    (hseg : ∀ᵐ x ∂ν, ∀ s ∈ Icc (0 : ℝ) 1, b x - s • d x ∈ K)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ P : E → ℝ≥0∞, Measurable P →
      ∫⁻ x, P (b x - s • d x) ∂ν ≤ c * ∫⁻ y, P y ∂μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    eLpNorm (fun x ↦ ψ (b x - d x) - ψ (b x)) p ν ≤
      r * c ^ (1 / p.toReal) * eLpNorm (fderiv ℝ ψ) p (μ.restrict K) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  rw [eLpNorm_le_iff_lintegral_rpow_le hm hp0 hp, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one, eLpNorm_rpow_toReal_eq_lintegral hp0 hp
      (((hψ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU).aestronglyMeasurable hK), mul_assoc]
  exact lintegral_enorm_sub_rpow_le_of_segments hU hψ hK hKU hb hd hdr hseg hc hq

end Segments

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

/-- **Local smoothing estimate**: let `ψ` be `C¹` on an open set `U` containing a compact set
`K ⊇ cthickening r Ω`, `r = φ.rOut`. Then the mollification of `1_K ψ` by the normalized bump
function `φ.normed μ` satisfies `‖ρ ⋆ (1_K ψ) - ψ‖_{Lᵖ(Ω)} ≤ r ‖Dψ‖_{Lᵖ(K)}` for `1 ≤ p < ∞`. -/
theorem eLpNorm_normed_convolution_indicator_sub_le (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {Ω K U : Set E} (hΩ : MeasurableSet Ω) (hK : IsCompact K)
    (hΩK : cthickening φ.rOut Ω ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U) {ψ : E → F}
    (hψ : ContDiffOn ℝ 1 ψ U) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ - ψ) p
        (μ.restrict Ω) ≤ ENNReal.ofReal φ.rOut * eLpNorm (fderiv ℝ ψ) p (μ.restrict K) := by
  have hKm := hK.measurableSet
  have hψK := (hψ.mono hKU).continuousOn
  set g := K.indicator ψ
  have hΩK' : Ω ⊆ K := (self_subset_cthickening Ω).trans hΩK
  have hgi : Integrable g μ := (integrable_indicator_iff hKm).2 (hψK.integrableOn_compact hK)
  have hg : StronglyMeasurable g := by
    classical
    borelize F
    refine stronglyMeasurable_iff_measurable_separable.2
      ⟨by rw [show g = K.piecewise ψ 0 from piecewise_eq_indicator.symm]
          exact hψK.measurable_piecewise continuousOn_const hKm,
        ((hK.image_of_continuousOn hψK).isSeparable.union (finite_singleton 0).isSeparable).mono ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · exact .inl ⟨x, hx, (indicator_of_mem hx _).symm⟩
    · exact .inr (indicator_of_notMem hx _)
  have hconv : φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - ψ =ᵐ[μ.restrict Ω]
      fun x ↦ ∫ t, φ.normed μ t • (g (x - t) - g x) ∂μ := by
    refine ae_restrict_of_forall_mem hΩ fun x hx ↦ ?_
    have hint : Integrable (fun t ↦ φ.normed μ t • g (x - t)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed hgi.locallyIntegrable x
    simp only [smul_sub]
    rw [integral_sub hint (φ.integrable_normed.smul_const _), integral_smul_const,
      φ.integral_normed, one_smul, show g x = ψ x from indicator_of_mem (hΩK' hx) _]
    rfl
  rw [eLpNorm_congr_ae hconv]
  refine (MinkowskiIntegral.eLpNorm_integral_le_of_ne_top
    (f := fun z : E × E ↦ φ.normed μ z.2 • (g (z.1 - z.2) - g z.1))
    ((φ.continuous_normed.stronglyMeasurable.comp_measurable measurable_snd).smul
      ((hg.comp_measurable (measurable_fst.sub measurable_snd)).sub
        (hg.comp_measurable measurable_fst))) hp hp').trans ?_
  calc _ ≤ ∫⁻ t, ‖φ.normed μ t‖ₑ *
        (ENNReal.ofReal φ.rOut * eLpNorm (fderiv ℝ ψ) p (μ.restrict K)) ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        have hdm : StronglyMeasurable fun x ↦ g (x - t) - g x :=
          (hg.comp_measurable (measurable_sub_const t)).sub hg
        refine (eLpNorm_const_smul (φ.normed μ t) (fun x ↦ g (x - t) - g x) p _).le.trans ?_
        rcases eq_or_ne (φ.normed μ t) 0 with h0 | h0
        · simp [h0]
        have ht : ‖t‖ < φ.rOut := by
          simpa [φ.support_normed_eq] using Function.mem_support.2 h0
        have hmem {x : E} (hx : x ∈ Ω) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : x - s • t ∈ K := by
          refine hΩK (mem_cthickening_of_dist_le _ x _ Ω hx ?_)
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
          nlinarith [norm_nonneg t, hs.2]
        have he : (fun x ↦ g (x - t) - g x) =ᵐ[μ.restrict Ω] fun x ↦ ψ (x - t) - ψ x :=
          ae_restrict_of_forall_mem hΩ fun x hx ↦ by
            simp only [g, indicator_of_mem (hΩK' hx),
              indicator_of_mem (show x - t ∈ K by simpa using hmem hx (s := 1) (by simp))]
        gcongr
        rw [eLpNorm_congr_ae he]
        simpa using eLpNorm_sub_le_of_segments (c := 1) (b := fun x ↦ x) (d := fun _ ↦ t) hU hψ
          hKm hKU measurable_id measurable_const (hdm.aestronglyMeasurable.congr he)
          (ae_of_all _ fun _ ↦ (ofReal_norm t).ge.trans (ENNReal.ofReal_le_ofReal ht.le))
          (ae_restrict_of_forall_mem hΩ fun x hx s hs ↦ hmem hx hs)
          (fun s _ P _ ↦ (setLIntegral_le_lintegral _ _).trans (by
            simpa using (lintegral_sub_right_eq_self P (s • t)).le)) hp hp'
    _ = _ := by
        rw [lintegral_mul_const _ φ.continuous_normed.measurable.eNorm,
          lintegral_enorm_normed_eq_one, one_mul]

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

/-! ### From `C¹` functions to Sobolev functions -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

/-- **Passing an increment estimate to `W^{1,p}`**: let `V ⊆ K ⊆ Ω` with `V` open and `K` compact,
and let composition with `T` be bounded from `Lᵖ(K)` to `Lᵖ(A)`, `A ⊆ K`. If
`‖ψ ∘ T - ψ‖_{Lᵖ(A)} ≤ C ‖Dψ‖_{Lᵖ(V)}` for every `ψ ∈ C¹(V; F)`, then
`‖f ∘ T - f‖_{Lᵖ(A)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`. -/
theorem MemWkp.eLpNorm_comp_sub_le_of_contDiffOn (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {V K A : Set E} (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K)
    (hKΩ : K ⊆ Ω) (hAK : A ⊆ K) {T : E → E} {c C : ℝ≥0∞} (hc : c ≠ ∞) (hC : C ≠ ∞)
    (hT : ∀ g : E → F, AEStronglyMeasurable g (μ.restrict K) →
      eLpNorm (fun x ↦ g (T x)) p (μ.restrict A) ≤ c * eLpNorm g p (μ.restrict K))
    (h : ∀ ψ : E → F, ContDiffOn ℝ 1 ψ V → eLpNorm (fun x ↦ ψ (T x) - ψ x) p (μ.restrict A) ≤
      C * eLpNorm (fderiv ℝ ψ) p (μ.restrict V)) :
    eLpNorm (fun x ↦ f (T x) - f x) p (μ.restrict A) ≤
      C * eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) := by
  set φ : ℕ → ContDiffBump (0 : E) := fun j ↦ bumpOfRadius E (1 / ((j : ℝ) + 1))
  have hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) := tendsto_bumpOfRadius_one_div_rOut E
  set ψ : ℕ → E → F := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hloc : LocallyIntegrableOn f Ω μ := locallyIntegrableOn_of_memLp_restrict hf.memLp hp1
  have hα := tendsto_eLpNorm_restrict_normed_convolution_sub (μ := μ) hK hKΩ hφ hp1 hp hf.memLp
  have hβ := hf.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp1 hp hK hKΩ hφ
    le_rfl
  set D := eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω)
  have hlim := ((ENNReal.Tendsto.const_mul hα (.inr hc)).add
    (ENNReal.Tendsto.const_mul (hβ.add (tendsto_const_nhds (x := D))) (.inr hC))).add hα
  rw [mul_zero, zero_add, zero_add, add_zero] at hlim
  rw [eLpNorm_weakFDeriv]
  refine ge_of_tendsto hlim ?_
  filter_upwards [hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ)] with j hj
  have hψK : ContDiffOn ℝ 1 (ψ j) (shrinkOpens Ω (φ j).rOut) :=
    (contDiffOn_normed_convolution (φ j) hloc).of_le (by exact_mod_cast le_top)
  have hfm : AEStronglyMeasurable (f - ψ j) (μ.restrict K) :=
    (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hKΩ le_rfl)).sub
      ((hψK.continuousOn.mono hj).aestronglyMeasurable hK.measurableSet)
  have hdecomp : (fun x ↦ f (T x) - f x) =
      ((fun x ↦ (f - ψ j) (T x)) + fun x ↦ ψ j (T x) - ψ j x) + (ψ j - f) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [hdecomp]
  refine (eLpNorm_add_le hp1).trans (add_le_add ((eLpNorm_add_le hp1).trans (add_le_add ?_ ?_))
    (eLpNorm_mono_measure _ (Measure.restrict_mono hAK le_rfl)))
  · rw [eLpNorm_sub_comm (ψ j)]
    exact hT _ hfm
  · refine (h _ (hψK.mono (hVK.trans hj))).trans ?_
    gcongr
    have hd := ((hψK.mono (hVK.trans hj)).continuousOn_fderiv_of_isOpen hV
      le_rfl).aestronglyMeasurable (μ := μ) hV.measurableSet
    have e : iteratedFDeriv ℝ 1 (ψ j) = fun x ↦
        (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ (ψ j) x) := by
      ext x m
      simp
    calc eLpNorm (fderiv ℝ (ψ j)) p (μ.restrict V)
        = eLpNorm (iteratedFDeriv ℝ 1 (ψ j)) p (μ.restrict V) := by
          rw [e]; exact (eLpNorm_linearIsometryEquiv_comp _ _).symm
      _ ≤ _ := (eLpNorm_le_eLpNorm_sub_add hp1).trans (add_le_add
          (eLpNorm_mono_measure _ (Measure.restrict_mono hVK le_rfl))
          (eLpNorm_mono_measure _ (Measure.restrict_mono (hVK.trans hKΩ) le_rfl)))

end Sobolev

end PDEResLib
