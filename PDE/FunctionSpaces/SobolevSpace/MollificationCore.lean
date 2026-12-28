import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PDE.FunctionSpaces.SobolevSpace.SobolevSpaces

/-!
# Core mollification estimates and approximation results

`mollify φ U f` is the convolution of the zero-extension of `f : (Fin d → ℝ) →ₘ[μU d U] ℝ`
with the normalized bump `φ.normed volume` (mollifier radius `φ.rOut`).

This file depends on the reusable Sobolev vocabulary from `SobolevSpaces`, including `μU`,
`Cc_inftyU`, `IsWeakMultiDerivU`, and `unitSeq`. The `WkpU`-specific result
`mollify_weakDeriv` lives in the compatibility entry point `Mollification.lean`. Headline
results here:

* **`eLpNorm_mollify_le` (Minkowski-type bound; the quantitative half of M5)**:
  `‖mollify φ U f‖_{Lᵖ(ℝᵈ)} ≤ ‖f‖_{Lᵖ(U)}`.  This is Minkowski's integral inequality for a
  probability kernel, proven unconditionally at the `ℝ≥0∞` level
  (`lintegral_convolution_pow_le`) via the sum-form Hölder inequality
  (`ENNReal.lintegral_mul_norm_pow_le`, exponents `1/p` and `1 − 1/p`) + Tonelli +
  translation invariance of `volume` - no finiteness case analysis anywhere.

* **`eLpNorm_translate_sub_le` (G3a)**: the `L²` translation estimate
  `‖φ(· + y) − φ‖_{L²} ≤ ‖y‖·‖x ↦ ‖Dφ(x)‖‖_{L²}` for `C¹` functions.

* **`eLpNorm_mollify_sub_le` (G3b)**: the mollification error bound
  `‖mollify φb U f − φ‖_{L²(ℝᵈ)} ≤ rOut · ‖x ↦ ‖Dφ(x)‖‖_{L²}` for `Cc∞(U)`
  representatives `φ` of `f` - the quantitative core of Rellich–Kondrachov.

The qualitative half of M5 (`mollify φ f → f` in `Lᵖ` as `φ.rOut → 0`) additionally needs
continuity of translation in `Lᵖ` (via G3a) and is a next step of the plan.
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Zero extension -/

/-- Zero-extension to `ℝᵈ` of (the canonical representative of) an a.e. class on `U`. -/
noncomputable def extZ (U : Set (Fin d → ℝ)) (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
    (Fin d → ℝ) → ℝ :=
  U.indicator f

lemma extZ_ae_eq (hU : MeasurableSet U) (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
    extZ U f =ᵐ[μU d U] ⇑f := by
  filter_upwards [ae_restrict_mem hU] with x hx
  exact Set.indicator_of_mem hx _

lemma extZ_aestronglyMeasurable (hU : MeasurableSet U) (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
    AEStronglyMeasurable (extZ U f) volume :=
  (aestronglyMeasurable_indicator_iff hU).mpr f.aestronglyMeasurable

/-- The zero-extension of a globally-`Lᵖ` function on `U` is locally integrable on all of
`ℝᵈ` (via Hölder on each compact; this can fail for merely locally-`Lᵖ` functions). -/
lemma extZ_locallyIntegrable (hU : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} (hf : MemLp f p (μU d U)) :
    LocallyIntegrable (extZ U f) volume := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  rw [IntegrableOn, extZ, integrable_indicator_iff hU.measurableSet, IntegrableOn,
    Measure.restrict_restrict hU.measurableSet]
  haveI : IsFiniteMeasure (volume.restrict (U ∩ K)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hK.measure_lt_top
  exact (hf.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)).integrable
    Fact.out

/-! ## Mollification: definition and smoothness (M1–M3) -/

/-- Mollification of an a.e. class on `U`: convolution of its zero-extension with the
normalized bump `φ.normed volume`. -/
noncomputable def mollify (φ : ContDiffBump (0 : Fin d → ℝ)) (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ :=
  (extZ U f) ⋆ φ.normed volume

/-- The mollification of a (globally) `Lᵖ` function is smooth on all of `ℝᵈ`. -/
lemma mollify_contDiff (φ : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : MemLp f p (μU d U)) {n : ℕ∞} :
    ContDiff ℝ n (mollify φ U f) :=
  HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    φ.hasCompactSupport_normed (extZ_locallyIntegrable hU hf) φ.contDiff_normed

/-! ## Iterated directional derivatives of a convolution (classical side of M4) -/

/-- Right-peeling form of `iteratedFDeriv_succ_apply_right`, with the evaluation pushed
inside: the `(n+1)`-st derivative applied to `m` is the `n`-th derivative of the directional
derivative along the last entry of `m`. -/
lemma iteratedFDeriv_succ_apply_right' {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (n : ℕ) (x : Fin d → ℝ)
    (m : Fin (n + 1) → (Fin d → ℝ)) :
    iteratedFDeriv ℝ (n + 1) F x m
      = iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ F y (m (Fin.last n))) x (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by exact_mod_cast le_top)
  have hcomp : iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ F y (m (Fin.last n))) x
      = (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last n))).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fderiv ℝ F) x) :=
    ContinuousLinearMap.iteratedFDeriv_comp_left
      (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last n))) hfd.contDiffAt
      (by exact_mod_cast le_top)
  rw [hcomp]
  rfl

/-- **Iterated directional derivatives of a convolution hit the smooth factor**:
`D^m (f ⋆ g) = f ⋆ D^m g` for `f` locally integrable and `g` smooth with compact support. -/
lemma iteratedFDeriv_convolution_right (n : ℕ) :
    ∀ {f g : (Fin d → ℝ) → ℝ}, LocallyIntegrable f volume →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
      ∀ (x : Fin d → ℝ) (m : Fin n → (Fin d → ℝ)),
        iteratedFDeriv ℝ n (f ⋆ g) x m
          = (f ⋆ fun z ↦ iteratedFDeriv ℝ n g z m) x := by
  induction n with
  | zero =>
    intro f g hf hg hgs x m
    have h0 : (fun z ↦ iteratedFDeriv ℝ 0 g z m) = g :=
      funext fun z ↦ iteratedFDeriv_zero_apply m
    rw [iteratedFDeriv_zero_apply, h0]
  | succ n ih =>
    intro f g hf hg hgs x m
    have hconv_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ⋆ g) :=
      HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hgs hf hg
    rw [iteratedFDeriv_succ_apply_right' hconv_smooth n x m]
    have hgd_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z ↦ fderiv ℝ g z (m (Fin.last n))) :=
      (hg.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    have hgd_supp : HasCompactSupport (fun z ↦ fderiv ℝ g z (m (Fin.last n))) :=
      HasCompactSupport.comp_left
        (g := fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (m (Fin.last n)))
        (hgs.fderiv ℝ) rfl
    have hfd : (fun y ↦ fderiv ℝ (f ⋆ g) y (m (Fin.last n)))
        = fun y ↦ (f ⋆ fun z ↦ fderiv ℝ g z (m (Fin.last n))) y := by
      funext y
      rw [(hgs.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hf
        (hg.of_le (by exact_mod_cast le_top)) y).fderiv]
      exact convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ) hf
        (hgs.fderiv ℝ) (hg.continuous_fderiv (by simp)) y (m (Fin.last n))
    rw [hfd, ih hf hgd_smooth hgd_supp x (Fin.init m)]
    congr 1
    funext z
    exact (iteratedFDeriv_succ_apply_right' hg n z m).symm

/-! ## Reflection chain rule -/

/-- Iterated derivatives of the reflected function `z ↦ g (x − z)`: composing with the
negation continuous linear map and a translation; the multilinear sign is `(−1)ⁿ`. -/
lemma iteratedFDeriv_comp_const_sub {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (n : ℕ) (x y : Fin d → ℝ)
    (m : Fin n → (Fin d → ℝ)) :
    iteratedFDeriv ℝ n (fun z ↦ g (x - z)) y m
      = (-1 : ℝ) ^ n • iteratedFDeriv ℝ n g (x - y) m := by
  have hdecomp : (fun z : Fin d → ℝ ↦ g (x - z))
      = (fun w : Fin d → ℝ ↦ g (x + w)) ∘ ⇑(-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) := by
    funext z
    simp [sub_eq_add_neg]
  have htrans : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin d → ℝ ↦ g (x + w)) :=
    hg.comp (contDiff_const.add contDiff_id)
  rw [hdecomp,
    ContinuousLinearMap.iteratedFDeriv_comp_right
      (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) htrans y (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have harg : (fun i ↦ (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) (m i))
      = fun i ↦ (-1 : ℝ) • m i := by
    funext i
    simp
  have hpt : (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) y = -y := by simp
  rw [harg, hpt, iteratedFDeriv_comp_add_left n x (-y),
    ContinuousMultilinearMap.map_smul_univ]
  rw [show x + -y = x - y from (sub_eq_add_neg x y).symm]
  congr 1
  simp

/-! ## The reflected bump is a test function -/

/-- For `x` with `closedBall x φ.rOut ⊆ U`, the reflected bump `y ↦ φ.normed (x − y)` is a
`Cc_inftyU` test function on `U`. -/
lemma bumpReflect_mem_Cc_inftyU (φ : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ)
    (hx : Metric.closedBall x φ.rOut ⊆ U) :
    (fun y ↦ φ.normed volume (x - y)) ∈ Cc_inftyU d U := by
  have hsupp : Function.support (fun y ↦ φ.normed volume (x - y))
      ⊆ Metric.ball x φ.rOut := by
    intro y hy
    have hmem : x - y ∈ Function.support (φ.normed volume) := hy
    rw [φ.support_normed_eq (μ := volume), Metric.mem_ball, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hmem
  have htsupp : tsupport (fun y ↦ φ.normed volume (x - y))
      ⊆ Metric.closedBall x φ.rOut :=
    (closure_mono hsupp).trans Metric.closure_ball_subset_closedBall
  refine ⟨?_, htsupp.trans hx, ?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall x φ.rOut)
      (isClosed_tsupport _) htsupp
  · exact φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)


/-! ## Minkowski-type bound (quantitative half of M5) -/

set_option maxHeartbeats 1000000 in
/-- **Minkowski's integral inequality for a probability kernel** (unconditional, `ℝ≥0∞`
level): if `∫ w = 1` then `∫ (∫ F t · w(x−t) dt)^p dx ≤ ∫ F^p`.  Sum-form Hölder against the
probability weight (Jensen), then Tonelli and translation invariance of `volume`. -/
theorem lintegral_convolution_pow_le {w F : (Fin d → ℝ) → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hw : Measurable w) (hF : Measurable F) (hw1 : (∫⁻ y, w y) = 1) :
    (∫⁻ x, (∫⁻ t, F t * w (x - t)) ^ p) ≤ ∫⁻ x, F x ^ p := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  -- translation/reflection invariance of the kernel mass
  have hshift₁ : ∀ t₀ : Fin d → ℝ, (∫⁻ x, w (x - t₀)) = 1 := by
    intro t₀
    have hmp : MeasurePreserving (fun x : Fin d → ℝ ↦ x + -t₀) volume volume :=
      ⟨measurable_add_const _, map_add_right_eq_self volume _⟩
    calc (∫⁻ x, w (x - t₀)) = ∫⁻ x, w (x + -t₀) := by
          refine lintegral_congr fun x ↦ ?_
          rw [sub_eq_add_neg]
      _ = ∫⁻ y, w y := hmp.lintegral_comp hw
      _ = 1 := hw1
  have hshift₂ : ∀ x₀ : Fin d → ℝ, (∫⁻ t, w (x₀ - t)) = 1 := by
    intro x₀
    have hmpn : MeasurePreserving (fun t : Fin d → ℝ ↦ -t) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    have hmpl : MeasurePreserving (fun t : Fin d → ℝ ↦ x₀ + t) volume volume :=
      ⟨measurable_const_add _, map_add_left_eq_self volume _⟩
    have hcomp := (hmpl.comp hmpn).lintegral_comp hw
    calc (∫⁻ t, w (x₀ - t)) = ∫⁻ t, w (x₀ + -t) := by
          refine lintegral_congr fun t ↦ ?_
          rw [sub_eq_add_neg]
      _ = ∫⁻ y, w y := hcomp
      _ = 1 := hw1
  -- Tonelli + invariance: ∫∫ G t · w(x−t) dt dx = ∫ G
  have hkey : ∀ {G : (Fin d → ℝ) → ℝ≥0∞}, Measurable G →
      (∫⁻ x, ∫⁻ t, G t * w (x - t)) = ∫⁻ t, G t := by
    intro G hG
    rw [lintegral_lintegral_swap
      (((hG.comp measurable_snd).mul
        (hw.comp (measurable_fst.sub measurable_snd))).aemeasurable)]
    calc (∫⁻ t, ∫⁻ x, G t * w (x - t))
        = ∫⁻ t, G t * ∫⁻ x, w (x - t) := by
          refine lintegral_congr fun t ↦ ?_
          have hwt : Measurable fun x : Fin d → ℝ ↦ w (x - t) :=
            hw.comp (measurable_id.sub measurable_const)
          rw [lintegral_const_mul _ hwt]
      _ = ∫⁻ t, G t := by
          refine lintegral_congr fun t ↦ ?_
          rw [hshift₁ t, mul_one]
  -- pointwise Jensen via the sum-form Hölder inequality
  have hjensen : ∀ x : Fin d → ℝ,
      (∫⁻ t, F t * w (x - t)) ^ p ≤ ∫⁻ t, F t ^ p * w (x - t) := by
    intro x
    have hwx : Measurable fun t ↦ w (x - t) := hw.comp (measurable_const.sub measurable_id)
    have hFp : Measurable fun t ↦ F t ^ p :=
      (ENNReal.continuous_rpow_const.measurable).comp hF
    have hexp1 : (0 : ℝ) ≤ 1 / p := by positivity
    have hexp2 : (0 : ℝ) ≤ 1 - 1 / p := by
      have h1 : 1 / p ≤ 1 := by
        rw [div_le_one hp0]
        exact hp
      linarith
    have hHolder := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
      ((hFp.mul hwx).aemeasurable) hwx.aemeasurable hexp1 hexp2 (by ring)
    simp only [Pi.mul_apply] at hHolder
    have hcollapse : (fun t ↦ (F t ^ p * w (x - t)) ^ (1 / p) * w (x - t) ^ (1 - 1 / p))
        = fun t ↦ F t * w (x - t) := by
      funext t
      rw [ENNReal.mul_rpow_of_nonneg _ _ hexp1, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ hexp1 hexp2,
        show 1 / p + (1 - 1 / p) = 1 from by ring, ENNReal.rpow_one]
    rw [hcollapse, hshift₂ x, ENNReal.one_rpow, mul_one] at hHolder
    have hpow := ENNReal.rpow_le_rpow hHolder (le_of_lt hp0)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc (∫⁻ x, (∫⁻ t, F t * w (x - t)) ^ p)
      ≤ ∫⁻ x, ∫⁻ t, F t ^ p * w (x - t) := lintegral_mono hjensen
    _ = ∫⁻ t, F t ^ p := hkey ((ENNReal.continuous_rpow_const.measurable).comp hF)

set_option maxHeartbeats 1000000 in
/-- **The mollification does not increase the `Lᵖ` norm**: `‖mollify φ U f‖_{Lᵖ(ℝᵈ)} ≤
‖f‖_{Lᵖ(U)}` for `1 ≤ p < ∞` - Minkowski's inequality for the probability kernel
`φ.normed volume`. -/
theorem eLpNorm_mollify_le (φ : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hp1 : 1 ≤ p)
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
    eLpNorm (mollify φ U f) p volume ≤ eLpNorm (f : (Fin d → ℝ) → ℝ) p (μU d U) := by
  -- a measurable representative of the zero-extension
  set f₀ := (extZ_aestronglyMeasurable hU.measurableSet f).mk (extZ U f) with hf₀def
  have hf₀meas : StronglyMeasurable f₀ :=
    (extZ_aestronglyMeasurable hU.measurableSet f).stronglyMeasurable_mk
  have h_ae : extZ U f =ᵐ[volume] f₀ :=
    (extZ_aestronglyMeasurable hU.measurableSet f).ae_eq_mk
  -- the mollification is unchanged under the representative swap
  have hmoll : mollify φ U f = fun x ↦ ∫ t, f₀ t • φ.normed volume (x - t) := by
    funext x
    simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply]
    exact integral_congr_ae (h_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  have hmoll_meas : AEStronglyMeasurable (fun x ↦ ∫ t, f₀ t • φ.normed volume (x - t)) volume := by
    rw [← hmoll]
    exact (extZ_aestronglyMeasurable hU.measurableSet f).convolution _
      φ.continuous_normed.aestronglyMeasurable
  -- pointwise enorm bound by the ℝ≥0∞ convolution
  have hpt_bound : ∀ x : Fin d → ℝ, ‖(∫ t, f₀ t • φ.normed volume (x - t))‖ₑ
      ≤ ∫⁻ t, ‖f₀ t‖ₑ * ‖φ.normed volume (x - t)‖ₑ := by
    intro x
    refine (enorm_integral_le_lintegral_enorm _).trans
      (le_of_eq (lintegral_congr fun t ↦ ?_))
    rw [smul_eq_mul, enorm_mul]
  -- unit mass of the kernel in ℝ≥0∞
  have hmass : (∫⁻ y, ‖φ.normed volume y‖ₑ) = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume))
      (Eventually.of_forall φ.nonneg_normed)
    rw [φ.integral_normed, ENNReal.ofReal_one] at h1
    calc (∫⁻ y, ‖φ.normed volume y‖ₑ)
        = ∫⁻ y, ENNReal.ofReal (φ.normed volume y) :=
          lintegral_congr fun y ↦ Real.enorm_of_nonneg (φ.nonneg_normed y)
      _ = 1 := h1.symm
  have hw_meas : Measurable fun z : Fin d → ℝ ↦ ‖φ.normed volume z‖ₑ :=
    φ.continuous_normed.measurable.enorm
  have hF_meas : Measurable fun t ↦ ‖f₀ t‖ₑ := hf₀meas.measurable.enorm
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp1
  -- assemble
  have hext : eLpNorm (extZ U f) p volume = eLpNorm (f : (Fin d → ℝ) → ℝ) p (μU d U) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet
  rw [← hext, hmoll, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hmoll_meas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (extZ_aestronglyMeasurable hU.measurableSet f)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc (∫⁻ x, ‖(∫ t, f₀ t • φ.normed volume (x - t))‖ₑ ^ p.toReal)
      ≤ ∫⁻ x, (∫⁻ t, ‖f₀ t‖ₑ * ‖φ.normed volume (x - t)‖ₑ) ^ p.toReal := by
        refine lintegral_mono fun x ↦ ?_
        exact ENNReal.rpow_le_rpow (hpt_bound x) (by positivity)
    _ ≤ ∫⁻ x, ‖f₀ x‖ₑ ^ p.toReal :=
        lintegral_convolution_pow_le (w := fun z ↦ ‖φ.normed volume z‖ₑ) (F := fun t ↦ ‖f₀ t‖ₑ)
          hpR hw_meas hF_meas hmass
    _ = ∫⁻ x, ‖extZ U f x‖ₑ ^ p.toReal := by
        refine lintegral_congr_ae (h_ae.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]

/-! ## Translation estimate (G3a of the Galerkin-basis plan; shared with M5)

`eLpNorm_translate_sub_le` is stated for any `C¹` function with an `L²` derivative bound in
sight - no mollifiers, no Sobolev spaces.  It is the standalone quantitative core consumed
by both the Rellich compactness argument (via the mollification error bound) and by
mollifier convergence in `Lᵖ` (M5). -/

/-- **Jensen's inequality for a probability measure** (`ℝ≥0∞` powers, via the sum-form
Hölder inequality): `(∫⁻ H ∂μ)^p ≤ ∫⁻ H^p ∂μ` for `1 ≤ p` and `μ univ = 1`. -/
theorem lintegral_pow_le_of_probability {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ = 1) {H : α → ℝ≥0∞} (hH : AEMeasurable H μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, H a ∂μ) ^ p ≤ ∫⁻ a, H a ^ p ∂μ := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  have hexp1 : (0 : ℝ) ≤ 1 / p := by positivity
  have hexp2 : (0 : ℝ) ≤ 1 - 1 / p := by
    have h1 : 1 / p ≤ 1 := by
      rw [div_le_one hp0]
      exact hp
    linarith
  have hHp : AEMeasurable (fun a ↦ H a ^ p) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hH
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun a ↦ H a ^ p)
    (g := fun _ ↦ (1 : ℝ≥0∞)) hHp aemeasurable_const hexp1 hexp2 (by ring)
  have hcollapse : (fun a ↦ (H a ^ p) ^ (1 / p) * (1 : ℝ≥0∞) ^ (1 - 1 / p))
      = fun a ↦ H a := by
    funext a
    rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  rw [hcollapse, lintegral_const, hμ, mul_one, ENNReal.one_rpow, mul_one] at h
  have hpow := ENNReal.rpow_le_rpow h (le_of_lt hp0)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

set_option maxHeartbeats 1000000 in
/-- **Translation estimate (G3a)**: for a `C¹` function,
`‖φ(· + y) − φ‖_{L²(ℝᵈ)} ≤ ‖y‖ · ‖x ↦ ‖Dφ(x)‖‖_{L²(ℝᵈ)}`.
FTC along the segment `[x, x+y]`, Jensen over the unit interval, Tonelli, and translation
invariance of `volume`. -/
theorem eLpNorm_translate_sub_le {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (y : Fin d → ℝ) :
    eLpNorm (fun x ↦ φ (x + y) - φ x) 2 volume
      ≤ ‖y‖ₑ * eLpNorm (fun x ↦ ‖fderiv ℝ φ x‖) 2 volume := by
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hDcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  -- FTC along the segment
  have hftc : ∀ x : Fin d → ℝ, φ (x + y) - φ x
      = ∫ t in (0:ℝ)..1, fderiv ℝ φ (x + t • y) y := by
    intro x
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (x + s • y))
        (fderiv ℝ φ (x + t • y) y) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add x
      exact (hφdiff.differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
    have hcont : Continuous fun t : ℝ ↦ fderiv ℝ φ (x + t • y) y :=
      (ContinuousLinearMap.apply ℝ ℝ y).continuous.comp
        (hDcont.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hline t) (hcont.intervalIntegrable 0 1)
    rw [h2]
    simp
  -- the unit interval carries a probability measure
  have hprob : (volume.restrict (Set.Ioc (0:ℝ) 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  -- pointwise bound: Jensen over the unit interval
  have hpt : ∀ x : Fin d → ℝ, ‖φ (x + y) - φ x‖ₑ ^ (2:ℝ)
      ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1,
          (‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ) ^ (2:ℝ) ∂volume := by
    intro x
    have h1 : ‖φ (x + y) - φ x‖ₑ
        ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ ∂volume := by
      rw [hftc x, intervalIntegral.integral_of_le zero_le_one]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t ↦ ?_)
      calc ‖fderiv ℝ φ (x + t • y) y‖ₑ
          ≤ ‖‖fderiv ℝ φ (x + t • y)‖ * ‖y‖‖ₑ := by
            rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            calc |fderiv ℝ φ (x + t • y) y|
                = ‖fderiv ℝ φ (x + t • y) y‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ φ (x + t • y)‖ * ‖y‖ :=
                  ContinuousLinearMap.le_opNorm _ y
              _ ≤ |‖fderiv ℝ φ (x + t • y)‖ * ‖y‖| := le_abs_self _
        _ = ‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ := by
            rw [enorm_mul, enorm_norm, enorm_norm]
    have hmeas : AEMeasurable (fun t ↦ ‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ)
        (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      (((hDcont.comp (continuous_const.add
        (continuous_id.smul continuous_const))).enorm.measurable).mul
        measurable_const).aemeasurable
    exact le_trans (ENNReal.rpow_le_rpow h1 (by norm_num))
      (lintegral_pow_le_of_probability hprob hmeas one_le_two)
  -- integrate over x: Tonelli + translation invariance
  have hDmeas : Measurable fun x : Fin d → ℝ ↦ ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ) :=
    (ENNReal.continuous_rpow_const.measurable).comp hDcont.enorm.measurable
  have hswap : (∫⁻ x, ∫⁻ t in Set.Ioc (0:ℝ) 1,
        (‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ) ^ (2:ℝ) ∂volume)
      = ‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ) := by
    have hjoint : AEMeasurable
        (Function.uncurry fun (x : Fin d → ℝ) (t : ℝ) ↦
          (‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ) ^ (2:ℝ))
        (volume.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
      exact ((ENNReal.continuous_rpow_const.measurable).comp
        (((hDcont.comp (continuous_fst.add
          (continuous_snd.smul continuous_const))).enorm.measurable).mul
          measurable_const)).aemeasurable
    rw [lintegral_lintegral_swap hjoint]
    have hper : ∀ t : ℝ, (∫⁻ x, (‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ) ^ (2:ℝ))
        = ‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ) := by
      intro t
      have hmp : MeasurePreserving (fun x : Fin d → ℝ ↦ x + t • y) volume volume :=
        ⟨measurable_add_const _, map_add_right_eq_self volume _⟩
      calc (∫⁻ x, (‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ) ^ (2:ℝ))
          = ∫⁻ x, ‖fderiv ℝ φ (x + t • y)‖ₑ ^ (2:ℝ) * ‖y‖ₑ ^ (2:ℝ) := by
            refine lintegral_congr fun x ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
        _ = (∫⁻ x, ‖fderiv ℝ φ (x + t • y)‖ₑ ^ (2:ℝ)) * ‖y‖ₑ ^ (2:ℝ) := by
            have hm : Measurable fun x : Fin d → ℝ ↦ ‖fderiv ℝ φ (x + t • y)‖ₑ ^ (2:ℝ) :=
              (ENNReal.continuous_rpow_const.measurable).comp
                ((hDcont.comp (continuous_id.add continuous_const)).enorm.measurable)
            rw [lintegral_mul_const _ hm]
        _ = (∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ)) * ‖y‖ₑ ^ (2:ℝ) := by
            rw [hmp.lintegral_comp hDmeas]
        _ = ‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ) := mul_comm _ _
    calc (∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x, (‖fderiv ℝ φ (x + t • y)‖ₑ * ‖y‖ₑ) ^ (2:ℝ))
        = ∫⁻ _t in Set.Ioc (0:ℝ) 1,
            ‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ) :=
          lintegral_congr fun t ↦ hper t
      _ = ‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ (2:ℝ) := by
          rw [lintegral_const, hprob, mul_one]
  -- assemble the eLpNorms
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
  have htwo : ((2:ℝ≥0∞).toReal) = (2:ℝ) := by norm_num
  rw [htwo]
  have hchain : (∫⁻ x, ‖φ (x + y) - φ x‖ₑ ^ (2:ℝ))
      ≤ ‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ) := by
    refine le_trans (lintegral_mono hpt) (le_of_eq (hswap.trans ?_))
    congr 1
    exact lintegral_congr fun x ↦ by rw [enorm_norm]
  calc (∫⁻ x, ‖φ (x + y) - φ x‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ))
      ≤ (‖y‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ)) :=
        ENNReal.rpow_le_rpow hchain (by norm_num)
    _ = ‖y‖ₑ * (∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
          ← ENNReal.rpow_mul]
        norm_num

/-! ## Mollification error bound (G3b)

For a test-function representative `φ ∈ Cc∞(U)` of `f`, the mollification error is a
kernel-averaged translation error: `mollify φb U f x − φ x = ∫ (φ t − φ x) • η (x − t) dt`
with `η := φb.normed volume` of unit mass.  Jensen against the probability kernel, Tonelli,
and the translation estimate `eLpNorm_translate_sub_le` - with the translations confined to
`‖s‖ < rOut` by the kernel support - give
`‖mollify φb U f − φ‖_{L²(ℝᵈ)} ≤ rOut · ‖x ↦ ‖Dφ(x)‖‖_{L²}`.
This is the quantitative core of Rellich–Kondrachov; the extension from `Cc∞`
representatives to all of `H¹₀` is by density. -/

/-- **Weighted Jensen inequality** (`ℝ≥0∞`, via sum-form Hölder): for a probability weight
`w`, `(∫⁻ A·w)^p ≤ ∫⁻ A^p·w` when `1 ≤ p`. -/
theorem lintegral_weight_pow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A w : α → ℝ≥0∞} (hA : AEMeasurable A μ) (hw : AEMeasurable w μ)
    (hw1 : (∫⁻ a, w a ∂μ) = 1) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, A a * w a ∂μ) ^ p ≤ ∫⁻ a, A a ^ p * w a ∂μ := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  have hexp1 : (0 : ℝ) ≤ 1 / p := by positivity
  have hexp2 : (0 : ℝ) ≤ 1 - 1 / p := by
    have h1 : 1 / p ≤ 1 := by
      rw [div_le_one hp0]
      exact hp
    linarith
  have hApw : AEMeasurable (fun a ↦ A a ^ p * w a) μ :=
    (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hA).mul hw
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun a ↦ A a ^ p * w a) (g := w) hApw hw hexp1 hexp2 (by ring)
  have hcollapse : (fun a ↦ (A a ^ p * w a) ^ (1 / p) * w a ^ (1 - 1 / p))
      = fun a ↦ A a * w a := by
    funext a
    rw [ENNReal.mul_rpow_of_nonneg _ _ hexp1, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ hexp1 hexp2,
      show 1 / p + (1 - 1 / p) = 1 from by ring, ENNReal.rpow_one]
  rw [hcollapse, hw1, ENNReal.one_rpow, mul_one] at h
  have hpow := ENNReal.rpow_le_rpow h (le_of_lt hp0)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Reflected-translation invariance of the `lintegral`: `∫⁻ t, h (x − t) = ∫⁻ h`. -/
lemma lintegral_comp_const_sub {h : (Fin d → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (x : Fin d → ℝ) :
    (∫⁻ t, h (x - t)) = ∫⁻ t, h t := by
  have hmpn : MeasurePreserving (fun t : Fin d → ℝ ↦ -t) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hmpl : MeasurePreserving (fun t : Fin d → ℝ ↦ x + t) volume volume :=
    ⟨measurable_const_add _, map_add_left_eq_self volume _⟩
  have hcomp := (hmpl.comp hmpn).lintegral_comp hh
  calc (∫⁻ t, h (x - t)) = ∫⁻ t, h (x + -t) := by
        refine lintegral_congr fun t ↦ ?_
        rw [sub_eq_add_neg]
    _ = ∫⁻ t, h t := hcomp

/-- Unit `ℝ≥0∞`-mass of the normalized bump. -/
lemma lintegral_enorm_normed (φb : ContDiffBump (0 : Fin d → ℝ)) :
    (∫⁻ y, ‖φb.normed volume y‖ₑ) = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (φb.integrable_normed (μ := volume))
    (Eventually.of_forall φb.nonneg_normed)
  rw [φb.integral_normed, ENNReal.ofReal_one] at h1
  calc (∫⁻ y, ‖φb.normed volume y‖ₑ)
      = ∫⁻ y, ENNReal.ofReal (φb.normed volume y) :=
        lintegral_congr fun y ↦ Real.enorm_of_nonneg (φb.nonneg_normed y)
    _ = 1 := h1.symm

/-- The shifted bump kernel is integrable. -/
lemma integrable_normed_shift (φb : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    Integrable (fun t ↦ φb.normed volume (x - t)) volume :=
  (integrable_comp_sub_left (φb.normed volume) x).mpr (φb.integrable_normed (μ := volume))

/-- The shifted bump kernel integrates to `1` (Bochner). -/
lemma integral_normed_shift (φb : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    (∫ t, φb.normed volume (x - t)) = 1 :=
  (integral_sub_left_eq_self (φb.normed volume) volume x).trans
    (φb.integral_normed (μ := volume))

/-- The reflected bump kernel `t ↦ η(x − t)` is supported in `closedBall x rOut`. -/
lemma tsupport_normed_shift_subset (φb : ContDiffBump (0 : Fin d → ℝ)) (x : Fin d → ℝ) :
    tsupport (fun t ↦ φb.normed volume (x - t)) ⊆ Metric.closedBall x φb.rOut := by
  have hsupp : Function.support (fun t ↦ φb.normed volume (x - t))
      ⊆ Metric.ball x φb.rOut := by
    intro t ht
    have hmem : x - t ∈ Function.support (φb.normed volume) := ht
    rw [φb.support_normed_eq (μ := volume), Metric.mem_ball, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hmem
  exact (closure_mono hsupp).trans Metric.closure_ball_subset_closedBall

set_option maxHeartbeats 1000000 in
/-- **Mollification error bound (G3b)**: for a `Cc∞(U)` representative `φ` of `f`, the
mollification error is at most the mollifier radius times the `L²` norm of the derivative:
`‖mollify φb U f − φ‖_{L²(ℝᵈ)} ≤ rOut · ‖x ↦ ‖Dφ(x)‖‖_{L²(ℝᵈ)}`. -/
theorem eLpNorm_mollify_sub_le (φb : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    {f : (Fin d → ℝ) →ₘ[μU d U] ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hrep : (f : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ) (hφ : φ ∈ Cc_inftyU d U) :
    eLpNorm (fun x ↦ mollify φb U f x - φ x) 2 volume
      ≤ ENNReal.ofReal φb.rOut * eLpNorm (fun x ↦ ‖fderiv ℝ φ x‖) 2 volume := by
  obtain ⟨-, hφsub, hφsmooth⟩ := hφ
  have hφc1 : ContDiff ℝ 1 φ := hφsmooth.of_le (by exact_mod_cast le_top)
  have hφcont : Continuous φ := hφsmooth.continuous
  -- the zero extension of `f` is a.e. (volume) the test function `φ`
  have hext_ae : extZ U f =ᵐ[volume] φ := by
    have h0 : ∀ᵐ z ∂volume, z ∈ U → (f : (Fin d → ℝ) → ℝ) z = φ z :=
      (ae_restrict_iff' hU.measurableSet).mp hrep
    filter_upwards [h0] with z hz
    by_cases hzU : z ∈ U
    · simp only [extZ, Set.indicator_of_mem hzU]
      exact hz hzU
    · simp only [extZ, Set.indicator_of_notMem hzU]
      exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hzU (hφsub hmem)).symm
  -- the mollification through the continuous representative
  have hmoll : ∀ x, mollify φb U f x = ∫ t, φ t • φb.normed volume (x - t) := by
    intro x
    simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply]
    exact integral_congr_ae (hext_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  -- integrability of the kernel-weighted integrands
  have hηcont : ∀ x : Fin d → ℝ, Continuous fun t ↦ φb.normed volume (x - t) := fun x ↦
    φb.continuous_normed.comp (continuous_const.sub continuous_id)
  have hφη_int : ∀ x : Fin d → ℝ,
      Integrable (fun t ↦ φ t • φb.normed volume (x - t)) volume := by
    intro x
    have hcs : HasCompactSupport fun t ↦ φ t • φb.normed volume (x - t) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall x φb.rOut)
        (isClosed_tsupport _) (closure_minimal ?_ isClosed_closedBall)
      intro t ht
      have hη : t ∈ Function.support fun s ↦ φb.normed volume (x - s) := by
        simp only [Function.mem_support] at ht ⊢
        intro h0
        exact ht (by rw [h0, smul_zero])
      exact tsupport_normed_shift_subset φb x (subset_tsupport _ hη)
    exact (hφcont.smul (hηcont x)).integrable_of_hasCompactSupport hcs
  -- difference representation: kernel-averaged translation error
  have hdiff : ∀ x, mollify φb U f x - φ x
      = ∫ t, (φ t - φ x) • φb.normed volume (x - t) := by
    intro x
    have hc : (∫ t, φ x • φb.normed volume (x - t)) = φ x := by
      rw [integral_smul, integral_normed_shift φb x, smul_eq_mul, mul_one]
    calc mollify φb U f x - φ x
        = (∫ t, φ t • φb.normed volume (x - t))
            - ∫ t, φ x • φb.normed volume (x - t) := by rw [hmoll x, hc]
      _ = ∫ t, (φ t • φb.normed volume (x - t) - φ x • φb.normed volume (x - t)) :=
          (integral_sub (hφη_int x) ((integrable_normed_shift φb x).smul (φ x))).symm
      _ = ∫ t, (φ t - φ x) • φb.normed volume (x - t) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [sub_smul]
  -- pointwise enorm bound
  have hptE : ∀ x, ‖mollify φb U f x - φ x‖ₑ
      ≤ ∫⁻ t, ‖φ t - φ x‖ₑ * ‖φb.normed volume (x - t)‖ₑ := by
    intro x
    rw [hdiff x]
    refine (enorm_integral_le_lintegral_enorm _).trans
      (le_of_eq (lintegral_congr fun t ↦ ?_))
    rw [smul_eq_mul, enorm_mul]
  -- shifted kernel mass in ℝ≥0∞
  have hηe : Measurable fun s : Fin d → ℝ ↦ ‖φb.normed volume s‖ₑ :=
    φb.continuous_normed.measurable.enorm
  have hmassx : ∀ x : Fin d → ℝ, (∫⁻ t, ‖φb.normed volume (x - t)‖ₑ) = 1 := fun x ↦
    (lintegral_comp_const_sub hηe x).trans (lintegral_enorm_normed φb)
  -- Jensen against the kernel weight
  have hjensen : ∀ x : Fin d → ℝ,
      (∫⁻ t, ‖φ t - φ x‖ₑ * ‖φb.normed volume (x - t)‖ₑ) ^ (2:ℝ)
        ≤ ∫⁻ t, ‖φ t - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume (x - t)‖ₑ := by
    intro x
    refine lintegral_weight_pow_le (A := fun t ↦ ‖φ t - φ x‖ₑ)
      (w := fun t ↦ ‖φb.normed volume (x - t)‖ₑ) ?_ ?_ (hmassx x) one_le_two
    · exact ((hφcont.sub continuous_const).enorm.measurable).aemeasurable
    · exact ((hηcont x).enorm.measurable).aemeasurable
  -- substitute t := x − s in the inner integral
  have hsub : ∀ x : Fin d → ℝ,
      (∫⁻ t, ‖φ t - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume (x - t)‖ₑ)
        = ∫⁻ s, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume s‖ₑ := by
    intro x
    have hg : Measurable fun t : Fin d → ℝ ↦
        ‖φ t - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume (x - t)‖ₑ :=
      ((ENNReal.continuous_rpow_const.measurable).comp
        ((hφcont.sub continuous_const).enorm.measurable)).mul ((hηcont x).enorm.measurable)
    calc (∫⁻ t, ‖φ t - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume (x - t)‖ₑ)
        = ∫⁻ s, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume (x - (x - s))‖ₑ :=
          (lintegral_comp_const_sub hg x).symm
      _ = ∫⁻ s, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume s‖ₑ := by
          refine lintegral_congr fun s ↦ ?_
          have harg : x - (x - s) = s := by
            funext i
            simp only [Pi.sub_apply]
            ring
          rw [harg]
  -- Tonelli: integrate in x, swap, pull the kernel out
  have hswap : (∫⁻ x, ∫⁻ s, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume s‖ₑ)
      = ∫⁻ s, (∫⁻ x, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ)) * ‖φb.normed volume s‖ₑ := by
    have hjoint : AEMeasurable
        (Function.uncurry fun (x : Fin d → ℝ) (s : Fin d → ℝ) ↦
          ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume s‖ₑ)
        (volume.prod volume) := by
      exact (((ENNReal.continuous_rpow_const.measurable).comp
        (((hφcont.measurable.comp (measurable_fst.sub measurable_snd)).sub
          (hφcont.measurable.comp measurable_fst)).enorm)).mul
        ((φb.continuous_normed.measurable.comp measurable_snd).enorm)).aemeasurable
    rw [lintegral_lintegral_swap hjoint]
    refine lintegral_congr fun s ↦ ?_
    have hm : Measurable fun x : Fin d → ℝ ↦ ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) :=
      (ENNReal.continuous_rpow_const.measurable).comp
        (((hφcont.comp (continuous_id.sub continuous_const)).sub hφcont).enorm.measurable)
    rw [lintegral_mul_const _ hm]
  -- translation bound via G3a
  have hT : ∀ s : Fin d → ℝ, (∫⁻ x, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ))
      ≤ ‖s‖ₑ ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ) := by
    intro s
    have hG3a := eLpNorm_translate_sub_le hφc1 (-s)
    have hcongr : (fun x ↦ φ (x + -s) - φ x) = fun x ↦ φ (x - s) - φ x := by
      funext x
      rw [← sub_eq_add_neg]
    have hnegE : ‖(-s : Fin d → ℝ)‖ₑ = ‖s‖ₑ := by
      rw [← enorm_norm, norm_neg, enorm_norm]
    rw [hcongr, hnegE, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop)] at hG3a
    have htwo : ((2:ℝ≥0∞).toReal) = (2:ℝ) := by norm_num
    rw [htwo] at hG3a
    have hpow := ENNReal.rpow_le_rpow hG3a (by norm_num : (0:ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0),
      ENNReal.rpow_one] at hpow
  -- kernel bound: confine to the support ball and integrate the kernel out
  have hker : (∫⁻ s, (∫⁻ x, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ)) * ‖φb.normed volume s‖ₑ)
      ≤ ENNReal.ofReal φb.rOut ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ) := by
    have hstep : ∀ s : Fin d → ℝ,
        (∫⁻ x, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ)) * ‖φb.normed volume s‖ₑ
          ≤ (ENNReal.ofReal φb.rOut ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ))
              * ‖φb.normed volume s‖ₑ := by
      intro s
      by_cases hs : φb.normed volume s = 0
      · rw [hs]
        simp
      · refine mul_le_mul_left ?_ _
        have hmem : s ∈ Function.support (φb.normed volume) := Function.mem_support.mpr hs
        rw [φb.support_normed_eq (μ := volume), Metric.mem_ball, dist_zero_right] at hmem
        have hsE : ‖s‖ₑ ≤ ENNReal.ofReal φb.rOut := by
          rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg s)]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hmem)
        refine (hT s).trans (mul_le_mul_left ?_ _)
        exact ENNReal.rpow_le_rpow hsE (by norm_num)
    calc (∫⁻ s, (∫⁻ x, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ)) * ‖φb.normed volume s‖ₑ)
        ≤ ∫⁻ s, (ENNReal.ofReal φb.rOut ^ (2:ℝ)
              * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ)) * ‖φb.normed volume s‖ₑ :=
          lintegral_mono hstep
      _ = (ENNReal.ofReal φb.rOut ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ))
            * ∫⁻ s, ‖φb.normed volume s‖ₑ := lintegral_const_mul _ hηe
      _ = ENNReal.ofReal φb.rOut ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ) := by
          rw [lintegral_enorm_normed φb, mul_one]
  -- assemble the eLpNorms
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ mollify φb U f x - φ x) volume :=
    ((extZ_aestronglyMeasurable hU.measurableSet f).convolution _
      φb.continuous_normed.aestronglyMeasurable).sub hφcont.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hdiff_meas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
  have htwo : ((2:ℝ≥0∞).toReal) = (2:ℝ) := by norm_num
  rw [htwo]
  have hchain : (∫⁻ x, ‖mollify φb U f x - φ x‖ₑ ^ (2:ℝ))
      ≤ ENNReal.ofReal φb.rOut ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ) := by
    calc (∫⁻ x, ‖mollify φb U f x - φ x‖ₑ ^ (2:ℝ))
        ≤ ∫⁻ x, (∫⁻ t, ‖φ t - φ x‖ₑ * ‖φb.normed volume (x - t)‖ₑ) ^ (2:ℝ) := by
          refine lintegral_mono fun x ↦ ?_
          exact ENNReal.rpow_le_rpow (hptE x) (by norm_num)
      _ ≤ ∫⁻ x, ∫⁻ t, ‖φ t - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume (x - t)‖ₑ :=
          lintegral_mono hjensen
      _ = ∫⁻ x, ∫⁻ s, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ) * ‖φb.normed volume s‖ₑ :=
          lintegral_congr hsub
      _ = ∫⁻ s, (∫⁻ x, ‖φ (x - s) - φ x‖ₑ ^ (2:ℝ)) * ‖φb.normed volume s‖ₑ := hswap
      _ ≤ ENNReal.ofReal φb.rOut ^ (2:ℝ) * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ) := hker
  calc (∫⁻ x, ‖mollify φb U f x - φ x‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ))
      ≤ (ENNReal.ofReal φb.rOut ^ (2:ℝ)
          * ∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ)) :=
        ENNReal.rpow_le_rpow hchain (by norm_num)
    _ = ENNReal.ofReal φb.rOut * (∫⁻ x, ‖‖fderiv ℝ φ x‖‖ₑ ^ (2:ℝ)) ^ (1/(2:ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
          ← ENNReal.rpow_mul]
        norm_num

/-! ## G3b-ibp: the weak derivative of a test-function class is its classical derivative

For `φ ∈ Cc∞(U)` the IBP identity defining the order-1 weak derivative holds with the
classical directional derivative on the right-hand side.  The classical side is Mathlib's
compact-support integration by parts (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`,
over `volume` with `IsAddHaarMeasure`); the `μU`-integrals coincide with `volume`-integrals
because one factor of each integrand is compactly supported inside `U`
(`integral_muU_eq_volume_of_Cc`).  Stated at the shared `IsWeakMultiDerivU` level so both
Sobolev stacks can consume it. -/

set_option maxHeartbeats 400000 in
/-- **The weak derivative of a smooth compactly supported class is classical**: if
`f =ᵐ φ ∈ Cc∞(U)` and `Df =ᵐ ∂ₛφ` then `Df` is the order-1 weak `s`-derivative of `f`. -/
theorem isWeakMultiDerivU_one_of_Cc (hU : IsOpen U) {f Df : Lp_locU d 1 U}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (s : Fin 1 → Fin d)
    (hrep : ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ)
    (hDrep : ((Df : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s)) :
    IsWeakMultiDerivU U s f Df := by
  obtain ⟨hφcomp, hφsupp, hφsmooth⟩ := id hφ
  have hφc1 : ContDiff ℝ 1 φ := hφsmooth.of_le (by exact_mod_cast le_top)
  have hφcont : Continuous φ := hφsmooth.continuous
  have hφdiff : Differentiable ℝ φ := hφc1.differentiable (by norm_num)
  have hDφcont : Continuous fun x ↦ fderiv ℝ φ x (unitSeq s 0) :=
    (ContinuousLinearMap.apply ℝ ℝ (unitSeq s 0)).continuous.comp
      (hφc1.continuous_fderiv (by norm_num))
  intro ψ hψ
  obtain ⟨hψcomp, hψsupp, hψsmooth⟩ := id hψ
  have hψc1 : ContDiff ℝ 1 ψ := hψsmooth.of_le (by exact_mod_cast le_top)
  have hψcont : Continuous ψ := hψsmooth.continuous
  have hψdiff : Differentiable ℝ ψ := hψc1.differentiable (by norm_num)
  have hDψcont : Continuous fun x ↦ fderiv ℝ ψ x (unitSeq s 0) :=
    (ContinuousLinearMap.apply ℝ ℝ (unitSeq s 0)).continuous.comp
      (hψc1.continuous_fderiv (by norm_num))
  -- products against a compactly supported continuous factor are integrable
  have hmulint : ∀ a b : (Fin d → ℝ) → ℝ, Continuous a → Continuous b →
      HasCompactSupport b → Integrable (fun x ↦ a x * b x) volume := by
    intro a b ha hb hbs
    refine (ha.mul hb).integrable_of_hasCompactSupport ?_
    refine IsCompact.of_isClosed_subset hbs (isClosed_tsupport _)
      (closure_minimal ?_ (isClosed_tsupport b))
    intro t ht
    have hb0 : b t ≠ 0 := by
      simp only [Function.mem_support] at ht
      intro h0
      exact ht (by rw [Pi.mul_apply, h0, mul_zero])
    exact subset_tsupport b hb0
  -- Mathlib's compact-support integration by parts over `volume`
  have hIBP : ∫ x, φ x * fderiv ℝ ψ x (unitSeq s 0) ∂volume
      = - ∫ x, fderiv ℝ φ x (unitSeq s 0) * ψ x ∂volume := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
    · exact hmulint _ _ hDφcont hψcont hψcomp
    · exact (hmulint _ _ hDψcont hφcont hφcomp).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    · exact hmulint _ _ hφcont hψcont hψcomp
    · exact fun x _ ↦ hφdiff.differentiableAt
    · exact fun x _ ↦ hψdiff.differentiableAt
  calc ∫ x, (f : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U
      = ∫ x, φ x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂μU d U := by
        refine integral_congr_ae (hrep.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
    _ = ∫ x, φ x • (iteratedFDeriv ℝ 1 ψ x) (unitSeq s) ∂volume :=
        integral_muU_eq_volume_of_Cc hU hφ _
    _ = ∫ x, φ x * fderiv ℝ ψ x (unitSeq s 0) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [iteratedFDeriv_one_apply, smul_eq_mul]
    _ = - ∫ x, fderiv ℝ φ x (unitSeq s 0) * ψ x ∂volume := hIBP
    _ = - ∫ x, ψ x • (iteratedFDeriv ℝ 1 φ x) (unitSeq s) ∂volume := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [iteratedFDeriv_one_apply, smul_eq_mul, mul_comm]
    _ = - ∫ x, ψ x • (iteratedFDeriv ℝ 1 φ x) (unitSeq s) ∂μU d U := by
        rw [← integral_muU_eq_volume_of_Cc hU hψ
          (fun x ↦ (iteratedFDeriv ℝ 1 φ x) (unitSeq s))]
    _ = (-1 : ℝ)^1 • ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [pow_one, neg_smul, one_smul]
        congr 1
        refine integral_congr_ae (hDrep.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]

/-! ## Operator norm of a functional on `(Fin d → ℝ, ‖·‖_∞)` vs coordinate partials

`ℝᵈ` carries the sup norm here, so the operator norm of `fderiv ℝ φ x` is the `ℓ¹` norm of
the gradient.  We only need `≤`, which lets the `L²` norm of `x ↦ ‖fderiv φ x‖` be bounded
by the sum of the `L²` norms of the coordinate partials - the bridge from the G3b error
bound to the `W^{1,2}` norm. -/

/-- A continuous linear functional on `Fin d → ℝ` is bounded by the sum of its values on
the standard basis. -/
lemma opNorm_le_sum_single (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, |L (Pi.single i 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) fun v ↦ ?_
  have hexp : v = ∑ i, v i • Pi.single i (1:ℝ) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have hv : L v = ∑ i, v i * L (Pi.single i 1) := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hv]
  calc |∑ i, v i * L (Pi.single i 1)|
      ≤ ∑ i, |v i * L (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i| * |L (Pi.single i 1)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul]
    _ ≤ ∑ i, ‖v‖ * |L (Pi.single i 1)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm v i
    _ = (∑ i, |L (Pi.single i 1)|) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- The `L²` norm of the operator norm of the derivative is bounded by the sum of the `L²`
norms of the coordinate partials. -/
theorem eLpNorm_fderiv_le_sum {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    eLpNorm (fun x ↦ ‖fderiv ℝ φ x‖) 2 volume
      ≤ ∑ i, eLpNorm (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume := by
  have hDcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hicont : ∀ i : Fin d, Continuous fun x ↦ fderiv ℝ φ x (Pi.single i 1) := by
    intro i
    have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ))).continuous.comp hDcont
    exact h
  calc eLpNorm (fun x ↦ ‖fderiv ℝ φ x‖) 2 volume
      ≤ eLpNorm (fun x ↦ ∑ i, |fderiv ℝ φ x (Pi.single i 1)|) 2 volume := by
        refine eLpNorm_mono (by fun_prop) fun x ↦ ?_
        rw [norm_norm, Real.norm_eq_abs]
        exact (opNorm_le_sum_single (fderiv ℝ φ x)).trans (le_abs_self _)
    _ = eLpNorm (∑ i, fun x ↦ |fderiv ℝ φ x (Pi.single i 1)|) 2 volume := by
        congr 1
        funext x
        rw [Finset.sum_apply]
    _ ≤ ∑ i, eLpNorm (fun x ↦ |fderiv ℝ φ x (Pi.single i 1)|) 2 volume := by
        exact eLpNorm_sum_le (by norm_num)
    _ = ∑ i, eLpNorm (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : eLpNorm (fun x ↦ |fderiv ℝ φ x (Pi.single i 1)|) 2 volume
            = eLpNorm (fun x ↦ ‖fderiv ℝ φ x (Pi.single i 1)‖) 2 volume := by
          refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]
        exact h1.trans (eLpNorm_norm _ (by fun_prop))

/-! ## Mollification as a `μU`-integral, and linearity in the class -/

/-- The mollification is the `μU`-integral of the class against the shifted kernel (the
zero extension collapses the `volume`-integral onto `U`). -/
lemma mollify_eq_integral_muU (φb : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    (f : (Fin d → ℝ) →ₘ[μU d U] ℝ) (x : Fin d → ℝ) :
    mollify φb U f x
      = ∫ t, (f : (Fin d → ℝ) → ℝ) t • φb.normed volume (x - t) ∂μU d U := by
  rw [mollify, convolution_def]
  have heq : (fun t ↦ ContinuousLinearMap.lsmul ℝ ℝ (extZ U f t) (φb.normed volume (x - t)))
      = U.indicator fun t ↦ (f : (Fin d → ℝ) → ℝ) t • φb.normed volume (x - t) := by
    funext t
    by_cases ht : t ∈ U
    · simp [extZ, Set.indicator_of_mem ht]
    · simp [extZ, Set.indicator_of_notMem ht]
  rw [heq, integral_indicator hU.measurableSet]
  rfl

/-- Mollification is linear in the class: `mollify (f − g) = mollify f − mollify g`
pointwise, for globally-`Lᵖ` classes. -/
lemma mollify_sub (φb : ContDiffBump (0 : Fin d → ℝ)) (hU : IsOpen U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : (Fin d → ℝ) →ₘ[μU d U] ℝ}
    (hf : MemLp f p (μU d U)) (hg : MemLp g p (μU d U)) (x : Fin d → ℝ) :
    mollify φb U (f - g) x = mollify φb U f x - mollify φb U g x := by
  have hIf : Integrable (fun t ↦ extZ U f t • φb.normed volume (x - t)) volume := by
    have h := HasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φb.hasCompactSupport_normed (μ := volume)) (extZ_locallyIntegrable hU hf)
      (φb.continuous_normed (μ := volume)) x
    exact h.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [ContinuousLinearMap.lsmul_apply])
  have hIg : Integrable (fun t ↦ extZ U g t • φb.normed volume (x - t)) volume := by
    have h := HasCompactSupport.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φb.hasCompactSupport_normed (μ := volume)) (extZ_locallyIntegrable hU hg)
      (φb.continuous_normed (μ := volume)) x
    exact h.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [ContinuousLinearMap.lsmul_apply])
  have hsub_ae : extZ U (f - g) =ᵐ[volume] fun t ↦ extZ U f t - extZ U g t := by
    have h0 : ∀ᵐ z ∂volume, z ∈ U →
        ((f - g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) z
          = (f : (Fin d → ℝ) → ℝ) z - (g : (Fin d → ℝ) → ℝ) z :=
      (ae_restrict_iff' hU.measurableSet).mp (AEEqFun.coeFn_sub f g)
    filter_upwards [h0] with z hz
    by_cases hzU : z ∈ U
    · simp only [extZ, Set.indicator_of_mem hzU]
      exact hz hzU
    · simp only [extZ, Set.indicator_of_notMem hzU, sub_zero]
  calc mollify φb U (f - g) x
      = ∫ t, (extZ U f t - extZ U g t) • φb.normed volume (x - t) := by
        rw [mollify, convolution_def]
        refine integral_congr_ae (hsub_ae.mono fun t ht ↦ ?_)
        dsimp only
        rw [ContinuousLinearMap.lsmul_apply, ht]
    _ = (∫ t, extZ U f t • φb.normed volume (x - t))
          - ∫ t, extZ U g t • φb.normed volume (x - t) := by
        rw [← integral_sub hIf hIg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [sub_smul]
    _ = mollify φb U f x - mollify φb U g x := by
        rw [mollify, mollify, convolution_def, convolution_def]
        congr 1
