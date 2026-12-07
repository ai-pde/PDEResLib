import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianDecayEstimate
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The uniform time-L² estimate for the Gaussian Duhamel term -/

open MeasureTheory Set
open scoped ENNReal Convolution NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The causal exponential, equal to $e^{-at}$ for positive time and zero elsewhere. -/
private def causalExponential (a : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun t => Real.exp (-a * t))

/-- If `0 < a`, then `causalExponential a` is integrable. -/
private theorem causalExponential_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (causalExponential a) := by
  rw [causalExponential, integrable_indicator_iff measurableSet_Ioi]
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t => Real.exp (-t))
    (c := 0) (a := a) ha).mpr
    (by simpa only [mul_zero] using integrableOn_exp_neg_Ioi 0)
  simpa only [neg_mul] using h

/-- `causalExponential a t` is nonnegative. -/
private theorem causalExponential_nonneg (a t : ℝ) : 0 ≤ causalExponential a t :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) t

/-- If `0 < a`, then `(∫⁻ t, ‖causalExponential a t‖ₑ)` equals the nonnegative extended-real value
of `a⁻¹`. -/
private theorem lintegral_enorm_causalExponential {a : ℝ} (ha : 0 < a) :
    (∫⁻ t, ‖causalExponential a t‖ₑ) = ENNReal.ofReal a⁻¹ := by
  have h := causalExponential_integrable ha
  simp_rw [Real.enorm_eq_ofReal (causalExponential_nonneg a _)]
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (causalExponential_nonneg a))]
  unfold causalExponential
  rw [integral_indicator measurableSet_Ioi]
  simp_rw [neg_mul]
  rw [integral_comp_mul_left_Ioi (fun t => Real.exp (-t)) 0 ha, mul_zero,
    integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]

/-- If `t ∈ Ioo 0 T`, then `(causalExponential a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ioo 0
T).indicator g) t` is the integral `∫ r in Ioo 0 t, Real.exp (-a * (t - r)) * g r`. -/
private theorem causalExponential_convolution_restrict (a T t : ℝ) (ht : t ∈ Ioo 0 T)
    (g : ℝ → ℝ) :
    (causalExponential a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ioo 0 T).indicator g) t =
      ∫ r in Ioo 0 t, Real.exp (-a * (t - r)) * g r := by
  rw [convolution_lsmul_swap]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ Ioo 0 t
  · rw [indicator_of_mem hr, indicator_of_mem (show r ∈ Ioo 0 T from ⟨hr.1, hr.2.trans ht.2⟩)]
    unfold causalExponential
    rw [indicator_of_mem (show t - r ∈ Ioi 0 from sub_pos.mpr hr.2), smul_eq_mul]
  · rw [indicator_of_notMem hr]
    by_cases hT : r ∈ Ioo 0 T
    · have hn : t - r ∉ Ioi (0 : ℝ) := fun h => hr ⟨hT.1, sub_pos.mp h⟩
      unfold causalExponential
      rw [indicator_of_notMem hn, zero_smul]
    · rw [indicator_of_notMem hT, smul_zero]

/-- The causal exponential convolution has an L² bound uniform in the
length of the time interval. The rate is the decay rate minus the time weight. -/
theorem causalExponential_timeL2_le {a T : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    let D (t : ℝ) := ∫ r in Ioo 0 t, Real.exp (-a * (t - r)) * g r
    MemLp D 2 (volume.restrict (Ioo 0 T)) ∧
      eLpNorm D 2 (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal a⁻¹ * eLpNorm g 2 (volume.restrict (Ioo 0 T)) := by
  intro D
  let A := (Ioo 0 T).indicator g
  let C := causalExponential a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A
  have hA : MemLp A 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hg
  have hK := causalExponential_integrable ha
  have hC : MemLp C 2 volume := PDEResLib.memLp_convolution_lsmul hK hA (by norm_num)
  have he : C =ᵐ[volume.restrict (Ioo 0 T)] D := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact causalExponential_convolution_restrict a T t ht g
  refine ⟨(hC.mono_measure Measure.restrict_le_self).ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  refine (eLpNorm_mono_measure C Measure.restrict_le_self).trans ?_
  have hBound := PDEResLib.eLpNorm_convolution_lsmul_le hK.aestronglyMeasurable
    hA.aestronglyMeasurable (p := 2) (by norm_num)
  change eLpNorm C 2 volume ≤ _ at hBound
  rw [lintegral_enorm_causalExponential ha] at hBound
  exact hBound.trans_eq (congrArg (ENNReal.ofReal a⁻¹ * ·)
    (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo))

/-- The microscopic Duhamel term satisfies the time-weighted L² estimate
of Step C4 with a constant independent of the terminal time. -/
theorem eLpNorm_weighted_projected_duhamel_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : C0Semigroup ℂ X) (P : X →L[ℂ] X) {rate lam T H : ℝ} (hlam : lam < rate)
    (hH : 0 ≤ H) (hS : ∀ r ≥ 0, ‖P.comp (S r)‖ ≤ H * Real.exp (-rate * r))
    (F : ℝ → X)
    (hF : MemLp (fun t => Real.exp (lam * t) * ‖F t‖) 2 (volume.restrict (Ioo 0 T)))
    (hV : AEStronglyMeasurable
      (fun t => Real.exp (lam * t) • P (∫ r in Ioo 0 t, S (t - r) (F r)))
      (volume.restrict (Ioo 0 T)))
    (hi : ∀ t ∈ Ioo 0 T, IntegrableOn (fun r => S (t - r) (F r)) (Ioo 0 t)) :
    let V (t : ℝ) := Real.exp (lam * t) • P (∫ r in Ioo 0 t, S (t - r) (F r))
    MemLp V 2 (volume.restrict (Ioo 0 T)) ∧
      eLpNorm V 2 (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal H * ENNReal.ofReal (rate - lam)⁻¹ *
          eLpNorm (fun t => Real.exp (lam * t) * ‖F t‖) 2
            (volume.restrict (Ioo 0 T)) := by
  intro V
  let d := rate - lam
  let g (t : ℝ) := Real.exp (lam * t) * ‖F t‖
  let D (t : ℝ) := ∫ r in Ioo 0 t, Real.exp (-d * (t - r)) * g r
  have hd : 0 < d := sub_pos.mpr hlam
  have hD : MemLp D 2 (volume.restrict (Ioo 0 T)) ∧
      eLpNorm D 2 (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal d⁻¹ * eLpNorm g 2 (volume.restrict (Ioo 0 T)) :=
    causalExponential_timeL2_le hd hF
  have hmajor : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖V t‖ ≤ ‖H • D t‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    let μ := volume.restrict (Ioo 0 t)
    have hg₁ : Integrable g μ := (hF.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)).integrable (by norm_num)
    have hw : Integrable (fun r => H * (Real.exp (-d * (t - r)) * g r)) μ := by
      apply (hg₁.const_mul H).mono'
      · exact (aestronglyMeasurable_const.mul
          (((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hg₁.1))
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
        have hExp : Real.exp (-d * (t - r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
            (sub_nonneg.mpr hr.2.le))
        have hg₀ : 0 ≤ g r := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg hH (mul_nonneg (Real.exp_pos _).le hg₀))]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hExp hg₀).trans_eq (one_mul _)) hH
    have hE (r : ℝ) :
        Real.exp (lam * t) * Real.exp (-rate * (t - r)) =
          Real.exp (-d * (t - r)) * Real.exp (lam * r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [d]
      ring
    calc
      ‖V t‖ = ‖∫ r, Real.exp (lam * t) • P (S (t - r) (F r)) ∂μ‖ := by
        change ‖Real.exp (lam * t) • P (∫ r, S (t - r) (F r) ∂μ)‖ = _
        have hI : Integrable (fun r => S (t - r) (F r)) μ := hi t ht
        rw [← P.integral_comp_comm hI, integral_smul]
      _ ≤ ∫ r, ‖Real.exp (lam * t) • P (S (t - r) (F r))‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ r, H * (Real.exp (-d * (t - r)) * g r) ∂μ := by
        have hI : Integrable (fun r => P (S (t - r) (F r))) μ := P.integrable_comp (hi t ht)
        apply integral_mono_ae (hI.smul (Real.exp (lam * t))).norm hw
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
        change ‖Real.exp (lam * t) • P (S (t - r) (F r))‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hb := (P.comp (S (t - r))).le_of_opNorm_le
          (hS _ (sub_nonneg.mpr hr.2.le)) (F r)
        calc
          _ ≤ Real.exp (lam * t) * (H * Real.exp (-rate * (t - r)) * ‖F r‖) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
          _ = _ := by
            change _ = H * (Real.exp (-d * (t - r)) * (Real.exp (lam * r) * ‖F r‖))
            calc
              _ = H * ((Real.exp (lam * t) * Real.exp (-rate * (t - r))) * ‖F r‖) := by ring
              _ = _ := by rw [hE]; ring
      _ ≤ ‖H • D t‖ := by
        rw [integral_const_mul]
        exact Real.le_norm_self _
  refine ⟨(hD.1.const_smul H).mono hV hmajor, ?_⟩
  refine (eLpNorm_mono_ae hmajor).trans ?_
  change eLpNorm (H • D) 2 (volume.restrict (Ioo 0 T)) ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hH, mul_assoc]
  exact mul_le_mul_right hD.2 _

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
/-- The macroscopic Gaussian term is bounded in weighted time L² by the
polynomial term when the sum has zero hydrodynamic moments. -/
theorem eLpNorm_weighted_gaussianMacro_le {m₀ : ℝ≥0} {k lam T : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (f₁ : ℝ → WeightedJet 0 m₀ k) (f₂ : ℝ → GaussianSpatialSpace)
    (hf : MemLp (fun t => Real.exp (lam * t) • f₁ t) 2 (volume.restrict (Ioo 0 T)))
    (hc : AEStronglyMeasurable f₂ (volume.restrict (Ioo 0 T)))
    (hZero : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (f₁ t + gaussianSpatialEmbedding m₀ k (f₂ t)).HasZeroHydroMoments) :
    let μ := volume.restrict (Ioo 0 T)
    let U (t : ℝ) := Real.exp (lam * t) • gaussianSpatialMacroProj (f₂ t)
    MemLp U 2 μ ∧
      eLpNorm U 2 μ ≤
        ENNReal.ofReal ‖weightedMacroPart hk‖ *
          eLpNorm (fun t => Real.exp (lam * t) • f₁ t) 2 μ := by
  intro μ U
  let Z (t : ℝ) := Real.exp (lam * t) • f₁ t
  let C := ‖weightedMacroPart hk‖
  have hm : AEStronglyMeasurable U μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      (gaussianSpatialMacroProj.continuous.comp_aestronglyMeasurable hc)
  have hmajor : ∀ᵐ t ∂μ, ‖U t‖ ≤ ‖C • Z t‖ := by
    filter_upwards [hZero] with t ht
    let a := Real.exp (lam * t)
    have ha : 0 ≤ a := (Real.exp_pos _).le
    have hC : 0 ≤ C := norm_nonneg _
    have h1 : ‖U t‖ = a * ‖gaussianSpatialMacroProj (f₂ t)‖ := by
      change ‖a • gaussianSpatialMacroProj (f₂ t)‖ = _
      exact (norm_smul a _).trans (congrArg (· * _) (Real.norm_of_nonneg ha))
    have h2 : ‖C • Z t‖ = C * (a * ‖f₁ t‖) := by
      exact (norm_smul C (Z t)).trans (congrArg₂ (· * ·) (Real.norm_of_nonneg hC)
        ((norm_smul a (f₁ t)).trans (congrArg (· * _) (Real.norm_of_nonneg ha))))
    calc
      ‖U t‖ = a * ‖gaussianSpatialMacroProj (f₂ t)‖ := h1
      _ ≤ a * (C * ‖f₁ t‖) := mul_le_mul_of_nonneg_left
        (norm_gaussianSpatialMacroProj_le_polynomial hk (f₁ t) (f₂ t) ht) ha
      _ = C * (a * ‖f₁ t‖) := mul_left_comm _ _ _
      _ = ‖C • Z t‖ := h2.symm
  refine ⟨(hf.const_smul C).mono hm hmajor, (eLpNorm_mono_ae hmajor).trans_eq ?_⟩
  change eLpNorm (C • Z) 2 μ = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg _)]



/-- Combine the microscopic Duhamel bound and the macroscopic bound in
weighted time L², as used for the Gaussian summand in Step C4. -/
theorem eLpNorm_weighted_duhamel_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : C0Semigroup ℂ X) (P : X →L[ℂ] X) {rate lam T H : ℝ} (hlam : lam < rate)
    (hH : 0 ≤ H) (hS : ∀ r ≥ 0, ‖P.comp (S r)‖ ≤ H * Real.exp (-rate * r))
    (u F : ℝ → X)
    (hF : MemLp (fun t => Real.exp (lam * t) * ‖F t‖) 2 (volume.restrict (Ioo 0 T)))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    (hi : ∀ t ∈ Ioo 0 T, IntegrableOn (fun r => S (t - r) (F r)) (Ioo 0 t))
    (he : ∀ t ∈ Ioo 0 T, u t = ∫ r in Ioo 0 t, S (t - r) (F r)) :
    let μ := volume.restrict (Ioo 0 T)
    let U (t : ℝ) := Real.exp (lam * t) • u t
    let Y (t : ℝ) := Real.exp (lam * t) • (u t - P (u t))
    MemLp Y 2 μ →
    MemLp U 2 μ ∧
      eLpNorm U 2 μ ≤
        ENNReal.ofReal H * ENNReal.ofReal (rate - lam)⁻¹ *
          eLpNorm (fun t => Real.exp (lam * t) * ‖F t‖) 2 μ + eLpNorm Y 2 μ := by
  intro μ U Y hY
  let V (t : ℝ) := Real.exp (lam * t) • P (u t)
  let W (t : ℝ) := Real.exp (lam * t) • P (∫ r in Ioo 0 t, S (t - r) (F r))
  have hv : AEStronglyMeasurable V μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      (P.continuous.comp_aestronglyMeasurable hu)
  have heq : V =ᵐ[μ] W :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun t ht =>
      congrArg (fun z => Real.exp (lam * t) • P z) (he t ht)
  obtain ⟨hm, hb⟩ := eLpNorm_weighted_projected_duhamel_le S P hlam hH hS F hF (hv.congr heq) hi
  have hV : MemLp V 2 μ := hm.ae_eq heq.symm
  have hsum : V + Y = U := by
    funext t
    change Real.exp (lam * t) • P (u t) + Real.exp (lam * t) • (u t - P (u t)) = _
    rw [← smul_add, add_sub_cancel]
  refine ⟨hsum ▸ hV.add hY, ?_⟩
  calc
    eLpNorm U 2 μ = eLpNorm (V + Y) 2 μ := congrArg (fun z => eLpNorm z 2 μ) hsum.symm
    _ ≤ eLpNorm V 2 μ + eLpNorm Y 2 μ :=
      eLpNorm_add_le hv hY.aestronglyMeasurable (by norm_num)
    _ ≤ _ := add_le_add ((eLpNorm_congr_ae heq).le.trans hb) le_rfl


/-- If `0 ≤ a`, then `a * ‖L x‖` equals the norm of `L (a • x)`. -/
private theorem weighted_scalar_norm_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (a : ℝ) (ha : 0 ≤ a) (x : X) :
    a * ‖L x‖ = ‖L (a • x)‖ := by
  rw [show L (a • x) = a • L x from (L.restrictScalars ℝ).map_smul a x]
  rw [norm_smul, Real.norm_of_nonneg ha]

/-- Applying a bounded source operator preserves the exponentially weighted
time L² norm with its operator norm. -/
theorem eLpNorm_weighted_source_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) {ν : Measure ℝ} {lam : ℝ} (f : ℝ → X)
    (hf : MemLp (fun t => Real.exp (lam * t) • f t) 2 ν) :
    MemLp (fun t => Real.exp (lam * t) * ‖L (f t)‖) 2 ν ∧
      eLpNorm (fun t => Real.exp (lam * t) * ‖L (f t)‖) 2 ν ≤
        ENNReal.ofReal ‖L‖ * eLpNorm (fun t => Real.exp (lam * t) • f t) 2 ν := by
  let U (t : ℝ) := Real.exp (lam * t) • f t
  have hL : MemLp (fun t => L (U t)) 2 ν := L.comp_memLp' hf
  have he : (fun t => Real.exp (lam * t) * ‖L (f t)‖) =ᵐ[ν] fun t => ‖L (U t)‖ :=
    ae_of_all _ fun t => weighted_scalar_norm_apply L _ (Real.exp_pos _).le (f t)
  refine ⟨hL.norm.ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he, eLpNorm_norm]
  have hB : ∀ᵐ t ∂ν, ‖L (U t)‖ ≤ ‖(‖L‖ • U : ℝ → X) t‖ := ae_of_all _ fun t => by
    change ‖L (U t)‖ ≤ ‖‖L‖ • U t‖
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
    exact L.le_opNorm (U t)
  refine (eLpNorm_mono_ae hB).trans_eq ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (norm_nonneg L)]


/-- `x - ((1 : X →L[ℂ] X) - Q) x` equals `Q x`. -/
private theorem projection_complement_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (Q : X →L[ℂ] X) (x : X) :
    x - ((1 : X →L[ℂ] X) - Q) x = Q x := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_sub_cancel]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian term of the splitting is bounded in weighted time L²
by the polynomial term, with a constant independent of the horizon. -/
theorem eLpNorm_weighted_gaussianPart_le {m₀ : ℝ≥0} {k lam rate T : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (hlam : lam < rate) (S : C0Semigroup ℂ GaussianSpatialSpace)
    (hS : ∀ r ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
      gaussianSpatialMacroProj).comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (L : WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace)
    (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → GaussianSpatialSpace)
    (hf : MemLp (fun t => Real.exp (lam * t) • f t) 2 (volume.restrict (Ioo 0 T)))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    (hZero : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (f t + gaussianSpatialEmbedding m₀ k (u t)).HasZeroHydroMoments)
    (hi : ∀ t ∈ Ioo 0 T, IntegrableOn (fun r => S (t - r) (L (f r))) (Ioo 0 t))
    (hEq : ∀ t ∈ Ioo 0 T, u t = ∫ r in Ioo 0 t, S (t - r) (L (f r))) :
    let μ := volume.restrict (Ioo 0 T)
    let Z (t : ℝ) := Real.exp (lam * t) • f t
    let U (t : ℝ) := Real.exp (lam * t) • u t
    MemLp U 2 μ ∧ eLpNorm U 2 μ ≤
      (ENNReal.ofReal 2 * ENNReal.ofReal (rate - lam)⁻¹ * ENNReal.ofReal ‖L‖ +
        ENNReal.ofReal ‖weightedMacroPart hk‖) * eLpNorm Z 2 μ := by
  intro μ Z U
  let P : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace := 1 - gaussianSpatialMacroProj
  let F (t : ℝ) := L (f t)
  obtain ⟨hF, hFn⟩ := eLpNorm_weighted_source_le L f hf
  let Y (t : ℝ) := Real.exp (lam * t) • gaussianSpatialMacroProj (u t)
  have hmacro : MemLp Y 2 μ ∧
      eLpNorm Y 2 μ ≤ ENNReal.ofReal ‖weightedMacroPart hk‖ * eLpNorm Z 2 μ :=
    eLpNorm_weighted_gaussianMacro_le (m₀ := m₀) (k := k) (lam := lam) (T := T)
      hk f u hf hu hZero
  have hY := hmacro.1
  have hy := hmacro.2
  have hp (t : ℝ) : u t - P (u t) = gaussianSpatialMacroProj (u t) :=
    projection_complement_apply gaussianSpatialMacroProj (u t)
  have hY' : MemLp (fun t => Real.exp (lam * t) • (u t - P (u t))) 2 μ :=
    hY.ae_eq (ae_of_all _ fun t => congrArg (fun z : GaussianSpatialSpace =>
      Real.exp (lam * t) • z) (hp t).symm)
  have hMain : MemLp U 2 μ ∧ eLpNorm U 2 μ ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (rate - lam)⁻¹ *
        eLpNorm (fun t => Real.exp (lam * t) * ‖F t‖) 2 μ +
        eLpNorm (fun t => Real.exp (lam * t) • (u t - P (u t))) 2 μ :=
    eLpNorm_weighted_duhamel_le (X := GaussianSpatialSpace) S P (T := T)
      hlam (by norm_num : (0 : ℝ) ≤ 2) hS u F hF hu hi hEq hY'
  refine ⟨hMain.1, hMain.2.trans ?_⟩
  simp only [hp, add_mul, mul_assoc (ENNReal.ofReal 2 * _)]
  exact add_le_add (mul_le_mul_right hFn _) hy

end KineticTheory.Boltzmann.AMSY
