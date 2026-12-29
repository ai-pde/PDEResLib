import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SeparatedCutoffAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SingularInputDifference

/-!
# Cutoff bound for the singular separated input difference

The near and far physical estimates apply after canceling the near linear
term at each fixed partner velocity.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The singular integral splits into a near part with the first-order Taylor term removed and a far
part. -/
private theorem integral_singularCutoffInput_split
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφi : Integrable (fun z : Vel d ↦ (φ ‖z‖ : ℂ)))
    (H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    let X := Vel d × sphere (0 : Vel d) 1
    let w (vs : Vel d) (x : X) := postVel x.1 vs x.2
    let B (vs : Vel d) (x : X) := φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang
      (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
    let μ : Measure X := volume.prod (sphereMeasure d)
    let I (vs : Vel d) (x : X) := (B vs x * (H x.1 - H (w vs x))) • T (w vs x)
    let J (vs : Vel d) (x : X) := (B vs x *
      (H x.1 - H (w vs x) - fderiv ℝ H (w vs x) (x.1 - w vs x))) • T (w vs x)
    let E (vs : Vel d) : Set X := {x | ‖w vs x - x.1‖ ≤ r}
    let N (vs : Vel d) := (E vs).indicator (J vs)
    let F (vs : Vel d) := (E vs)ᶜ.indicator (I vs)
    ∀ vs : Vel d, (∫ x, I vs x ∂μ) = (∫ x, N vs x ∂μ) + ∫ x, F vs x ∂μ := by
  intro X w B μ I J E N F
  have hws (vs : Vel d) : Continuous (w vs) := by
    change Continuous (fun x : Vel d × sphere (0 : Vel d) 1 ↦ postVel x.1 vs x.2)
    unfold postVel
    fun_prop
  have hE (vs : Vel d) : MeasurableSet (E vs) :=
    measurableSet_le (((hws vs).sub continuous_fst).norm.measurable) measurable_const
  have hi (vs : Vel d) : Integrable (I vs) μ := by
    let D (x : X) := H x.1 - H (w vs x)
    have hD : Measurable D :=
      ((H.continuous.comp continuous_fst).sub (H.continuous.comp (hws vs))).measurable
    have hDle (x : X) : |D x| ≤ 2 * SchwartzMap.seminorm ℝ 0 0 H := by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (by
        have hv := SchwartzMap.norm_le_seminorm ℝ H x.1
        have hw' := SchwartzMap.norm_le_seminorm ℝ H (w vs x)
        linarith)
    have hI := h.integrable_cutoff_mul_bounded hd hε hφ hφi vs hD hDle
    have hIc := hI.ofReal (𝕜 := ℂ)
    refine (hIc.mul_bdd (T.continuous.comp (hws vs)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ SchwartzMap.norm_le_seminorm ℝ T (w vs x))).congr ?_
    filter_upwards with x
    rfl
  intro vs
  let I₀ := (E vs).indicator (I vs)
  have hI₀ : Integrable I₀ μ := (hi vs).indicator (hE vs)
  have hF : Integrable (F vs) μ := (hi vs).indicator (hE vs).compl
  rw [← Set.indicator_self_add_compl (E vs) (I vs), integral_add' hI₀ hF]
  congr 1
  have he := h.integral_cutoff_near_inputDifference_eq_sub_fderiv hd hε hφ hφi vs hr H T
  have hform (x : X) :
      I₀ x = (B vs x * (if ‖w vs x - x.1‖ ≤ r then 1 else 0) *
        (H x.1 - H (w vs x))) • T (w vs x) := by
    by_cases hx : ‖w vs x - x.1‖ ≤ r
    · have hm : x ∈ E vs := hx
      simp [I₀, I, Set.indicator_of_mem hm, hx]
    · have hm : x ∉ E vs := hx
      simp [I₀, Set.indicator_of_notMem hm, hx]
  have hform' (x : X) :
      N vs x = (B vs x * (if ‖w vs x - x.1‖ ≤ r then 1 else 0) *
        (H x.1 - H (w vs x) - fderiv ℝ H (w vs x) (x.1 - w vs x))) • T (w vs x) := by
    by_cases hx : ‖w vs x - x.1‖ ≤ r
    · have hm : x ∈ E vs := hx
      simp [N, J, Set.indicator_of_mem hm, hx]
    · have hm : x ∉ E vs := hx
      simp [N, Set.indicator_of_notMem hm, hx]
  have he₀ := integral_congr_ae (ae_of_all μ hform)
  have he₁ := integral_congr_ae (ae_of_all μ hform')
  exact he₀.trans (he.trans he₁.symm)

/-- The `D₁` estimate of He, Lemma 2.1(4), at positive angular cutoff, with the weighted
kinetic norm `‖|z|^{2s} φ(|z|)‖_{L²}`. The two terms on the right are the near (Hessian) and
far (endpoint) differences. -/
theorem HasAngularTailBound.enorm_partnerInputDifference_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφi : Integrable (fun z : Vel d ↦ (φ ‖z‖ : ℂ)))
    {g : Vel d → ℝ} (hg : Measurable g) (H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    ‖partnerInputDifference (K.angularTruncation ε) φ g H T‖ₑ ≤
      relativePairingConst d s C *
        (eLpNorm (fun z : Vel d ↦ ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ) 2 volume *
          eLpNorm T 2 volume * eLpNorm g 2 volume) *
        (ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume +
          2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm H 2 volume) := by
  let X := Vel d × sphere (0 : Vel d) 1
  let w (vs : Vel d) (x : X) := postVel x.1 vs x.2
  let B (vs : Vel d) (x : X) := φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang
    (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
  let μ : Measure X := volume.prod (sphereMeasure d)
  let I (vs : Vel d) (x : X) := (B vs x * (H x.1 - H (w vs x))) • T (w vs x)
  let J (vs : Vel d) (x : X) := (B vs x *
    (H x.1 - H (w vs x) - fderiv ℝ H (w vs x) (x.1 - w vs x))) • T (w vs x)
  let E (vs : Vel d) : Set X := {x | ‖w vs x - x.1‖ ≤ r}
  let N (vs : Vel d) := (E vs).indicator (J vs)
  let F (vs : Vel d) := (E vs)ᶜ.indicator (I vs)
  have hw : Continuous (fun y : Vel d × X ↦ w y.1 y.2) := by
    change Continuous (fun y : Vel d × Vel d × sphere (0 : Vel d) 1 ↦
      postVel y.2.1 y.1 y.2.2)
    unfold postVel
    fun_prop
  have hsplit (vs : Vel d) : (∫ x, I vs x ∂μ) =
      (∫ x, N vs x ∂μ) + ∫ x, F vs x ∂μ :=
    integral_singularCutoffInput_split h hd hr.le hε hφ hφi H T vs
  let Y := Vel d × X
  have hB : Measurable (fun y : Y ↦ B y.1 y.2) := by
    have hz : Measurable (fun y : Y ↦ y.2.1 - y.1) := measurable_snd.fst.sub measurable_fst
    apply (hφ.comp hz.norm).mul
    exact (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by
      change Measurable (fun y : Vel d × Vel d × sphere (0 : Vel d) 1 ↦
        ⟪y.2.1 - y.1, (y.2.2 : Vel d)⟫ / ‖y.2.1 - y.1‖)
      fun_prop)
  have hsep : MeasurableSet {y : Y | y.2 ∈ E y.1} :=
    measurableSet_le ((hw.measurable.sub measurable_snd.fst).norm) measurable_const
  have hJ : Measurable (fun y : Y ↦ J y.1 y.2) := by
    let D := SchwartzMap.fderivCLM ℝ (Vel d) ℝ H
    have hm : Measurable (fun y : Y ↦ fderiv ℝ H (w y.1 y.2) (y.2.1 - w y.1 y.2)) := by
      change Measurable (fun y : Y ↦ D (w y.1 y.2) (y.2.1 - w y.1 y.2))
      exact ((D.continuous.comp hw).clm_apply
        ((continuous_fst.comp continuous_snd).sub hw)).measurable
    exact (hB.mul (((H.continuous.measurable.comp measurable_snd.fst).sub
      (H.continuous.measurable.comp hw.measurable)).sub hm)).smul
      (T.continuous.measurable.comp hw.measurable)
  have hI : Measurable (fun y : Y ↦ I y.1 y.2) :=
    (hB.mul ((H.continuous.measurable.comp measurable_snd.fst).sub
      (H.continuous.measurable.comp hw.measurable))).smul
      (T.continuous.measurable.comp hw.measurable)
  have hN : Measurable (fun y : Y ↦ ‖N y.1 y.2‖ₑ) := (hJ.indicator hsep).eNorm
  have hF : Measurable (fun y : Y ↦ ‖F y.1 y.2‖ₑ) := (hI.indicator hsep.compl).eNorm
  have hng : Measurable (fun vs ↦ ‖g vs‖ₑ * ∫⁻ x, ‖N vs x‖ₑ ∂μ) :=
    hg.eNorm.mul (hN.lintegral_prod_right' (ν := μ))
  let P := relativePairingConst d s C *
    (eLpNorm (fun z : Vel d ↦ ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ) 2 volume *
      eLpNorm T 2 volume * eLpNorm g 2 volume)
  have integral_weighted (Q : Vel d → X → ℂ)
      (hQ : Measurable (fun y : Y ↦ ‖Q y.1 y.2‖ₑ)) (vs : Vel d) :
      ‖g vs‖ₑ * (∫⁻ x, ‖Q vs x‖ₑ ∂μ) =
        ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1, ‖g vs‖ₑ * ‖Q vs (v, σ)‖ₑ ∂sphereMeasure d := by
    have harg : Measurable (fun x : X ↦ (vs, x)) := measurable_const.prodMk measurable_id
    have hm : Measurable (fun x : X ↦ ‖Q vs x‖ₑ) := hQ.comp harg
    rw [← lintegral_const_mul _ hm]
    exact lintegral_prod _ (measurable_const.mul hm).aemeasurable
  have nearIntegral := lintegral_congr (μ := volume) (integral_weighted N hN)
  have farIntegral := lintegral_congr (μ := volume) (integral_weighted F hF)
  have hn : (∫⁻ vs, ‖g vs‖ₑ * ∫⁻ x, ‖N vs x‖ₑ ∂μ) ≤
      P * (ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume) := by
    rw [nearIntegral]
    have hle := (h.angularTruncation ε).lintegral_small_physical_inputRemainder_le
      (hforward.angularTruncation ε) hd hs₀ hs hr (hφ.comp measurable_norm) hg
      (H.smooth 2) T.continuous.measurable
    let L (vs v : Vel d) (σ : sphere (0 : Vel d) 1) :=
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal ((K.angularTruncation ε).ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖φ ‖v - vs‖‖ₑ * ‖T (postVel v vs σ)‖ₑ *
          (‖g vs‖ₑ * ‖H v - H (postVel v vs σ) -
            fderiv ℝ H (postVel v vs σ) (v - postVel v vs σ)‖ₑ))
    have hpoint (vs v : Vel d) (σ : sphere (0 : Vel d) 1) :
        ‖g vs‖ₑ * ‖N vs (v, σ)‖ₑ = L vs v σ := by
      dsimp only [L]
      let x : X := (v, σ)
      change ‖g vs‖ₑ * ‖(E vs).indicator (J vs) x‖ₑ = _
      by_cases hx : x ∈ E vs
      · have hc : ‖postVel v vs σ - v‖ ≤ r := hx
        rw [Set.indicator_of_mem hx, ite_eq_left hc]
        simp only [J, B, w, eNorm_smul, eNorm_mul]
        rw [Real.eNorm_eq_ofReal ((K.angularTruncation ε).ang_nonneg _)]
        let a := ‖φ ‖v - vs‖‖ₑ
        let c := ENNReal.ofReal ((K.angularTruncation ε).ang
          (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖))
        let t := ‖T (postVel v vs σ)‖ₑ
        let u := ‖H v - H (postVel v vs σ) -
          fderiv ℝ H (postVel v vs σ) (v - postVel v vs σ)‖ₑ
        change ‖g vs‖ₑ * (a * c * u * t) = c * ((a * t) * (‖g vs‖ₑ * u))
        ac_rfl
      · have hcut : ¬ ‖postVel v vs σ - v‖ ≤ r := hx
        rw [Set.indicator_of_notMem hx, eNorm_zero, mul_zero]
        rw [ite_eq_right hcut, zero_mul]
    have he : (∫⁻ vs, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
        ‖g vs‖ₑ * ‖N vs (v, σ)‖ₑ ∂sphereMeasure d) =
        ∫⁻ vs, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1, L vs v σ ∂sphereMeasure d :=
      lintegral_congr fun vs ↦ lintegral_congr fun v ↦ lintegral_congr (hpoint vs v)
    rw [he]
    exact hle.trans_eq (by simp only [P, Function.comp_apply]; ac_rfl)
  have hf : (∫⁻ vs, ‖g vs‖ₑ * ∫⁻ x, ‖F vs x‖ₑ ∂μ) ≤
      P * (2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm H 2 volume) := by
    rw [farIntegral]
    have hle := (h.angularTruncation ε).lintegral_large_physical_inputDifference_le
      (hforward.angularTruncation ε) hd hs₀ hs hr (hφ.comp measurable_norm) hg
      H.continuous T.continuous.measurable
    let L (vs v : Vel d) (σ : sphere (0 : Vel d) 1) :=
      (if r < ‖postVel v vs σ - v‖ then
        ENNReal.ofReal ((K.angularTruncation ε).ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖φ ‖v - vs‖‖ₑ * ‖T (postVel v vs σ)‖ₑ *
          (‖g vs‖ₑ * ‖H v - H (postVel v vs σ)‖ₑ))
    have hpoint (vs v : Vel d) (σ : sphere (0 : Vel d) 1) :
        ‖g vs‖ₑ * ‖F vs (v, σ)‖ₑ = L vs v σ := by
      dsimp only [L]
      let x : X := (v, σ)
      change ‖g vs‖ₑ * ‖(E vs)ᶜ.indicator (I vs) x‖ₑ = _
      by_cases hx : x ∈ (E vs)ᶜ
      · have hc : r < ‖postVel v vs σ - v‖ := lt_of_not_ge hx
        rw [Set.indicator_of_mem hx, ite_eq_left hc]
        simp only [I, B, w, eNorm_smul, eNorm_mul]
        rw [Real.eNorm_eq_ofReal ((K.angularTruncation ε).ang_nonneg _)]
        let a := ‖φ ‖v - vs‖‖ₑ
        let c := ENNReal.ofReal ((K.angularTruncation ε).ang
          (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖))
        let t := ‖T (postVel v vs σ)‖ₑ
        let u := ‖H v - H (postVel v vs σ)‖ₑ
        change ‖g vs‖ₑ * (a * c * u * t) = c * ((a * t) * (‖g vs‖ₑ * u))
        ac_rfl
      · have hmem : x ∈ E vs := by simpa only [Set.mem_compl_iff, not_not] using hx
        have hcut : ¬ r < ‖postVel v vs σ - v‖ :=
          not_lt_of_ge (show ‖w vs x - x.1‖ ≤ r from hmem)
        rw [Set.indicator_of_notMem hx, eNorm_zero, mul_zero]
        rw [ite_eq_right hcut, zero_mul]
    have he : (∫⁻ vs, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
        ‖g vs‖ₑ * ‖F vs (v, σ)‖ₑ ∂sphereMeasure d) =
        ∫⁻ vs, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1, L vs v σ ∂sphereMeasure d :=
      lintegral_congr fun vs ↦ lintegral_congr fun v ↦ lintegral_congr (hpoint vs v)
    rw [he]
    exact hle.trans_eq (by simp only [P, Function.comp_apply]; ac_rfl)
  change ‖∫ vs, g vs • ∫ x, I vs x ∂μ‖ₑ ≤ _
  calc
    _ ≤ ∫⁻ vs, ‖g vs‖ₑ * ((∫⁻ x, ‖N vs x‖ₑ ∂μ) + ∫⁻ x, ‖F vs x‖ₑ ∂μ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun vs ↦ ?_)
      rw [hsplit, eNorm_smul]
      exact mul_le_mul' (le_refl _) ((eNorm_add_le _ _).trans
        (add_le_add (eNorm_integral_le_lintegral_eNorm _) (eNorm_integral_le_lintegral_eNorm _)))
    _ = (∫⁻ vs, ‖g vs‖ₑ * ∫⁻ x, ‖N vs x‖ₑ ∂μ) +
        ∫⁻ vs, ‖g vs‖ₑ * ∫⁻ x, ‖F vs x‖ₑ ∂μ := by
      simp only [mul_add]
      exact lintegral_add_left hng _
    _ ≤ _ := by
      change _ ≤ P * _
      rw [mul_add]
      exact add_le_add hn hf

end KineticTheory.Boltzmann.NonCutoff
