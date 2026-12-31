import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.RelativeVelocityPairing
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing
import PDEResLib.Toolkit.Calculus.Differentiation.TaylorSegment

/-!
# The singular low-block Taylor remainder

The Hessian is evaluated along the segment and paired with the weighted
kinetic factor in (L²), uniformly in the angular truncation.
-/

open MeasureTheory Metric Set AffineMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

section TaylorRemainder

variable {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
  (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
  (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {r : ℝ} (hr : 0 < r)
  {Φ g H : Vel d → ℝ} {T : Vel d → ℂ} (hΦ : Measurable Φ)
  (hg : Measurable g) (hH : ContDiff ℝ 2 H) (hT : Measurable T)

include h hforward hd hs₀ hs hr hΦ hg hH hT

/-- Integrate the second-order Taylor remainder between two points on the
collision segment, with the other factor evaluated at an independent
parameter. In particular, the Taylor expansion can start at either endpoint. -/
theorem HasAngularTailBound.lintegral_small_physical_remainder_lineMap_le
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (ι : ℝ) :
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖Φ (v - vs)‖ₑ * ‖T (lineMap v (postVel v vs σ) ι)‖ₑ *
          (‖g vs‖ₑ * ‖H (lineMap v (postVel v vs σ) a) - H (lineMap v (postVel v vs σ) b) -
            fderiv ℝ H (lineMap v (postVel v vs σ) b)
              (lineMap v (postVel v vs σ) a - lineMap v (postVel v vs σ) b)‖ₑ))
        ∂sphereMeasure d ≤
      relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
        (eLpNorm (fun z ↦ ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ) 2 volume *
          eLpNorm T 2 volume * eLpNorm g 2 volume * eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume) := by
  let q (v w : Vel d) := lineMap v w b
  let Q (v w : Vel d) := lineMap v w a
  let J (v : Vel d) := ‖fderiv ℝ (fderiv ℝ H) v‖ₑ
  have hJ : Continuous J :=
    ((hH.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).eNorm
  let κ (t : ℝ) := (1 - t) * b + t * a
  have hκ : Continuous κ := ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)
  have hκI : MapsTo κ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hb.1) (mul_nonneg ht.1 ha.1),
      calc
        _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left ha.2 ht.1)
        _ = 1 := by ring⟩
  have hpair := h.lintegral_physical_relative_min_average_postVel_mul_le hforward hd hs₀ hs hr
    (ι := ι) κ hκ.measurable hκI hΦ.eNorm hT.eNorm hg.eNorm hJ
  have hm := ((hH.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    (by norm_num)).aestronglyMeasurable (μ := (volume : Measure (Vel d)))
  simp only [J, eLpNorm_eNorm _ hm, eLpNorm_eNorm _ hT.aestronglyMeasurable,
    eLpNorm_eNorm _ hg.aestronglyMeasurable] at hpair
  refine le_trans ?_ hpair
  refine lintegral_mono fun vs ↦ lintegral_mono fun v ↦ lintegral_mono fun σ ↦ ?_
  let w := postVel v vs σ
  let c := K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)
  let Y (t : ℝ) := J (lineMap v w (κ t))
  have hY : Measurable Y := hJ.measurable.comp (lineMap_continuous.measurable.comp hκ.measurable)
  change (if ‖w - v‖ ≤ r then ENNReal.ofReal c else 0) * _ ≤ _
  by_cases hcut : ‖w - v‖ ≤ r
  · rw [ite_eq_left hcut]
    have hsq : ‖w - v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcut _
    have hsub : Q v w - q v w = (a - b) • (w - v) := by
      simp only [q, Q, lineMap_apply_module', sub_smul]
      abel
    have he (t : ℝ) : q v w + t • (Q v w - q v w) = lineMap v w (κ t) := by
      rw [hsub]
      simp only [q, lineMap_apply_module']
      rw [smul_smul, add_right_comm, ← add_smul]
      congr 2
      dsimp only [κ]
      ring
    have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have hnorm : ‖Q v w - q v w‖ ≤ ‖w - v‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hab
    have hTaylor := enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv hH (q v w) (Q v w - q v w)
    rw [add_sub_cancel] at hTaylor
    simp_rw [he] at hTaylor
    have hR := hTaylor.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)) _)
    change _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (c * min (‖w - v‖ ^ 2) (r ^ 2)) *
        ((‖Φ (v - vs)‖ₑ * ‖T (lineMap v w ι)‖ₑ) * (‖g vs‖ₑ * Y t))
    rw [min_eq_left hsq, ENNReal.ofReal_mul (K.ang_nonneg _)]
    calc
      _ ≤ ENNReal.ofReal c *
        (‖Φ (v - vs)‖ₑ * ‖T (lineMap v w ι)‖ₑ * (‖g vs‖ₑ *
          (ENNReal.ofReal (‖w - v‖ ^ 2) * ∫⁻ t in Icc (0 : ℝ) 1, Y t))) := by
            exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hR _) _) _
      _ = (ENNReal.ofReal c * ENNReal.ofReal (‖w - v‖ ^ 2) *
          (‖Φ (v - vs)‖ₑ * ‖T (lineMap v w ι)‖ₑ * ‖g vs‖ₑ)) * ∫⁻ t in Icc (0 : ℝ) 1, Y t := by
        ac_rfl
      _ = _ := by
        rw [← lintegral_const_mul _ hY]
        exact lintegral_congr fun t ↦ by ac_rfl
  · simp [hcut]

/-- The absolute near Taylor remainder for the singular kinetic block
in He, Lemma 2.1, Step 1.1. -/
theorem HasAngularTailBound.lintegral_small_physical_inputRemainder_le
:
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖Φ (v - vs)‖ₑ * ‖T (postVel v vs σ)‖ₑ *
          (‖g vs‖ₑ * ‖H v - H (postVel v vs σ) -
            fderiv ℝ H (postVel v vs σ) (v - postVel v vs σ)‖ₑ)) ∂sphereMeasure d ≤
      relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
        (eLpNorm (fun z ↦ ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ) 2 volume *
          eLpNorm T 2 volume * eLpNorm g 2 volume * eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume) := by
  simpa only [lineMap_apply_zero, lineMap_apply_one] using
    h.lintegral_small_physical_remainder_lineMap_le hforward hd hs₀ hs hr hΦ hg hH hT
      (a := 0) (b := 1) (by simp) (by simp) 1

/-- The near Taylor remainder in He, Lemma 2.2, with the derivative at the
precollisional velocity and the other input evaluated there. -/
theorem HasAngularTailBound.lintegral_small_physical_testRemainder_le
:
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) else 0) *
        (‖Φ (v - vs)‖ₑ * ‖T v‖ₑ *
          (‖g vs‖ₑ * ‖H (postVel v vs σ) - H v -
            fderiv ℝ H v (postVel v vs σ - v)‖ₑ)) ∂sphereMeasure d ≤
      relativePairingConst d s C * ENNReal.ofReal (r ^ (2 - 2 * s)) *
        (eLpNorm (fun z ↦ ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ) 2 volume *
          eLpNorm T 2 volume * eLpNorm g 2 volume * eLpNorm (fderiv ℝ (fderiv ℝ H)) 2 volume) := by
  simpa only [lineMap_apply_zero, lineMap_apply_one] using
    h.lintegral_small_physical_remainder_lineMap_le hforward hd hs₀ hs hr hΦ hg hH hT
      (a := 1) (b := 0) (by simp) (by simp) 0

end TaylorRemainder

/-- The near cutoff input difference equals its first-order Taylor remainder
at fixed partner velocity. The nonnegative cutoff and the integrable kinetic
profile imply absolute convergence for Schwartz input and test functions. -/
theorem HasAngularTailBound.integral_cutoff_near_inputDifference_eq_sub_fderiv
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (hΦi : Integrable (fun z : Vel d ↦ (Φ ‖z‖ : ℂ)))
    (vs : Vel d) {r : ℝ} (hr : 0 ≤ r) (H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    let X := Vel d × sphere (0 : Vel d) 1
    let w (x : X) := postVel x.1 vs x.2
    let ψ (a : ℝ) := if a ≤ r then (1 : ℝ) else 0
    let B (x : X) := Φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang
      (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖) * ψ ‖w x - x.1‖
    (∫ x : X, (B x * (H x.1 - H (w x))) • T (w x)
      ∂volume.prod (sphereMeasure d)) =
      ∫ x : X, (B x * (H x.1 - H (w x) - fderiv ℝ H (w x) (x.1 - w x))) • T (w x)
      ∂volume.prod (sphereMeasure d) := by
  intro X w ψ B
  let μ : Measure X := volume.prod (sphereMeasure d)
  let Δ (x : X) := H x.1 - H (w x)
  let L (x : X) := fderiv ℝ H (w x) (x.1 - w x)
  let D := SchwartzMap.fderivCLM ℝ (Vel d) ℝ H
  have hw : Continuous w := by
    change Continuous (fun x : Vel d × sphere (0 : Vel d) 1 ↦ postVel x.1 vs x.2)
    unfold postVel
    fun_prop
  have hψ : Measurable (fun a : ℝ ↦ ψ a) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hcut : Measurable (fun x : X ↦ ψ ‖w x - x.1‖) :=
    hψ.comp (hw.sub continuous_fst).norm.measurable
  have hΔ : Measurable Δ :=
    (H.continuous.comp continuous_fst).sub (H.continuous.comp hw) |>.measurable
  have hL : Measurable L := by
    change Measurable (fun x : X ↦ D (w x) (x.1 - w x))
    exact ((D.continuous.comp hw).clm_apply (continuous_fst.sub hw)).measurable
  have hbound (x : X) : |ψ ‖w x - x.1‖ * Δ x| ≤ 2 * SchwartzMap.seminorm ℝ 0 0 H := by
    by_cases hx : ‖w x - x.1‖ ≤ r
    · simp only [ψ, ite_eq_left hx, one_mul, Δ, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (by
        have h₁ := SchwartzMap.norm_le_seminorm ℝ H x.1
        have h₂ := SchwartzMap.norm_le_seminorm ℝ H (w x)
        linarith)
    · simp [ψ, hx]
  have hboundL (x : X) : |ψ ‖w x - x.1‖ * L x| ≤ SchwartzMap.seminorm ℝ 0 0 D * r := by
    by_cases hx : ‖w x - x.1‖ ≤ r
    · simp only [ψ, ite_eq_left hx, one_mul, ← Real.norm_eq_abs]
      change ‖D (w x) (x.1 - w x)‖ ≤ _
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ D (w x))
          (by simpa only [norm_sub_rev x.1 (w x)] using hx) (norm_nonneg _) (apply_nonneg _ _))
    · simp only [ψ, ite_eq_right hx, zero_mul, abs_zero]
      exact mul_nonneg (apply_nonneg _ _) hr
  have hint (F : X → ℝ) (hF : Measurable F) {M : ℝ}
      (hM : ∀ x, |ψ ‖w x - x.1‖ * F x| ≤ M) :
      Integrable (fun x : X ↦ (B x * F x) • T (w x)) μ := by
    have hI := h.integrable_cutoff_mul_bounded hd hε hΦ hΦi vs (hcut.mul hF) hM
    have hC := hI.ofReal (𝕜 := ℂ)
    refine (hC.mul_bdd (T.continuous.comp hw).aestronglyMeasurable
      (ae_of_all _ fun x ↦ SchwartzMap.norm_le_seminorm ℝ T (w x))).congr ?_
    filter_upwards with x
    simp only [B, Complex.real_smul, mul_assoc, Pi.mul_apply, Function.comp_apply]
    rfl
  have hIΔ := hint Δ hΔ hbound
  have hIL := hint L hL hboundL
  have hzero : (∫ x : X, (B x * L x) • T (w x) ∂μ) = 0 := by
    rw [integral_prod_symm _ hIL]
    have hz := integral_integral_sub_postVel_eq_zero_of_clm vs Φ (K.angularTruncation ε).ang ψ
      (fun v ↦ (fderiv ℝ H v).smulRight (T v)) (by
        simpa only [B, L, w, ContinuousLinearMap.smulRight_apply, mul_smul] using hIL)
    simpa only [B, L, w, ContinuousLinearMap.smulRight_apply, mul_smul] using hz
  have he : (fun x ↦ (B x * (Δ x - L x)) • T (w x)) =
      (fun x ↦ (B x * Δ x) • T (w x) - (B x * L x) • T (w x)) := by
    funext x
    rw [mul_sub, sub_smul]
  change (∫ x : X, (B x * Δ x) • T (w x) ∂μ) = ∫ x : X, (B x * (Δ x - L x)) • T (w x) ∂μ
  rw [he, integral_sub hIΔ hIL, hzero, sub_zero]

end KineticTheory.Boltzmann.NonCutoff
