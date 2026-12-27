import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.FirstOrderVelocityPairing
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.TruncatedFirstMoment
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The singular first-order cutoff term

The angular average is taken before estimating its velocity pairing.
-/

open MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The integrated first-order cutoff term is bounded by a weighted velocity integral involving
the derivative of the test and the angular tail. -/
private theorem HasAngularTailBound.enorm_integral_cutoff_firstOrder_le_lintegral
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M R : ℝ} (hR : 0 < R)
    (hbound : ∀ a, |ψ a| ≤ M) (hzero : ∀ a, R < a → ψ a = 0)
    {φ g H : Vel d → ℝ} (T : 𝓢(Vel d, ℝ)) :
    let U (z : Vel d) := ∫ σ : sphere (0 : Vel d) 1,
      ((K.angularTruncation ε).ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        ψ (r * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ ∂sphereMeasure d
    let A (z : Vel d) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ z‖ₑ
    ‖∫ v, ∫ vs, φ (v - vs) * g vs * H v * fderiv ℝ T v (U (v - vs))‖ₑ ≤
      ENNReal.ofReal (M * C * angularMomentConst d s * R ^ (2 - 2 * s)) *
        ENNReal.ofReal (r ^ (2 * s - 2)) *
        (∫⁻ v : Vel d, ∫⁻ vs : Vel d,
          A (v - vs) * ‖v - vs‖ₑ ^ (-1 : ℝ) * ‖g vs‖ₑ * ‖H v‖ₑ *
            ‖fderiv ℝ T v‖ₑ) := by
  intro U A
  let D := ENNReal.ofReal (M * C * angularMomentConst d s * R ^ (2 - 2 * s))
  let K₀ := D * ENNReal.ofReal (r ^ (2 * s - 2))
  let J (v : Vel d) := ‖fderiv ℝ T v‖ₑ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound 0)
  have hC := angularMomentConst_nonneg (d := d) hs
  have hK₀ : K₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hu (z : Vel d) :
      ‖U z‖ₑ ≤ K₀ * ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖z‖ₑ ^ (-1 : ℝ) := by
    by_cases hz : z = 0
    · subst z
      simp [U, postVelStar]
    have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let c := r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s)
    have hc : 0 < c := by dsimp [c]; positivity
    have hn := h.norm_scaled_integral_displacement_cutoff_postVelStar_le
      hd hs hε hr hz hψ hR hbound hzero
    change ‖c • U z‖ ≤ _ at hn
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hn
    have hm : ‖U z‖ ≤
        (M * C * angularMomentConst d s * R ^ (2 - 2 * s)) *
          r ^ (2 * s - 2) * ‖z‖ ^ (2 * s) * ‖z‖⁻¹ := by
      have he : c⁻¹ = r ^ (2 * s - 2) * ‖z‖ ^ (2 * s) := by
        dsimp only [c]
        rw [mul_inv, ← Real.rpow_neg hr.le, ← Real.rpow_neg hz₀.le]
        have hr' : -(2 - 2 * s) = 2 * s - 2 := by ring
        have hz' : -(-2 * s) = 2 * s := by ring
        rw [hr', hz']
      calc
        ‖U z‖ ≤ c⁻¹ * (M * C * angularMomentConst d s * R ^ (2 - 2 * s) * ‖z‖⁻¹) := by
          exact (le_inv_mul_iff₀ hc).2 hn
        _ = _ := by rw [he]; ring
    rw [← ofReal_norm, ← ofReal_norm z, ENNReal.ofReal_rpow_of_pos hz₀, Real.rpow_neg_one]
    dsimp only [K₀, D]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hm
  calc
    _ ≤ ∫⁻ v, ∫⁻ vs, K₀ *
        (A (v - vs) * ‖v - vs‖ₑ ^ (-1 : ℝ) * ‖g vs‖ₑ * ‖H v‖ₑ * J v) := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun vs => ?_)
      have hclm : ‖fderiv ℝ T v (U (v - vs))‖ₑ ≤ J v * ‖U (v - vs)‖ₑ :=
        ContinuousLinearMap.le_opENorm _ _
      simp only [enorm_mul]
      calc
        _ ≤ ‖φ (v - vs)‖ₑ * ‖g vs‖ₑ * ‖H v‖ₑ * (J v * ‖U (v - vs)‖ₑ) :=
          mul_le_mul' le_rfl hclm
        _ ≤ ‖φ (v - vs)‖ₑ * ‖g vs‖ₑ * ‖H v‖ₑ *
            (J v * (K₀ * ENNReal.ofReal (‖v - vs‖ ^ (2 * s)) * ‖v - vs‖ₑ ^ (-1 : ℝ))) := by
          gcongr
          exact hu _
        _ = _ := by unfold A; ac_rfl
    _ = _ := by
      simp_rw [lintegral_const_mul' K₀ _ hK₀]
      rfl

/-- The first-order near term in He, Lemma 2.2(3), at positive angular cutoff.
The scale parameter \(r\) is the reciprocal of the displacement radius. -/
theorem HasAngularTailBound.enorm_integral_cutoff_firstOrder_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M R : ℝ} (hR : 0 < R)
    (hbound : ∀ a, |ψ a| ≤ M) (hzero : ∀ a, R < a → ψ a = 0)
    {φ g H : Vel 3 → ℝ} (hφ : Measurable φ) (hg : Measurable g)
    (hH : Measurable H) (T : 𝓢(Vel 3, ℝ)) :
    let U (z : Vel 3) := ∫ σ : sphere (0 : Vel 3) 1,
      ((K.angularTruncation ε).ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
        ψ (r * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ ∂sphereMeasure 3
    let A (z : Vel 3) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ z‖ₑ
    ‖∫ v, ∫ vs, φ (v - vs) * g vs * H v * fderiv ℝ T v (U (v - vs))‖ₑ ≤
      ENNReal.ofReal (M * C * angularMomentConst 3 s * R ^ (2 - 2 * s)) *
        ENNReal.ofReal (r ^ (2 * s - 2)) *
        ((PDEResLib.rieszPotentialConst (volume : Measure (Vel 3)) 1 2) ^ (1 / 2 : ℝ) *
          eLpNorm A 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume *
          eLpNorm (fderiv ℝ T) 6 volume) := by
  intro U A
  let J (v : Vel 3) := ‖fderiv ℝ T v‖ₑ
  have hJ : Measurable J := (SchwartzMap.fderivCLM ℝ (Vel 3) ℝ T).continuous.enorm.measurable
  have hA : Measurable A := ((measurable_norm.pow_const (2 * s)).ennreal_ofReal).mul hφ.enorm
  refine (enorm_integral_cutoff_firstOrder_le_lintegral h (by decide)
    hs hε hr hψ hR hbound hzero T).trans ?_
  have hpair := lintegral_lintegral_firstOrder_velocity_pairing_le hA hg.enorm hH.enorm hJ
  simpa only [J, eLpNorm_eNorm _ hg.aestronglyMeasurable,
    eLpNorm_eNorm _ hH.aestronglyMeasurable,
    eLpNorm_eNorm _ ((T.smooth 1).continuous_fderiv one_ne_zero).aestronglyMeasurable] using mul_le_mul_right hpair _

/-- The averaged first-order cutoff estimate with a bounded kinetic
coefficient and an (L^1) partner input. The radius (a) is used to split
the inverse-speed kernel in the velocity pairing. -/
theorem HasAngularTailBound.enorm_integral_cutoff_firstOrder_le_one
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M R : ℝ} (hR : 0 < R)
    (hbound : ∀ a, |ψ a| ≤ M) (hzero : ∀ a, R < a → ψ a = 0)
    {φ g H : Vel 3 → ℝ} (hg : Measurable g)
    (hH : Measurable H) (T : 𝓢(Vel 3, ℝ)) {Q : ℝ≥0∞}
    (hQ : ∀ z : Vel 3, ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ z‖ₑ ≤ Q)
    {a : ℝ} (ha : 0 < a) :
    let U (z : Vel 3) := ∫ σ : sphere (0 : Vel 3) 1,
      ((K.angularTruncation ε).ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
        ψ (r * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ ∂sphereMeasure 3
    ‖∫ v, ∫ vs, φ (v - vs) * g vs * H v * fderiv ℝ T v (U (v - vs))‖ₑ ≤
      ENNReal.ofReal (M * C * angularMomentConst 3 s * R ^ (2 - 2 * s)) *
        ENNReal.ofReal (r ^ (2 * s - 2)) *
        (Q * eLpNorm g 1 volume * eLpNorm H 2 volume *
          ((ENNReal.ofReal (3 * a) * volume (ball (0 : Vel 3) 1)) ^ (1 / 2 : ℝ) *
            eLpNorm (fderiv ℝ T) ∞ volume +
              ENNReal.ofReal a⁻¹ * eLpNorm (fderiv ℝ T) 2 volume)) := by
  intro U
  let J (v : Vel 3) := ‖fderiv ℝ T v‖ₑ
  have hJ : Measurable J := (SchwartzMap.fderivCLM ℝ (Vel 3) ℝ T).continuous.enorm.measurable
  refine (enorm_integral_cutoff_firstOrder_le_lintegral h (by decide)
    hs hε hr hψ hR hbound hzero T).trans ?_
  have hpair := lintegral_lintegral_firstOrder_velocity_pairing_le_one
    hg.enorm hH.enorm hJ hQ ha
  simpa only [J, eLpNorm_eNorm _ hg.aestronglyMeasurable,
    eLpNorm_eNorm _ hH.aestronglyMeasurable,
    eLpNorm_eNorm _ ((T.smooth 1).continuous_fderiv one_ne_zero).aestronglyMeasurable] using mul_le_mul_right hpair
    (ENNReal.ofReal (M * C * angularMomentConst 3 s * R ^ (2 - 2 * s)) *
      ENNReal.ofReal (r ^ (2 * s - 2)))

end KineticTheory.Boltzmann.NonCutoff
