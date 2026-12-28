import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import PDEResLib.Toolkit.FunctionSpaces.BMO.Vanishing.Basic

/-!
# Approximation of functions in `VMO`

For a function `f ∈ BMO(ℝⁿ)` and its mollifications `f_δ`, the distance `‖f - f_δ‖_BMO` is bounded
by a constant times the mean oscillation of `f` over cubes of half-side at most `2δ`. The functions
`f_δ` are smooth and uniformly continuous. This gives Sarason's characterisations of `VMO`: the
closure in `BMO` of the uniformly continuous functions, and the space of the functions in `BMO` on
which translations act continuously.

## Main definitions

* `BMO.mollify f δ`: the convolution of `f` with a smooth kernel supported in the ball of radius
  `δ`.

## Main results

* `BMO.exists_seminorm_sub_mollify_le`: `‖f - f_δ‖_BMO ≤ C oscModulus f (2δ)`;
* `BMO.uniformContinuous_mollify`, `BMO.contDiff_mollify`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace BMO

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : EuclideanSpace ℝ (Fin n) → F}

variable (n) in
/-- A smooth bump function which is one on the ball of radius `δ/2` and vanishes outside the ball of
radius `δ`, for `δ > 0`. -/
def bump (δ : ℝ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  if h : 0 < δ then ⟨δ / 2, δ, half_pos h, half_lt_self h⟩ else ⟨1, 2, one_pos, one_lt_two⟩

variable (n) in
/-- The smooth kernel of integral one supported in the ball of radius `δ`. -/
def kernel (δ : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := (bump n δ).normed volume

/-- The mollification of `f` at scale `δ`. -/
def mollify (f : EuclideanSpace ℝ (Fin n) → F) (δ : ℝ) : EuclideanSpace ℝ (Fin n) → F :=
  kernel n δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The kernel is nonnegative. -/
theorem kernel_nonneg (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ kernel n δ x :=
  (bump n δ).nonneg_normed x

/-- The kernel is smooth. -/
theorem contDiff_kernel (δ : ℝ) : ContDiff ℝ ∞ (kernel n δ) := (bump n δ).contDiff_normed

/-- The kernel has compact support. -/
theorem hasCompactSupport_kernel (δ : ℝ) : HasCompactSupport (kernel n δ) :=
  (bump n δ).hasCompactSupport_normed

/-- The kernel has integral one. -/
theorem integral_kernel (δ : ℝ) : ∫ x, kernel n δ x = 1 := (bump n δ).integral_normed

/-- The kernel is integrable. -/
theorem integrable_kernel (δ : ℝ) : Integrable (kernel n δ) := (bump n δ).integrable_normed

/-- The kernel vanishes outside the ball of radius `δ`. -/
theorem kernel_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)} (hx : δ ≤ ‖x‖) :
    kernel n δ x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support ((bump n δ).normed volume) := h
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h1
  simp only [bump, hδ, dite_eq_left] at h1
  exact absurd hx (not_le.2 h1)

variable (n) in
/-- The kernel is bounded by a constant times the inverse volume of a cube of half-side `2δ`. -/
theorem exists_kernel_le : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (δ : ℝ), 0 < δ →
    ∀ x z : EuclideanSpace ℝ (Fin n), ‖kernel n δ x‖ₑ * volume (cube z (2 * δ)) ≤ A := by
  set B := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hB0 : B ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hBt : B ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨ENNReal.ofReal (8 ^ n) / B, ENNReal.div_ne_top ENNReal.ofReal_ne_top hB0,
    fun δ hδ x z ↦ ?_⟩
  have hr : (bump n δ).rIn = δ / 2 := by simp only [bump, hδ, dite_eq_left]
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) =
      ENNReal.ofReal ((δ / 2) ^ n) * B := by
    have := Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin n))) 0
      (half_pos hδ).le
    simpa using this
  have h1 : ‖kernel n δ x‖ₑ ≤ (ENNReal.ofReal ((δ / 2) ^ n) * B)⁻¹ := by
    have h2 := (bump n δ).normed_le_div_measure_closedBall_rIn volume x
    rw [hr, measureReal_def, hvol] at h2
    have h3 : 0 < (ENNReal.ofReal ((δ / 2) ^ n) * B).toReal :=
      ENNReal.toReal_pos (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hB0)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)
    rw [Real.eNorm_eq_ofReal (kernel_nonneg δ x)]
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos h3, ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)]
  rw [volume_cube z (by positivity)]
  have h4 : ENNReal.ofReal ((2 * (2 * δ)) ^ n) =
      ENNReal.ofReal (8 ^ n) * ENNReal.ofReal ((δ / 2) ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    ring
  have h5 : ENNReal.ofReal ((δ / 2) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc ‖kernel n δ x‖ₑ * ENNReal.ofReal ((2 * (2 * δ)) ^ n)
      ≤ (ENNReal.ofReal ((δ / 2) ^ n) * B)⁻¹ *
          (ENNReal.ofReal (8 ^ n) * ENNReal.ofReal ((δ / 2) ^ n)) := by rw [h4]; gcongr
    _ = ENNReal.ofReal (8 ^ n) * B⁻¹ *
          (ENNReal.ofReal ((δ / 2) ^ n) * (ENNReal.ofReal ((δ / 2) ^ n))⁻¹) := by
        rw [ENNReal.mul_inv (.inl h5) (.inl ENNReal.ofReal_ne_top)]; ring
    _ = ENNReal.ofReal (8 ^ n) / B := by
        rw [ENNReal.mul_inv_cancel h5 ENNReal.ofReal_ne_top, mul_one, ENNReal.div_eq_inv_mul,
          mul_comm]

omit [NormedSpace ℝ F] in
/-- Functions integrable on cubes are locally integrable. -/
theorem locallyIntegrable_of_cube (hf : ∀ c r, IntegrableOn f (cube c r)) :
    LocallyIntegrable f := fun x ↦
  ⟨cube x 1, (isOpen_cube x 1).mem_nhds fun i ↦ by simp, hf x 1⟩

/-- The kernel, translated and reflected, is integrable against `f`. -/
theorem integrable_kernel_smul (hf : LocallyIntegrable f) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun t ↦ kernel n δ (x - t) • f t := by
  have h1 : HasCompactSupport fun t ↦ kernel n δ (x - t) :=
    (hasCompactSupport_kernel δ).comp_homeomorph (Homeomorph.subLeft x)
  exact hf.integrable_smul_left_of_hasCompactSupport
    ((contDiff_kernel δ).continuous.comp (continuous_const.sub continuous_id)) h1

variable [CompleteSpace F]

/-- `f_δ(x) - a = ∫ k(x - t) (f(t) - a) dt`. -/
theorem mollify_sub_const (hf : LocallyIntegrable f) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (a : F) : mollify f δ x - a = ∫ t, kernel n δ (x - t) • (f t - a) := by
  have h1 : mollify f δ x = ∫ t, kernel n δ (x - t) • f t := by
    rw [mollify, convolution_eq_swap]
    rfl
  have h2 : ∫ t, kernel n δ (x - t) • a = a := by
    rw [integral_smul_const, integral_sub_left_eq_self (kernel n δ) volume x, integral_kernel,
      one_smul]
  have h3 : Integrable fun t ↦ kernel n δ (x - t) • a :=
    ((integrable_kernel δ).comp_sub_left x).smul_const a
  simp only [smul_sub]
  rw [integral_sub (integrable_kernel_smul hf δ x) h3, h2, h1]

/-- For `x` in the cube `Q(z, δ)`, `|f_δ(x) - a| ≤ sup k · ∫_{Q(z, 2δ)} |f - a|`. -/
theorem eNorm_mollify_sub_le (hf : LocallyIntegrable f) {δ : ℝ} (hδ : 0 < δ)
    {x z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cube z δ) (a : F) {K : ℝ≥0∞}
    (hK : ∀ y, ‖kernel n δ y‖ₑ ≤ K) :
    ‖mollify f δ x - a‖ₑ ≤ K * ∫⁻ t in cube z (2 * δ), ‖f t - a‖ₑ := by
  rw [mollify_sub_const hf]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hfm : AEMeasurable (fun t ↦ ‖f t - a‖ₑ) (volume.restrict (cube z (2 * δ))) :=
    ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm).restrict
  rw [← lintegral_const_mul'' _ hfm, ← lintegral_indicator (measurableSet_cube _ _)]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ cube z (2 * δ)
  · rw [indicator_of_mem ht, eNorm_smul]
    gcongr
    exact hK _
  · have h0 : kernel n δ (x - t) = 0 := by
      refine kernel_eq_zero hδ ?_
      by_contra hlt
      refine ht fun i ↦ ?_
      have h1 := (PiLp.norm_apply_le (x - t) i).trans_lt (not_le.1 hlt)
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
      calc |t i - z i| ≤ |t i - x i| + |x i - z i| := abs_sub_le _ _ _
        _ < δ + δ := add_lt_add h1 (hx i)
        _ = 2 * δ := (two_mul δ).symm
    rw [h0, zero_smul, eNorm_zero]
    exact zero_le

variable (n F) in
/-- On a cube of half-side `δ`, `f_δ` differs from the average of `f` over the double cube by at
most a constant times the mean oscillation of `f` over the double cube. -/
theorem exists_eNorm_mollify_sub_average_le : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ f : EuclideanSpace ℝ (Fin n) → F, LocallyIntegrable f → ∀ (δ : ℝ), 0 < δ →
      ∀ z, ∀ x ∈ cube z δ,
      ‖mollify f δ x - ⨍ y in cube z (2 * δ), f y‖ₑ ≤ A * meanOsc f (cube z (2 * δ)) := by
  obtain ⟨A, hA, hker⟩ := exists_kernel_le n
  refine ⟨A, hA, fun f hf δ hδ z x hx ↦ ?_⟩
  have hV0 := (volume_cube_pos z (mul_pos two_pos hδ)).ne'
  have hVt := volume_cube_ne_top z (2 * δ)
  refine (eNorm_mollify_sub_le hf hδ hx _ (K := A / volume (cube z (2 * δ))) fun y ↦
    (ENNReal.le_div_iff_mul_le (.inl hV0) (.inl hVt)).2 (hker δ hδ y z)).trans_eq ?_
  rw [lintegral_eq_volume_mul_meanOsc hV0 hVt, ← mul_assoc, ENNReal.div_mul_cancel hV0 hVt]

/-- A nonnegative function whose averages over all cubes of half-side `δ` are at most `B` satisfies
`∫_{Q(c, r)} H ≤ B |Q(c, r + δ)|`. -/
theorem setLIntegral_cube_le_of_average {H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hH : AEMeasurable H) {δ : ℝ} (hδ : 0 < δ) {B : ℝ≥0∞}
    (h : ∀ z, ∫⁻ x in cube z δ, H x ≤ B * volume (cube z δ)) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : ∫⁻ x in cube c r, H x ≤ B * volume (cube c (r + δ)) := by
  set V := volume (cube (0 : EuclideanSpace ℝ (Fin n)) δ)
  have hV (z : EuclideanSpace ℝ (Fin n)) : volume (cube z δ) = V := by
    show volume (cube z δ) = volume (cube 0 δ)
    rw [volume_cube z hδ.le, volume_cube 0 hδ.le]
  have hV0 : V ≠ 0 := (volume_cube_pos 0 hδ).ne'
  have hVt : V ≠ ⊤ := volume_cube_ne_top 0 δ
  have hsymm (x z : EuclideanSpace ℝ (Fin n)) : x ∈ cube z δ ↔ z ∈ cube x δ :=
    forall_congr' fun i ↦ by rw [abs_sub_comm]
  set P : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 ∈ cube c r ∧ p.1 ∈ cube p.2 δ}
  have hP : MeasurableSet P := by
    show MeasurableSet (Prod.fst ⁻¹' cube c r ∩
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ cube p.2 δ})
    refine (measurable_fst (measurableSet_cube c r)).inter (IsOpen.measurableSet ?_)
    have : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ cube p.2 δ} =
        ⋂ i, {p | |p.1 i - p.2 i| < δ} := by ext; simp [cube]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  have hG : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      P.indicator (fun p ↦ H p.1) p) (volume.prod volume) :=
    (hH.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hP
  refine (ENNReal.mul_le_mul_iff_right hV0 hVt).1 ?_
  calc V * ∫⁻ x in cube c r, H x
      = ∫⁻ x, ∫⁻ z, P.indicator (fun p ↦ H p.1) (x, z) := by
        rw [← lintegral_const_mul'' _ hH.restrict, ← lintegral_indicator (measurableSet_cube c r)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ cube c r
        · rw [indicator_of_mem hx, ← hV x, mul_comm, ← setLIntegral_const,
            ← lintegral_indicator (measurableSet_cube x δ)]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ cube x δ
          · rw [indicator_of_mem hz, indicator_of_mem (show (x, z) ∈ P from ⟨hx, (hsymm x z).2 hz⟩)]
          · rw [indicator_of_notMem hz,
              indicator_of_notMem (show (x, z) ∉ P from fun hp ↦ hz ((hsymm x z).1 hp.2))]
        · rw [indicator_of_notMem hx]
          refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun z ↦ ?_)).symm
          exact indicator_of_notMem (fun hp : (x, z) ∈ P ↦ hx hp.1) _
    _ = ∫⁻ z, ∫⁻ x, P.indicator (fun p ↦ H p.1) (x, z) := lintegral_lintegral_swap hG
    _ ≤ ∫⁻ z, (cube c (r + δ)).indicator (fun _ ↦ B * V) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ cube c (r + δ)
        · rw [indicator_of_mem hz]
          refine le_trans ?_ ((h z).trans_eq (by rw [hV]))
          rw [← lintegral_indicator (measurableSet_cube z δ)]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : (x, z) ∈ P
          · rw [indicator_of_mem hx, indicator_of_mem hx.2]
          · rw [indicator_of_notMem hx]
            exact zero_le
        · rw [indicator_of_notMem hz]
          refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)).le
          refine indicator_of_notMem (fun hp : (x, z) ∈ P ↦ hz fun i ↦ ?_) _
          calc |z i - c i| ≤ |z i - x i| + |x i - c i| := abs_sub_le _ _ _
            _ < δ + r := add_lt_add ((hsymm x z).1 hp.2 i) (hp.1 i)
            _ = r + δ := add_comm _ _
    _ = V * (B * volume (cube c (r + δ))) := by
        rw [lintegral_indicator (measurableSet_cube _ _), setLIntegral_const]
        ring

omit [CompleteSpace F] in
/-- Mollifications are smooth. -/
theorem contDiff_mollify (hf : LocallyIntegrable f) (δ : ℝ) : ContDiff ℝ ∞ (mollify f δ) :=
  (hasCompactSupport_kernel δ).contDiff_convolution_left _ (contDiff_kernel δ) hf

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Continuous functions are integrable on cubes. -/
theorem _root_.Continuous.integrableOn_cube (hg : Continuous g) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : IntegrableOn g (cube c r) := by
  refine (hg.continuousOn.integrableOn_compact (isCompact_closedBall c (√n * max r 0))).mono_set
    fun x hx ↦ ?_
  exact dist_le_of_mem_cube (le_max_right _ _) (cube_mono c (le_max_left _ _) hx)

variable (n F) in
/-- **The distance to the mollification**: `‖f - f_δ‖_BMO ≤ C oscModulus f (2δ)`. -/
theorem exists_seminorm_sub_mollify_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ f : EuclideanSpace ℝ (Fin n) → F, MemBMO f → ∀ δ : ℝ, 0 < δ →
      seminorm (f - mollify f δ) ≤ C * oscModulus f (2 * δ) := by
  obtain ⟨A, hA, hmoll⟩ := exists_eNorm_mollify_sub_average_le n F
  set N : ℝ≥0∞ := 2 ^ n
  have hN : N ≠ ⊤ := by finiteness
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  refine ⟨2 * ((A + N) * N) + (1 + 2 * A), by finiteness, fun f hf δ hδ ↦ ?_⟩
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  have hgc : Continuous (mollify f δ) := (contDiff_mollify hfl δ).continuous
  set w := oscModulus f (2 * δ)
  have h2δ : 0 < 2 * δ := by positivity
  have hdouble (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
      volume (cube z (2 * r)) = N * volume (cube z r) := by
    rw [volume_cube z (by positivity), volume_cube z hr.le, mul_pow 2 (2 * r),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hosc (z : EuclideanSpace ℝ (Fin n)) : meanOsc f (cube z (2 * δ)) ≤ w :=
    meanOsc_le_oscModulus z h2δ le_rfl
  have hHm : AEMeasurable (fun x ↦ ‖(f - mollify f δ) x‖ₑ) :=
    (hfl.aestronglyMeasurable.sub hgc.aestronglyMeasurable).eNorm
  -- the average of `|f - f_δ|` over cubes of half-side `δ`
  have hsmall (z : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ x in cube z δ, ‖(f - mollify f δ) x‖ₑ ≤ (A + N) * w * volume (cube z δ) := by
    set a := ⨍ y in cube z (2 * δ), f y
    have hm : AEMeasurable (fun x ↦ ‖f x - a‖ₑ) (volume.restrict (cube z δ)) :=
      (hfl.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.restrict
    calc ∫⁻ x in cube z δ, ‖(f - mollify f δ) x‖ₑ
        ≤ ∫⁻ x in cube z δ, (‖f x - a‖ₑ + A * w) := by
          refine setLIntegral_mono' (measurableSet_cube z δ) fun x hx ↦ ?_
          have e : (f - mollify f δ) x = (f x - a) - (mollify f δ x - a) := by
            rw [Pi.sub_apply]; abel
          rw [e]
          refine eNorm_sub_le.trans ?_
          gcongr
          exact (hmoll f hfl δ hδ z x hx).trans (by gcongr; exact hosc z)
      _ = (∫⁻ x in cube z δ, ‖f x - a‖ₑ) + A * w * volume (cube z δ) := by
          rw [lintegral_add_left' hm, setLIntegral_const]
      _ ≤ N * w * volume (cube z δ) + A * w * volume (cube z δ) := by
          gcongr
          calc ∫⁻ x in cube z δ, ‖f x - a‖ₑ ≤ ∫⁻ x in cube z (2 * δ), ‖f x - a‖ₑ :=
                lintegral_mono_set (cube_mono z (by linarith))
            _ = N * volume (cube z δ) * meanOsc f (cube z (2 * δ)) := by
                rw [lintegral_eq_volume_mul_meanOsc (volume_cube_pos z h2δ).ne'
                  (volume_cube_ne_top _ _), hdouble z hδ]
            _ ≤ N * volume (cube z δ) * w := by gcongr; exact hosc z
            _ = N * w * volume (cube z δ) := by ring
      _ = (A + N) * w * volume (cube z δ) := by ring
  refine seminormOn_le_of_forall fun c r hr _ ↦ ?_
  have hint : IntegrableOn (f - mollify f δ) (cube c r) :=
    (hf.integrableOn_cube c r).sub (hgc.integrableOn_cube c r)
  have hV0 := (volume_cube_pos c hr).ne'
  have hVt := volume_cube_ne_top c r
  rcases le_total δ r with hδr | hrδ
  · -- large cubes
    refine le_trans (b := 2 * ((A + N) * N) * w) ?_ (mul_le_mul_left (le_add_right le_rfl) w)
    refine (meanOsc_le_two_mul hVt hint 0).trans ?_
    rw [mul_assoc 2]
    gcongr
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    simp only [sub_zero]
    calc ∫⁻ x in cube c r, ‖(f - mollify f δ) x‖ₑ
        ≤ (A + N) * w * volume (cube c (r + δ)) :=
          setLIntegral_cube_le_of_average hHm hδ hsmall c r
      _ ≤ (A + N) * w * volume (cube c (2 * r)) := by
          gcongr
          exact cube_mono c (by linarith)
      _ = (A + N) * N * w * volume (cube c r) := by rw [hdouble c hr]; ring
  · -- small cubes
    refine le_trans (b := (1 + 2 * A) * w) ?_ (mul_le_mul_left (le_add_left le_rfl) w)
    have h1 : meanOsc (mollify f δ) (cube c r) ≤ 2 * (A * w) := by
      refine (meanOsc_le_two_mul hVt (hgc.integrableOn_cube c r)
        (⨍ y in cube c (2 * δ), f y)).trans ?_
      gcongr
      rw [setLAverage_eq]
      refine ENNReal.div_le_of_le_mul ?_
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_cube c r) fun x hx ↦ ?_
      exact (hmoll f hfl δ hδ c x (cube_mono c hrδ hx)).trans (by gcongr; exact hosc c)
    have h2 : meanOsc (-mollify f δ) (cube c r) = meanOsc (mollify f δ) (cube c r) := by
      simp only [meanOsc, setLAverage_eq, setAverage_eq, Pi.neg_apply, integral_neg, smul_neg]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← neg_sub', eNorm_neg]
    calc meanOsc (f - mollify f δ) (cube c r)
        ≤ meanOsc f (cube c r) + meanOsc (-mollify f δ) (cube c r) := by
          rw [sub_eq_add_neg]
          exact meanOsc_add_le hr (hf.integrableOn_cube c r) (hgc.integrableOn_cube c r).neg
      _ ≤ w + 2 * (A * w) := by
          rw [h2]
          exact add_le_add (meanOsc_le_oscModulus c hr (by linarith)) h1
      _ = (1 + 2 * A) * w := by ring

/-- Mollifications of functions in `BMO` are in `BMO`. -/
theorem memBMO_mollify (hf : MemBMO f) {δ : ℝ} (hδ : 0 < δ) : MemBMO (mollify f δ) := by
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  have hgc : Continuous (mollify f δ) := (contDiff_mollify hfl δ).continuous
  obtain ⟨C, hC, h⟩ := exists_seminorm_sub_mollify_le n F
  have h1 : MemBMO (f - mollify f δ) :=
    ⟨fun c r _ _ ↦ (hf.integrableOn_cube c r).sub (hgc.integrableOn_cube c r),
      (h f hf δ hδ).trans_lt (ENNReal.mul_lt_top hC.lt_top
        ((oscModulus_le_seminorm _ _).trans_lt hf.seminorm_ne_top.lt_top))⟩
  simpa using MemBMO.sub hf h1

/-- **Mollifications of functions in `BMO` are uniformly continuous.** -/
theorem uniformContinuous_mollify (hf : MemBMO f) {δ : ℝ} (hδ : 0 < δ) :
    UniformContinuous (mollify f δ) := by
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  have h2δ : 0 < 2 * δ := by positivity
  obtain ⟨L, hL⟩ := ((contDiff_kernel (n := n) δ).of_le (by exact_mod_cast le_top)
    : ContDiff ℝ 1 (kernel n δ)).lipschitzWith_of_hasCompactSupport (hasCompactSupport_kernel δ)
      one_ne_zero
  set V := volume (cube (0 : EuclideanSpace ℝ (Fin n)) (2 * δ))
  set M : ℝ≥0∞ := V * seminorm f
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (volume_cube_ne_top _ _) hf.seminorm_ne_top
  -- the Lipschitz estimate for points at distance less than `δ`
  have key (x y : EuclideanSpace ℝ (Fin n)) (hxy : dist x y < δ) :
      edist (mollify f δ x) (mollify f δ y) ≤ L * M * edist x y := by
    set a := ⨍ t in cube x (2 * δ), f t
    have hfa : LocallyIntegrable fun t ↦ f t - a := hfl.sub (locallyIntegrable_const a)
    have e : mollify f δ x - mollify f δ y =
        ∫ t, (kernel n δ (x - t) - kernel n δ (y - t)) • (f t - a) := by
      rw [← sub_sub_sub_cancel_right _ _ a, mollify_sub_const hfl, mollify_sub_const hfl,
        ← integral_sub (integrable_kernel_smul hfa δ x) (integrable_kernel_smul hfa δ y)]
      simp only [sub_smul]
    have hm : AEMeasurable (fun t ↦ ‖f t - a‖ₑ) (volume.restrict (cube x (2 * δ))) :=
      hfa.aestronglyMeasurable.eNorm.restrict
    rw [eDist_eq_eNorm_sub, e]
    calc ‖∫ t, (kernel n δ (x - t) - kernel n δ (y - t)) • (f t - a)‖ₑ
        ≤ ∫⁻ t, ‖(kernel n δ (x - t) - kernel n δ (y - t)) • (f t - a)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ t, (cube x (2 * δ)).indicator (fun t ↦ L * edist x y * ‖f t - a‖ₑ) t := by
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : t ∈ cube x (2 * δ)
          · rw [indicator_of_mem ht, eNorm_smul]
            gcongr
            rw [← eDist_eq_eNorm_sub]
            refine (hL (x - t) (y - t)).trans_eq ?_
            rw [edist_sub_right]
          · have hxt : 2 * δ ≤ ‖x - t‖ := by
              by_contra hlt
              refine ht fun i ↦ ?_
              have h1 := (PiLp.norm_apply_le (x - t) i).trans_lt (not_le.1 hlt)
              rwa [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
            have hyt : δ ≤ ‖y - t‖ := by
              rw [← dist_eq_norm] at hxt ⊢
              have := dist_triangle x y t
              linarith
            rw [kernel_eq_zero hδ (by linarith), kernel_eq_zero hδ hyt, sub_zero, zero_smul,
              eNorm_zero]
            exact zero_le
      _ = L * edist x y * (V * meanOsc f (cube x (2 * δ))) := by
          rw [lintegral_indicator (measurableSet_cube _ _), lintegral_const_mul'' _ hm,
            lintegral_eq_volume_mul_meanOsc (volume_cube_pos x h2δ).ne' (volume_cube_ne_top _ _),
            volume_cube x h2δ.le, ← volume_cube 0 h2δ.le]
      _ ≤ L * edist x y * (V * seminorm f) := by
          gcongr
          exact meanOsc_le_seminormOn h2δ (subset_univ _)
      _ = L * M * edist x y := by ring
  have hLM : L * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hM
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  refine ⟨min δ (ε / ((L * M).toReal + 1)), lt_min hδ (by positivity), fun {x y} hxy ↦ ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hLM (edist_ne_top _ _))
    (key x y (hxy.trans_le (min_le_left _ _)))
  rw [ENNReal.toReal_mul, ← dist_edist, ← dist_edist] at h1
  have h2 := hxy.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith [dist_nonneg (x := x) (y := y)]

end BMO
