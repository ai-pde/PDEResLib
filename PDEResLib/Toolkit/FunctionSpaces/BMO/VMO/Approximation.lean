import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import PDEResLib.Toolkit.FunctionSpaces.BMO.VMO.Basic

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

omit [CompleteSpace F] in
/-- `|∫ φ g| ≤ K ∫_s |g|` if `|φ| ≤ K` and `φ` vanishes outside `s`. -/
theorem eNorm_integral_smul_le_of_forall_notMem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {u : α → F} {s : Set α}
    (hu : AEStronglyMeasurable u (μ.restrict s)) {K : ℝ≥0∞} (hK : ∀ t, ‖φ t‖ₑ ≤ K)
    (h0 : ∀ t ∉ s, φ t = 0) : ‖∫ t, φ t • u t ∂μ‖ₑ ≤ K * ∫⁻ t in s, ‖u t‖ₑ ∂μ := by
  rw [← lintegral_const_mul'' _ hu.eNorm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [h0 t ht, zero_smul]]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  rw [eNorm_smul]
  gcongr
  exact hK t

/-- `k_δ(x - t) = 0` if `t` is outside a cube which contains the ball of radius `δ` around `x`. -/
theorem kernel_sub_eq_zero {δ : ℝ} (hδ : 0 < δ) {x z t : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hx : x ∈ cube z r) (ht : t ∉ cube z (r + δ)) : kernel n δ (x - t) = 0 := by
  refine kernel_eq_zero hδ (not_lt.1 fun hlt ↦ ht fun i ↦ ?_)
  have h1 := ball_subset_cube x δ (mem_ball_iff_norm'.2 hlt) i
  linarith [abs_sub_le (t i) (x i) (z i), hx i]

/-- For `x` in the cube `Q(z, δ)`, `|f_δ(x) - a| ≤ sup k · ∫_{Q(z, 2δ)} |f - a|`. -/
theorem eNorm_mollify_sub_le (hf : LocallyIntegrable f) {δ : ℝ} (hδ : 0 < δ)
    {x z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cube z δ) (a : F) {K : ℝ≥0∞}
    (hK : ∀ y, ‖kernel n δ y‖ₑ ≤ K) :
    ‖mollify f δ x - a‖ₑ ≤ K * ∫⁻ t in cube z (2 * δ), ‖f t - a‖ₑ := by
  rw [mollify_sub_const hf]
  exact eNorm_integral_smul_le_of_forall_notMem
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).restrict (fun t ↦ hK _)
    fun t ht ↦ kernel_sub_eq_zero hδ hx (by rwa [← two_mul])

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
    change volume (cube z δ) = volume (cube 0 δ)
    rw [volume_cube z hδ.le, volume_cube 0 hδ.le]
  have hV0 : V ≠ 0 := (volume_cube_pos 0 hδ).ne'
  have hVt : V ≠ ⊤ := volume_cube_ne_top 0 δ
  have hsymm (x z : EuclideanSpace ℝ (Fin n)) : x ∈ cube z δ ↔ z ∈ cube x δ :=
    forall_congr' fun i ↦ by rw [abs_sub_comm]
  have hP : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ cube p.2 δ} := by
    have : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ cube p.2 δ} =
        ⋂ i, {p | |p.1 i - p.2 i| < δ} := by ext; simp [cube]
    rw [this]
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const).measurableSet
  set G := (cube c r).indicator H
  have hG : AEMeasurable G := hH.indicator (measurableSet_cube c r)
  refine (ENNReal.mul_le_mul_iff_right hV0 hVt).1 ?_
  calc V * ∫⁻ x in cube c r, H x = ∫⁻ x, ∫⁻ z, (cube z δ).indicator G x := by
        rw [← lintegral_indicator (measurableSet_cube c r), ← lintegral_const_mul'' _ hG]
        refine lintegral_congr fun x ↦ ?_
        rw [← hV x, mul_comm, ← setLIntegral_const, ← lintegral_indicator (measurableSet_cube x δ)]
        exact lintegral_congr fun z ↦ by by_cases hz : z ∈ cube x δ <;> simp [hz, hsymm x z]
    _ = ∫⁻ z, ∫⁻ x in cube z δ, G x := by
        have hGm : AEMeasurable (Function.uncurry fun x z ↦ (cube z δ).indicator G x)
            (volume.prod volume) :=
          (hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hP
        rw [lintegral_lintegral_swap hGm]
        exact lintegral_congr fun z ↦ lintegral_indicator (measurableSet_cube z δ) _
    _ ≤ ∫⁻ z, (cube c (r + δ)).indicator (fun _ ↦ B * V) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ cube c (r + δ)
        · rw [indicator_of_mem hz, ← hV z]
          exact (lintegral_mono (indicator_le_self _ _)).trans (h z)
        · rw [indicator_of_notMem hz]
          refine (setLIntegral_eq_zero (measurableSet_cube z δ) fun x hx ↦ ?_).le
          refine indicator_of_notMem (fun hxc ↦ hz fun i ↦ ?_) _
          calc |z i - c i| ≤ |z i - x i| + |x i - c i| := abs_sub_le _ _ _
            _ < δ + r := add_lt_add ((hsymm x z).1 hx i) (hxc i)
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
/-- On a cube `Q` of centre `z` and half-side `r ≤ δ`, and with `c = ⨍_{Q(z, 2δ)} f`,
`∫_Q |f - f_δ - (a - c)| ≤ ∫_Q |f - a| + A oscModulus f (2δ) |Q|` for every constant `a`. -/
theorem exists_lintegral_sub_mollify_sub_le : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    ∀ f : EuclideanSpace ℝ (Fin n) → F, MemBMO f → ∀ δ : ℝ, 0 < δ →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), r ≤ δ → ∀ a : F,
        ∫⁻ x in cube z r, ‖(f - mollify f δ) x - (a - ⨍ y in cube z (2 * δ), f y)‖ₑ ≤
          (∫⁻ x in cube z r, ‖f x - a‖ₑ) + A * oscModulus f (2 * δ) * volume (cube z r) := by
  obtain ⟨A, hA, hmoll⟩ := exists_eNorm_mollify_sub_average_le n F
  refine ⟨A, hA, fun f hf δ hδ z r hr a ↦ ?_⟩
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  have hm : AEMeasurable (fun x ↦ ‖f x - a‖ₑ) (volume.restrict (cube z r)) :=
    (hfl.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.restrict
  rw [← setLIntegral_const, ← lintegral_add_left' hm]
  refine setLIntegral_mono' (measurableSet_cube z r) fun x hx ↦ ?_
  rw [Pi.sub_apply, sub_sub_sub_comm]
  refine eNorm_sub_le.trans ?_
  gcongr
  exact (hmoll f hfl δ hδ z x (cube_mono z hr hx)).trans
    (by gcongr; exact meanOsc_le_oscModulus z (by positivity) le_rfl)

variable (n F) in
/-- **The distance to the mollification**: `‖f - f_δ‖_BMO ≤ C oscModulus f (2δ)`. -/
theorem exists_seminorm_sub_mollify_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ f : EuclideanSpace ℝ (Fin n) → F, MemBMO f → ∀ δ : ℝ, 0 < δ →
      seminorm (f - mollify f δ) ≤ C * oscModulus f (2 * δ) := by
  obtain ⟨A, hA, hdiff⟩ := exists_lintegral_sub_mollify_sub_le n F
  set N : ℝ≥0∞ := 2 ^ n
  have hN : N ≠ ⊤ := by finiteness
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  refine ⟨2 * ((A + N) * N) + 2 * (1 + A), by finiteness, fun f hf δ hδ ↦ ?_⟩
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  have hgc : Continuous (mollify f δ) := (contDiff_mollify hfl δ).continuous
  set w := oscModulus f (2 * δ)
  have h2δ : 0 < 2 * δ := by positivity
  have hdouble (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
      volume (cube z (2 * r)) = N * volume (cube z r) := by
    rw [volume_cube_mul z z zero_le_two hr.le, ENNReal.ofReal_ofNat]
  have hHm : AEMeasurable (fun x ↦ ‖(f - mollify f δ) x‖ₑ) :=
    (hfl.aestronglyMeasurable.sub hgc.aestronglyMeasurable).eNorm
  -- the average of `|f - f_δ|` over cubes of half-side `δ`
  have hsmall (z : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ x in cube z δ, ‖(f - mollify f δ) x‖ₑ ≤ (A + N) * w * volume (cube z δ) := by
    have h := hdiff f hf δ hδ z δ le_rfl (⨍ y in cube z (2 * δ), f y)
    simp only [sub_self, sub_zero] at h
    refine h.trans ?_
    calc _ ≤ N * volume (cube z δ) * w + A * w * volume (cube z δ) := by
          gcongr
          refine (lintegral_mono_set (cube_mono z (by linarith : δ ≤ 2 * δ))).trans ?_
          rw [lintegral_eq_volume_mul_meanOsc (volume_cube_pos z h2δ).ne'
            (volume_cube_ne_top _ _), hdouble z hδ]
          gcongr
          exact meanOsc_le_oscModulus z h2δ le_rfl
      _ = (A + N) * w * volume (cube z δ) := by ring
  refine seminormOn_le_of_forall fun c r hr _ ↦ ?_
  have hint : IntegrableOn (f - mollify f δ) (cube c r) :=
    (hf.integrableOn_cube c r).sub (hgc.integrableOn_cube c r)
  rcases le_total δ r with hδr | hrδ
  · -- large cubes
    refine (meanOsc_cube_le_of_lintegral_le hr hint 0 (A := (A + N) * N * w) ?_).trans ?_
    · simp only [sub_zero]
      calc ∫⁻ x in cube c r, ‖(f - mollify f δ) x‖ₑ
          ≤ (A + N) * w * volume (cube c (r + δ)) :=
            setLIntegral_cube_le_of_average hHm hδ hsmall c r
        _ ≤ (A + N) * w * volume (cube c (2 * r)) := by
            gcongr
            exact cube_mono c (by linarith)
        _ = (A + N) * N * w * volume (cube c r) := by rw [hdouble c hr]; ring
    · rw [← mul_assoc]
      exact mul_le_mul_left le_self_add w
  · -- small cubes
    refine (meanOsc_cube_le_of_lintegral_le hr hint ((⨍ y in cube c r, f y) -
      ⨍ y in cube c (2 * δ), f y) (A := (1 + A) * w) ?_).trans ?_
    · refine (hdiff f hf δ hδ c r hrδ _).trans ?_
      rw [lintegral_eq_volume_mul_meanOsc (volume_cube_pos c hr).ne' (volume_cube_ne_top c r)]
      calc _ ≤ volume (cube c r) * w + A * w * volume (cube c r) := by
            gcongr
            exact meanOsc_le_oscModulus c hr (by linarith)
        _ = (1 + A) * w * volume (cube c r) := by ring
    · rw [← mul_assoc]
      exact mul_le_mul_left le_add_self w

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
  have hM : L * (V * seminorm f) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (volume_cube_ne_top _ _) hf.seminorm_ne_top)
  -- the Lipschitz estimate for points at distance less than `δ`
  have key (x y : EuclideanSpace ℝ (Fin n)) (hxy : edist x y < ENNReal.ofReal δ) :
      edist (mollify f δ x) (mollify f δ y) ≤ L * (V * seminorm f) * edist x y := by
    set a := ⨍ t in cube x (2 * δ), f t
    have hfa : LocallyIntegrable fun t ↦ f t - a := hfl.sub (locallyIntegrable_const a)
    have e : mollify f δ x - mollify f δ y =
        ∫ t, (kernel n δ (x - t) - kernel n δ (y - t)) • (f t - a) := by
      rw [← sub_sub_sub_cancel_right _ _ a, mollify_sub_const hfl, mollify_sub_const hfl,
        ← integral_sub (integrable_kernel_smul hfa δ x) (integrable_kernel_smul hfa δ y)]
      simp only [sub_smul]
    have hy : y ∈ cube x δ := ball_subset_cube x δ (by
      rwa [Metric.mem_ball, dist_comm, ← edist_lt_ofReal])
    rw [eDist_eq_eNorm_sub, e]
    calc ‖∫ t, (kernel n δ (x - t) - kernel n δ (y - t)) • (f t - a)‖ₑ
        ≤ L * edist x y * ∫⁻ t in cube x (2 * δ), ‖f t - a‖ₑ := by
          refine eNorm_integral_smul_le_of_forall_notMem
            hfa.aestronglyMeasurable.restrict (fun t ↦ ?_) fun t ht ↦ ?_
          · rw [← eDist_eq_eNorm_sub]
            exact (hL (x - t) (y - t)).trans_eq (by rw [edist_sub_right])
          · rw [two_mul] at ht
            rw [kernel_sub_eq_zero hδ hy ht,
              kernel_sub_eq_zero hδ (fun i ↦ by simpa using hδ) ht, sub_zero]
      _ = L * edist x y * (V * meanOsc f (cube x (2 * δ))) := by
          rw [lintegral_eq_volume_mul_meanOsc (volume_cube_pos x h2δ).ne' (volume_cube_ne_top _ _),
            volume_cube x h2δ.le, ← volume_cube 0 h2δ.le]
      _ ≤ L * edist x y * (V * seminorm f) := by
          gcongr
          exact meanOsc_le_seminormOn h2δ (subset_univ _)
      _ = _ := by ring
  refine EMetric.uniformContinuous_iff.2 fun ε hε ↦ ⟨min (ENNReal.ofReal δ)
    (ε / (L * (V * seminorm f))), lt_min (ENNReal.ofReal_pos.2 hδ) (ENNReal.div_pos hε.ne' hM),
    fun {x y} hxy ↦ ?_⟩
  exact (key x y (hxy.trans_le (min_le_left _ _))).trans_lt
    (ENNReal.mul_lt_of_lt_div' (hxy.trans_le (min_le_right _ _)))

end BMO
