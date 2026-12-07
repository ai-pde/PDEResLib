import PDEResearchLib.ConvexIntegration.Transport.LpContinuity
import PDEResearchLib.ConvexIntegration.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Operators.DivergenceAlgebra
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The initial data of the convex-integration iteration

Equation (27) in the proof of Theorem 1.2 of Modena–Székelyhidi: given a smooth periodic
`ρb : [0,1] × 𝕋^d → ℝ` with time-independent spatial mean and a small `ε̃ > 0`, set

  `ρ₀(t) = φ₀(t) ρb(0) + φ(t) ρb(t) + φ₁(t) ρb(1)`,  `u₀ = 0`,  `R₀(t) = − antidiv (∂ₜ ρ₀(t))`,

where `φ₀ + φ + φ₁ = 1`, `φ₀ = 1` on `(-∞, ε̃]`, `φ₁ = 1` on `[1 − ε̃, ∞)`, and `φ = 1` on
`[2ε̃, 1 − 2ε̃]`. Then `(ρ₀, u₀, R₀)` is a classical solution of the continuity-defect equation
(`initial_isClassicalDefectSolution`), `R₀(t) = 0` for `t < ε̃` and `t > 1 − ε̃`
(`initialDefect_eq_zero_left/right`), `ρ₀(0) = ρb(0)`, `ρ₀(1) = ρb(1)`, and
`‖ρ₀(t) − ρb(t)‖_{L^p}` is small for all `t ∈ [0, 1]` once `ε̃` is small (estimate (31),
`exists_initial_eLpNorm_sub_le`).

The time cutoffs are built from Mathlib's `Real.smoothTransition`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

/-! ### Smooth time cutoffs -/

section cutoffs

/-- `leftCutoff ε t = 1` for `t ≤ ε`, `= 0` for `t ≥ 2ε`, smooth, with values in `[0, 1]`. -/
noncomputable def leftCutoff (ε t : ℝ) : ℝ := Real.smoothTransition ((2 * ε - t) / ε)

/-- `rightCutoff ε t = 1` for `t ≥ 1 - ε`, `= 0` for `t ≤ 1 - 2ε`, smooth, with values in `[0, 1]`. -/
noncomputable def rightCutoff (ε t : ℝ) : ℝ := Real.smoothTransition ((t - (1 - 2 * ε)) / ε)

variable {ε : ℝ}

/-- `leftCutoff ε` is smooth. -/
theorem contDiff_leftCutoff : ContDiff ℝ ∞ (leftCutoff ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

/-- `rightCutoff ε` is smooth. -/
theorem contDiff_rightCutoff : ContDiff ℝ ∞ (rightCutoff ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

/-- `leftCutoff ε t` is nonnegative. -/
theorem leftCutoff_nonneg (t : ℝ) : 0 ≤ leftCutoff ε t := Real.smoothTransition.nonneg _
/-- `leftCutoff ε t` is bounded above by `1`. -/
theorem leftCutoff_le_one (t : ℝ) : leftCutoff ε t ≤ 1 := Real.smoothTransition.le_one _
/-- `rightCutoff ε t` is nonnegative. -/
theorem rightCutoff_nonneg (t : ℝ) : 0 ≤ rightCutoff ε t := Real.smoothTransition.nonneg _
/-- `rightCutoff ε t` is bounded above by `1`. -/
theorem rightCutoff_le_one (t : ℝ) : rightCutoff ε t ≤ 1 := Real.smoothTransition.le_one _

/-- The absolute value of `leftCutoff ε t` is bounded above by `1`. -/
theorem abs_leftCutoff_le_one (t : ℝ) : |leftCutoff ε t| ≤ 1 :=
  abs_le.2 ⟨by linarith [leftCutoff_nonneg (ε := ε) t], leftCutoff_le_one t⟩

/-- The absolute value of `rightCutoff ε t` is bounded above by `1`. -/
theorem abs_rightCutoff_le_one (t : ℝ) : |rightCutoff ε t| ≤ 1 :=
  abs_le.2 ⟨by linarith [rightCutoff_nonneg (ε := ε) t], rightCutoff_le_one t⟩

/-- If `0 < ε` and `t ≤ ε`, then `leftCutoff ε t` equals one. -/
theorem leftCutoff_eq_one (hε : 0 < ε) {t : ℝ} (ht : t ≤ ε) : leftCutoff ε t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith))

/-- If `0 < ε` and `2 * ε ≤ t`, then `leftCutoff ε t` vanishes. -/
theorem leftCutoff_eq_zero (hε : 0 < ε) {t : ℝ} (ht : 2 * ε ≤ t) : leftCutoff ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- If `0 < ε` and `1 - ε ≤ t`, then `rightCutoff ε t` equals one. -/
theorem rightCutoff_eq_one (hε : 0 < ε) {t : ℝ} (ht : 1 - ε ≤ t) : rightCutoff ε t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith))

/-- If `0 < ε` and `t ≤ 1 - 2 * ε`, then `rightCutoff ε t` vanishes. -/
theorem rightCutoff_eq_zero (hε : 0 < ε) {t : ℝ} (ht : t ≤ 1 - 2 * ε) : rightCutoff ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

end cutoffs

/-! ### The initial density -/

section density

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ρ₀(t) = φ₀(t) ρb(0) + (1 − φ₀(t) − φ₁(t)) ρb(t) + φ₁(t) ρb(1)`. -/
noncomputable def initialDensity (ε : ℝ) (ρb : ℝ → (ι → ℝ) → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  leftCutoff ε t * ρb 0 x + (1 - leftCutoff ε t - rightCutoff ε t) * ρb t x
    + rightCutoff ε t * ρb 1 x

variable {ε : ℝ} {ρb : ℝ → (ι → ℝ) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- `initialDensity ε ρb t x - ρb t x` equals `leftCutoff ε t * (ρb 0 x - ρb t x) + rightCutoff ε
t * (ρb 1 x - ρb t x)`. -/
theorem initialDensity_sub (t : ℝ) (x : ι → ℝ) :
    initialDensity ε ρb t x - ρb t x
      = leftCutoff ε t * (ρb 0 x - ρb t x) + rightCutoff ε t * (ρb 1 x - ρb t x) := by
  unfold initialDensity; ring

omit [DecidableEq ι] in
/-- If `ρb` is smooth and periodic, then `initialDensity ε ρb` is smooth and periodic. -/
theorem isSmoothPeriodic_initialDensity (hρb : IsSmoothPeriodic ρb) :
    IsSmoothPeriodic (initialDensity ε ρb) := by
  have h0 : IsSmoothPeriodic fun (_ : ℝ) x => ρb 0 x :=
    IsSmoothPeriodic.ofSpace (hρb.contDiff_slice 0) (hρb.periodic 0)
  have h1 : IsSmoothPeriodic fun (_ : ℝ) x => ρb 1 x :=
    IsSmoothPeriodic.ofSpace (hρb.contDiff_slice 1) (hρb.periodic 1)
  have hl : IsSmoothPeriodic fun t (_ : ι → ℝ) => leftCutoff ε t :=
    IsSmoothPeriodic.ofTime contDiff_leftCutoff
  have hr : IsSmoothPeriodic fun t (_ : ι → ℝ) => rightCutoff ε t :=
    IsSmoothPeriodic.ofTime contDiff_rightCutoff
  have hm : IsSmoothPeriodic fun t (_ : ι → ℝ) => 1 - leftCutoff ε t - rightCutoff ε t :=
    IsSmoothPeriodic.ofTime ((contDiff_const.sub contDiff_leftCutoff).sub contDiff_rightCutoff)
  exact ((hl.mul h0).add (hm.mul hρb)).add (hr.mul h1)

omit [Fintype ι] [DecidableEq ι] in
/-- Assume `0 < ε`, `ε ≤ 1 / 3`, and `t ≤ ε`. Then `initialDensity ε ρb t` equals `ρb 0`. -/
theorem initialDensity_eq_left (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {t : ℝ} (ht : t ≤ ε) :
    initialDensity ε ρb t = ρb 0 := by
  funext x
  simp only [initialDensity, leftCutoff_eq_one hε ht, rightCutoff_eq_zero hε (by linarith)]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Assume `0 < ε`, `ε ≤ 1 / 3`, and `1 - ε ≤ t`. Then `initialDensity ε ρb t` equals `ρb 1`. -/
theorem initialDensity_eq_right (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {t : ℝ} (ht : 1 - ε ≤ t) :
    initialDensity ε ρb t = ρb 1 := by
  funext x
  simp only [initialDensity, rightCutoff_eq_one hε ht, leftCutoff_eq_zero hε (by linarith)]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- If `0 < ε` and `ε ≤ 1 / 3`, then `initialDensity ε ρb 0` equals `ρb 0`. -/
theorem initialDensity_zero (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) : initialDensity ε ρb 0 = ρb 0 :=
  initialDensity_eq_left hε hε3 hε.le

omit [Fintype ι] [DecidableEq ι] in
/-- If `0 < ε` and `ε ≤ 1 / 3`, then `initialDensity ε ρb 1` equals `ρb 1`. -/
theorem initialDensity_one (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) : initialDensity ε ρb 1 = ρb 1 :=
  initialDensity_eq_right hε hε3 (by linarith)

omit [DecidableEq ι] in
/-- The spatial mean of `ρ₀(t)` is the (constant) spatial mean of `ρb`. -/
theorem integral_initialDensity (hρb : IsSmoothPeriodic ρb)
    (hmean : ∀ t, ∫ x, ρb t x ∂(vol ι) = ∫ x, ρb 0 x ∂(vol ι)) (t : ℝ) :
    ∫ x, initialDensity ε ρb t x ∂(vol ι) = ∫ x, ρb 0 x ∂(vol ι) := by
  have hi : ∀ s, Integrable (ρb s) (vol ι) := fun s =>
    integrable_vol_of_continuous (hρb.continuous_slice s)
  unfold initialDensity
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    hmean t, hmean 1]
  · ring
  · exact (hi 0).const_mul _
  · exact (hi t).const_mul _
  · exact ((hi 0).const_mul _).add ((hi t).const_mul _)
  · exact (hi 1).const_mul _

omit [Fintype ι] [DecidableEq ι] in
/-- `∂ₜ ρ₀(t) = 0` for `t < ε̃`. -/
theorem dt_initialDensity_eq_zero_left (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {t : ℝ} (ht : t < ε) :
    dt (initialDensity ε ρb) t = 0 := by
  funext x
  have hev : (fun s => initialDensity ε ρb s x) =ᶠ[𝓝 t] fun _ => ρb 0 x := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [initialDensity_eq_left hε hε3 hs.le]
  simp only [dt, Pi.zero_apply]
  rw [hev.deriv_eq, deriv_const]

omit [Fintype ι] [DecidableEq ι] in
/-- `∂ₜ ρ₀(t) = 0` for `t > 1 − ε̃`. -/
theorem dt_initialDensity_eq_zero_right (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {t : ℝ}
    (ht : 1 - ε < t) : dt (initialDensity ε ρb) t = 0 := by
  funext x
  have hev : (fun s => initialDensity ε ρb s x) =ᶠ[𝓝 t] fun _ => ρb 1 x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [initialDensity_eq_right hε hε3 hs.le]
  simp only [dt, Pi.zero_apply]
  rw [hev.deriv_eq, deriv_const]

omit [DecidableEq ι] in
/-- Estimate (31): `‖ρ₀(t) − ρb(t)‖_{L^p} ≤ r` on `[0, 1]`, once `ε̃` is small enough that
`‖ρb(t) − ρb(0)‖_{L^p} ≤ r` for `|t| < 2ε̃` and `‖ρb(t) − ρb(1)‖_{L^p} ≤ r` for `|t − 1| < 2ε̃`. -/
theorem eLpNorm_initialDensity_sub_le (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (p : ℝ≥0∞) {r : ℝ}
    (h0 : ∀ t, |t - 0| ≤ 2 * ε → eLpNorm (fun x => ρb t x - ρb 0 x) p (vol ι) ≤ ENNReal.ofReal r)
    (h1 : ∀ t, |t - 1| ≤ 2 * ε → eLpNorm (fun x => ρb t x - ρb 1 x) p (vol ι) ≤ ENNReal.ofReal r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun x => initialDensity ε ρb t x - ρb t x) p (vol ι) ≤ ENNReal.ofReal r := by
  simp_rw [initialDensity_sub]
  have hc : ∀ (c : ℝ) (g : (ι → ℝ) → ℝ), |c| ≤ 1 →
      eLpNorm (fun x => c * g x) p (vol ι) ≤ eLpNorm g p (vol ι) := fun c g hc => by
    rw [show (fun x => c * g x) = c • g from rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |c| * eLpNorm g p (vol ι)
        ≤ 1 * eLpNorm g p (vol ι) := by
          gcongr; exact ENNReal.ofReal_le_one.2 hc
      _ = _ := one_mul _
  rcases le_or_gt t (2 * ε) with h2 | h2
  · -- near `t = 0`: `φ₁ = 0`
    have hr0 : rightCutoff ε t = 0 := rightCutoff_eq_zero hε (by linarith)
    simp only [hr0, zero_mul, add_zero]
    refine (hc _ _ (abs_leftCutoff_le_one t)).trans ?_
    have e := eLpNorm_sub_comm (μ := vol ι) (p := p) (fun x => ρb t x) (fun x => ρb 0 x)
    exact e.symm.trans_le (h0 t (by rw [sub_zero, abs_of_nonneg ht.1]; exact h2))
  rcases le_or_gt (1 - 2 * ε) t with h3 | h3
  · -- near `t = 1`: `φ₀ = 0`
    have hl0 : leftCutoff ε t = 0 := leftCutoff_eq_zero hε (by linarith)
    simp only [hl0, zero_mul, zero_add]
    refine (hc _ _ (abs_rightCutoff_le_one t)).trans ?_
    have e := eLpNorm_sub_comm (μ := vol ι) (p := p) (fun x => ρb t x) (fun x => ρb 1 x)
    exact e.symm.trans_le
      (h1 t (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith))
  · -- in the middle: `ρ₀ = ρb`
    have hl0 : leftCutoff ε t = 0 := leftCutoff_eq_zero hε h2.le
    have hr0 : rightCutoff ε t = 0 := rightCutoff_eq_zero hε h3.le
    simp [hl0, hr0]

end density

/-! ### The defect field of smooth data

For smooth periodic `(ρ₀, u₀)` set `R₀(t) := −antidiv (∂ₜρ₀(t) + div(ρ₀(t) u₀(t)))`. When the
residual `∂ₜρ₀ + div(ρ₀ u₀)` has zero spatial mean and `div u₀ = 0`, `(ρ₀, u₀, R₀)` solves the
continuity-defect equation (`isClassicalDefectSolution_residualDefect`), and `R₀(t) = 0` exactly
where `(ρ₀, u₀)` solves the continuity equation (`residual_eq_zero_iff`). The 2018 paper uses
this with `u₀ = 0` (`initialDefect`); the 2019 paper with general divergence-free `u₀`. -/

section residual

variable {d : ℕ}

/-- The residual `∂ₜρ₀ + div (ρ₀ u₀)` of the continuity equation. -/
noncomputable def residual (ρ₀ : ℝ → (Fin d → ℝ) → ℝ) (u₀ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  dt ρ₀ t x + div (fun y => ρ₀ t y • u₀ t y) x

/-- `R₀(t) = −antidiv (∂ₜρ₀(t) + div (ρ₀(t) u₀(t)))`. -/
noncomputable def residualDefect (ρ₀ : ℝ → (Fin d → ℝ) → ℝ)
    (u₀ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  -antidiv (residual ρ₀ u₀ t) x

variable {ρ₀ : ℝ → (Fin d → ℝ) → ℝ} {u₀ : ℝ → (Fin d → ℝ) → Fin d → ℝ}

/-- For `u₀ = 0` the residual is `∂ₜρ₀`. -/
theorem residual_zero_field (ρ₀ : ℝ → (Fin d → ℝ) → ℝ) :
    residual ρ₀ (fun _ _ => 0) = dt ρ₀ := by
  funext t x
  have hz : (fun y => ρ₀ t y • (0 : Fin d → ℝ)) = fun _ => 0 := by funext y; simp
  simp only [residual, hz, div_zero_fun, add_zero]

/-- If `ρ₀` is smooth and periodic and `u₀` is smooth and periodic, then `residual ρ₀ u₀` is
smooth and periodic. -/
theorem isSmoothPeriodic_residual (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀) :
    IsSmoothPeriodic (residual ρ₀ u₀) :=
  hρ.dt.add (hρ.smul hu).div

/-- If `ρ₀` is smooth and periodic and `u₀` is smooth and periodic, then `residualDefect ρ₀ u₀` is
smooth and periodic. -/
theorem isSmoothPeriodic_residualDefect (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀) :
    IsSmoothPeriodic (residualDefect ρ₀ u₀) where
  contDiff := (contDiff_antidiv_param (isSmoothPeriodic_residual hρ hu).contDiff).neg
  periodic t :=
    (((isSmoothPeriodic_residual hρ hu).periodic t).antidiv
      ((isSmoothPeriodic_residual hρ hu).continuous_slice t)).neg'

/-- Where the residual vanishes, so does the defect. -/
theorem residualDefect_eq_zero {t : ℝ} (h : residual ρ₀ u₀ t = 0) :
    residualDefect ρ₀ u₀ t = 0 := by
  funext x
  simp only [residualDefect, h, antidiv_zero, Pi.zero_apply, neg_zero]

/-- `∫ ∂ₜρ₀(t) = 0` when the spatial mean of `ρ₀` is time-independent. -/
theorem integral_dt_eq_zero (hρ : IsSmoothPeriodic ρ₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin d)) = ∫ x, ρ₀ 0 x ∂(vol (Fin d))) (t : ℝ) :
    ∫ x, dt ρ₀ t x ∂(vol (Fin d)) = 0 := by
  have h := (hρ.hasDerivAt_integral t).deriv
  have hc : (fun τ => ∫ y, ρ₀ τ y ∂(vol (Fin d))) = fun _ => ∫ y, ρ₀ 0 y ∂(vol (Fin d)) :=
    funext fun τ => hmean τ
  rw [hc, deriv_const] at h
  exact h.symm

/-- `(ρ₀, u₀, R₀)` solves the continuity-defect equation when the residual has zero mean and
`div u₀ = 0`. -/
theorem isClassicalDefectSolution_residualDefect (hρ : IsSmoothPeriodic ρ₀)
    (hu : IsSmoothPeriodic u₀) (h0 : ∀ t, ∫ x, residual ρ₀ u₀ t x ∂(vol (Fin d)) = 0)
    (hdiv : ∀ t x, div (u₀ t) x = 0) :
    IsClassicalDefectSolution ρ₀ u₀ (residualDefect ρ₀ u₀) where
  ρ_smooth := hρ
  u_smooth := hu
  R_smooth := isSmoothPeriodic_residualDefect hρ hu
  eq t x := by
    have hres := isSmoothPeriodic_residual hρ hu
    have hd := div_antidiv_of_integral_eq_zero (hres.periodic t)
      ((hres.contDiff_slice t).of_le (by simp)) (h0 t)
    show _ = -div (-antidiv (residual ρ₀ u₀ t)) x
    rw [div_neg', Pi.neg_apply, neg_neg, hd]
    rfl
  divFree := hdiv

/-- `R₀(t) = 0` iff `∂ₜρ₀(t) + div(ρ₀(t) u₀(t)) = 0`. -/
theorem residual_eq_zero_iff (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
    (h0 : ∀ t, ∫ x, residual ρ₀ u₀ t x ∂(vol (Fin d)) = 0)
    (hdiv : ∀ t x, div (u₀ t) x = 0) (t : ℝ) :
    residual ρ₀ u₀ t = 0 ↔ residualDefect ρ₀ u₀ t = 0 := by
  refine ⟨residualDefect_eq_zero, fun h => ?_⟩
  funext x
  have e := (isClassicalDefectSolution_residualDefect hρ hu h0 hdiv).eq t x
  have h00 : div (0 : (Fin d → ℝ) → Fin d → ℝ) x = 0 := div_zero_fun x
  rw [h, h00, neg_zero] at e
  exact e

end residual

section residualMean

variable {n : ℕ} {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- The residual has zero spatial mean when the mean of `ρ₀` is time-independent. -/
theorem integral_residual (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1)))) (t : ℝ) :
    ∫ x, residual ρ₀ u₀ t x ∂(vol (Fin (n + 1))) = 0 := by
  have hF1 : ContDiff ℝ 1 fun y => ρ₀ t y • u₀ t y :=
    ((hρ.contDiff_slice t).smul (hu.contDiff_slice t)).of_le (by simp)
  have hFp : IsPeriodic fun y => ρ₀ t y • u₀ t y := fun m x => by
    simp only [hρ.periodic t m x, hu.periodic t m x]
  unfold residual
  rw [integral_add (integrable_vol_of_continuous (hρ.dt.continuous_slice t))
    (integrable_vol_of_continuous (continuous_div hF1)), integral_dt_eq_zero hρ hmean t,
    integral_div_eq_zero hF1 hFp, add_zero]

/-- `(ρ₀, u₀, R₀)` solves the continuity-defect equation when the mean of `ρ₀` is
time-independent and `div u₀ = 0`. -/
theorem isClassicalDefectSolution_residualDefect_of_mean (hρ : IsSmoothPeriodic ρ₀)
    (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
    (hdiv : ∀ t x, div (u₀ t) x = 0) :
    IsClassicalDefectSolution ρ₀ u₀ (residualDefect ρ₀ u₀) :=
  isClassicalDefectSolution_residualDefect hρ hu (integral_residual hρ hu hmean) hdiv

end residualMean

/-! ### The initial defect field of the 2018 scheme (`u₀ = 0`) -/

section defect

variable {d : ℕ} {ε : ℝ} {ρb : ℝ → (Fin d → ℝ) → ℝ}

/-- `R₀(t) = − antidiv (∂ₜ ρ₀(t))`. -/
noncomputable def initialDefect (ε : ℝ) (ρb : ℝ → (Fin d → ℝ) → ℝ) :
    ℝ → (Fin d → ℝ) → Fin d → ℝ :=
  residualDefect (initialDensity ε ρb) fun _ _ => 0

/-- If `ρb` is smooth and periodic, then `initialDefect ε ρb` is smooth and periodic. -/
theorem isSmoothPeriodic_initialDefect (hρb : IsSmoothPeriodic ρb) :
    IsSmoothPeriodic (initialDefect ε ρb) :=
  isSmoothPeriodic_residualDefect (isSmoothPeriodic_initialDensity hρb) (IsSmoothPeriodic.const 0)

/-- Assume `0 < ε`, `ε ≤ 1 / 3`, and `t < ε`. Then `initialDefect ε ρb t` vanishes. -/
theorem initialDefect_eq_zero_left (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {t : ℝ} (ht : t < ε) :
    initialDefect ε ρb t = 0 :=
  residualDefect_eq_zero (by rw [residual_zero_field]; exact dt_initialDensity_eq_zero_left hε hε3 ht)

/-- Assume `0 < ε`, `ε ≤ 1 / 3`, and `1 - ε < t`. Then `initialDefect ε ρb t` vanishes. -/
theorem initialDefect_eq_zero_right (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) {t : ℝ}
    (ht : 1 - ε < t) : initialDefect ε ρb t = 0 :=
  residualDefect_eq_zero
    (by rw [residual_zero_field]; exact dt_initialDensity_eq_zero_right hε hε3 ht)

/-- `(ρ₀, 0, R₀)` solves the continuity-defect equation. -/
theorem initial_isClassicalDefectSolution (hρb : IsSmoothPeriodic ρb)
    (hmean : ∀ t, ∫ x, ρb t x ∂(vol (Fin d)) = ∫ x, ρb 0 x ∂(vol (Fin d))) :
    IsClassicalDefectSolution (initialDensity ε ρb) (fun _ _ => 0) (initialDefect ε ρb) := by
  have hρ₀ := isSmoothPeriodic_initialDensity (ε := ε) hρb
  refine isClassicalDefectSolution_residualDefect hρ₀ (IsSmoothPeriodic.const 0) (fun t => ?_)
    fun _ x => div_zero_fun x
  rw [residual_zero_field]
  exact integral_dt_eq_zero hρ₀ (fun τ => (integral_initialDensity hρb hmean τ).trans
    (integral_initialDensity hρb hmean 0).symm) t

end defect

/-! ### Choice of `ε̃` -/

section choice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρb : ℝ → (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
/-- For every `r > 0` there is `ε̃ ∈ (0, 1/4]` such that `‖ρ₀(t) − ρb(t)‖_{L^p} ≤ r` on `[0,1]`. -/
theorem exists_initial_eLpNorm_sub_le (hρb : IsSmoothPeriodic ρb) (p : ℝ≥0∞) {r : ℝ}
    (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (fun x => initialDensity ε ρb t x - ρb t x) p (vol ι) ≤ ENNReal.ofReal r := by
  obtain ⟨δ₀, hδ₀, h0⟩ := hρb.exists_forall_eLpNorm_sub_le 0 hr p
  obtain ⟨δ₁, hδ₁, h1⟩ := hρb.exists_forall_eLpNorm_sub_le 1 hr p
  refine ⟨min (1 / 4) (min δ₀ δ₁ / 4), by positivity, min_le_left _ _, fun t ht => ?_⟩
  have hε : 0 < min (1 / 4) (min δ₀ δ₁ / 4) := by positivity
  refine eLpNorm_initialDensity_sub_le hε (min_le_left _ _) p (fun s hs => h0 s ?_)
    (fun s hs => h1 s ?_) ht
  · calc |s - 0| ≤ 2 * min (1 / 4) (min δ₀ δ₁ / 4) := hs
      _ ≤ 2 * (min δ₀ δ₁ / 4) := by gcongr; exact min_le_right _ _
      _ < δ₀ := by linarith [min_le_left δ₀ δ₁]
  · calc |s - 1| ≤ 2 * min (1 / 4) (min δ₀ δ₁ / 4) := hs
      _ ≤ 2 * (min δ₀ δ₁ / 4) := by gcongr; exact min_le_right _ _
      _ < δ₁ := by linarith [min_le_right δ₀ δ₁]

end choice

end ConvexIntegration
