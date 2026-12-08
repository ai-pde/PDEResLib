import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Ingredients of the compact radial embedding

The compactness of `W^{1,2}_{rad}(ℝⁿ) ↪ L^q(ℝⁿ)`, `2 < q < 2*`, for radial functions rests on a
pointwise decay estimate for radial functions, a uniform tail estimate, and the
Rellich–Kondrachov theorem into `L^q` on balls. This file provides the first two, which are
pieces of one-dimensional real analysis and measure theory; the third is
`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_ball_of_lt`
(`Sobolev/Compactness/ConvexLq.lean`), for every bounded convex set and every `q < p*`.

## Main results

* `PDEResLib.lintegral_tail_le_of_decay`: **tail estimate from pointwise decay**. If
  `|u x| ≤ K ρ(x)^{-β}` where `ρ x ≥ R` (for a measurable "radius" `ρ`), then
  `∫_{ρ ≥ R} |u|^q ≤ (K R^{-β})^{q-2} ∫ |u|²` for `q ≥ 2`.
* `PDEResLib.sq_le_two_mul_integral_abs_mul_abs_deriv`: the one-dimensional inequality
  `U(r)² ≤ 2 ∫_r^∞ |U| |U'|` for a `C¹` profile `U` with compact support.
* `PDEResLib.sq_le_two_mul_inv_pow_mul_integral`: its weighted form
  `U(r)² ≤ 2 r^{1-d} ∫_r^∞ |U(s)| |U'(s)| s^{d-1} ds` for `r > 0`, which gives the decay
  `|u(x)| ≤ C |x|^{-(d-1)/2} ‖u‖₂^{1/2} ‖∇u‖₂^{1/2}` of radial functions in polar coordinates.
-/

open MeasureTheory ENNReal Filter Topology Set

namespace PDEResLib

/-! ### The tail estimate from pointwise decay -/

/-- **Tail estimate from pointwise decay.** If `|u x| ≤ K ρ(x)^{-β}` whenever `ρ x ≥ R` (`K ≥ 0`,
`R > 0`, `β ≥ 0`) and `q ≥ 2`, then `∫_{ρ ≥ R} |u|^q ≤ (K R^{-β})^{q-2} ∫ |u|²`. -/
theorem lintegral_tail_le_of_decay {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u ρ : α → ℝ} (hρ : Measurable ρ) {K R β q : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hβ : 0 ≤ β)
    (hq : 2 ≤ q) (hdecay : ∀ x, R ≤ ρ x → |u x| ≤ K * ρ x ^ (-β)) :
    ∫⁻ x in {x | R ≤ ρ x}, ‖u x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hs : MeasurableSet {x | R ≤ ρ x} := measurableSet_le measurable_const hρ
  have hpt : ∀ x, R ≤ ρ x →
      ‖u x‖ₑ ^ q ≤ ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ‖u x‖ₑ ^ (2 : ℝ) := by
    intro x hx
    have h1 : ρ x ^ (-β) ≤ R ^ (-β) := Real.rpow_le_rpow_of_nonpos hR hx (by linarith)
    have h2 : |u x| ≤ K * R ^ (-β) :=
      (hdecay x hx).trans (mul_le_mul_of_nonneg_left h1 hK)
    have h3 : ‖u x‖ₑ ≤ ENNReal.ofReal (K * R ^ (-β)) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal h2
    calc ‖u x‖ₑ ^ q = ‖u x‖ₑ ^ ((q - 2) + 2) := by ring_nf
      _ = ‖u x‖ₑ ^ (q - 2) * ‖u x‖ₑ ^ (2 : ℝ) :=
          ENNReal.rpow_add_of_nonneg (x := ‖u x‖ₑ) (q - 2) 2 (by linarith) (by norm_num)
      _ ≤ ENNReal.ofReal (K * R ^ (-β)) ^ (q - 2) * ‖u x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow h3 (by linarith)) le_rfl
      _ = ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ‖u x‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
  calc ∫⁻ x in {x | R ≤ ρ x}, ‖u x‖ₑ ^ q ∂μ
      ≤ ∫⁻ x in {x | R ≤ ρ x}, ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ‖u x‖ₑ ^ (2 : ℝ) ∂μ :=
        setLIntegral_mono' hs hpt
    _ = ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ∫⁻ x in {x | R ≤ ρ x}, ‖u x‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ :=
        mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

/-! ### The one-dimensional decay inequality -/

/-- **One-dimensional decay inequality** for a `C¹` profile with compact support:
`U(r)² ≤ 2 ∫_r^∞ |U(s)| |U'(s)| ds`. -/
theorem sq_le_two_mul_integral_abs_mul_abs_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (hUc : HasCompactSupport U) (r : ℝ) :
    U r ^ 2 ≤ 2 * ∫ s in Ioi r, |U s| * |deriv U s| := by
  obtain ⟨R₀, hR₀⟩ := hUc.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ r + 1 with hRdef
  have hrR : r ≤ R := by
    have := le_max_right R₀ r
    linarith
  have hUR : U R = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have h1 := le_max_left R₀ r
    have h3 : |R| ≥ R := le_abs_self R
    linarith
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hderiv : ∀ s, HasDerivAt (fun s => U s ^ 2) (2 * U s * deriv U s) s := by
    intro s
    have h := (hUd s).hasDerivAt.pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h
  have hcont : Continuous fun s => 2 * U s * deriv U s :=
    (continuous_const.mul hU.continuous).mul (hU.continuous_deriv le_rfl)
  have hcs : HasCompactSupport fun s => 2 * U s * deriv U s :=
    (hUc.mul_left).mul_right
  have hint : Integrable fun s => 2 * U s * deriv U s := hcont.integrable_of_hasCompactSupport hcs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := R)
    (fun s _ => hderiv s) hint.intervalIntegrable
  rw [hUR] at hftc
  have h1 : U r ^ 2 = -∫ s in r..R, 2 * U s * deriv U s := by
    rw [hftc]
    ring
  have hcont' : Continuous fun s => |U s| * |deriv U s| :=
    (hU.continuous.abs).mul (hU.continuous_deriv le_rfl).abs
  have hcs' : HasCompactSupport fun s => |U s| * |deriv U s| := by
    have : (fun s => |U s| * |deriv U s|) = fun s => |U s * deriv U s| := by
      funext s; rw [abs_mul]
    rw [this]
    exact (hUc.mul_right).abs
  have hint' : Integrable fun s => |U s| * |deriv U s| :=
    hcont'.integrable_of_hasCompactSupport hcs'
  calc U r ^ 2 = -∫ s in r..R, 2 * U s * deriv U s := h1
    _ ≤ |∫ s in r..R, 2 * U s * deriv U s| := neg_le_abs _
    _ = ‖∫ s in r..R, 2 * U s * deriv U s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in r..R, ‖2 * U s * deriv U s‖ := intervalIntegral.norm_integral_le_integral_norm hrR
    _ = ∫ s in r..R, 2 * (|U s| * |deriv U s|) := by
        congr 1
        funext s
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        ring
    _ = 2 * ∫ s in Ioc r R, |U s| * |deriv U s| := by
        rw [intervalIntegral.integral_of_le hrR, integral_const_mul]
    _ ≤ 2 * ∫ s in Ioi r, |U s| * |deriv U s| := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact setIntegral_mono_set hint'.integrableOn
          (ae_of_all _ fun s => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (ae_of_all _ fun s hs => hs.1)

/-- **One-dimensional decay inequality, weighted form**: for a `C¹` profile `U` with compact
support, `r > 0` and `d : ℕ`, `U(r)² ≤ 2 r^{1-d} ∫_r^∞ |U(s)| |U'(s)| s^{d-1} ds`. -/
theorem sq_le_two_mul_inv_pow_mul_integral {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (hUc : HasCompactSupport U) {r : ℝ} (hr : 0 < r) (d : ℕ) :
    U r ^ 2 ≤ 2 * (r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1) := by
  have h1 := sq_le_two_mul_integral_abs_mul_abs_deriv hU hUc r
  have hrp : 0 < r ^ (d - 1) := pow_pos hr _
  have hcont0 : Continuous fun s => |U s| * |deriv U s| :=
    (hU.continuous.abs).mul (hU.continuous_deriv le_rfl).abs
  have hcs0 : HasCompactSupport fun s => |U s| * |deriv U s| := by
    have : (fun s => |U s| * |deriv U s|) = fun s => |U s * deriv U s| := by
      funext s; rw [abs_mul]
    rw [this]
    exact (hUc.mul_right).abs
  have hint0 : Integrable fun s => |U s| * |deriv U s| :=
    hcont0.integrable_of_hasCompactSupport hcs0
  have hint : Integrable fun s => |U s| * |deriv U s| * s ^ (d - 1) :=
    (hcont0.mul (continuous_pow _)).integrable_of_hasCompactSupport hcs0.mul_right
  have h2 : ∫ s in Ioi r, |U s| * |deriv U s| ≤
      (r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint0.integrableOn (hint.const_mul _).integrableOn
      measurableSet_Ioi fun s hs => ?_
    have hpow : r ^ (d - 1) ≤ s ^ (d - 1) := pow_le_pow_left₀ hr.le (le_of_lt hs) _
    have hnn : 0 ≤ |U s| * |deriv U s| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |U s| * |deriv U s| = |U s| * |deriv U s| * (r ^ (d - 1) * (r ^ (d - 1))⁻¹) := by
          rw [mul_inv_cancel₀ hrp.ne', mul_one]
      _ ≤ |U s| * |deriv U s| * (s ^ (d - 1) * (r ^ (d - 1))⁻¹) := by gcongr
      _ = (r ^ (d - 1))⁻¹ * (|U s| * |deriv U s| * s ^ (d - 1)) := by ring
  calc U r ^ 2 ≤ 2 * ∫ s in Ioi r, |U s| * |deriv U s| := h1
    _ ≤ 2 * ((r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1)) := by gcongr
    _ = 2 * (r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1) := by ring

end PDEResLib
