import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChainRuleZero
import Mathlib.Basic.Real.Sign

/-!
# Truncation of Sobolev functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `Ω ⊆ E`
open. For real-valued `u` this file computes the weak differentials of `|u|`, `u⁺`, `u⁻`, of the
maxima and minima of two functions and of truncations at levels (Stampacchia), in three settings:
weak differentials on `Ω`, `W^{1,p}(Ω)` and `W₀^{1,p}(Ω)` (Evans §5.10, Problem 18;
Gilbarg–Trudinger, Lemma 7.6 and Theorem 7.8). These are the inputs of De Giorgi and
maximum-principle arguments.

## Main results

* Smooth approximations of `|t|` and `t⁺` on `ℝ`: `PDEResLib.absApprox ε t = √(t² + ε²)`
  (`C^∞` for `ε ≠ 0`, `|t| ≤ absApprox ε t ≤ |t| + |ε|`, derivative bounded by `1`, derivatives
  converging to `sign t`), and the `C¹` approximation `PDEResLib.posApprox ε z = ∫_0^z t⁺ /
  √(t² + ε²) dt` of `z⁺` (equal to `√(z² + ε²) - |ε|` for `z ≥ 0` and to `0` for `z ≤ 0`, with
  `0 ≤ posApprox ε z ≤ z⁺`, `|posApprox ε z - z⁺| ≤ |ε|`, derivative
  `PDEResLib.posApproxDeriv ε t = t⁺ / √(t² + ε²) ∈ [0, 1]` converging to `1_{t > 0}`).
* Weak differentials (no integrability beyond `L¹_loc`):
  `PDEResLib.HasWeakFDeriv.abs` (`D|u| = sign u • Du`), `HasWeakFDeriv.posPart`
  (`Du⁺ = 1_{u > 0} Du`), `HasWeakFDeriv.negPart`, `HasWeakFDeriv.posPart_sub_const`
  (`D(u - k)⁺ = 1_{u > k} Du`), `HasWeakFDeriv.max_const`, `HasWeakFDeriv.min_const`,
  `HasWeakFDeriv.min_max_sub_const` (`D min((u - k)⁺, h - k) = 1_{k < u < h} Du`),
  `HasWeakFDeriv.max`, `HasWeakFDeriv.min`; and **Stampacchia's theorem**
  `PDEResLib.HasWeakFDeriv.ae_eq_zero_of_eq`: `Du = 0` a.e. on `{u = c}`.
* `W^{1,p}(Ω)`, any `p`: `PDEResLib.MemWkp.abs`, `.posPart`, `.negPart`, `.max`, `.min`,
  `.posPart_sub_const` (`k ≥ 0`), `.max_const` (`c ≤ 0`), `.min_const` (`c ≥ 0`),
  `.min_max_sub_const` (`0 ≤ k ≤ h`), the `_of_measure_ne_top` variants for all levels when
  `μ Ω < ∞`, the formulas `MemWkp.weakFDeriv_abs`, `.weakFDeriv_posPart`, ..., and
  `MemWkp.ae_weakFDeriv_eq_zero_of_eq`; and the dyadic slices of `|u|`, `u ∈ W^{1,1}(Ω)`:
  `MemWkp.tsum_eLpNorm_weakFDeriv_dyadic_truncation_le`.
* `PDEResLib.tendsto_eLpNorm_weakFDeriv_posPart_sub`: continuity of `u ↦ u⁺` in `W^{1,p}`,
  `1 ≤ p < ∞`.
* `W₀^{1,p}(Ω)`, `1 ≤ p < ∞`: `PDEResLib.MemWkpZero.posPart_sub_const` (`k ≥ 0`), `.posPart`,
  `.negPart`, `.abs`, `.max`, `.min`, `.min_const` (`c ≥ 0`), `.max_const` (`c ≤ 0`),
  `.min_max_sub_const` (`0 ≤ k ≤ h`).

## Implementation notes

* `|u|` is the limit of `√(u² + εₙ²)` (smooth, with derivative bounded by `1`), via the chain rule
  `HasWeakFDeriv.comp_contDiff_real` and dominated convergence in the weak formulation; this gives
  `D|u| = sign u • Du` with `sign 0 = 0`.
* `Du = 0` a.e. on `{u = 0}` then follows without a further limit: `u⁺ = (u + |u|) / 2` has the
  weak differential `W = (Du + sign u • Du) / 2`, and `|u⁺| = u⁺` gives `W = sign(u⁺) • W` by
  uniqueness, which vanishes where `u = 0`. Then `Du⁺ = 1_{u > 0} Du`.
* In `W₀^{1,p}`, `(u - k)⁺` (`k ≥ 0`) is the `W^{1,p}` limit of `Gₙ ∘ u`,
  `Gₙ t = posApprox εₙ (t - k)`, which are `C¹` with `Gₙ 0 = 0` and `|Gₙ'| ≤ 1`
  (`PDEResLib.MemWkpZero.comp_contDiff`); all other `W₀^{1,p}` results are algebraic
  consequences. `posApprox` vanishes on `(-∞, 0]`, so it also gives approximations
  `posApprox εₙ ∘ (v - k)` of `(v - k)⁺` supported in `{v > k}`.
* With constants, `W^{1,p}` membership needs a sign condition on the level or `μ Ω < ∞` (a nonzero
  constant is not in `Lᵖ` of a set of infinite measure); the weak-differential formulas need
  neither.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped Topology ENNReal

noncomputable section

namespace PDEResLib

/-! ### Smooth approximations of the absolute value and the positive part -/

section Approx

/-- The smooth approximation `√(t² + ε²)` of `|t|`: for `ε ≠ 0` it is `C^∞`
(`PDEResLib.contDiff_absApprox`), `|t| ≤ √(t² + ε²) ≤ |t| + |ε|`, and its derivative
`t / √(t² + ε²)` has absolute value at most `1`. -/
def absApprox (ε t : ℝ) : ℝ := √(t ^ 2 + ε ^ 2)

/-- If `ε ≠ 0`, then `absApprox ε t` is positive. -/
theorem absApprox_pos {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : 0 < absApprox ε t :=
  Real.sqrt_pos.2 (by positivity)

/-- `|t| ≤ √(t² + ε²)`. -/
theorem abs_le_absApprox (ε t : ℝ) : |t| ≤ absApprox ε t :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- `|ε| ≤ √(t² + ε²)`. -/
theorem abs_le_absApprox_left (ε t : ℝ) : |ε| ≤ absApprox ε t :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))

/-- `√(t² + ε²) ≤ |t| + |ε|`. -/
theorem absApprox_le (ε t : ℝ) : absApprox ε t ≤ |t| + |ε| := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs t, sq_abs ε, abs_nonneg t, abs_nonneg ε]

/-- `d/dt √(t² + ε²) = t / √(t² + ε²)` for `ε ≠ 0`. -/
theorem hasDerivAt_absApprox {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (absApprox ε) (t / absApprox ε t) t := by
  have h := ((hasDerivAt_pow 2 t).add_const (ε ^ 2)).sqrt
    (Real.sqrt_pos.1 (absApprox_pos hε t)).ne'
  convert h using 1
  · rfl
  change t / √(t ^ 2 + ε ^ 2) = _
  rw [Nat.cast_ofNat, pow_one, mul_div_mul_left _ _ two_ne_zero]

/-- `t ↦ √(t² + ε²)` is smooth (indeed analytic) for `ε ≠ 0`. -/
theorem contDiff_absApprox {ε : ℝ} (hε : ε ≠ 0) {n : WithTop ℕ∞} :
    ContDiff ℝ n (absApprox ε) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun t ↦
    (Real.sqrt_pos.1 (absApprox_pos hε t)).ne'

/-- The derivative of `t ↦ √(t² + ε²)` has absolute value at most `1`. -/
theorem abs_deriv_absApprox_le {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    |deriv (absApprox ε) t| ≤ 1 := by
  rw [(hasDerivAt_absApprox hε t).deriv, abs_div, abs_of_pos (absApprox_pos hε t)]
  exact div_le_one_of_le₀ (abs_le_absApprox ε t) (absApprox_pos hε t).le

/-- `√(t² + εₙ²) → |t|` along `εₙ = 1 / (n + 1)`. -/
theorem tendsto_absApprox (t : ℝ) :
    Tendsto (fun n : ℕ ↦ absApprox (1 / ((n : ℝ) + 1)) t) atTop (𝓝 |t|) := by
  have h : Tendsto (fun n : ℕ ↦ t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (t ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)
  have h2 := (Real.continuous_sqrt.tendsto _).comp h
  rw [show t ^ 2 + 0 ^ 2 = t ^ 2 by simp, Real.sqrt_sq_eq_abs] at h2
  exact h2

/-- The derivatives of `√(t² + εₙ²)`, `εₙ = 1 / (n + 1)`, converge to `sign t` (with
`sign 0 = 0`). -/
theorem tendsto_deriv_absApprox (t : ℝ) :
    Tendsto (fun n : ℕ ↦ deriv (absApprox (1 / ((n : ℝ) + 1))) t) atTop
      (𝓝 (Real.sign t)) := by
  simp only [fun n : ℕ ↦ (hasDerivAt_absApprox (Nat.one_div_pos_of_nat (n := n)).ne' t).deriv]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := (tendsto_const_nhds (x := t)).div (tendsto_absApprox t) (abs_ne_zero.2 ht.ne)
    rw [abs_of_neg ht, div_neg, div_self ht.ne] at h
    rw [Real.sign_of_neg ht]
    exact h
  · simp [Real.sign_zero]
  · have h := (tendsto_const_nhds (x := t)).div (tendsto_absApprox t) (abs_ne_zero.2 ht.ne')
    rw [abs_of_pos ht, div_self ht.ne'] at h
    rw [Real.sign_of_pos ht]
    exact h

/-- The derivative `t⁺ / √(t² + ε²)` of `PDEResLib.posApprox ε`. -/
def posApproxDeriv (ε t : ℝ) : ℝ := max t 0 / absApprox ε t

/-- The `C¹` approximation `F_ε(z) = ∫_0^z t⁺ / √(t² + ε²) dt` of `z⁺`: for `ε ≠ 0`,
`F_ε(z) = √(z² + ε²) - |ε|` for `z ≥ 0` and `F_ε(z) = 0` for `z ≤ 0`, with `0 ≤ F_ε' ≤ 1`,
`0 ≤ F_ε(z) ≤ z⁺` and `|F_ε(z) - z⁺| ≤ |ε|`. Unlike `(z + √(z² + ε²)) / 2`, it vanishes on
`(-∞, 0]`. -/
def posApprox (ε z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, posApproxDeriv ε t

/-- If `ε ≠ 0`, then `posApproxDeriv ε` is continuous. -/
theorem continuous_posApproxDeriv {ε : ℝ} (hε : ε ≠ 0) : Continuous (posApproxDeriv ε) :=
  (continuous_id.max continuous_const).div (contDiff_absApprox hε (n := 0)).continuous
    fun t ↦ (absApprox_pos hε t).ne'

/-- `posApproxDeriv ε t` is nonnegative. -/
theorem posApproxDeriv_nonneg {ε : ℝ} (t : ℝ) : 0 ≤ posApproxDeriv ε t :=
  div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

/-- If `ε ≠ 0`, then `posApproxDeriv ε t` is bounded above by `1`. -/
theorem posApproxDeriv_le_one {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : posApproxDeriv ε t ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (absApprox_pos hε t).le
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht]; exact (absApprox_pos hε t).le
  · rw [max_eq_left ht]; exact (le_abs_self t).trans (abs_le_absApprox ε t)

/-- If `ε ≠ 0`, then the absolute value of `posApproxDeriv ε t` is bounded above by `1`. -/
theorem abs_posApproxDeriv_le_one {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : |posApproxDeriv ε t| ≤ 1 := by
  rw [abs_of_nonneg (posApproxDeriv_nonneg t)]
  exact posApproxDeriv_le_one hε t

/-- If `t ≤ 0`, then `posApproxDeriv ε t` vanishes. -/
theorem posApproxDeriv_of_nonpos {ε t : ℝ} (ht : t ≤ 0) : posApproxDeriv ε t = 0 := by
  rw [posApproxDeriv, max_eq_right ht, zero_div]

/-- `F_ε' = posApproxDeriv ε` (fundamental theorem of calculus). -/
theorem hasDerivAt_posApprox {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    HasDerivAt (posApprox ε) (posApproxDeriv ε z) z := by
  have hc := continuous_posApproxDeriv hε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- If `ε ≠ 0`, then the derivative of `posApprox ε` equals `posApproxDeriv ε`. -/
theorem deriv_posApprox {ε : ℝ} (hε : ε ≠ 0) : deriv (posApprox ε) = posApproxDeriv ε :=
  funext fun z ↦ (hasDerivAt_posApprox hε z).deriv

/-- `F_ε` is `C¹` for `ε ≠ 0`. -/
theorem contDiff_posApprox {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 1 (posApprox ε) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun z ↦ (hasDerivAt_posApprox hε z).differentiableAt,
    by rw [deriv_posApprox hε]; exact continuous_posApproxDeriv hε⟩

/-- If `ε ≠ 0`, then the absolute value of `deriv (posApprox ε) s` is bounded above by `1`. -/
theorem abs_deriv_posApprox_le_one {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    |deriv (posApprox ε) s| ≤ 1 := by
  rw [deriv_posApprox hε]; exact abs_posApproxDeriv_le_one hε s

/-- `F_ε = 0` on `(-∞, 0]`. -/
theorem posApprox_of_nonpos {ε z : ℝ} (hz : z ≤ 0) : posApprox ε z = 0 := by
  rw [posApprox, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
  · simp
  · rw [Set.uIcc_of_ge hz] at ht
    exact posApproxDeriv_of_nonpos ht.2

/-- `F_ε(z) = √(z² + ε²) - |ε|` for `z ≥ 0`. -/
theorem posApprox_of_nonneg {ε z : ℝ} (hε : ε ≠ 0) (hz : 0 ≤ z) :
    posApprox ε z = absApprox ε z - |ε| := by
  have hc : Continuous fun t ↦ t / absApprox ε t :=
    continuous_id.div (contDiff_absApprox hε (n := 0)).continuous
      fun t ↦ (absApprox_pos hε t).ne'
  rw [posApprox, intervalIntegral.integral_congr (g := fun t ↦ t / absApprox ε t) fun t ht ↦ ?_,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_absApprox hε t)
      (hc.intervalIntegrable _ _)]
  · simp [absApprox, Real.sqrt_sq_eq_abs]
  · rw [Set.uIcc_of_le hz] at ht
    rw [posApproxDeriv, max_eq_left ht.1]

/-- If `ε ≠ 0`, then `posApprox ε z` is nonnegative. -/
theorem posApprox_nonneg {ε z : ℝ} (hε : ε ≠ 0) : 0 ≤ posApprox ε z := by
  rcases le_total z 0 with hz | hz
  · rw [posApprox_of_nonpos hz]
  · rw [posApprox_of_nonneg hε hz, sub_nonneg]
    exact abs_le_absApprox_left ε z

/-- `F_ε(z) ≤ z⁺`. -/
theorem posApprox_le_posPart {ε z : ℝ} (hε : ε ≠ 0) : posApprox ε z ≤ max z 0 := by
  rcases le_total z 0 with hz | hz
  · rw [posApprox_of_nonpos hz, max_eq_right hz]
  · rw [posApprox_of_nonneg hε hz, max_eq_left hz, sub_le_iff_le_add]
    exact (absApprox_le ε z).trans_eq (by rw [abs_of_nonneg hz])

/-- `|F_ε(z) - z⁺| ≤ |ε|`. -/
theorem abs_posApprox_sub_posPart_le {ε z : ℝ} (hε : ε ≠ 0) :
    |posApprox ε z - max z 0| ≤ |ε| := by
  rcases le_total z 0 with hz | hz
  · rw [posApprox_of_nonpos hz, max_eq_right hz, sub_zero, abs_zero]; exact abs_nonneg _
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (posApprox_le_posPart hε)),
      posApprox_of_nonneg hε hz, max_eq_left hz]
    linarith [abs_of_nonneg hz ▸ abs_le_absApprox ε z]

/-- Pointwise convergence `F_{εₙ}(z) → z⁺` along `εₙ = 1 / (n + 1)`. -/
theorem tendsto_posApprox (z : ℝ) :
    Tendsto (fun n : ℕ ↦ posApprox (1 / ((n : ℝ) + 1)) z) atTop (𝓝 (max z 0)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [Real.norm_eq_abs]
  refine (abs_posApprox_sub_posPart_le Nat.one_div_pos_of_nat.ne').trans_eq ?_
  exact abs_of_pos Nat.one_div_pos_of_nat

/-- Pointwise convergence `F_{εₙ}'(t) → 1_{t > 0}` along `εₙ = 1 / (n + 1)`. -/
theorem tendsto_posApproxDeriv (t : ℝ) :
    Tendsto (fun n : ℕ ↦ posApproxDeriv (1 / ((n : ℝ) + 1)) t) atTop
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_right (not_lt.2 ht)]
    exact tendsto_const_nhds.congr fun n ↦ (posApproxDeriv_of_nonpos ht).symm
  · rw [ite_eq_left ht]
    have h := (tendsto_const_nhds (x := t)).div (tendsto_absApprox t) (abs_pos.2 ht.ne').ne'
    rw [abs_of_pos ht, div_self ht.ne'] at h
    refine h.congr fun n ↦ ?_
    rw [posApproxDeriv, max_eq_left ht.le]
    rfl

end Approx

/-- The absolute value of `Real.sign t` is bounded above by `1`. -/
private theorem abs_real_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

/-- `Real.sign` is measurable. -/
private theorem measurable_real_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {u v : E → ℝ} {Du Dv : E → E →L[ℝ] ℝ}

/-! ### Weak differentials of `|u|`, `u⁺` and `u⁻` -/

/-- **The absolute value**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`, then
`x ↦ sign (u x) • Du x` is a weak differential of `|u|`. -/
theorem HasWeakFDeriv.abs (hu : HasWeakFDeriv μ Ω u Du) :
    HasWeakFDeriv μ Ω (fun x ↦ |u x|) (fun x ↦ Real.sign (u x) • Du x) := by
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε : ∀ n, ε n ≠ 0 := fun n ↦ Nat.one_div_pos_of_nat.ne'
  have hn : ∀ n, HasWeakFDeriv μ Ω (fun x ↦ absApprox (ε n) (u x))
      (fun x ↦ deriv (absApprox (ε n)) (u x) • Du x) := fun n ↦
    hu.comp_contDiff_real (contDiff_absApprox (hε n)) (abs_deriv_absApprox_le (hε n))
  have hum := hu.locallyIntegrableOn.aestronglyMeasurable
  have habs : LocallyIntegrableOn (fun x ↦ |u x|) Ω μ := hu.locallyIntegrableOn.norm
  have hD : LocallyIntegrableOn (fun x ↦ Real.sign (u x) • Du x) Ω μ :=
    locallyIntegrableOn_of_norm_le_add hu.locallyIntegrableOn_deriv
      (((measurable_real_sign.comp_aemeasurable hum.aemeasurable).aestronglyMeasurable).smul
        hu.locallyIntegrableOn_deriv.aestronglyMeasurable) 0 1 fun x ↦ by
      rw [norm_smul, zero_add, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_real_sign_le_one _)
  refine ⟨hD, fun v ↦ ⟨habs, (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp hD,
    fun φ ↦ ?_⟩⟩
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  have hlhs : Tendsto (fun n ↦ ∫ x, fderiv ℝ φ x v • absApprox (ε n) (u x) ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x v • |u x| ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖fderiv ℝ φ x v • (|u x| + 1)‖)
      (fun n ↦ (integrable_fderiv_testFunction_smul φ v (hn n).locallyIntegrableOn).1)
      (integrable_fderiv_testFunction_smul φ v (habs.add (locallyIntegrableOn_const 1))).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (absApprox_pos (hε n) _),
        abs_of_nonneg (by positivity)]
      refine (absApprox_le _ _).trans ?_
      gcongr
      rw [abs_of_pos Nat.one_div_pos_of_nat]
      exact div_le_one_of_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by positivity)
    · exact (tendsto_absApprox (u x)).const_smul _
  have hrhs : Tendsto (fun n ↦ ∫ x, φ x • (deriv (absApprox (ε n)) (u x) • Du x) v ∂μ) atTop
      (𝓝 (∫ x, φ x • (Real.sign (u x) • Du x) v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x • Du x v‖)
      (fun n ↦ (TestFunction.integrable_smul φ
        ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
          (hn n).locallyIntegrableOn_deriv)).1)
      (TestFunction.integrable_smul φ ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
        hu.locallyIntegrableOn_deriv)).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · simp only [smul_apply, norm_smul]
      rw [← mul_assoc, mul_comm ‖φ x‖, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (abs_deriv_absApprox_le (hε n) _)
    · simp only [smul_apply]
      exact ((tendsto_deriv_absApprox (u x)).smul_const _).const_smul _
  have hid : ∀ n, ∫ x, fderiv ℝ φ x v • absApprox (ε n) (u x) ∂μ =
      -∫ x, φ x • (deriv (absApprox (ε n)) (u x) • Du x) v ∂μ := fun n ↦
    ((hn n).hasWeakLineDeriv v).integral_fderiv_smul_eq φ
  exact tendsto_nhds_unique (hlhs.congr hid) hrhs.neg

/-- `u - c` has the same weak differential as `u`. -/
private theorem HasWeakFDeriv.sub_const (hu : HasWeakFDeriv μ Ω u Du) (c : ℝ) :
    HasWeakFDeriv μ Ω (fun x ↦ u x - c) Du :=
  (hu.sub (hasWeakFDeriv_const c)).congr_ae (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun _ ↦ sub_zero _)

/-- `u⁺ = (u + |u|) / 2` has the weak differential `(Du + sign u • Du) / 2`. -/
private theorem HasWeakFDeriv.posPart_aux (hu : HasWeakFDeriv μ Ω u Du) :
    HasWeakFDeriv μ Ω (fun x ↦ max (u x) 0)
      (fun x ↦ (1 / 2 : ℝ) • (Du x + Real.sign (u x) • Du x)) := by
  refine ((hu.add hu.abs).const_smul (1 / 2 : ℝ)).congr_ae (ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ rfl)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rcases le_total (u x) 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]
    ring
  · rw [max_eq_left h, abs_of_nonneg h]
    ring

/-- **The weak differential vanishes on level sets** (Stampacchia): if `Du` is a weak differential
of `u : E → ℝ` on `Ω`, then `Du = 0` a.e. on `{x ∈ Ω | u x = c}`. -/
theorem HasWeakFDeriv.ae_eq_zero_of_eq (hu : HasWeakFDeriv μ Ω u Du) (c : ℝ) :
    ∀ᵐ x ∂μ.restrict Ω, u x = c → Du x = 0 := by
  -- reduce to `c = 0`
  have hw := (hu.sub_const c).posPart_aux
  -- `|u⁺| = u⁺` and uniqueness give `D u⁺ = sign (u⁺) • D u⁺`
  have hw' : HasWeakFDeriv μ Ω (fun x ↦ max (u x - c) 0) (fun x ↦ Real.sign (max (u x - c) 0) •
      ((1 / 2 : ℝ) • (Du x + Real.sign (u x - c) • Du x))) :=
    hw.abs.congr_ae (ae_of_all _ fun x ↦ abs_of_nonneg (le_max_right _ _))
      (ae_of_all _ fun x ↦ rfl)
  filter_upwards [hw.ae_eq hw'] with x hx hxc
  simp only [hxc, sub_self, max_self, Real.sign_zero, zero_smul, add_zero] at hx
  exact (smul_eq_zero.1 hx).resolve_left (by norm_num)

/-- **The positive part**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`, then
`1_{u > 0} Du` is a weak differential of `u⁺ = max u 0`. -/
theorem HasWeakFDeriv.posPart (hu : HasWeakFDeriv μ Ω u Du) :
    HasWeakFDeriv μ Ω (fun x ↦ max (u x) 0) ({x | 0 < u x}.indicator Du) := by
  refine hu.posPart_aux.congr_ae (ae_of_all _ fun x ↦ rfl) ?_
  filter_upwards [hu.ae_eq_zero_of_eq 0] with x hx
  rcases lt_trichotomy (u x) 0 with h | h | h
  · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right (not_lt.2 h.le), Real.sign_of_neg h]
    module
  · simp [Set.indicator, h, hx h]
  · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left h, Real.sign_of_pos h, one_smul]
    rw [← two_smul ℝ (Du x), smul_smul]
    norm_num

/-- **The negative part**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`, then
`-1_{u < 0} Du` is a weak differential of `u⁻ = max (-u) 0`. -/
theorem HasWeakFDeriv.negPart (hu : HasWeakFDeriv μ Ω u Du) :
    HasWeakFDeriv μ Ω (fun x ↦ max (-u x) 0) ({x | u x < 0}.indicator (-Du)) := by
  have h := hu.neg.posPart
  simp only [Pi.neg_apply, neg_pos] at h
  exact h

/-! ### Truncation at levels -/

/-- **Truncation from below at a level `k`**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`,
then `1_{u > k} Du` is a weak differential of `(u - k)⁺ = max (u - k) 0`. -/
theorem HasWeakFDeriv.posPart_sub_const (hu : HasWeakFDeriv μ Ω u Du) (k : ℝ) :
    HasWeakFDeriv μ Ω (fun x ↦ max (u x - k) 0) ({x | k < u x}.indicator Du) := by
  have h := (hu.sub_const k).posPart
  simp only [sub_pos] at h
  exact h

/-- **The maximum with a constant**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`, then
`1_{u > c} Du` is a weak differential of `max u c`. -/
theorem HasWeakFDeriv.max_const (hu : HasWeakFDeriv μ Ω u Du) (c : ℝ) :
    HasWeakFDeriv μ Ω (fun x ↦ max (u x) c) ({x | c < u x}.indicator Du) :=
  ((hasWeakFDeriv_const c).add (hu.posPart_sub_const c)).congr_ae
    (ae_of_all _ fun x ↦ by simp [← max_add_add_left]) (ae_of_all _ fun _ ↦ by simp)

/-- **The minimum with a constant**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`, then
`1_{u < c} Du` is a weak differential of `min u c`. -/
theorem HasWeakFDeriv.min_const (hu : HasWeakFDeriv μ Ω u Du) (c : ℝ) :
    HasWeakFDeriv μ Ω (fun x ↦ min (u x) c) ({x | u x < c}.indicator Du) := by
  refine (hu.neg.max_const (-c)).neg.congr_ae (ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ?_)
  · simp only [Pi.neg_apply, max_neg_neg, neg_neg]
  · simp only [Pi.neg_apply, Set.indicator, Set.mem_ofPred_eq, neg_lt_neg_iff]
    split_ifs <;> simp

/-- **Double truncation**: if `Du` is a weak differential of `u : E → ℝ` on `Ω`, then
`1_{k < u < h} Du` is a weak differential of `min ((u - k)⁺) (h - k)`. -/
theorem HasWeakFDeriv.min_max_sub_const (hu : HasWeakFDeriv μ Ω u Du) (k h : ℝ) :
    HasWeakFDeriv μ Ω (fun x ↦ min (max (u x - k) 0) (h - k))
      ({x | k < u x ∧ u x < h}.indicator Du) := by
  refine ((hu.posPart_sub_const k).min_const (h - k)).congr_ae (ae_of_all _ fun x ↦ rfl)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hk : k < u x
  · by_cases hh : u x < h
    · simp [Set.indicator, hk, hh, hk.trans hh]
    · simp [Set.indicator, hk, hh]
  · simp [Set.indicator, hk]

/-! ### Maxima and minima of two functions -/

/-- **The maximum of two functions**: if `Du`, `Dv` are weak differentials of `u, v : E → ℝ` on
`Ω`, then `x ↦ if v x ≤ u x then Du x else Dv x` is a weak differential of `max u v`. -/
theorem HasWeakFDeriv.max (hu : HasWeakFDeriv μ Ω u Du) (hv : HasWeakFDeriv μ Ω v Dv) :
    HasWeakFDeriv μ Ω (fun x ↦ max (u x) (v x)) (fun x ↦ if v x ≤ u x then Du x else Dv x) := by
  have huv := hu.sub hv
  refine (hv.add huv.posPart).congr_ae (ae_of_all _ fun x ↦ ?_) ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_right h, add_zero]
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_left h, add_sub_cancel]
  · filter_upwards [huv.ae_eq_zero_of_eq 0] with x hx
    simp only [Pi.add_apply, Pi.sub_apply, sub_eq_zero] at hx ⊢
    rcases lt_trichotomy (u x) (v x) with h | h | h
    · simp [Set.indicator, h.le, not_le.2 h]
    · simp [Set.indicator, h, hx h]
    · simp [Set.indicator, h, h.le]

/-- **The minimum of two functions**: if `Du`, `Dv` are weak differentials of `u, v : E → ℝ` on
`Ω`, then `x ↦ if u x ≤ v x then Du x else Dv x` is a weak differential of `min u v`. -/
theorem HasWeakFDeriv.min (hu : HasWeakFDeriv μ Ω u Du) (hv : HasWeakFDeriv μ Ω v Dv) :
    HasWeakFDeriv μ Ω (fun x ↦ min (u x) (v x)) (fun x ↦ if u x ≤ v x then Du x else Dv x) := by
  have h := (hu.neg.max hv.neg).neg
  refine h.congr_ae (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · simp only [Pi.neg_apply, max_neg_neg, neg_neg]
  · simp only [Pi.neg_apply, neg_le_neg_iff]
    split_ifs <;> simp

/-! ### Sobolev functions -/

section MemWkp

variable {p : ℝ≥0∞}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `|f| ≤ |u| + c` and `u ∈ Lᵖ(Ω)` give `f ∈ Lᵖ(Ω)` when `μ Ω < ∞`. -/
private theorem memLp_of_abs_le_add_const (hΩ : μ Ω ≠ ⊤) (hu : MemLp u p (μ.restrict Ω))
    {f : E → ℝ} (hf : AEStronglyMeasurable f (μ.restrict Ω)) (c : ℝ)
    (h : ∀ x, |f x| ≤ |u x| + c) : MemLp f p (μ.restrict Ω) := by
  have : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  refine (hu.norm.add (memLp_const c)).of_le hf (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact (h x).trans (le_abs_self _)

omit [μ.IsAddHaarMeasure] in
/-- A function with a weak differential bounded by `g ∈ Lᵖ(Ω)` and itself in `Lᵖ(Ω)` is in
`W^{1,p}(Ω)`. -/
private theorem memWkp_one_of_hasWeakFDeriv {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}
    (hf : HasWeakFDeriv μ Ω f Df) (hfp : MemLp f p (μ.restrict Ω)) {g : E → ℝ}
    (hg : MemLp g p (μ.restrict Ω)) (hDf : ∀ x, ‖Df x‖ ≤ g x) : MemWkp μ Ω p 1 f :=
  memWkp_one_iff.2 ⟨hfp, Df, hf, hg.of_le hf.locallyIntegrableOn_deriv.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (hDf x).trans (le_abs_self _))⟩

namespace MemWkp

/-- **Absolute value in `W^{1,p}`**: `u ∈ W^{1,p}(Ω)` implies `|u| ∈ W^{1,p}(Ω)`. -/
theorem abs (hu : MemWkp μ Ω p 1 u) : MemWkp μ Ω p 1 (fun x ↦ |u x|) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).abs
  refine memWkp_one_of_hasWeakFDeriv hD hu.memLp.norm (hu.memLp_weakFDeriv le_rfl).norm
    fun x ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_real_sign_le_one _)

/-- The weak differential of `|u|` is `sign u • Du`, a.e. on `Ω`. -/
theorem weakFDeriv_abs (hu : MemWkp μ Ω p 1 u) :
    weakFDeriv μ Ω (fun x ↦ |u x|) =ᵐ[μ.restrict Ω]
      fun x ↦ Real.sign (u x) • weakFDeriv μ Ω u x :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).abs.weakFDeriv_ae_eq

/-- **Level sets** (Stampacchia): for `u ∈ W^{1,p}(Ω)`, `Du = 0` a.e. on `{x ∈ Ω | u x = c}`. -/
theorem ae_weakFDeriv_eq_zero_of_eq (hu : MemWkp μ Ω p 1 u) (c : ℝ) :
    ∀ᵐ x ∂μ.restrict Ω, u x = c → weakFDeriv μ Ω u x = 0 :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).ae_eq_zero_of_eq c

/-- **Positive part in `W^{1,p}`**: `u ∈ W^{1,p}(Ω)` implies `u⁺ = max u 0 ∈ W^{1,p}(Ω)`. -/
theorem posPart (hu : MemWkp μ Ω p 1 u) : MemWkp μ Ω p 1 (fun x ↦ max (u x) 0) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).posPart
  refine memWkp_one_of_hasWeakFDeriv hD (hu.memLp.of_le
    hD.locallyIntegrableOn.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    (hu.memLp_weakFDeriv le_rfl).norm fun x ↦ norm_indicator_le_norm_self _ _
  simp only [Real.norm_eq_abs]
  rcases le_total (u x) 0 with h | h <;> simp [h, abs_nonneg]

/-- **The weak differential of `u⁺`**: `D u⁺ = 1_{u > 0} Du` a.e. on `Ω`. -/
theorem weakFDeriv_posPart (hu : MemWkp μ Ω p 1 u) :
    weakFDeriv μ Ω (fun x ↦ max (u x) 0) =ᵐ[μ.restrict Ω]
      {x | 0 < u x}.indicator (weakFDeriv μ Ω u) :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).posPart.weakFDeriv_ae_eq

/-- **Negative part in `W^{1,p}`**: `u ∈ W^{1,p}(Ω)` implies `u⁻ = max (-u) 0 ∈ W^{1,p}(Ω)`. -/
theorem negPart (hu : MemWkp μ Ω p 1 u) : MemWkp μ Ω p 1 (fun x ↦ max (-u x) 0) :=
  hu.neg.posPart

/-- **The weak differential of `u⁻`**: `D u⁻ = -1_{u < 0} Du` a.e. on `Ω`. -/
theorem weakFDeriv_negPart (hu : MemWkp μ Ω p 1 u) :
    weakFDeriv μ Ω (fun x ↦ max (-u x) 0) =ᵐ[μ.restrict Ω]
      {x | u x < 0}.indicator (-weakFDeriv μ Ω u) :=
  (hu.hasWeakFDeriv_weakFDeriv le_rfl).negPart.weakFDeriv_ae_eq

/-- **Truncation at a level `k ≥ 0`**: `u ∈ W^{1,p}(Ω)` implies `(u - k)⁺ ∈ W^{1,p}(Ω)`. -/
theorem posPart_sub_const (hu : MemWkp μ Ω p 1 u) {k : ℝ} (hk : 0 ≤ k) :
    MemWkp μ Ω p 1 (fun x ↦ max (u x - k) 0) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).posPart_sub_const k
  refine memWkp_one_of_hasWeakFDeriv hD (hu.memLp.of_le
    hD.locallyIntegrableOn.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    (hu.memLp_weakFDeriv le_rfl).norm fun x ↦ norm_indicator_le_norm_self _ _
  simp only [Real.norm_eq_abs]
  rcases le_total (u x - k) 0 with h | h
  · simp [h, abs_nonneg]
  · rw [max_eq_left h, abs_of_nonneg h, abs_of_nonneg (by linarith)]
    linarith

/-- **Truncation at a level on a set of finite measure**: for `μ Ω < ∞`, `u ∈ W^{1,p}(Ω)` implies
`(u - k)⁺ ∈ W^{1,p}(Ω)` for every `k`. -/
theorem posPart_sub_const_of_measure_ne_top (hΩ : μ Ω ≠ ⊤) (hu : MemWkp μ Ω p 1 u) (k : ℝ) :
    MemWkp μ Ω p 1 (fun x ↦ max (u x - k) 0) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).posPart_sub_const k
  refine memWkp_one_of_hasWeakFDeriv hD (memLp_of_abs_le_add_const hΩ hu.memLp
    hD.locallyIntegrableOn.aestronglyMeasurable |k| fun x ↦ ?_)
    (hu.memLp_weakFDeriv le_rfl).norm fun x ↦ norm_indicator_le_norm_self _ _
  rcases le_total (u x - k) 0 with h | h
  · simp only [h, sup_of_le_right, abs_zero]; positivity
  · rw [max_eq_left h]
    exact (abs_sub _ _)

/-- **The weak differential of `(u - k)⁺`**: `D (u - k)⁺ = 1_{u > k} Du` a.e. on `Ω`. -/
theorem weakFDeriv_posPart_sub_const (hu : MemWkp μ Ω p 1 u) (k : ℝ) :
    weakFDeriv μ Ω (fun x ↦ max (u x - k) 0) =ᵐ[μ.restrict Ω]
      {x | k < u x}.indicator (weakFDeriv μ Ω u) :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).posPart_sub_const k).weakFDeriv_ae_eq

/-- **Maximum with a constant `c ≤ 0`**: `u ∈ W^{1,p}(Ω)` implies `max u c ∈ W^{1,p}(Ω)`. -/
theorem max_const (hu : MemWkp μ Ω p 1 u) {c : ℝ} (hc : c ≤ 0) :
    MemWkp μ Ω p 1 (fun x ↦ max (u x) c) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).max_const c
  refine memWkp_one_of_hasWeakFDeriv hD (hu.memLp.of_le
    hD.locallyIntegrableOn.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    (hu.memLp_weakFDeriv le_rfl).norm fun x ↦ norm_indicator_le_norm_self _ _
  simp only [Real.norm_eq_abs]
  rcases le_total (u x) c with h | h
  · rw [max_eq_right h, abs_of_nonpos hc, abs_of_nonpos (h.trans hc)]
    linarith
  · rw [max_eq_left h]

/-- **Maximum with a constant on a set of finite measure**: for `μ Ω < ∞`, `u ∈ W^{1,p}(Ω)`
implies `max u c ∈ W^{1,p}(Ω)` for every `c`. -/
theorem max_const_of_measure_ne_top (hΩ : μ Ω ≠ ⊤) (hu : MemWkp μ Ω p 1 u) (c : ℝ) :
    MemWkp μ Ω p 1 (fun x ↦ max (u x) c) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).max_const c
  refine memWkp_one_of_hasWeakFDeriv hD (memLp_of_abs_le_add_const hΩ hu.memLp
    hD.locallyIntegrableOn.aestronglyMeasurable |c| fun x ↦ ?_)
    (hu.memLp_weakFDeriv le_rfl).norm fun x ↦ norm_indicator_le_norm_self _ _
  rcases le_total (u x) c with h | h
  · rw [max_eq_right h]
    linarith [abs_nonneg (u x)]
  · rw [max_eq_left h]
    linarith [abs_nonneg c]

/-- **The weak differential of `max u c`**: `D max u c = 1_{u > c} Du` a.e. on `Ω`. -/
theorem weakFDeriv_max_const (hu : MemWkp μ Ω p 1 u) (c : ℝ) :
    weakFDeriv μ Ω (fun x ↦ max (u x) c) =ᵐ[μ.restrict Ω]
      {x | c < u x}.indicator (weakFDeriv μ Ω u) :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).max_const c).weakFDeriv_ae_eq

/-- **Minimum with a constant `c ≥ 0`**: `u ∈ W^{1,p}(Ω)` implies `min u c ∈ W^{1,p}(Ω)`. -/
theorem min_const (hu : MemWkp μ Ω p 1 u) {c : ℝ} (hc : 0 ≤ c) :
    MemWkp μ Ω p 1 (fun x ↦ min (u x) c) := by
  exact (hu.neg.max_const (neg_nonpos.2 hc)).neg.congr_ae
    (ae_of_all _ fun x ↦ by simp [max_neg_neg])

/-- **Minimum with a constant on a set of finite measure**: for `μ Ω < ∞`, `u ∈ W^{1,p}(Ω)`
implies `min u c ∈ W^{1,p}(Ω)` for every `c`. -/
theorem min_const_of_measure_ne_top (hΩ : μ Ω ≠ ⊤) (hu : MemWkp μ Ω p 1 u) (c : ℝ) :
    MemWkp μ Ω p 1 (fun x ↦ min (u x) c) := by
  exact (hu.neg.max_const_of_measure_ne_top hΩ (-c)).neg.congr_ae
    (ae_of_all _ fun x ↦ by simp [max_neg_neg])

/-- **The weak differential of `min u c`**: `D min u c = 1_{u < c} Du` a.e. on `Ω`. -/
theorem weakFDeriv_min_const (hu : MemWkp μ Ω p 1 u) (c : ℝ) :
    weakFDeriv μ Ω (fun x ↦ min (u x) c) =ᵐ[μ.restrict Ω]
      {x | u x < c}.indicator (weakFDeriv μ Ω u) :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).min_const c).weakFDeriv_ae_eq

/-- **Double truncation**: for `0 ≤ k ≤ h` and `u ∈ W^{1,p}(Ω)`,
`min ((u - k)⁺) (h - k) ∈ W^{1,p}(Ω)`. -/
theorem min_max_sub_const (hu : MemWkp μ Ω p 1 u) {k h : ℝ} (hk : 0 ≤ k) (hkh : k ≤ h) :
    MemWkp μ Ω p 1 (fun x ↦ min (max (u x - k) 0) (h - k)) :=
  (hu.posPart_sub_const hk).min_const (sub_nonneg.2 hkh)

/-- **Double truncation on a set of finite measure**: for `μ Ω < ∞` and `u ∈ W^{1,p}(Ω)`,
`min ((u - k)⁺) (h - k) ∈ W^{1,p}(Ω)` for all `k`, `h`. -/
theorem min_max_sub_const_of_measure_ne_top (hΩ : μ Ω ≠ ⊤) (hu : MemWkp μ Ω p 1 u) (k h : ℝ) :
    MemWkp μ Ω p 1 (fun x ↦ min (max (u x - k) 0) (h - k)) :=
  (hu.posPart_sub_const_of_measure_ne_top hΩ k).min_const_of_measure_ne_top hΩ (h - k)

/-- **The weak differential of the double truncation**:
`D min ((u - k)⁺) (h - k) = 1_{k < u < h} Du` a.e. on `Ω`. -/
theorem weakFDeriv_min_max_sub_const (hu : MemWkp μ Ω p 1 u) (k h : ℝ) :
    weakFDeriv μ Ω (fun x ↦ min (max (u x - k) 0) (h - k)) =ᵐ[μ.restrict Ω]
      {x | k < u x ∧ u x < h}.indicator (weakFDeriv μ Ω u) :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).min_max_sub_const k h).weakFDeriv_ae_eq

/-- **The dyadic slices of `|u|`**: for `u ∈ W^{1,1}(Ω)` and `τ > 0` the differentials of the
truncations `min (|u| - a)⁺ a`, `a = τ 2ᵏ`, live on the disjoint sets `{a < |u| < 2a}`, so their
`L¹` norms add up to at most `‖Du‖_{L¹(Ω)}`. -/
theorem tsum_eLpNorm_weakFDeriv_dyadic_truncation_le (hu : MemWkp μ Ω 1 1 u)
    {τ : ℝ} (hτ : 0 < τ) :
    ∑' k : ℕ, eLpNorm (weakFDeriv μ Ω fun x ↦
      Min.min (Max.max (|u x| - τ * 2 ^ k) 0) (2 * (τ * 2 ^ k) - τ * 2 ^ k)) 1 (μ.restrict Ω) ≤
      eLpNorm (weakFDeriv μ Ω u) 1 (μ.restrict Ω) := by
  have ha (k : ℕ) : 0 < τ * 2 ^ k := by positivity
  have hvW (k : ℕ) : MemWkp μ Ω 1 1 fun x ↦
      Min.min (Max.max (|u x| - τ * 2 ^ k) 0) (2 * (τ * 2 ^ k) - τ * 2 ^ k) :=
    hu.abs.min_max_sub_const (ha k).le (by linarith [ha k])
  have hDvm (k : ℕ) := ((hvW k).memLp_weakFDeriv le_rfl).aestronglyMeasurable
  rw [tsum_congr fun k ↦ eLpNorm_one_eq_lintegral_eNorm (hDvm k),
    eLpNorm_one_eq_lintegral_eNorm (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
    ← lintegral_tsum fun k ↦ (hDvm k).eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.2 fun k : ℕ ↦
    hu.abs.weakFDeriv_min_max_sub_const (τ * 2 ^ k) (2 * (τ * 2 ^ k)),
    hu.weakFDeriv_abs] with x h1 h2
  refine (tsum_le_tsum fun k ↦ ?_).trans
    (tsum_indicator_dyadic_le hτ.le |u x| ‖weakFDeriv μ Ω u x‖ₑ)
  have hs : ‖(u x).sign‖ₑ ≤ 1 := by
    rcases lt_trichotomy (u x) 0 with h | h | h <;> simp [h, Real.sign_of_neg, Real.sign_of_pos]
  rw [h1 k]
  by_cases hk : τ * 2 ^ k < |u x| ∧ |u x| < 2 * (τ * 2 ^ k)
  · rw [indicator_of_mem (show x ∈ {x | τ * 2 ^ k < |u x| ∧ |u x| < 2 * (τ * 2 ^ k)} from hk),
      indicator_of_mem (show |u x| ∈ {s | τ * 2 ^ k < s ∧ s < 2 * (τ * 2 ^ k)} from hk), h2,
      eNorm_smul]
    exact mul_le_of_le_one_left zero_le hs
  · rw [indicator_of_notMem (show x ∉ {x | τ * 2 ^ k < |u x| ∧ |u x| < 2 * (τ * 2 ^ k)} from hk),
      ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- **The weak differential of `max u v`**: `D max u v = Du` on `{v ≤ u}` and `Dv` on `{u < v}`,
a.e. on `Ω`. -/
theorem weakFDeriv_max (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω p 1 v) :
    weakFDeriv μ Ω (fun x ↦ max (u x) (v x)) =ᵐ[μ.restrict Ω]
      fun x ↦ if v x ≤ u x then weakFDeriv μ Ω u x else weakFDeriv μ Ω v x :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).max (hv.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq

/-- **The weak differential of `min u v`**: `D min u v = Du` on `{u ≤ v}` and `Dv` on `{v < u}`,
a.e. on `Ω`. -/
theorem weakFDeriv_min (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω p 1 v) :
    weakFDeriv μ Ω (fun x ↦ min (u x) (v x)) =ᵐ[μ.restrict Ω]
      fun x ↦ if u x ≤ v x then weakFDeriv μ Ω u x else weakFDeriv μ Ω v x :=
  ((hu.hasWeakFDeriv_weakFDeriv le_rfl).min (hv.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq

/-- **Maximum in `W^{1,p}`**: `u, v ∈ W^{1,p}(Ω)` implies `max u v ∈ W^{1,p}(Ω)`. -/
theorem max (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω p 1 v) :
    MemWkp μ Ω p 1 (fun x ↦ max (u x) (v x)) := by
  have hD := (hu.hasWeakFDeriv_weakFDeriv le_rfl).max (hv.hasWeakFDeriv_weakFDeriv le_rfl)
  refine memWkp_one_of_hasWeakFDeriv hD ((hu.memLp.norm.add hv.memLp.norm).of_le
    hD.locallyIntegrableOn.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    ((hu.memLp_weakFDeriv le_rfl).norm.add (hv.memLp_weakFDeriv le_rfl).norm) fun x ↦ ?_
  · simp only [Pi.add_apply, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (u x)]
    · rw [max_eq_left h]; linarith [abs_nonneg (v x)]
  · simp only [Pi.add_apply]
    split_ifs
    · linarith [norm_nonneg (weakFDeriv μ Ω v x)]
    · linarith [norm_nonneg (weakFDeriv μ Ω u x)]

/-- **Minimum in `W^{1,p}`**: `u, v ∈ W^{1,p}(Ω)` implies `min u v ∈ W^{1,p}(Ω)`. -/
theorem min (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω p 1 v) :
    MemWkp μ Ω p 1 (fun x ↦ min (u x) (v x)) := by
  exact (hu.neg.max hv.neg).neg.congr_ae (ae_of_all _ fun x ↦ by simp [max_neg_neg])

end MemWkp

end MemWkp

/-! ### Continuity of the positive part -/

section Continuity

variable {p : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0` is measurable. -/
private theorem measurable_step : Measurable fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0 :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- **Continuity of the positive part in `W^{1,p}`**, `1 ≤ p < ∞`: if `u n → u₀` in `W^{1,p}(Ω)`
(in `Lᵖ(Ω)` with `D (u n) → D u₀` in `Lᵖ(Ω)`), then `D (u n)⁺ → D u₀⁺` in `Lᵖ(Ω)` (and
`(u n)⁺ → u₀⁺` in `Lᵖ(Ω)`, since `|a⁺ - b⁺| ≤ |a - b|`). -/
theorem tendsto_eLpNorm_weakFDeriv_posPart_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) {u : ℕ → E → ℝ}
    {u₀ : E → ℝ} (hu : ∀ n, MemWkp μ Ω p 1 (u n)) (hu₀ : MemWkp μ Ω p 1 u₀)
    (h0 : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) p (μ.restrict Ω)) atTop (𝓝 0))
    (h1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv μ Ω (u n) x - weakFDeriv μ Ω u₀ x) p
      (μ.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv μ Ω (fun y ↦ max (u n y) 0) x -
      weakFDeriv μ Ω (fun y ↦ max (u₀ y) 0) x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set step : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  have hDu₀ := hu₀.memLp_weakFDeriv le_rfl
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 (h0.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  set v : ℕ → E → ℝ := fun m ↦ u (ns (ms m))
  have hv : ∀ m, MemWkp μ Ω p 1 (v m) := fun m ↦ hu _
  -- the second term `|1_{v > 0} - 1_{u₀ > 0}| ‖Du₀‖` tends to `0` by dominated convergence
  set t2 : ℕ → E → ℝ := fun m x ↦ |step (v m x) - step (u₀ x)| * ‖weakFDeriv μ Ω u₀ x‖
  have hstep : ∀ a b, |step a - step b| ≤ 1 := fun a b ↦ by
    simp only [step]; split_ifs <;> norm_num
  have ht2 : Tendsto (fun m ↦ eLpNorm (t2 m) p (μ.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hp' (fun m ↦
      (((measurable_step.comp_aemeasurable (hv m).aestronglyMeasurable.aemeasurable).sub
        (measurable_step.comp_aemeasurable hu₀.aestronglyMeasurable.aemeasurable))
          |>.aestronglyMeasurable.norm).mul hDu₀.aestronglyMeasurable.norm) hDu₀.norm
      (fun m ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hstep _ _)
    · filter_upwards [hae, hu₀.ae_weakFDeriv_eq_zero_of_eq 0] with x hx hx0
      rcases lt_trichotomy (u₀ x) 0 with h | h | h
      · have hev : ∀ᶠ m in atTop, t2 m x = 0 := by
          filter_upwards [hx.eventually (gt_mem_nhds h)] with m hm
          have hm : v m x < 0 := hm
          simp only [t2, step, ite_eq_right (not_lt.2 hm.le),
            ite_eq_right (not_lt.2 h.le), sub_self,
            abs_zero, zero_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
      · simp only [t2, hx0 h, norm_zero, mul_zero]
        exact tendsto_const_nhds
      · have hev : ∀ᶠ m in atTop, t2 m x = 0 := by
          filter_upwards [hx.eventually (lt_mem_nhds h)] with m hm
          have hm : 0 < v m x := hm
          simp only [t2, step, ite_eq_left hm, ite_eq_left h, sub_self, abs_zero, zero_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
  have hlim := ((h1.comp hns).comp hms.tendsto_atTop).add ht2
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun m ↦ ?_
  have hm1 := (hv m).weakFDeriv_posPart
  have hm0 := hu₀.weakFDeriv_posPart
  calc eLpNorm (fun x ↦ weakFDeriv μ Ω (fun y ↦ max (v m y) 0) x -
        weakFDeriv μ Ω (fun y ↦ max (u₀ y) 0) x) p (μ.restrict Ω)
      ≤ eLpNorm (fun x ↦ ‖weakFDeriv μ Ω (v m) x - weakFDeriv μ Ω u₀ x‖ + t2 m x) p
          (μ.restrict Ω) := by
        have hm :=
          (((hv m).posPart.memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub
            (hu₀.posPart.memLp_weakFDeriv le_rfl).aestronglyMeasurable)
        refine eLpNorm_mono_ae_real hm ?_
        filter_upwards [hm1, hm0] with x hx1 hx0
        rw [hx1, hx0]
        simp only [t2, step, Set.indicator, Set.mem_ofPred_eq]
        have hi := norm_le_insert' (weakFDeriv μ Ω (v m) x) (weakFDeriv μ Ω u₀ x)
        have hn := norm_nonneg (weakFDeriv μ Ω u₀ x)
        have hn' := norm_nonneg (weakFDeriv μ Ω (v m) x - weakFDeriv μ Ω u₀ x)
        split_ifs <;> simp only [sub_zero, zero_sub, norm_neg, sub_self, abs_one, abs_zero,
          abs_neg, one_mul, zero_mul, add_zero, norm_zero] <;> linarith
    _ ≤ eLpNorm (fun x ↦ weakFDeriv μ Ω (v m) x - weakFDeriv μ Ω u₀ x) p (μ.restrict Ω) +
          eLpNorm (t2 m) p (μ.restrict Ω) := by
        have hm := ((hv m).memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub
          hDu₀.aestronglyMeasurable
        exact (eLpNorm_add_le hp).trans_eq
          (congrArg (· + eLpNorm (t2 m) p (μ.restrict Ω)) (eLpNorm_norm _ hm))

end Continuity

/-! ### Truncation in `W₀^{1,p}` -/

section MemWkpZero

variable {p : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `0 ≤ k`, then the absolute value of `max (t - k) 0` is bounded above by the absolute value
of `t`. -/
private theorem abs_max_sub_zero_le {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : |max (t - k) 0| ≤ |t| := by
  rcases le_total (t - k) 0 with h | h
  · simp [h]
  · rw [max_eq_left h, abs_of_nonneg h, abs_of_nonneg (by linarith)]
    linarith

/-- **Truncation at a level `k ≥ 0` in `W₀^{1,p}`**: for `u ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`,
`(u - k)⁺ ∈ W₀^{1,p}(Ω)`. -/
theorem MemWkpZero.posPart_sub_const (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u)
    {k : ℝ} (hk : 0 ≤ k) : MemWkpZero μ Ω p 1 (fun x ↦ max (u x - k) 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hW := hu.memWkp
  have hDu := hW.hasWeakFDeriv_weakFDeriv le_rfl
  have hWk := hW.posPart_sub_const hk
  -- the `C¹` approximations `G n t = F_{εₙ}(t - k)` of `t ↦ (t - k)⁺`
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε : ∀ n, ε n ≠ 0 := fun n ↦ Nat.one_div_pos_of_nat.ne'
  set G : ℕ → ℝ → ℝ := fun n t ↦ posApprox (ε n) (t - k)
  have hGd : ∀ n t, HasDerivAt (G n) (posApproxDeriv (ε n) (t - k)) t := fun n t ↦
    (hasDerivAt_posApprox (hε n) (t - k)).comp_sub_const t k
  have hGc : ∀ n, ContDiff ℝ 1 (G n) := fun n ↦
    (contDiff_posApprox (hε n)).comp (contDiff_id.sub contDiff_const)
  have hGb : ∀ n t, |deriv (G n) t| ≤ 1 := fun n t ↦ by
    rw [(hGd n t).deriv]; exact abs_posApproxDeriv_le_one (hε n) _
  have hGb' : ∀ n y, ‖fderiv ℝ (G n) y‖ ≤ 1 := fun n y ↦ by
    rw [← norm_deriv_eq_norm_fderiv]; exact hGb n y
  have hG0 : ∀ n, G n 0 = 0 := fun n ↦ posApprox_of_nonpos (by linarith)
  have hGu : ∀ n, MemWkpZero μ Ω p 1 (fun x ↦ G n (u x)) := fun n ↦
    hu.comp_contDiff hp hp' (hGc n) (hGb' n) (hG0 n)
  have hGt : ∀ n t, |G n t| ≤ |t| := fun n t ↦ by
    have h := (lipschitzWith_of_norm_fderiv_le ((hGc n).differentiable one_ne_zero)
      (hGb' n)).norm_sub_le t 0
    simpa [hG0 n] using h
  refine memWkpZero_of_tendsto hp hGu hWk ?_ ?_
  · refine tendsto_eLpNorm_zero_of_dominated hp'
      (fun n ↦ (hGu n).memLp.aestronglyMeasurable.sub hWk.memLp.aestronglyMeasurable)
      (hW.memLp.norm.const_mul 2)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · simp only [Real.norm_eq_abs]
      linarith [abs_sub (G n (u x)) (max (u x - k) 0), hGt n (u x),
        abs_max_sub_zero_le hk (u x)]
    · have h := (tendsto_posApprox (u x - k)).sub_const (max (u x - k) 0)
      rwa [sub_self] at h
  -- the differentials
  have h1 : ∀ n, weakFDeriv μ Ω (fun x ↦ G n (u x)) =ᵐ[μ.restrict Ω]
      fun x ↦ deriv (G n) (u x) • weakFDeriv μ Ω u x := fun n ↦
    (hDu.comp_contDiff_real (hGc n) (hGb n)).weakFDeriv_ae_eq
  have h2 := hW.weakFDeriv_posPart_sub_const k
  refine tendsto_eLpNorm_zero_of_dominated hp' (fun n ↦
      ((hGu n).memWkp.memLp_weakFDeriv le_rfl).aestronglyMeasurable.sub
        (hWk.memLp_weakFDeriv le_rfl).aestronglyMeasurable)
    ((hW.memLp_weakFDeriv le_rfl).norm.const_mul 2) (fun n ↦ ?_) ?_
  · filter_upwards [h1 n, h2] with x hx1 hx2
    rw [hx1, hx2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, two_mul]
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hGb n _))
      (norm_indicator_le_norm_self _ _)
  · filter_upwards [ae_all_iff.2 h1, h2, hW.ae_weakFDeriv_eq_zero_of_eq k] with x hx1 hx2 hx3
    simp only [hx1, hx2, (fun n ↦ (hGd n (u x)).deriv)]
    rcases lt_trichotomy (u x) k with h | h | h
    · have hd : Tendsto (fun n ↦ posApproxDeriv (ε n) (u x - k)) atTop _ :=
        tendsto_posApproxDeriv (u x - k)
      rw [ite_eq_right (not_lt.2 (sub_nonpos.2 h.le))] at hd
      have := (hd.smul_const (weakFDeriv μ Ω u x)).sub_const (0 : E →L[ℝ] ℝ)
      simpa [Set.indicator, not_lt.2 h.le] using this
    · simp [hx3 h]
    · have hd : Tendsto (fun n ↦ posApproxDeriv (ε n) (u x - k)) atTop _ :=
        tendsto_posApproxDeriv (u x - k)
      rw [ite_eq_left (sub_pos.2 h)] at hd
      have := (hd.smul_const (weakFDeriv μ Ω u x)).sub_const (weakFDeriv μ Ω u x)
      simpa [Set.indicator, h] using this

namespace MemWkpZero

/-- **Positive part in `W₀^{1,p}`**: `u ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, implies
`u⁺ = max u 0 ∈ W₀^{1,p}(Ω)`. -/
theorem posPart (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) :
    MemWkpZero μ Ω p 1 (fun x ↦ max (u x) 0) :=
  (hu.posPart_sub_const hp hp' le_rfl).congr_ae (ae_of_all _ fun x ↦ by simp)

/-- **Negative part in `W₀^{1,p}`**: `u ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, implies
`u⁻ = max (-u) 0 ∈ W₀^{1,p}(Ω)`. -/
theorem negPart (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) :
    MemWkpZero μ Ω p 1 (fun x ↦ max (-u x) 0) :=
  hu.neg.posPart hp hp'

/-- **Absolute value in `W₀^{1,p}`**: `u ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, implies
`|u| ∈ W₀^{1,p}(Ω)`. -/
theorem abs (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) :
    MemWkpZero μ Ω p 1 (fun x ↦ |u x|) :=
  ((hu.posPart hp hp').add (hu.negPart hp hp')).congr_ae (ae_of_all _ fun x ↦ by
    simp only [Pi.add_apply]
    rcases le_total (u x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h, add_zero])

/-- **Minimum with a constant `c ≥ 0` in `W₀^{1,p}`**: `u ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, implies
`min u c ∈ W₀^{1,p}(Ω)`. -/
theorem min_const (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) {c : ℝ} (hc : 0 ≤ c) :
    MemWkpZero μ Ω p 1 (fun x ↦ min (u x) c) :=
  (hu.sub (hu.posPart_sub_const hp hp' hc)).congr_ae (ae_of_all _ fun x ↦ by
    simp only [Pi.sub_apply]
    rcases le_total (u x) c with h | h
    · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_zero]
    · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h, sub_sub_cancel])

/-- **Maximum with a constant `c ≤ 0` in `W₀^{1,p}`**: `u ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, implies
`max u c ∈ W₀^{1,p}(Ω)`. -/
theorem max_const (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) {c : ℝ} (hc : c ≤ 0) :
    MemWkpZero μ Ω p 1 (fun x ↦ max (u x) c) :=
  (hu.neg.min_const hp hp' (neg_nonneg.2 hc)).neg.congr_ae
    (ae_of_all _ fun x ↦ by simp [min_neg_neg])

/-- **Double truncation in `W₀^{1,p}`**: for `0 ≤ k ≤ h`, `u ∈ W₀^{1,p}(Ω)` and `1 ≤ p < ∞`,
`min ((u - k)⁺) (h - k) ∈ W₀^{1,p}(Ω)`. -/
theorem min_max_sub_const (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) {k h : ℝ}
    (hk : 0 ≤ k) (hkh : k ≤ h) :
    MemWkpZero μ Ω p 1 (fun x ↦ min (max (u x - k) 0) (h - k)) :=
  (hu.posPart_sub_const hp hp' hk).min_const hp hp' (sub_nonneg.2 hkh)

/-- **Maximum in `W₀^{1,p}`**: `u, v ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, imply
`max u v ∈ W₀^{1,p}(Ω)`. -/
theorem max (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) (hv : MemWkpZero μ Ω p 1 v) :
    MemWkpZero μ Ω p 1 (fun x ↦ max (u x) (v x)) :=
  (hv.add ((hu.sub hv).posPart hp hp')).congr_ae (ae_of_all _ fun x ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_right h, add_zero]
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_left h, add_sub_cancel])

/-- **Minimum in `W₀^{1,p}`**: `u, v ∈ W₀^{1,p}(Ω)`, `1 ≤ p < ∞`, imply
`min u v ∈ W₀^{1,p}(Ω)`. -/
theorem min (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : MemWkpZero μ Ω p 1 u) (hv : MemWkpZero μ Ω p 1 v) :
    MemWkpZero μ Ω p 1 (fun x ↦ min (u x) (v x)) :=
  (hu.neg.max hp hp' hv.neg).neg.congr_ae (ae_of_all _ fun x ↦ by simp [max_neg_neg])

end MemWkpZero

end MemWkpZero

end PDEResLib
