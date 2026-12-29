import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Evans's standard mollifier `η(x) = C exp(1/(|x|² − 1))`

(`pde_latex/PDE/Background/MeasureTheory/MollifiersAndConvolution.tex`, Definition
"Standard mollifier"; Evans, Appendix C.4.)

On a finite-dimensional real inner product space `E` the **standard mollifier** of Evans is

  `η(x) = C exp(1/(|x|² − 1))` for `|x| < 1`,  `η(x) = 0` for `|x| ≥ 1`,

with `C > 0` chosen so that `∫ η = 1`. We write it as `C · expNegInvGlue (1 − ‖x‖²)`, where
Mathlib's `expNegInvGlue s = exp(−1/s)` for `s > 0` and `0` for `s ≤ 0`
(`exp(−1/(1 − |x|²)) = exp(1/(|x|² − 1))`), which gives smoothness for free.

Main declarations (namespace `StandardMollifier`):
* `bump x = expNegInvGlue (1 − ‖x‖²)` — the unnormalised profile; `bump_eq` writes it as the
  textbook case distinction `if ‖x‖ < 1 then exp (1 / (‖x‖² − 1)) else 0` (`bump_real` for `ℝ`
  with `|x|`);
* `bump_nonneg`, `contDiff_bump` (`C^∞`), `tsupport_bump_subset` (`⊆ closedBall 0 1`),
  `hasCompactSupport_bump`, `integral_bump_pos` (for any open-positive, finite-on-compacts
  measure);
* `normConst μ = (∫ bump ∂μ)⁻¹` (`normConst_pos`) and the normalised mollifier
  `std μ x = normConst μ * bump x` with `std_nonneg`, `contDiff_std`, `tsupport_std_subset`,
  `hasCompactSupport_std`, `integral_std : ∫ std μ ∂μ = 1`;
* on `ℝ` (Lebesgue measure): `tsupport_std_subset_Icc` (`supp η ⊆ [−1, 1]`), `normConst_real`
  and `std_real` (the explicit formulas with `|x|`).
-/

open MeasureTheory Metric Set
open scoped ContDiff

namespace StandardMollifier

variable {E : Type*} [NormedAddCommGroup E]

/-- The unnormalised Evans profile `exp(1/(|x|² − 1))` for `|x| < 1`, `0` for `|x| ≥ 1`, written
as `expNegInvGlue (1 − ‖x‖²)`. -/
noncomputable def bump (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

/-- The textbook case distinction for `bump`. -/
theorem bump_eq (x : E) :
    bump x = if ‖x‖ < 1 then Real.exp (1 / (‖x‖ ^ 2 - 1)) else 0 := by
  unfold bump expNegInvGlue
  by_cases h : ‖x‖ < 1
  · have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [ite_eq_right (not_le.mpr h1), ite_eq_left h, one_div, neg_inv, neg_sub]
  · have h1 : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x, not_lt.mp h]
    rw [ite_eq_left h1, ite_eq_right h]

/-- `bump x` is nonnegative. -/
theorem bump_nonneg (x : E) : 0 ≤ bump x := expNegInvGlue.nonneg _

/-- `bump (0 : E)` is positive. -/
theorem bump_zero_pos : 0 < bump (0 : E) := by
  unfold bump; rw [norm_zero]; norm_num
  exact expNegInvGlue.pos_of_pos one_pos

/-- The support of `(bump : E → ℝ)` is contained in `closedBall 0 1`. -/
theorem support_bump_subset : Function.support (bump : E → ℝ) ⊆ closedBall 0 1 := by
  intro x hx
  rw [Function.mem_support, bump, Ne, expNegInvGlue.zero_iff_nonpos, not_le, sub_pos] at hx
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]

/-- The topological support of `(bump : E → ℝ)` is contained in `closedBall 0 1`. -/
theorem tsupport_bump_subset : tsupport (bump : E → ℝ) ⊆ closedBall 0 1 :=
  closure_minimal support_bump_subset isClosed_closedBall

/-- If `1 ≤ ‖x‖`, then `bump x` vanishes. -/
theorem bump_eq_zero_of_one_le {x : E} (hx : 1 ≤ ‖x‖) : bump x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

/-- `(bump : E → ℝ)` has compact support. -/
theorem hasCompactSupport_bump [ProperSpace E] : HasCompactSupport (bump : E → ℝ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) tsupport_bump_subset

/-- `bump ∈ C^∞(E)` on a real inner product space. -/
theorem contDiff_bump [InnerProductSpace ℝ E] : ContDiff ℝ ∞ (bump : E → ℝ) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

section Measure

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- `∫ bump ∂μ > 0`. -/
theorem integral_bump_pos : 0 < ∫ x, bump x ∂μ :=
  contDiff_bump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_bump bump_nonneg bump_zero_pos.ne'

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] in
/-- The normalising constant `C = (∫ bump ∂μ)⁻¹`. -/
noncomputable def normConst : ℝ := (∫ x, bump x ∂μ)⁻¹

/-- `normConst μ` is positive. -/
theorem normConst_pos : 0 < normConst μ := inv_pos.2 (integral_bump_pos μ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] in
/-- **Evans's standard mollifier** `η(x) = C exp(1/(|x|² − 1))` (`|x| < 1`), `0` (`|x| ≥ 1`),
normalised so that `∫ η ∂μ = 1`. -/
noncomputable def std (x : E) : ℝ := normConst μ * bump x

/-- `std μ x` is nonnegative. -/
theorem std_nonneg (x : E) : 0 ≤ std μ x := mul_nonneg (normConst_pos μ).le (bump_nonneg x)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] in
/-- `std μ` is smooth. -/
theorem contDiff_std : ContDiff ℝ ∞ (std μ) := contDiff_const.mul contDiff_bump

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts μ] in
/-- The support of `std μ` is contained in `closedBall 0 1`. -/
theorem support_std_subset : Function.support (std μ) ⊆ closedBall 0 1 :=
  (Function.support_mul_subset_right _ _).trans support_bump_subset

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts μ] in
/-- The topological support of `std μ` is contained in `closedBall 0 1`. -/
theorem tsupport_std_subset : tsupport (std μ) ⊆ closedBall 0 1 :=
  closure_minimal (support_std_subset μ) isClosed_closedBall

omit [BorelSpace E] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `std μ` has compact support. -/
theorem hasCompactSupport_std [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasCompactSupport (std μ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_std_subset μ)

/-- `∫ η ∂μ = 1`. -/
theorem integral_std : ∫ x, std μ x ∂μ = 1 := by
  unfold std
  rw [integral_const_mul, normConst, inv_mul_cancel₀ (integral_bump_pos μ).ne']

end Measure

/-! ### The one-dimensional case `E = ℝ` (Lebesgue measure) -/

/-- On `ℝ`: `bump x = exp(1/(x² − 1))` for `|x| < 1`, `0` for `|x| ≥ 1`. -/
theorem bump_real (x : ℝ) : bump x = if |x| < 1 then Real.exp (1 / (x ^ 2 - 1)) else 0 := by
  rw [bump_eq, Real.norm_eq_abs, sq_abs]

/-- On `ℝ`: `C = (∫ exp(1/(t² − 1)) 𝟙_{|t|<1} dt)⁻¹`. -/
theorem normConst_real :
    normConst (volume : Measure ℝ) =
      (∫ t, if |t| < 1 then Real.exp (1 / (t ^ 2 - 1)) else 0)⁻¹ := by
  simp only [normConst, bump_real]

/-- On `ℝ`: `η(x) = C exp(1/(x² − 1))` for `|x| < 1`, `0` for `|x| ≥ 1`. -/
theorem std_real :
    std (volume : Measure ℝ) = fun x ↦
      (∫ t, if |t| < 1 then Real.exp (1 / (t ^ 2 - 1)) else 0)⁻¹ *
        if |x| < 1 then Real.exp (1 / (x ^ 2 - 1)) else 0 := by
  funext x
  simp only [std, normConst, bump_real]

/-- On `ℝ` the support of the Evans mollifier lies in `[−1, 1]`. -/
theorem tsupport_std_subset_Icc : tsupport (std (volume : Measure ℝ)) ⊆ Icc (-1) 1 := by
  refine (tsupport_std_subset volume).trans ?_
  intro x hx
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx
  exact ⟨hx.1, hx.2⟩

end StandardMollifier
