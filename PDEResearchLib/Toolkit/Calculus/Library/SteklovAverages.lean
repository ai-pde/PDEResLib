import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.IntervalIntegrals

/-! ## L476: Steklov averages in one direction, smooth parametric interval integrals, continuity of translations in `Lᵖ`, smooth steps and Euclidean ball cutoffs -/

/-!
* `SmoothStep.*` — derivative bounds of `Real.smoothTransition` and its affine rescalings;
* `EuclideanBallCutoff.cutoff x₀ R` — a smooth cutoff on `EuclideanSpace ℝ (Fin n)`, `1` on `B_R(x₀)`,
  supported in `closedBall x₀ (3R/2)`, with `|Dη| ≤ C/R`;
* `L2Convergence.*` — `‖f‖_{L²}² = ∫ ‖f‖²` conversions;
* `ParametricIntervalIntegral.*` — `C^k`/`C^∞` dependence of `x ↦ ∫ₐᵇ F(x, s) ds` on the parameter;
* `Steklov.steklov` — the Steklov average `∫₀ʰ φ(q + σ e) dσ / h` of a `C_c^∞` function along a
  direction `e`: smoothness, derivative, support;
* `TranslationLp.*` — `‖f(· + v) − f‖_{Lᵖ} → 0` as `v → 0` on a locally compact group, the `L²`
  pairing continuity and the one-sided Lebesgue differentiation `h⁻¹∫₀ʰ g → g(0)`.

Adapted from `PDE/Background/CalculusMeasureTheory/{SmoothStepDerivatives,EuclideanBallSmoothCutoff,
L2ProductConvergence,ParametricIntervalIntegralSmooth,SteklovAverageSmooth}.lean` and
`PDE/Background/MeasureTheory/TranslationContinuityGroup.lean`.
-/


noncomputable section

/-! ### From `PDE/Background/CalculusMeasureTheory/SmoothStepDerivatives.lean` -/
namespace Library
open Filter Set Topology
open scoped ContDiff
namespace SmoothStep
/-- The smooth transition function from zero to one. -/
local notation "H" => Real.smoothTransition
/-- The derivative of `H` at `t` is `deriv H t`. -/
theorem hasDerivAt (t : ℝ) : HasDerivAt H (deriv H t) t :=
  (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) t).hasDerivAt
/-- The derivative of `H` is of differentiability order `k`. -/
theorem contDiff_deriv {k : ℕ∞} : ContDiff ℝ k (deriv H) := by
  have h : ContDiff ℝ ((k : WithTop ℕ∞) + 1) H := Real.smoothTransition.contDiff (n := k + 1)
  exact (contDiff_succ_iff_deriv.mp h).2.2
/-- The derivative of `H` is continuous. -/
theorem continuous_deriv : Continuous (deriv H) := (contDiff_deriv (k := 0)).continuous
/-- If `t < 0`, then the derivative of `H` at `t` vanishes. -/
theorem deriv_eq_zero_of_neg {t : ℝ} (ht : t < 0) : deriv H t = 0 := by
  have h : H =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]
/-- If `1 < t`, then the derivative of `H` at `t` vanishes. -/
theorem deriv_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) : deriv H t = 0 := by
  have h : H =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]
/-- A function vanishing on `(−∞,0)` and `(1,∞)` and continuous is globally bounded. -/
theorem exists_bound_of_vanish {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ t, t < 0 → g t = 0) (h1 : ∀ t, 1 < t → g t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |g t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [h0 t ht, abs_zero]; exact le_max_right _ _
    · rw [h1 t ht, abs_zero]; exact le_max_right _ _
/-- There exists `M : ℝ` such that `M` is nonnegative and for every `t`, the absolute value of
`deriv H t` is bounded above by `M`. -/
theorem exists_bound_deriv : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv H t| ≤ M :=
  exists_bound_of_vanish continuous_deriv (fun _ => deriv_eq_zero_of_neg)
    (fun _ => deriv_eq_zero_of_one_lt)
/-- The rescaled step `t ↦ H((t − R)/a)`: `0` for `t ≤ R`, `1` for `t ≥ R + a` (`a > 0`). -/
noncomputable def scaled (R a t : ℝ) : ℝ := H ((t - R) / a)
end SmoothStep
end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/EuclideanBallSmoothCutoff.lean` -/
namespace Library
open Set Filter Topology Function
open scoped ContDiff
namespace EuclideanBallCutoff
variable {n : ℕ}
/-- The real Euclidean space of dimension `n`. -/
local notation "E" => EuclideanSpace ℝ (Fin n)
/-- The smooth transition function from zero to one. -/
local notation "H" => Real.smoothTransition
/-- The argument `g(x) = (9 − 4‖x − x₀‖²/R²)/5` of the cutoff. -/
noncomputable def arg (x₀ : E) (R : ℝ) (x : E) : ℝ := (9 - 4 * ‖x - x₀‖ ^ 2 / R ^ 2) / 5
/-- The smooth cutoff `η = H ∘ g`: `1` on `B_R(x₀)`, `0` outside `closedBall x₀ (3R/2)`. -/
noncomputable def cutoff (x₀ : E) (R : ℝ) (x : E) : ℝ := H (arg x₀ R x)
/-- `arg x₀ R` is smooth. -/
theorem contDiff_arg (x₀ : E) (R : ℝ) : ContDiff ℝ ∞ (arg x₀ R) := by
  unfold arg
  have h1 : ContDiff ℝ ∞ (fun x : E => ‖x - x₀‖ ^ 2) :=
    ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)
  exact (contDiff_const.sub ((contDiff_const.mul h1).div_const _)).div_const _
/-- `cutoff x₀ R` is smooth. -/
theorem contDiff_cutoff (x₀ : E) (R : ℝ) : ContDiff ℝ ∞ (cutoff x₀ R) :=
  Real.smoothTransition.contDiff.comp (contDiff_arg x₀ R)
/-- `cutoff x₀ R x` is nonnegative. -/
theorem cutoff_nonneg (x₀ : E) (R : ℝ) (x : E) : 0 ≤ cutoff x₀ R x :=
  Real.smoothTransition.nonneg _
/-- `cutoff x₀ R x` is bounded above by `1`. -/
theorem cutoff_le_one (x₀ : E) (R : ℝ) (x : E) : cutoff x₀ R x ≤ 1 :=
  Real.smoothTransition.le_one _
/-- `η = 1` on the ball `B_R(x₀)`. -/
theorem cutoff_eq_one {x₀ : E} {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball x₀ R) :
    cutoff x₀ R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
  have hR2 : 0 < R ^ 2 := by positivity
  unfold arg
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5), le_sub_comm, div_le_iff₀ hR2]
  nlinarith
/-- `η = 0` outside `closedBall x₀ (3R/2)`. -/
theorem cutoff_eq_zero {x₀ : E} {R : ℝ} (hR : 0 < R) {x : E} (hx : 3 * R / 2 ≤ ‖x - x₀‖) :
    cutoff x₀ R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : (3 * R / 2) ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
    have : 0 ≤ 3 * R / 2 := by positivity
    nlinarith
  have hR2 : 0 < R ^ 2 := by positivity
  unfold arg
  rw [div_nonpos_iff]
  right
  refine ⟨?_, by norm_num⟩
  rw [sub_nonpos, le_div_iff₀ hR2]
  nlinarith
/-- If `0 < R`, then the support of `cutoff x₀ R` is contained in `Metric.closedBall x₀ (3 * R /
2)`. -/
theorem support_cutoff_subset {x₀ : E} {R : ℝ} (hR : 0 < R) :
    support (cutoff x₀ R) ⊆ Metric.closedBall x₀ (3 * R / 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  exact hx (cutoff_eq_zero hR (le_of_lt (not_le.mp h)))
/-- If `0 < R`, then the topological support of `cutoff x₀ R` is contained in `Metric.closedBall
x₀ (3 * R / 2)`. -/
theorem tsupport_cutoff_subset {x₀ : E} {R : ℝ} (hR : 0 < R) :
    tsupport (cutoff x₀ R) ⊆ Metric.closedBall x₀ (3 * R / 2) :=
  closure_minimal (support_cutoff_subset hR) Metric.isClosed_closedBall
/-- The derivative of the argument `g`. -/
theorem hasFDerivAt_arg (x₀ : E) {R : ℝ} (hR : 0 < R) (x : E) :
    HasFDerivAt (arg x₀ R)
      ((-(4 / R ^ 2) / 5) • ((2 : ℝ) • (innerSL ℝ (x - x₀)))) x := by
  have h1 := ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have h2 := (h1.const_mul (4 / (5 * R ^ 2) : ℝ)).const_sub (9 / 5 : ℝ)
  have heq : arg x₀ R = fun y => 9 / 5 - 4 / (5 * R ^ 2) * ‖y - x₀‖ ^ 2 := by
    funext y; unfold arg; field_simp
  rw [heq]
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext v
  simp [div_eq_mul_inv]
  all_goals (try (left; ring))
/-- Chain rule for the cutoff. -/
theorem hasFDerivAt_cutoff (x₀ : E) {R : ℝ} (hR : 0 < R) (x : E) :
    HasFDerivAt (cutoff x₀ R)
      (deriv H (arg x₀ R x) • ((-(4 / R ^ 2) / 5) • ((2 : ℝ) • (innerSL ℝ (x - x₀))))) x :=
  (SmoothStep.hasDerivAt (arg x₀ R x)).comp_hasFDerivAt x (hasFDerivAt_arg x₀ hR x)
/-- **Gradient bound**: `|∂ᵢη(x)| ≤ C / R` with `C = 12 M / 5`, `M` a bound for `|H'|`. -/
theorem abs_fderiv_cutoff_le {M : ℝ} (hM : ∀ t, |deriv H t| ≤ M) (x₀ : E) {R : ℝ} (hR : 0 < R)
    (x : E) (i : Fin n) :
    |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ (12 * M / 5) / R := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [(hasFDerivAt_cutoff x₀ hR x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [abs_mul, abs_mul, abs_mul]
  by_cases hx : ‖x - x₀‖ ≤ 3 * R / 2
  · have hin : |inner ℝ (x - x₀) (EuclideanSpace.single i (1 : ℝ))| ≤ ‖x - x₀‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [this, mul_one]
    have hR2 : 0 < R ^ 2 := by positivity
    have h4 : |(-(4 / R ^ 2) / 5 : ℝ)| = 4 / R ^ 2 / 5 := by
      rw [abs_of_neg (by apply div_neg_of_neg_of_pos _ (by norm_num); exact neg_neg_of_pos (by positivity))]
      ring
    rw [h4, abs_two]
    have hc : 0 ≤ 4 / R ^ 2 / 5 * 2 := by positivity
    calc |deriv H (arg x₀ R x)| * (4 / R ^ 2 / 5 * (2 * |inner ℝ (x - x₀) (EuclideanSpace.single i (1:ℝ))|))
        ≤ M * (4 / R ^ 2 / 5 * (2 * (3 * R / 2))) := by
          apply mul_le_mul (hM _) _ (by positivity) hM0
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hin.trans hx) hc
      _ = (12 * M / 5) / R := by field_simp; ring
  · rw [not_le] at hx
    have h0 : deriv H (arg x₀ R x) = 0 := by
      apply SmoothStep.deriv_eq_zero_of_neg
      have h1 : (3 * R / 2) ^ 2 < ‖x - x₀‖ ^ 2 := by
        have : 0 ≤ 3 * R / 2 := by positivity
        nlinarith
      have hR2 : 0 < R ^ 2 := by positivity
      unfold arg
      rw [div_neg_iff]
      right
      refine ⟨?_, by norm_num⟩
      rw [sub_neg, lt_div_iff₀ hR2]
      nlinarith
    rw [h0, abs_zero, zero_mul]
    exact div_nonneg (by linarith) hR.le
/-- **Existence of a universal gradient constant**: there is `C ≥ 0` (depending only on the smooth
step `H`) such that `|∂ᵢ (cutoff x₀ R) x| ≤ C / R` for all `x₀`, `R > 0`, `x`, `i`. -/
theorem exists_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ (x : E) (i : Fin n),
      |fderiv ℝ (cutoff x₀ R) x (EuclideanSpace.single i (1 : ℝ))| ≤ C / R := by
  obtain ⟨M, hM0, hM⟩ := SmoothStep.exists_bound_deriv
  exact ⟨12 * M / 5, by positivity, fun x₀ R hR x i => abs_fderiv_cutoff_le hM x₀ hR x i⟩
end EuclideanBallCutoff
end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/L2ProductConvergence.lean` -/
namespace Library
open MeasureTheory Filter Topology
open scoped ENNReal
namespace L2Convergence
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E]
/-- `‖f‖_{L²(μ)} = √(∫ ‖f‖²)` for `f ∈ L²(μ)`. -/
theorem toReal_eLpNorm_two_eq_sqrt_integral_norm_sq {f : α → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by simp
  rw [h2, Real.sqrt_eq_rpow, one_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
/-- `∫ ‖f‖² = ‖f‖_{L²}²` for `f ∈ L²(μ)`. -/
theorem integral_norm_sq_eq_sq_toReal_eLpNorm_two {f : α → E} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf,
    Real.sq_sqrt (integral_nonneg fun x => by positivity)]
end L2Convergence
end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/ParametricIntervalIntegralSmooth.lean` -/
namespace Library
open MeasureTheory Metric Filter Topology Set intervalIntegral
open scoped ContDiff
set_option linter.unusedSectionVars false
namespace ParametricIntervalIntegral
universe uE uG
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
section General
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set E} {F : E × ℝ → G} {x₀ : E} {a b : ℝ}
/-- **Continuity of a parametric interval integral** on `U`. -/
theorem continuousOn_intervalIntegral (hU : IsOpen U) (hF : ContinuousOn F (U ×ˢ univ))
    (a b : ℝ) : ContinuousOn (fun x => ∫ y in a..b, F (x, y)) U :=
  fun _ hx => (continuousAt_intervalIntegral hU hF hx a b).continuousWithinAt
/-- The partial derivative in the parameter, `∂ₓF(p) = DF(p) ∘ inl`. -/
theorem hasFDerivAt_slice_fst (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) {x : E}
    (hx : x ∈ U) (y : ℝ) :
    HasFDerivAt (fun x => F (x, y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have hd : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    ((hF.differentiableOn one_ne_zero).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).hasFDerivAt
  exact hd.comp x (hasFDerivAt_prodMk_left x y)
/-- The partial derivative `p ↦ DF(p) ∘ inl` of a `Cⁿ⁺¹` integrand is jointly `Cⁿ` on `U × ℝ`. -/
theorem contDiffOn_fderiv_comp_inl (hU : IsOpen U) {n : ℕ}
    (hF : ContDiffOn ℝ (n + 1) F (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ))
      (U ×ˢ univ) :=
  (hF.fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp contDiffOn_const
/-- **Differentiation under the integral sign** over a compact interval: for `F ∈ C¹(U × ℝ)`,
`D_x ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x₀, y) dy` at every `x₀ ∈ U`. -/
theorem hasFDerivAt_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    HasFDerivAt (fun x => ∫ y in a..b, F (x, y))
      (∫ y in a..b, (fderiv ℝ F (x₀, y)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  set Φ : E × ℝ → E →L[ℝ] G := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    with hΦ
  have hΦc : ContinuousOn Φ (U ×ˢ univ) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp continuousOn_const
  obtain ⟨ρ, hρ, hρU⟩ := exists_closedBall_subset hU hx₀
  obtain ⟨M, hM⟩ := exists_bound_closedBall_uIcc hΦc hρU a b
  have hball : ball x₀ ρ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hρ
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => F (x, y)) (F' := fun x y => Φ (x, y)) (bound := fun _ => M) hball
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (continuous_slice_snd hF.continuousOn hx).aestronglyMeasurable
  · exact (continuous_slice_snd hF.continuousOn hx₀).intervalIntegrable a b
  · exact (continuous_slice_snd hΦc hx₀).aestronglyMeasurable
  · exact Eventually.of_forall fun y hy x hx =>
      hM x (ball_subset_closedBall hx) y (uIoc_subset_uIcc hy)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y _ x hx =>
      hasFDerivAt_slice_fst hU hF (hρU (ball_subset_closedBall hx)) y
/-- The parametric integral of a `C¹` integrand is differentiable on `U`. -/
theorem differentiableOn_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (a b : ℝ) : DifferentiableOn ℝ (fun x => ∫ y in a..b, F (x, y)) U :=
  fun _ hx => (hasFDerivAt_intervalIntegral hU hF hx a b).differentiableAt.differentiableWithinAt
end General
section Smooth
variable {U : Set E} {a b : ℝ}
/-- Induction engine for `Cⁿ` regularity, quantified over the target space so that the induction
closes (differentiating produces an integrand with values in `E →L[ℝ] G`). -/
theorem contDiffOn_intervalIntegral_aux (hU : IsOpen U) (a b : ℝ) (n : ℕ) :
    ∀ (G : Type (max uE uG)) [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E × ℝ → G),
      ContDiffOn ℝ n F (U ×ˢ univ) → ContDiffOn ℝ n (fun x => ∫ y in a..b, F (x, y)) U := by
  induction n with
  | zero =>
    intro G _ _ F hF
    rw [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    exact continuousOn_intervalIntegral hU hF a b
  | succ n ih =>
    intro G _ _ F hF
    have hF1 : ContDiffOn ℝ 1 F (U ×ˢ univ) := hF.of_le (by exact_mod_cast Nat.le_add_left 1 n : (1 : WithTop ℕ∞) ≤ (n + 1 : ℕ))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨differentiableOn_intervalIntegral hU hF1 a b, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · have hint := ih (E →L[ℝ] G) (fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ))
        (contDiffOn_fderiv_comp_inl hU (by exact_mod_cast hF))
      refine hint.congr fun x hx => ?_
      exact (hasFDerivAt_intervalIntegral hU hF1 hx a b).fderiv
end Smooth
end ParametricIntervalIntegral
end Library

/-! ### From `PDE/Background/CalculusMeasureTheory/SteklovAverageSmooth.lean` -/
namespace Library
open MeasureTheory Set Filter Topology intervalIntegral Function
open scoped ContDiff
set_option linter.unusedSectionVars false
namespace Steklov
universe uG uF
variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace G]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end Steklov
end Library

/-! ### From `PDE/Background/MeasureTheory/TranslationContinuityGroup.lean` -/
namespace Library
open MeasureTheory ENNReal Filter Topology Metric Set
set_option linter.unusedSectionVars false
namespace TranslationLp
variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G}
end TranslationLp
end Library

end
