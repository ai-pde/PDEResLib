import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothStepDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Cutoff functions between concentric balls with a gradient bound

On a finite-dimensional real normed space `E`, for `ρ < r` and every center `x₀` there is a smooth
function `ζ` with compact support in `B(x₀, r)`, `ζ = 1` on `B(x₀, ρ)`, `0 ≤ ζ ≤ 1` and
`‖Dζ‖ ≤ 4 / (r - ρ)`. It is the convolution of a piecewise linear cutoff with a normalized bump
function. These are the cutoffs of Caccioppoli inequalities and De Giorgi–Nash–Moser iterations.

## Main results

* `PDEResLib.lipschitzWith_normed_convolution`: convolution with a normalized bump function
  preserves the Lipschitz constant.
* `PDEResLib.exists_cutoff_ball_of_finiteDimensional`: the cutoffs on a normed space.
* `PDEResLib.exists_cutoff_ball`: the same cutoffs on an inner product space, in the form with a
  constant `C₀`.
* `PDEResLib.exists_cutoff_half_ball`: in any finite-dimensional normed space, cutoffs between
  `B(x₀, r/2)` and `B(x₀, r)` with `‖Dζ‖ ≤ M / r`.
* `PDEResLib.exists_bound_deriv_smoothTransition`: `σ'` is bounded.
-/

open MeasureTheory Set Metric
open scoped NNReal ContDiff Convolution

namespace PDEResLib

/-- The derivative of Mathlib's smooth transition function is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M :=
  SmoothStep.exists_bound_deriv

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convolution with a normalized bump function preserves the Lipschitz constant. -/
theorem lipschitzWith_normed_convolution [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E)) {g : E → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) :
    LipschitzWith L (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) := by
  have hi (x : E) : Integrable (fun t ↦ φ.normed μ t * g (x - t)) μ :=
    (φ.continuous_normed.mul (hg.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  refine .of_dist_le_mul fun x y ↦ ?_
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, dist_eq_norm]
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (L * ‖x - y‖))
    (.of_forall fun t ↦ ?_)).trans_eq (by rw [integral_mul_const, φ.integral_normed, one_mul])
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
  refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed _)
  simpa [dist_eq_norm] using hg.dist_le_mul (x - t) (y - t)

/-- **Cutoffs between concentric balls of a normed space**: for `ρ < r` there is a smooth function
with values in `[0, 1]` and compact support in `B(x₀, r)`, equal to `1` on `B(x₀, ρ)`, with
`‖Dζ‖ ≤ 4 / (r - ρ)`. -/
theorem exists_cutoff_ball_of_finiteDimensional (x₀ : E) {ρ r : ℝ} (h : ρ < r) :
    ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ ball x₀ r ∧
      (∀ x ∈ ball x₀ ρ, ζ x = 1) ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, ‖fderiv ℝ ζ x‖ ≤ 4 / (r - ρ) := by
  borelize E
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ r = ρ + 4 * δ := ⟨(r - ρ) / 4, by linarith, by ring⟩
  let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let g (x : E) : ℝ := thickenedIndicator hδ (ball x₀ (ρ + δ)) x
  have hg : LipschitzWith δ.toNNReal⁻¹ g := lipschitzWith_thickenedIndicator hδ _
  have h1 {x : E} (hx : x ∈ ball x₀ ρ) {y : E} (hy : y ∈ ball x δ) : g y = 1 := by
    have : dist y x₀ < ρ + δ := by linarith [dist_triangle y x x₀, mem_ball.1 hx, mem_ball.1 hy]
    exact congrArg NNReal.toReal (thickenedIndicator_one hδ _ (mem_ball.2 this))
  have h0 {x : E} (hx : x ∉ closedBall x₀ (ρ + 3 * δ)) {y : E} (hy : y ∈ ball x δ) : g y = 0 := by
    have : y ∉ thickening δ (ball x₀ (ρ + δ)) := fun h ↦ hx <| by
      have := mem_ball.1 (thickening_ball x₀ δ (ρ + δ) h)
      have := mem_ball'.1 hy
      exact (dist_triangle x y x₀).trans (by linarith)
    exact congrArg NNReal.toReal (thickenedIndicator_zero hδ _ this)
  let ζ := φ.normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] g
  have hζ {x : E} {c : ℝ} (hc : ∀ y ∈ ball x δ, g y = c) : ζ x = c :=
    (φ.normed_convolution_eq_right fun y hy ↦
      (hc y hy).trans (hc x (mem_ball_self hδ)).symm).trans (hc x (mem_ball_self hδ))
  have hs : tsupport ζ ⊆ closedBall x₀ (ρ + 3 * δ) := closure_minimal
    (fun x hx ↦ by_contra fun h ↦ hx (hζ fun _ ↦ h0 h)) isClosed_closedBall
  refine ⟨ζ, φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.continuous.locallyIntegrable, (isCompact_closedBall x₀ _).of_isClosed_subset
      (isClosed_tsupport ζ) hs, hs.trans (closedBall_subset_ball (by linarith)),
    fun x hx ↦ hζ fun _ ↦ h1 hx, fun x ↦ ⟨integral_nonneg fun t ↦ mul_nonneg
      (φ.nonneg_normed t) (NNReal.coe_nonneg _), ?_⟩, fun x ↦ ?_⟩
  · refine (integral_mono_of_nonneg (.of_forall fun t ↦ mul_nonneg (φ.nonneg_normed t)
      (NNReal.coe_nonneg _)) φ.integrable_normed (.of_forall fun t ↦
        mul_le_of_le_one_right (φ.nonneg_normed t)
          (mod_cast thickenedIndicator_le_one hδ _ _))).trans_eq φ.integral_normed
  · refine (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_normed_convolution φ hg)).trans_eq ?_
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le]
    field_simp
    ring

end NormedSpace

/-- **Cutoffs on balls of a normed space**: there is `M ≥ 0` such that for all `x₀ ∈ E`, `r > 0`
there is `ζ ∈ C^∞(E)` with `0 ≤ ζ ≤ 1`, `ζ = 1` on `B(x₀, r/2)`, `ζ = 0` outside `B(x₀, r)` and
`‖Dζ‖ ≤ M / r`. -/
theorem exists_cutoff_half_ball (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball x₀ (r / 2), ζ x = 1) ∧
        (∀ x ∉ ball x₀ r, ζ x = 0) ∧ ∀ x, ‖fderiv ℝ ζ x‖ ≤ M / r := by
  refine ⟨8, by norm_num, fun x₀ r hr ↦ ?_⟩
  obtain ⟨ζ, h1, -, h3, h4, h5, h6⟩ := exists_cutoff_ball_of_finiteDimensional x₀ (half_lt_self hr)
  refine ⟨ζ, h1, h5, h4, fun x hx ↦ image_eq_zero_of_notMem_tsupport (notMem_subset h3 hx),
    fun x ↦ (h6 x).trans_eq ?_⟩
  field_simp
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutoffs between concentric balls**: there is a universal `C₀ ≥ 0` such that for every
`x₀ ∈ E` and `0 ≤ ρ < r` there is `ζ ∈ C_c^∞(B(x₀, r))` with `ζ = 1` on `B(x₀, ρ)`, `0 ≤ ζ ≤ 1` and
`‖Dζ(x)‖ ≤ C₀ / (r - ρ)` for all `x`. -/
theorem exists_cutoff_ball :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x₀ : E) {ρ r : ℝ}, 0 ≤ ρ → ρ < r →
      ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ ball x₀ r ∧
        (∀ x ∈ ball x₀ ρ, ζ x = 1) ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
        ∀ x, ‖fderiv ℝ ζ x‖ ≤ C₀ / (r - ρ) :=
  ⟨4, by norm_num, fun x₀ _ _ _ h ↦ exists_cutoff_ball_of_finiteDimensional x₀ h⟩

end PDEResLib
