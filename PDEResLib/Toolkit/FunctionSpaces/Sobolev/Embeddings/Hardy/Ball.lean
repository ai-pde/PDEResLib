import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Hardy.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.StarShaped
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian

/-!
# Hardy's inequality on a ball without support condition

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 3` with an additive
Haar measure `μ`, `r > 0` and `B = B(0, r)`. Every `u ∈ H¹(B) = W^{1,2}(B)` satisfies
`u / ‖x‖ ∈ L²(B)` and

  `∫_B u² / ‖x‖² ≤ C_n ∫_B (‖Du‖² + u² / r²)`,   `C_n = 2n / (n - 2) + 4 / (n - 2)²`,

with no condition on the support or the boundary values of `u` (compare
`PDEResLib.setIntegral_sq_div_norm_sq_le_of_tsupport_subset` for `u` supported in `B`).

## Main results

* `PDEResLib.inverseSquareBallConst n = 2n / (n - 2) + 4 / (n - 2)²`.
* `PDEResLib.setIntegral_sq_mul_div_le_ball`: the regularized estimate
  `∫_B u² ‖x‖² / (‖x‖² + ε)² ≤ C_n ∫_B (‖Du‖² + u² / r²)`.
* `PDEResLib.setIntegral_sq_div_norm_sq_le_ball`: Hardy's inequality on `B` for `u ∈ C¹(E)`.
* `PDEResLib.MemWkp.setIntegral_sq_div_norm_sq_le_ball`: **Hardy's inequality on `B` for
  `u ∈ W^{1,2}(B)`**.

## Implementation notes

* For `u ∈ C¹(E)` the inequality is `PDEResLib.setIntegral_sq_div_norm_sq_le_ball_add` with both
  constants enlarged to `C_n`.
* The density of `C^∞(B̄)` in `W^{1,2}(B)` (balls are convex,
  `MemWkp.exists_testFunction_tendsto_of_convex`) and
  `PDEResLib.integrable_sq_div_norm_sq_of_tendsto` give the Sobolev case.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace Distributions
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace PDEResLib

/-- The constant `C_n = 2n / (n - 2) + 4 / (n - 2)²` of Hardy's inequality on a ball (the
inequality `∫_B u² / ‖x‖² ≤ C_n ∫_B (‖Du‖² + u² / r²)` for the inverse-square weight). -/
def inverseSquareBallConst (n : ℕ) : ℝ := 2 * n / ((n : ℝ) - 2) + 4 / ((n : ℝ) - 2) ^ 2

/-- The constant in Hardy's inequality on a ball is positive for `n ≥ 3`. -/
theorem inverseSquareBallConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < inverseSquareBallConst n := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold inverseSquareBallConst
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A continuous function is in `L²` on every ball. -/
private theorem memLp_ball_of_continuous {G : Type*} [NormedAddCommGroup G]
    {g : E → G} (hg : Continuous g) (r : ℝ) :
    MemLp g 2 (μ.restrict (ball 0 r)) :=
  (memLp_restrict_of_continuousOn (isCompact_closedBall 0 r) hg.continuousOn).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The two constants of Hardy's inequality on a ball are at most `C_n`. -/
private theorem add_le_inverseSquareBallConst_mul (hn : 3 ≤ finrank ℝ E) {u : E → ℝ}
    {Du : E → E →L[ℝ] ℝ} (hu : MemLp u 2 μ) (hDu : MemLp Du 2 μ) (r : ℝ) :
    (2 / ((finrank ℝ E : ℝ) - 2)) ^ 2 * ∫ x, ‖Du x‖ ^ 2 ∂μ +
      2 * finrank ℝ E / ((finrank ℝ E : ℝ) - 2) * ((∫ x, u x ^ 2 ∂μ) / r ^ 2) ≤
        inverseSquareBallConst (finrank ℝ E) * ∫ x, (‖Du x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ := by
  have hc : 0 < (finrank ℝ E : ℝ) - 2 := sub_pos.2 (Nat.ofNat_lt_cast.2 hn)
  have h1 : 0 ≤ 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 2) * ∫ x, ‖Du x‖ ^ 2 ∂μ := by
    positivity
  have h2 : 0 ≤ 4 / ((finrank ℝ E : ℝ) - 2) ^ 2 * ((∫ x, u x ^ 2 ∂μ) / r ^ 2) := by positivity
  rw [integral_add (hDu.integrable_norm_pow two_ne_zero) (hu.integrable_sq.div_const _),
    integral_div, inverseSquareBallConst, div_pow]
  linarith

/-- **The regularized Hardy estimate on the ball**: for `u ∈ C¹(E)`, `n ≥ 3`, `r, ε > 0`,
`∫_B u² ‖x‖² / (‖x‖² + ε)² ≤ C_n ∫_B (‖Du‖² + u² / r²)`, `B = B(0, r)`. -/
theorem setIntegral_sq_mul_div_le_ball (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball 0 r, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂μ ≤
      inverseSquareBallConst (finrank ℝ E) *
        ∫ x in ball 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ :=
  (setIntegral_sq_mul_div_le_ball_add hn hr hu hε).trans (add_le_inverseSquareBallConst_mul hn
    (memLp_ball_of_continuous hu.continuous r)
    (memLp_ball_of_continuous (hu.continuous_fderiv one_ne_zero) r) r)

/-- **Hardy's inequality on a ball for `C¹` functions**, `n ≥ 3`, `r > 0`, without support
condition: `u² / ‖x‖²` is integrable on `B = B(0, r)` and
`∫_B u² / ‖x‖² ≤ C_n ∫_B (‖Du‖² + u² / r²)`, `C_n = inverseSquareBallConst n`. -/
theorem setIntegral_sq_div_norm_sq_le_ball (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) (ball 0 r) μ ∧
      ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
        inverseSquareBallConst (finrank ℝ E) *
          ∫ x in ball 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ :=
  (setIntegral_sq_div_norm_sq_le_ball_add hn hr hu).imp_right fun h ↦
    h.trans (add_le_inverseSquareBallConst_mul hn (memLp_ball_of_continuous hu.continuous r)
    (memLp_ball_of_continuous (hu.continuous_fderiv one_ne_zero) r) r)

/-! ### Sobolev functions -/

/-- **Hardy's inequality on a ball for `H¹`**: for `n = dim E ≥ 3`, `r > 0`, `B = B(0, r)` and
`u ∈ W^{1,2}(B)`, without any support or boundary condition, `u / ‖x‖ ∈ L²(B)` and
`∫_B u² / ‖x‖² ≤ C_n ∫_B (‖Du‖² + u² / r²)`, `C_n = 2n/(n - 2) + 4/(n - 2)²`, with `Du` the weak
differential. -/
theorem MemWkp.setIntegral_sq_div_norm_sq_le_ball (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : MemWkp μ ⟨ball 0 r, isOpen_ball⟩ 2 1 u) :
    MemLp (fun x ↦ u x / ‖x‖) 2 (μ.restrict (ball 0 r)) ∧
      ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤ inverseSquareBallConst (finrank ℝ E) *
        ∫ x in ball 0 r, (‖weakFDeriv μ ⟨ball 0 r, isOpen_ball⟩ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ := by
  set B : Opens E := ⟨ball 0 r, isOpen_ball⟩
  obtain ⟨φ, hφ⟩ := hu.exists_testFunction_tendsto_of_convex one_le_two ENNReal.ofNat_ne_top
    isBounded_ball (convex_ball 0 r)
  have huL : MemLp u 2 (μ.restrict (ball 0 r)) := hu.memLp
  have hDu : MemLp (weakFDeriv μ B u) 2 (μ.restrict (ball 0 r)) := hu.memLp_weakFDeriv le_rfl
  have hφc (n) : ContDiff ℝ 1 (φ n : E → ℝ) := (φ n).contDiff.of_le (by exact_mod_cast le_top)
  obtain ⟨hi, hle⟩ := integrable_sq_div_norm_sq_of_tendsto
    (fun n ↦ memLp_ball_of_continuous (hφc n).continuous r)
    (fun n ↦ memLp_ball_of_continuous ((hφc n).continuous_fderiv one_ne_zero) r) huL hDu
    ((hφ 0 zero_le_one).congr fun _ ↦ eLpNorm_iteratedFDeriv_zero_sub ..)
    ((hφ 1 le_rfl).congr fun _ ↦ eLpNorm_iteratedFDeriv_one_sub ..)
    (b := 2 * finrank ℝ E / ((finrank ℝ E : ℝ) - 2) / r ^ 2) fun n ↦ by
      simpa only [IntegrableOn, mul_div_assoc', mul_div_right_comm _ _ (r ^ 2)] using
        setIntegral_sq_div_norm_sq_le_ball_add (μ := μ) hn hr (hφc n)
  refine ⟨memLp_div_norm_of_integrable huL.aestronglyMeasurable hi, hle.trans ?_⟩
  rw [div_mul_eq_mul_div, ← mul_div_assoc']
  exact add_le_inverseSquareBallConst_mul hn huL hDu r

end PDEResLib
