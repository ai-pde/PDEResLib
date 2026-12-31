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
* `PDEResLib.integral_fderiv_apply_self_eq`: `∫ Dw(x) x = -n ∫ w` for `w ∈ C¹_c(E)` (`div x = n`).
* `PDEResLib.setIntegral_identity_ball`: for `u ∈ C¹(E)` and `ε > 0`, the regularized identity
  `∫_B u² ((n-2)‖x‖² + nε)/(‖x‖² + ε)² - n/(r² + ε) ∫_B u²
    = -∫_B 2u Du(x)(x) (1/(‖x‖² + ε) - 1/(r² + ε))`
  (the divergence theorem for `u² x (1/(‖x‖² + ε) - 1/(r² + ε))`, whose normal component vanishes
  on `∂B`).
* `PDEResLib.setIntegral_sq_mul_div_le_ball`: the regularized estimate
  `∫_B u² ‖x‖² / (‖x‖² + ε)² ≤ C_n ∫_B (‖Du‖² + u² / r²)`.
* `PDEResLib.integrable_sq_div_norm_sq_of_forall_le`: the passage `ε ↓ 0` (monotone convergence).
* `PDEResLib.setIntegral_sq_div_norm_sq_le_ball`: Hardy's inequality on `B` for `u ∈ C¹(E)`.
* `PDEResLib.MemWkp.setIntegral_sq_div_norm_sq_le_ball`: **Hardy's inequality on `B` for
  `u ∈ W^{1,2}(B)`**.

## Implementation notes

* The divergence theorem on `B` is avoided: the identity is integration by parts on `E` for the
  compactly supported weights `ζ_k u²`, with cutoffs `ζ_k ∈ C_c^∞(B)` equal to `1` on
  `B(0, r - δ_k)` and `‖Dζ_k‖ ≤ C₀ / δ_k`. The error term `∫ u² Dζ_k(x)(x) ψ` is bounded by
  `2C₀/ε ∫_{r - δ_k < ‖x‖ < r} u²`, since the field factor `ψ = 1/(‖x‖² + ε) - 1/(r² + ε)` is
  `O(δ_k)` there; dominated convergence as `δ_k → 0` gives the identity.
* From the identity, `|2u Du(x)(x) ψ| ≤ t u² ‖x‖²/(‖x‖² + ε)² + ‖Du‖²/t` with `t = (n - 2)/2` gives
  the regularized estimate; the density of `C^∞(B̄)` in `W^{1,2}(B)` (balls are convex,
  `MemWkp.exists_testFunction_tendsto_of_convex`) and Fatou's lemma give the Sobolev case.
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

/-! ### Integration by parts against the field `x` -/

/-- **`div x = n`**: `∫ Dw(x) x = -n ∫ w` for `w ∈ C¹_c(E)`. -/
theorem integral_fderiv_apply_self_eq {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) :
    ∫ x, fderiv ℝ w x x ∂μ = -(finrank ℝ E : ℝ) * ∫ x, w x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hrepr : ∀ x, fderiv ℝ w x x = ∑ i, ⟪b i, x⟫ * fderiv ℝ w x (b i) := fun x ↦
    calc fderiv ℝ w x x = fderiv ℝ w x (∑ i, ⟪b i, x⟫ • b i) := by rw [b.sum_repr']
      _ = _ := by simp [map_sum, map_smul, smul_eq_mul]
  have hDw : ∀ i, Continuous fun x ↦ fderiv ℝ w x (b i) := fun i ↦
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : ∀ i, Integrable (fun x ↦ ⟪b i, x⟫ * fderiv ℝ w x (b i)) μ := fun i ↦
    ((continuous_const.inner continuous_id).mul (hDw i)).integrable_of_hasCompactSupport
      (hwc.fderiv_apply ℝ (b i)).mul_left
  have hibp : ∀ i, ∫ x, ⟪b i, x⟫ * fderiv ℝ w x (b i) ∂μ = -∫ x, w x ∂μ := fun i ↦ by
    have h := integral_mul_fderiv_eq_neg_of_hasCompactSupport (μ := μ)
      (f := fun y ↦ ⟪b i, y⟫) ((innerSL ℝ (b i)).contDiff) hw hwc (b i)
    rw [h]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have : fderiv ℝ (fun y ↦ ⟪b i, y⟫) x = innerSL ℝ (b i) := (innerSL ℝ (b i)).fderiv
    simp [this, b.orthonormal.1 i]
  simp_rw [hrepr]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hibp]
  simp [Finset.card_univ]

/-- **The regularized identity on `E` for compactly supported weights**: for `w ∈ C¹_c(E)`,
`ε, r > 0` and `ψ(x) = 1/(‖x‖² + ε) - 1/(r² + ε)`,
`∫ w ((n-2)‖x‖² + nε)/(‖x‖² + ε)² - n/(r² + ε) ∫ w = -∫ Dw(x)(x) ψ(x)`. -/
theorem integral_mul_div_sub_eq {w : E → ℝ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (hr : 0 < r) :
    ∫ x, w x * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) / (‖x‖ ^ 2 + ε) ^ 2 ∂μ -
        finrank ℝ E / (r ^ 2 + ε) * ∫ x, w x ∂μ =
      -∫ x, fderiv ℝ w x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)) ∂μ := by
  have h1 := integral_mul_div_norm_sq_add_sq_eq (μ := μ) hw hwc hε
  have h2 := integral_fderiv_apply_self_eq (μ := μ) hw hwc
  have hDw : Continuous fun x ↦ fderiv ℝ w x x :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hsupp : HasCompactSupport fun x ↦ fderiv ℝ w x x :=
    (hwc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [h])
  have hpos : ∀ x : E, 0 < ‖x‖ ^ 2 + ε := fun x ↦ by positivity
  have hi1 : Integrable (fun x ↦ fderiv ℝ w x x / (‖x‖ ^ 2 + ε)) μ :=
    (hDw.div ((continuous_norm.pow 2).add continuous_const) fun x ↦ (hpos x).ne')
      |>.integrable_of_hasCompactSupport (hsupp.mono fun x hx h ↦ hx (by simp [h]))
  have hi2 : Integrable (fun x ↦ fderiv ℝ w x x) μ := hDw.integrable_of_hasCompactSupport hsupp
  have hr2 : r ^ 2 + ε ≠ 0 := by positivity
  rw [h1]
  have e : ∫ x, fderiv ℝ w x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)) ∂μ =
      ∫ x, fderiv ℝ w x x / (‖x‖ ^ 2 + ε) ∂μ - (r ^ 2 + ε)⁻¹ * ∫ x, fderiv ℝ w x x ∂μ := by
    rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    field_simp
  rw [e, h2]
  field_simp
  ring

/-! ### The identity on the ball -/

omit [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous function is integrable on every ball around `0`. -/
private theorem integrableOn_ball_of_continuous [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : Continuous h) (r : ℝ)
    [IsFiniteMeasureOnCompacts μ] : IntegrableOn h (ball 0 r) μ :=
  (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The cutoffs `ζ_k ∈ C_c^∞(B(0, r))`, `ζ_k = 1` on `B(0, r - r/(k+2))`, converge to the indicator
of `B(0, r)`: `∫ ζ_k h → ∫_{B(0, r)} h` for continuous `h`. -/
private theorem tendsto_integral_cutoff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {ζ : ℕ → E → ℝ}
    (hζc : ∀ k, Continuous (ζ k)) (hζs : ∀ k, tsupport (ζ k) ⊆ ball 0 r)
    (hζ1 : ∀ k : ℕ, ∀ x ∈ ball (0 : E) (r - r / ((k : ℝ) + 2)), ζ k x = 1)
    (hζI : ∀ k x, ζ k x ∈ Icc (0 : ℝ) 1) {h : E → ℝ} (hh : Continuous h) :
    Tendsto (fun k ↦ ∫ x, ζ k x * h x ∂μ) atTop (𝓝 (∫ x in ball 0 r, h x ∂μ)) := by
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence ((ball 0 r).indicator fun x ↦ |h x|)
    (fun k ↦ ((hζc k).mul hh).aestronglyMeasurable)
    ((integrableOn_ball_of_continuous hh.abs r).integrable_indicator measurableSet_ball)
    (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · by_cases hx : x ∈ ball (0 : E) r
    · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hζI k x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hζI k x).2
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hζs k h'),
        zero_mul, norm_zero]
  · by_cases hx : x ∈ ball (0 : E) r
    · rw [indicator_of_mem hx]
      have hd : ‖x‖ < r := by simpa using hx
      have hlim : Tendsto (fun k : ℕ ↦ r - r / ((k : ℝ) + 2)) atTop (𝓝 (r - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      rw [sub_zero] at hlim
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually (lt_mem_nhds hd)] with k hk
      rw [hζ1 k x (by simpa using hk), one_mul]
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hζs k h'), zero_mul]

/-- **The regularized identity on the ball**: for `u ∈ C¹(E)`, `r, ε > 0`, `B = B(0, r)`,
`∫_B u² ((n-2)‖x‖² + nε)/(‖x‖² + ε)² - n/(r² + ε) ∫_B u²
  = -∫_B 2u Du(x)(x) (1/(‖x‖² + ε) - 1/(r² + ε))`. -/
theorem setIntegral_identity_ball {r : ℝ} (hr : 0 < r) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball 0 r, u x ^ 2 * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
        (‖x‖ ^ 2 + ε) ^ 2 ∂μ - finrank ℝ E / (r ^ 2 + ε) * ∫ x in ball 0 r, u x ^ 2 ∂μ =
      -∫ x in ball 0 r, 2 * u x * fderiv ℝ u x x * (1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)) ∂μ := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := E)
  have hδ : ∀ k : ℕ, 0 < r / ((k : ℝ) + 2) := fun k ↦ by positivity
  choose ζ hζd hζc hζs hζ1 hζI hζD using fun k : ℕ ↦
    hcut 0 (ρ := r - r / ((k : ℝ) + 2)) (r := r)
      (sub_nonneg.2 (div_le_self hr.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))
      (by linarith [hδ k])
  have hζ1' : ∀ k, ContDiff ℝ 1 (ζ k) := fun k ↦ (hζd k).of_le (by exact_mod_cast le_top)
  have hζcont : ∀ k, Continuous (ζ k) := fun k ↦ (hζd k).continuous
  set ψ : E → ℝ := fun x ↦ 1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)
  have hpos : ∀ x : E, 0 < ‖x‖ ^ 2 + ε := fun x ↦ by positivity
  have hψc : Continuous ψ := (continuous_const.div ((continuous_norm.pow 2).add continuous_const)
    fun x ↦ (hpos x).ne').sub continuous_const
  set A : E → ℝ := fun x ↦ (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
    (‖x‖ ^ 2 + ε) ^ 2
  have hAc : Continuous A := ((continuous_const.mul (continuous_norm.pow 2)).add
    continuous_const).div (((continuous_norm.pow 2).add continuous_const).pow 2)
    fun x ↦ (pow_pos (hpos x) 2).ne'
  have hDu : Continuous fun x ↦ fderiv ℝ u x x :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_id
  -- the identity for the weights `ζ_k u²`
  have hderiv : ∀ k x, fderiv ℝ (fun y ↦ ζ k y * u y ^ 2) x x =
      ζ k x * (2 * u x * fderiv ℝ u x x) + u x ^ 2 * fderiv ℝ (ζ k) x x := fun k x ↦ by
    have h1 := ((hζ1' k).differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((hu.differentiable one_ne_zero x).hasFDerivAt).pow 2
    have h3 : HasFDerivAt (fun y ↦ ζ k y * u y ^ 2)
        (ζ k x • (2 • u x ^ (2 - 1)) • fderiv ℝ u x + u x ^ 2 • fderiv ℝ (ζ k) x) x :=
      h1.mul h2
    rw [h3.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    norm_num
  have hid : ∀ k, ∫ x, ζ k x * (u x ^ 2 * A x) ∂μ -
      finrank ℝ E / (r ^ 2 + ε) * ∫ x, ζ k x * u x ^ 2 ∂μ =
      -(∫ x, ζ k x * (2 * u x * fderiv ℝ u x x * ψ x) ∂μ +
        ∫ x, u x ^ 2 * fderiv ℝ (ζ k) x x * ψ x ∂μ) := fun k ↦ by
    have hw : ContDiff ℝ 1 fun y ↦ ζ k y * u y ^ 2 := (hζ1' k).mul (hu.pow 2)
    have hwc : HasCompactSupport fun y ↦ ζ k y * u y ^ 2 := (hζc k).mul_right
    have h := integral_mul_div_sub_eq (μ := μ) hw hwc hε r hr
    have hDζ : Continuous fun x ↦ fderiv ℝ (ζ k) x x :=
      ((hζ1' k).continuous_fderiv one_ne_zero).clm_apply continuous_id
    have hi1 : Integrable (fun x ↦ ζ k x * (2 * u x * fderiv ℝ u x x * ψ x)) μ :=
      ((hζcont k).mul (((continuous_const.mul hu.continuous).mul hDu).mul hψc))
        |>.integrable_of_hasCompactSupport (hζc k).mul_right
    have hi2 : Integrable (fun x ↦ u x ^ 2 * fderiv ℝ (ζ k) x x * ψ x) μ :=
      (((hu.continuous.pow 2).mul hDζ).mul hψc).integrable_of_hasCompactSupport
        (((hζc k).fderiv ℝ).mono fun x hx h' ↦ hx (by simp [h'])).mul_left.mul_right
    rw [← integral_add hi1 hi2]
    convert h using 3
    · funext x; simp only [A]; ring
    · funext x; simp only [hderiv, ψ]; ring
  -- the limit `k → ∞`
  have hT1 := tendsto_integral_cutoff (μ := μ) hζcont hζs hζ1 hζI
    (h := fun x ↦ u x ^ 2 * A x) ((hu.continuous.pow 2).mul hAc)
  have hT2 := tendsto_integral_cutoff (μ := μ) hζcont hζs hζ1 hζI
    (h := fun x ↦ u x ^ 2) (hu.continuous.pow 2)
  have hT3 := tendsto_integral_cutoff (μ := μ) hζcont hζs hζ1 hζI
    (h := fun x ↦ 2 * u x * fderiv ℝ u x x * ψ x)
    (((continuous_const.mul hu.continuous).mul hDu).mul hψc)
  have hT4 : Tendsto (fun k ↦ ∫ x, u x ^ 2 * fderiv ℝ (ζ k) x x * ψ x ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : E, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence
      ((ball 0 r).indicator fun x ↦ 2 * C₀ / ε * u x ^ 2) (fun k ↦ ?_)
      ((integrableOn_ball_of_continuous (continuous_const.mul (hu.continuous.pow 2)) r)
        |>.integrable_indicator measurableSet_ball) (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · exact (((hu.continuous.pow 2).mul (((hζ1' k).continuous_fderiv one_ne_zero).clm_apply
        continuous_id)).mul hψc).aestronglyMeasurable
    · by_cases hx : x ∈ ball (0 : E) r
      · rw [indicator_of_mem hx]
        have hxr : ‖x‖ < r := by simpa using hx
        by_cases hxk : ‖x‖ < r - r / ((k : ℝ) + 2)
        · have hloc : ζ k =ᶠ[𝓝 x] fun _ ↦ 1 := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxk)] with y hy
            exact hζ1 k y hy
          have h0 : fderiv ℝ (ζ k) x = 0 := by rw [hloc.fderiv_eq]; simp
          rw [h0, zero_apply, mul_zero, zero_mul, norm_zero]
          have : 0 ≤ u x ^ 2 := sq_nonneg _
          positivity
        · push Not at hxk
          set δ := r / ((k : ℝ) + 2)
          have hψ0 : 0 ≤ ψ x := by
            simp only [ψ]
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le (hpos x) (by nlinarith [norm_nonneg x])
          have hψle : ψ x ≤ 2 * δ / (ε * r) := by
            simp only [ψ]
            rw [div_sub_div _ _ (hpos x).ne' (by positivity), div_le_div_iff₀ (by positivity)
              (by positivity)]
            have hx0 := norm_nonneg x
            have hδ0 : 0 ≤ δ := (hδ k).le
            have h1 : r ^ 2 - ‖x‖ ^ 2 ≤ 2 * r * δ := by
              have := mul_le_mul (show r - ‖x‖ ≤ δ by linarith)
                (show r + ‖x‖ ≤ 2 * r by linarith) (by linarith) hδ0
              nlinarith
            have h2 : ε * r ^ 2 ≤ (‖x‖ ^ 2 + ε) * (r ^ 2 + ε) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε * r),
              mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * δ)]
          have hDζx : |fderiv ℝ (ζ k) x x| ≤ C₀ / δ * r := by
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ (ζ k) x).le_opNorm x).trans (by
              have := hζD k x
              rw [show r - (r - r / ((k : ℝ) + 2)) = δ by ring] at this
              gcongr)
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg hψ0]
          calc u x ^ 2 * |fderiv ℝ (ζ k) x x| * ψ x
              ≤ u x ^ 2 * (C₀ / δ * r) * (2 * δ / (ε * r)) := by gcongr
            _ = 2 * C₀ / ε * u x ^ 2 := by
                have hδ0 : δ ≠ 0 := (hδ k).ne'
                field_simp
      · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ fun h' ↦ hx (hζs k h'),
          zero_apply, mul_zero, zero_mul, norm_zero]
    · by_cases hx : x ∈ ball (0 : E) r
      · have hd : ‖x‖ < r := by simpa using hx
        have hlim : Tendsto (fun k : ℕ ↦ r - r / ((k : ℝ) + 2)) atTop (𝓝 (r - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
        rw [sub_zero] at hlim
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim.eventually (lt_mem_nhds hd)] with k hk
        have hloc : ζ k =ᶠ[𝓝 x] fun _ ↦ 1 := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hk)] with y hy
          exact hζ1 k y hy
        have h0 : fderiv ℝ (ζ k) x = 0 := by rw [hloc.fderiv_eq]; simp
        rw [h0, zero_apply, mul_zero, zero_mul]
      · refine tendsto_const_nhds.congr fun k ↦ ?_
        rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hx (hζs k h'),
          zero_apply, mul_zero, zero_mul]
  have hL := hT1.sub (hT2.const_mul ((finrank ℝ E : ℝ) / (r ^ 2 + ε)))
  have hR := (hT3.add hT4).neg
  rw [add_zero] at hR
  have := tendsto_nhds_unique (hL.congr fun k ↦ hid k) hR
  convert this using 2
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  simp only [A]; ring

/-! ### The regularized estimate and the limit `ε ↓ 0` -/

/-- **The regularized Hardy estimate on the ball**: for `u ∈ C¹(E)`, `n ≥ 3`, `r, ε > 0`,
`∫_B u² ‖x‖² / (‖x‖² + ε)² ≤ C_n ∫_B (‖Du‖² + u² / r²)`, `B = B(0, r)`. -/
theorem setIntegral_sq_mul_div_le_ball (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in ball 0 r, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂μ ≤
      inverseSquareBallConst (finrank ℝ E) *
        ∫ x in ball 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn3 : (3 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
  set c := n - 2
  have hc : 0 < c := by simp only [c]; linarith
  have hpos : ∀ x : E, 0 < ‖x‖ ^ 2 + ε := fun x ↦ by positivity
  have hid := setIntegral_identity_ball (μ := μ) hr hu hε
  have hDu : Continuous fun x ↦ fderiv ℝ u x x :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hDn : Continuous fun x ↦ ‖fderiv ℝ u x‖ := (hu.continuous_fderiv one_ne_zero).norm
  set k : E → ℝ := fun x ↦ ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2
  have hkc : Continuous k := (continuous_norm.pow 2).div
    (((continuous_norm.pow 2).add continuous_const).pow 2) fun x ↦ (pow_pos (hpos x) 2).ne'
  set ψ : E → ℝ := fun x ↦ 1 / (‖x‖ ^ 2 + ε) - 1 / (r ^ 2 + ε)
  have hψc : Continuous ψ := (continuous_const.div ((continuous_norm.pow 2).add continuous_const)
    fun x ↦ (hpos x).ne').sub continuous_const
  set I := ∫ x in ball 0 r, u x ^ 2 * k x ∂μ with hIdef
  set S := ∫ x in ball 0 r, u x ^ 2 ∂μ with hSdef
  set G := ∫ x in ball 0 r, ‖fderiv ℝ u x‖ ^ 2 ∂μ with hGdef
  have hS : 0 ≤ S := setIntegral_nonneg measurableSet_ball fun x _ ↦ sq_nonneg _
  have hG : 0 ≤ G := setIntegral_nonneg measurableSet_ball fun x _ ↦ sq_nonneg _
  have hIk : IntegrableOn (fun x ↦ u x ^ 2 * k x) (ball 0 r) μ :=
    integrableOn_ball_of_continuous ((hu.continuous.pow 2).mul hkc) r
  have hIA : IntegrableOn (fun x ↦ u x ^ 2 * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 +
      finrank ℝ E * ε) / (‖x‖ ^ 2 + ε) ^ 2) (ball 0 r) μ :=
    integrableOn_ball_of_continuous (((hu.continuous.pow 2).mul ((continuous_const.mul
      (continuous_norm.pow 2)).add continuous_const)).div
      (((continuous_norm.pow 2).add continuous_const).pow 2)
      fun x ↦ (pow_pos (hpos x) 2).ne') r
  have hIG : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (ball 0 r) μ :=
    integrableOn_ball_of_continuous (hDn.pow 2) r
  have hIS : IntegrableOn (fun x ↦ u x ^ 2) (ball 0 r) μ :=
    integrableOn_ball_of_continuous (hu.continuous.pow 2) r
  have hIT : IntegrableOn (fun x ↦ 2 * u x * fderiv ℝ u x x * ψ x) (ball 0 r) μ :=
    integrableOn_ball_of_continuous (((continuous_const.mul hu.continuous).mul hDu).mul hψc) r
  -- (i) the left side dominates `(n - 2) I`
  have h1 : c * I ≤ ∫ x in ball 0 r, u x ^ 2 * (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 +
      finrank ℝ E * ε) / (‖x‖ ^ 2 + ε) ^ 2 ∂μ := by
    rw [hIdef, ← integral_const_mul]
    refine setIntegral_mono_on (hIk.const_mul c) hIA measurableSet_ball fun x _ ↦ ?_
    have hk : c * k x ≤ (((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
        (‖x‖ ^ 2 + ε) ^ 2 := by
      rw [show c * k x = (c * ‖x‖ ^ 2) / (‖x‖ ^ 2 + ε) ^ 2 by simp only [k]; ring]
      gcongr
      have : 0 ≤ (finrank ℝ E : ℝ) * ε := by positivity
      simp only [c, n]; linarith
    calc c * (u x ^ 2 * k x) = u x ^ 2 * (c * k x) := by ring
      _ ≤ u x ^ 2 * ((((finrank ℝ E : ℝ) - 2) * ‖x‖ ^ 2 + finrank ℝ E * ε) /
          (‖x‖ ^ 2 + ε) ^ 2) := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
      _ = _ := by rw [mul_div_assoc]
  -- (ii) the cross term, by Young's inequality with `t = (n - 2)/2`
  have h2 : ∫ x in ball 0 r, -(2 * u x * fderiv ℝ u x x * ψ x) ∂μ ≤
      c / 2 * I + 2 / c * G := by
    rw [hIdef, hGdef, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hIk.const_mul _) (hIG.const_mul _)]
    refine setIntegral_mono_on hIT.neg ((hIk.const_mul _).add (hIG.const_mul _))
      measurableSet_ball fun x hx ↦ ?_
    have hxr : ‖x‖ < r := by simpa using hx
    have hψ0 : 0 ≤ ψ x := by
      simp only [ψ]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (hpos x) (by nlinarith [norm_nonneg x])
    have hψle : ψ x ≤ 1 / (‖x‖ ^ 2 + ε) := by
      simp only [ψ]
      have : 0 < 1 / (r ^ 2 + ε) := by positivity
      linarith
    have hD : |fderiv ℝ u x x| ≤ ‖fderiv ℝ u x‖ * ‖x‖ := by
      rw [← Real.norm_eq_abs]; exact (fderiv ℝ u x).le_opNorm x
    set a := |u x| * ‖x‖ / (‖x‖ ^ 2 + ε)
    set b := ‖fderiv ℝ u x‖
    have hab : -(2 * u x * fderiv ℝ u x x * ψ x) ≤ 2 * a * b := by
      calc -(2 * u x * fderiv ℝ u x x * ψ x) ≤ |2 * u x * fderiv ℝ u x x * ψ x| :=
            neg_le_abs _
        _ = 2 * |u x| * |fderiv ℝ u x x| * ψ x := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ0]; norm_num
        _ ≤ 2 * |u x| * (b * ‖x‖) * (1 / (‖x‖ ^ 2 + ε)) := by gcongr
        _ = 2 * a * b := by simp only [a]; field_simp
    have hyoung : 2 * a * b ≤ c / 2 * a ^ 2 + 2 / c * b ^ 2 := by
      have : 0 ≤ (c / 2 * a - b) ^ 2 / (c / 2) := by positivity
      have e : (c / 2 * a - b) ^ 2 / (c / 2) = c / 2 * a ^ 2 - 2 * a * b + 2 / c * b ^ 2 := by
        field_simp; ring
      linarith
    have ha2 : a ^ 2 = u x ^ 2 * k x := by
      simp only [a, k]; rw [div_pow, mul_pow, sq_abs]; ring
    rw [← ha2]
    linarith
  -- (iii) conclusion
  have h3 : (finrank ℝ E : ℝ) / (r ^ 2 + ε) * S ≤ n / r ^ 2 * S :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by linarith)) hS
  have hmain : c * I ≤ n / r ^ 2 * S + (c / 2 * I + 2 / c * G) := by
    have := hid
    rw [← integral_neg] at this
    linarith
  have hI : I ≤ 2 * n / c * (S / r ^ 2) + 4 / c ^ 2 * G := by
    have h' : c / 2 * I ≤ n / r ^ 2 * S + 2 / c * G := by linarith
    have e1 : I = 2 / c * (c / 2 * I) := by field_simp
    rw [e1]
    calc 2 / c * (c / 2 * I) ≤ 2 / c * (n / r ^ 2 * S + 2 / c * G) := by gcongr
      _ = 2 * n / c * (S / r ^ 2) + 4 / c ^ 2 * G := by field_simp; ring
  have hC1 : 2 * n / c ≤ inverseSquareBallConst (finrank ℝ E) := by
    unfold inverseSquareBallConst; have : 0 ≤ 4 / c ^ 2 := by positivity
    simp only [c, n] at this ⊢; linarith
  have hC2 : 4 / c ^ 2 ≤ inverseSquareBallConst (finrank ℝ E) := by
    unfold inverseSquareBallConst; have : 0 ≤ 2 * n / c := by positivity
    simp only [c, n] at this ⊢; linarith
  rw [integral_add hIG (hIS.div_const _), integral_div]
  calc I ≤ 2 * n / c * (S / r ^ 2) + 4 / c ^ 2 * G := hI
    _ ≤ inverseSquareBallConst (finrank ℝ E) * (S / r ^ 2) +
          inverseSquareBallConst (finrank ℝ E) * G := by
        gcongr
    _ = inverseSquareBallConst (finrank ℝ E) * (G + S / r ^ 2) := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **The limit `ε ↓ 0`** (monotone convergence): if `u² ‖x‖² / (‖x‖² + ε)²` is integrable with
integral at most `C` for every `ε > 0`, then `u² / ‖x‖²` is integrable with integral at most `C`. -/
theorem integrable_sq_div_norm_sq_of_forall_le {ν : Measure E} {u : E → ℝ}
    (hu : AEStronglyMeasurable u ν) {C : ℝ}
    (hint : ∀ ε : ℝ, 0 < ε → Integrable (fun x ↦ u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2)) ν)
    (hle : ∀ ε : ℝ, 0 < ε → ∫ x, u x ^ 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) ∂ν ≤ C) :
    Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) ν ∧ ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂ν ≤ C := by
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hC : 0 ≤ C := (integral_nonneg fun x ↦ by positivity).trans (hle 1 one_pos)
  set k : ℕ → E → ℝ := fun j x ↦ ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε j) ^ 2
  have hkc : ∀ j, Continuous (k j) := fun j ↦
    (continuous_norm.pow 2).div (((continuous_norm.pow 2).add continuous_const).pow 2)
      fun y ↦ (pow_pos (by have := hε j; positivity : 0 < ‖y‖ ^ 2 + ε j) 2).ne'
  set f : ℕ → E → ℝ≥0∞ := fun j x ↦ ENNReal.ofReal (u x ^ 2 * k j x)
  have hfm : ∀ j, AEMeasurable (f j) ν := fun j ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hu.aemeasurable.pow_const 2).mul (hkc j).measurable.aemeasurable)
  have hmono : ∀ x, Monotone fun j ↦ f j x := by
    intro x i j hij
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hεij : ε j ≤ ε i := one_div_le_one_div_of_le (by positivity) hij'
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hε j; positivity)
      (pow_le_pow_left₀ (by have := hε j; positivity) (by linarith) 2)
  have hsup : ∀ x, ⨆ j, f j x = ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f, k]
    refine iSup_eq_of_tendsto (hmono x) (ENNReal.tendsto_ofReal ?_)
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add h1).pow 2
    have h3 := (tendsto_const_nhds (x := ‖x‖ ^ 2)).div h2 (by simpa using hx2.ne')
    convert (tendsto_const_nhds (x := u x ^ 2)).mul h3 using 2
    rw [add_zero, ← pow_mul]
    field_simp
  have hlint : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) ∂ν ≤ ENNReal.ofReal C := by
    simp_rw [← hsup]
    rw [lintegral_iSup' hfm (Eventually.of_forall hmono)]
    refine iSup_le fun j ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _ (hε j))
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (by positivity))]
    exact ENNReal.ofReal_le_ofReal (hle _ (hε j))
  have hnn : 0 ≤ᵐ[ν] fun x ↦ u x ^ 2 / ‖x‖ ^ 2 := Eventually.of_forall fun x ↦ by positivity
  have hm : AEStronglyMeasurable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) ν :=
    ((hu.aemeasurable.pow_const 2).div
      (continuous_norm.measurable.pow_const 2).aemeasurable).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal hC hlint

/-- **Hardy's inequality on a ball for `C¹` functions**, `n ≥ 3`, `r > 0`, without support
condition: `u² / ‖x‖²` is integrable on `B = B(0, r)` and
`∫_B u² / ‖x‖² ≤ C_n ∫_B (‖Du‖² + u² / r²)`, `C_n = inverseSquareBallConst n`. -/
theorem setIntegral_sq_div_norm_sq_le_ball (hn : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) (ball 0 r) μ ∧
      ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ ≤
        inverseSquareBallConst (finrank ℝ E) *
          ∫ x in ball 0 r, (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) ∂μ :=
  integrable_sq_div_norm_sq_of_forall_le hu.continuous.aestronglyMeasurable
    (fun ε hε ↦ integrableOn_ball_of_continuous ((hu.continuous.pow 2).mul
      ((continuous_norm.pow 2).div (((continuous_norm.pow 2).add continuous_const).pow 2)
        fun y ↦ (pow_pos (by positivity : 0 < ‖y‖ ^ 2 + ε) 2).ne')) r)
    fun ε hε ↦ setIntegral_sq_mul_div_le_ball hn hr hu hε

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
  set ν := μ.restrict (ball (0 : E) r)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set C := inverseSquareBallConst (finrank ℝ E)
  have hC : 0 ≤ C := (inverseSquareBallConst_pos hn).le
  obtain ⟨φ, hφ⟩ := hu.exists_testFunction_tendsto_of_convex one_le_two ENNReal.ofNat_ne_top
    isBounded_ball (convex_ball 0 r)
  have huL : MemLp u 2 ν := hu.memLp
  have hDu : MemLp (weakFDeriv μ B u) 2 ν := hu.memLp_weakFDeriv le_rfl
  have hφc : ∀ n, ContDiff ℝ 1 (φ n : E → ℝ) := fun n ↦
    (φ n).contDiff.of_le (by exact_mod_cast le_top)
  have hφL : ∀ n, MemLp (φ n : E → ℝ) 2 ν := fun n ↦
    (memLp_restrict_of_continuousOn (isCompact_closedBall (0 : E) r)
      (φ n).contDiff.continuous.continuousOn).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hDφL : ∀ n, MemLp (fderiv ℝ (φ n : E → ℝ)) 2 ν := fun n ↦
    (memLp_restrict_of_continuousOn (isCompact_closedBall (0 : E) r)
      ((hφc n).continuous_fderiv one_ne_zero).continuousOn).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hm (j n : ℕ) (hj : j ≤ 1) : AEStronglyMeasurable (fun x ↦
      iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ B j u x) ν :=
    ((φ n).contDiff.continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).aestronglyMeasurable.sub
      (hu.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
  -- convergence of `φ n` and `D (φ n)` in `L²(B)`
  have h0 : Tendsto (fun n ↦ eLpNorm ((φ n : E → ℝ) - u) 2 ν) atTop (𝓝 0) :=
    (hφ 0 zero_le_one).congr fun n ↦ eLpNorm_congr_norm_ae (hm 0 n zero_le_one)
      ((hφL n).aestronglyMeasurable.sub huL.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, weakIteratedFDeriv_zero_apply,
        ← map_sub, LinearIsometryEquiv.norm_map, Pi.sub_apply])
  have h1 : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (φ n : E → ℝ) - weakFDeriv μ B u) 2 ν) atTop
      (𝓝 0) := by
    refine (hφ 1 le_rfl).congr fun n ↦ eLpNorm_congr_norm_ae (hm 1 n le_rfl)
      ((hDφL n).aestronglyMeasurable.sub hDu.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    have e : iteratedFDeriv ℝ 1 (φ n : E → ℝ) x =
        (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ (φ n : E → ℝ) x) := by
      ext m; rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
    rw [e, weakIteratedFDeriv_one_eq, ← map_sub, LinearIsometryEquiv.norm_map, Pi.sub_apply]
  -- the right-hand sides converge
  have hR : Tendsto (fun n ↦ C * (∫ x in ball 0 r, ‖fderiv ℝ (φ n : E → ℝ) x‖ ^ 2 ∂μ +
      (∫ x in ball 0 r, (φ n : E → ℝ) x ^ 2 ∂μ) / r ^ 2)) atTop
      (𝓝 (C * (∫ x in ball 0 r, ‖weakFDeriv μ B u x‖ ^ 2 ∂μ +
        (∫ x in ball 0 r, u x ^ 2 ∂μ) / r ^ 2))) :=
    ((L2Convergence.tendsto_integral_norm_sq hDφL hDu h1).add
      ((L2Convergence.tendsto_integral_sq hφL huL h0).div_const _)).const_mul C
  have hRHS : ∀ (g : E → ℝ) (Dg : E → E →L[ℝ] ℝ), MemLp g 2 ν → MemLp Dg 2 ν →
      ∫ x in ball 0 r, (‖Dg x‖ ^ 2 + g x ^ 2 / r ^ 2) ∂μ =
        ∫ x in ball 0 r, ‖Dg x‖ ^ 2 ∂μ + (∫ x in ball 0 r, g x ^ 2 ∂μ) / r ^ 2 :=
    fun g Dg hg hDg ↦ by
      rw [integral_add (hDg.integrable_norm_pow two_ne_zero) ((hg.integrable_sq).div_const _),
        integral_div]
  -- the smooth case, in `L²` form
  have hquot : ∀ (g : E → ℝ), IntegrableOn (fun x ↦ g x ^ 2 / ‖x‖ ^ 2) (ball 0 r) μ →
      AEStronglyMeasurable g ν → MemLp (fun x ↦ g x / ‖x‖) 2 ν ∧
        eLpNorm (fun x ↦ g x / ‖x‖) 2 ν =
          ENNReal.ofReal (√(∫ x in ball 0 r, g x ^ 2 / ‖x‖ ^ 2 ∂μ)) := fun g hg hgm ↦ by
    have hm : AEStronglyMeasurable (fun x ↦ g x / ‖x‖) ν :=
      (hgm.aemeasurable.div continuous_norm.measurable.aemeasurable).aestronglyMeasurable
    have hsq : ∀ x, ‖g x / ‖x‖‖ ^ 2 = g x ^ 2 / ‖x‖ ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, sq_abs, div_pow]
    have hM : MemLp (fun x ↦ g x / ‖x‖) 2 ν :=
      (memLp_two_iff_integrable_sq hm).2 (hg.congr (Eventually.of_forall fun x ↦ by
        simp only [div_pow]))
    refine ⟨hM, ?_⟩
    rw [← ENNReal.ofReal_toReal hM.eLpNorm_ne_top,
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hM]
    simp_rw [hsq]
    rfl
  have hbound : ∀ n, eLpNorm (fun x ↦ (φ n : E → ℝ) x / ‖x‖) 2 ν ≤
      ENNReal.ofReal (√(C * (∫ x in ball 0 r, ‖fderiv ℝ (φ n : E → ℝ) x‖ ^ 2 ∂μ +
        (∫ x in ball 0 r, (φ n : E → ℝ) x ^ 2 ∂μ) / r ^ 2))) := fun n ↦ by
    obtain ⟨hi, hle⟩ := PDEResLib.setIntegral_sq_div_norm_sq_le_ball (μ := μ) hn hr (hφc n)
    rw [(hquot _ hi (hφL n).aestronglyMeasurable).2, ← hRHS _ _ (hφL n) (hDφL n)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)
  -- Fatou along an a.e. convergent subsequence
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h0).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun i ↦ (φ (ns i) : E → ℝ) x / ‖x‖) atTop (𝓝 (u x / ‖x‖)) :=
    hae.mono fun x hx ↦ hx.div_const _
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun i ↦
    ((hφL (ns i)).aestronglyMeasurable.aemeasurable.div
      continuous_norm.measurable.aemeasurable).aestronglyMeasurable)
    _ (huL.aestronglyMeasurable.aemeasurable.div
      continuous_norm.measurable.aemeasurable).aestronglyMeasurable hlim
  have hconv := ENNReal.tendsto_ofReal ((hR.comp hns.tendsto_atTop).sqrt)
  have hle : eLpNorm (fun x ↦ u x / ‖x‖) 2 ν ≤ ENNReal.ofReal (√(C *
      (∫ x in ball 0 r, ‖weakFDeriv μ B u x‖ ^ 2 ∂μ + (∫ x in ball 0 r, u x ^ 2 ∂μ) / r ^ 2))) := by
    refine hfatou.trans ?_
    rw [← hconv.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun i ↦ hbound (ns i))
  have hM : MemLp (fun x ↦ u x / ‖x‖) 2 ν :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hM, ?_⟩
  have hint : ∫ x in ball 0 r, u x ^ 2 / ‖x‖ ^ 2 ∂μ =
      (eLpNorm (fun x ↦ u x / ‖x‖) 2 ν).toReal ^ 2 := by
    rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hM,
      Real.sq_sqrt (integral_nonneg fun x ↦ by positivity)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs, div_pow]
  have hRnn : 0 ≤ C * (∫ x in ball 0 r, ‖weakFDeriv μ B u x‖ ^ 2 ∂μ +
      (∫ x in ball 0 r, u x ^ 2 ∂μ) / r ^ 2) :=
    mul_nonneg hC (add_nonneg (integral_nonneg fun x ↦ by positivity)
      (div_nonneg (integral_nonneg fun x ↦ by positivity) (by positivity)))
  rw [hint, hRHS _ _ huL hDu]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
  calc (eLpNorm (fun x ↦ u x / ‖x‖) 2 ν).toReal ^ 2 ≤ (√(C * (∫ x in ball 0 r,
        ‖weakFDeriv μ B u x‖ ^ 2 ∂μ + (∫ x in ball 0 r, u x ^ 2 ∂μ) / r ^ 2))) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg this 2
    _ = _ := Real.sq_sqrt hRnn

end PDEResLib
