import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# `C¹` radial cutoff functions with a near-optimal gradient bound

For `0 < r < R` and a ramp parameter `0 < δ < 1/2` we build a `C¹` function
`RadialCutoff.cutoff x₀ r R δ : E → ℝ` on a real inner product space `E` with

* `cutoff = 1` on the closed ball `‖x − x₀‖ ≤ r`, `cutoff = 0` for `‖x − x₀‖ ≥ R`, `0 ≤ cutoff ≤ 1`;
* `‖fderiv ℝ cutoff x‖ ≤ 1 / mass ≤ 1 / ((1 − 2δ)(R − r))` everywhere, and `fderiv = 0` on the open
  ball `‖x − x₀‖ < r` (and for `‖x − x₀‖ > R`).

As `δ → 0` the gradient bound tends to the optimal Lipschitz value `1/(R − r)` of the piecewise
linear cutoff `(R − |x|)/(R − r)`, which is what is needed to obtain sharp constants (e.g. the
Caccioppoli constant `4/r²` on `B_r ⊆ B_{2r}`) from `C¹` cutoffs by a limiting argument. With
`δ = 1/4` the bound is `2/(R − r)`.

Construction: the radial profile is `g(t) = 1 − (∫_r^t ρ)/(∫_r^R ρ)` for the continuous trapezoid
`ρ = max 0 (min 1 (min ((t−r)/(δ(R−r))) ((R−t)/(δ(R−r)))))`, which is `C¹` by the fundamental
theorem of calculus with `|g'| ≤ 1/∫_r^R ρ` and `∫_r^R ρ ≥ (1 − 2δ)(R − r)`; the cutoff is
`g(‖x − x₀‖)`, which is `C¹` because `g` is constant near `t = 0`.
-/

open Set Filter Topology

namespace RadialCutoff

/-! ### The trapezoid density -/

/-- Continuous trapezoid density: `0` outside `(r, R)`, `1` on `[r + δ(R−r), R − δ(R−r)]`,
linear ramps of width `δ(R − r)` in between. -/
noncomputable def rho (r R δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - r) / (δ * (R - r))) ((R - t) / (δ * (R - r)))))

variable {r R δ t : ℝ}

/-- The ramp density `rho` is continuous. -/
theorem continuous_rho : Continuous (rho r R δ) := by
  unfold rho
  fun_prop

/-- The ramp density `rho` is nonnegative. -/
theorem rho_nonneg : 0 ≤ rho r R δ t := le_max_left _ _

/-- The ramp density `rho` is at most `1`. -/
theorem rho_le_one : rho r R δ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The ramp density `rho` vanishes on `(-∞, r]`. -/
theorem rho_eq_zero_of_le (hpos : 0 ≤ δ * (R - r)) (ht : t ≤ r) : rho r R δ t = 0 := by
  apply max_eq_left
  have h : (t - r) / (δ * (R - r)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos
  exact (min_le_right _ _).trans ((min_le_left _ _).trans h)

/-- The ramp density `rho` vanishes on `[R, ∞)`. -/
theorem rho_eq_zero_of_ge (hpos : 0 ≤ δ * (R - r)) (ht : R ≤ t) : rho r R δ t = 0 := by
  apply max_eq_left
  have h : (R - t) / (δ * (R - r)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos
  exact (min_le_right _ _).trans ((min_le_right _ _).trans h)

/-- The ramp density `rho` equals `1` away from the two ramps, on `[r + δ(R - r), R - δ(R - r)]`. -/
theorem rho_eq_one (hpos : 0 < δ * (R - r)) (h1 : r + δ * (R - r) ≤ t) (h2 : t ≤ R - δ * (R - r)) :
    rho r R δ t = 1 := by
  unfold rho
  have ha : 1 ≤ (t - r) / (δ * (R - r)) := by rw [le_div_iff₀ hpos]; linarith
  have hb : 1 ≤ (R - t) / (δ * (R - r)) := by rw [le_div_iff₀ hpos]; linarith
  rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one]

/-- The total mass `∫_r^R ρ`. -/
noncomputable def mass (r R δ : ℝ) : ℝ := ∫ t in r..R, rho r R δ t

/-- The ramp density `rho` is integrable on every bounded interval. -/
theorem intervalIntegrable_rho (a b : ℝ) :
    IntervalIntegrable (rho r R δ) MeasureTheory.volume a b :=
  continuous_rho.intervalIntegrable a b

/-- `∫_r^R ρ ≥ (1 − 2δ)(R − r)`. -/
theorem mass_ge (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hrR : r < R) :
    (1 - 2 * δ) * (R - r) ≤ mass r R δ := by
  have hpos : 0 < δ * (R - r) := mul_pos hδ (sub_pos.mpr hrR)
  have hab : r + δ * (R - r) ≤ R - δ * (R - r) := by nlinarith
  calc (1 - 2 * δ) * (R - r) = ∫ _ in (r + δ * (R - r))..(R - δ * (R - r)), (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = ∫ t in (r + δ * (R - r))..(R - δ * (R - r)), rho r R δ t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hab] at ht
          exact (rho_eq_one hpos ht.1 ht.2).symm
    _ ≤ mass r R δ := intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
        (.of_forall fun _ ↦ rho_nonneg) (intervalIntegrable_rho r R)

/-- The total mass of the ramp density is positive when `0 < δ < 1/2` and `r < R`. -/
theorem mass_pos (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hrR : r < R) : 0 < mass r R δ :=
  lt_of_lt_of_le (mul_pos (by linarith) (sub_pos.mpr hrR)) (mass_ge hδ hδ' hrR)

/-! ### The `C¹` radial profile -/

/-- The radial profile `g(t) = 1 − (∫_r^t ρ)/(∫_r^R ρ)`: `C¹`, `= 1` for `t ≤ r`, `= 0` for `t ≥ R`,
`0 ≤ g ≤ 1`, `|g'| ≤ 1/mass`. -/
noncomputable def profile (r R δ : ℝ) (t : ℝ) : ℝ :=
  1 - (∫ s in r..t, rho r R δ s) / mass r R δ

/-- The radial profile has derivative `-rho / mass`, by the fundamental theorem of calculus. -/
theorem hasDerivAt_profile (t : ℝ) :
    HasDerivAt (profile r R δ) (-(rho r R δ t / mass r R δ)) t :=
  ((continuous_rho.integral_hasStrictDerivAt r t).hasDerivAt.div_const (mass r R δ)).const_sub 1

/-- Formula for the derivative of the radial profile: `-rho / mass`. -/
theorem deriv_profile (t : ℝ) : deriv (profile r R δ) t = -(rho r R δ t / mass r R δ) :=
  (hasDerivAt_profile t).deriv

/-- The radial profile is `C¹`. -/
theorem contDiff_profile : ContDiff ℝ 1 (profile r R δ) := by
  rw [contDiff_one_iff_deriv, funext (deriv_profile (r := r) (R := R) (δ := δ))]
  exact ⟨fun t ↦ (hasDerivAt_profile t).differentiableAt, (continuous_rho.div_const _).neg⟩

/-- The radial profile is decreasing. -/
theorem antitone_profile (hmass : 0 ≤ mass r R δ) : Antitone (profile r R δ) :=
  antitone_of_deriv_nonpos (contDiff_profile.differentiable one_ne_zero) fun t ↦ by
    rw [deriv_profile]
    exact neg_nonpos.2 (div_nonneg rho_nonneg hmass)

/-- The radial profile equals `1` on `(-∞, r]`. -/
theorem profile_eq_one (hpos : 0 ≤ δ * (R - r)) (ht : t ≤ r) : profile r R δ t = 1 := by
  have h : ∫ s in r..t, rho r R δ s = ∫ s in r..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ rho_eq_zero_of_le hpos (uIcc_of_ge ht ▸ hs).2
  simp [profile, h]

/-- The radial profile vanishes on `[R, ∞)`. -/
theorem profile_eq_zero (hpos : 0 ≤ δ * (R - r)) (hmass : mass r R δ ≠ 0) (ht : R ≤ t) :
    profile r R δ t = 0 := by
  have h : ∫ s in R..t, rho r R δ s = ∫ s in R..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ rho_eq_zero_of_ge hpos (uIcc_of_le ht ▸ hs).1
  rw [profile, ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_rho r R)
    (intervalIntegrable_rho R t), h, intervalIntegral.integral_zero, add_zero, ← mass,
    div_self hmass, sub_self]

/-- The radial profile is at most `1`. -/
theorem profile_le_one (hpos : 0 < δ * (R - r)) (hmass : 0 ≤ mass r R δ) (t : ℝ) :
    profile r R δ t ≤ 1 :=
  (antitone_profile hmass (min_le_left t r)).trans_eq (profile_eq_one hpos.le (min_le_right t r))

/-- The radial profile is nonnegative. -/
theorem profile_nonneg (hpos : 0 < δ * (R - r)) (hmass : 0 < mass r R δ) (t : ℝ) :
    0 ≤ profile r R δ t :=
  (profile_eq_zero hpos.le hmass.ne' (le_max_right t R)).symm.trans_le
    (antitone_profile hmass.le (le_max_left t R))

/-- The derivative of the radial profile is bounded by `1 / mass`. -/
theorem abs_deriv_profile_le (hmass : 0 < mass r R δ) (t : ℝ) :
    |deriv (profile r R δ) t| ≤ 1 / mass r R δ := by
  rw [deriv_profile, abs_neg, abs_of_nonneg (div_nonneg rho_nonneg hmass.le),
    div_le_div_iff_of_pos_right hmass]
  exact rho_le_one

/-- The derivative of the radial profile vanishes on `(-∞, r]`. -/
theorem deriv_profile_eq_zero_of_le (hpos : 0 ≤ δ * (R - r)) (ht : t ≤ r) :
    deriv (profile r R δ) t = 0 := by
  rw [deriv_profile, rho_eq_zero_of_le hpos ht]; simp

/-- The derivative of the radial profile vanishes on `[R, ∞)`. -/
theorem deriv_profile_eq_zero_of_ge (hpos : 0 ≤ δ * (R - r)) (ht : R ≤ t) :
    deriv (profile r R δ) t = 0 := by
  rw [deriv_profile, rho_eq_zero_of_ge hpos ht]; simp

/-! ### The radial cutoff in an inner product space -/

variable {E : Type*} [NormedAddCommGroup E]

/-- The `C¹` radial cutoff `x ↦ g(‖x − x₀‖)`. -/
noncomputable def cutoff (x₀ : E) (r R δ : ℝ) (x : E) : ℝ := profile r R δ ‖x - x₀‖

variable {x₀ x : E}

/-- The radial cutoff equals `1` on the closed ball of radius `r` around `x₀`. -/
theorem cutoff_eq_one (hpos : 0 < δ * (R - r)) (hx : ‖x - x₀‖ ≤ r) : cutoff x₀ r R δ x = 1 :=
  profile_eq_one hpos.le hx

/-- The radial cutoff vanishes outside the open ball of radius `R` around `x₀`. -/
theorem cutoff_eq_zero (hpos : 0 < δ * (R - r)) (hmass : mass r R δ ≠ 0) (hx : R ≤ ‖x - x₀‖) :
    cutoff x₀ r R δ x = 0 :=
  profile_eq_zero hpos.le hmass hx

/-- The radial cutoff is nonnegative. -/
theorem cutoff_nonneg (hpos : 0 < δ * (R - r)) (hmass : 0 < mass r R δ) (x : E) :
    0 ≤ cutoff x₀ r R δ x :=
  profile_nonneg hpos hmass _

/-- The radial cutoff is at most `1`. -/
theorem cutoff_le_one (hpos : 0 < δ * (R - r)) (hmass : 0 ≤ mass r R δ) (x : E) :
    cutoff x₀ r R δ x ≤ 1 :=
  profile_le_one hpos hmass _

/-- The radial cutoff takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (hpos : 0 < δ * (R - r)) (hmass : 0 < mass r R δ) (x : E) :
    cutoff x₀ r R δ x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoff_nonneg hpos hmass x, cutoff_le_one hpos hmass.le x⟩

/-- Near a point with `‖x − x₀‖ < r` the cutoff is identically `1`. -/
theorem cutoff_eventuallyEq_one (hpos : 0 < δ * (R - r)) (hx : ‖x - x₀‖ < r) :
    cutoff x₀ r R δ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
  ((by fun_prop : Continuous fun y : E ↦ ‖y - x₀‖).continuousAt.eventually_lt_const hx).mono
    fun _ hy ↦ cutoff_eq_one hpos hy.le

/-- Near a point with `‖x − x₀‖ > R` the cutoff is identically `0`. -/
theorem cutoff_eventuallyEq_zero (hpos : 0 < δ * (R - r)) (hmass : mass r R δ ≠ 0)
    (hx : R < ‖x - x₀‖) : cutoff x₀ r R δ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
  ((by fun_prop : Continuous fun y : E ↦ ‖y - x₀‖).continuousAt.eventually_const_lt hx).mono
    fun _ hy ↦ cutoff_eq_zero hpos hmass hy.le

/-- The distance function `y ↦ ‖y − x₀‖` is `1`-Lipschitz. -/
theorem lipschitzWith_norm_sub (x₀ : E) : LipschitzWith 1 fun y : E ↦ ‖y - x₀‖ := by
  simpa only [dist_eq_norm] using LipschitzWith.dist_left x₀

/-- The topological support of the cutoff lies in the closed ball of radius `R`. -/
theorem tsupport_cutoff_subset (hpos : 0 < δ * (R - r)) (hmass : mass r R δ ≠ 0) :
    tsupport (cutoff x₀ r R δ) ⊆ Metric.closedBall x₀ R :=
  closure_minimal (fun _ hx ↦ mem_closedBall_iff_norm.2
    (le_of_not_ge fun h ↦ hx (cutoff_eq_zero hpos hmass h))) Metric.isClosed_closedBall

/-- In a proper space the radial cutoff has compact support. -/
theorem hasCompactSupport_cutoff [ProperSpace E] (hpos : 0 < δ * (R - r)) (hmass : mass r R δ ≠ 0) :
    HasCompactSupport (cutoff x₀ r R δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
    (subset_closure.trans (tsupport_cutoff_subset hpos hmass))

variable [InnerProductSpace ℝ E]

/-- Chain rule for the radial cutoff away from its centre `x₀`. -/
theorem hasFDerivAt_cutoff (hx0 : x - x₀ ≠ 0) :
    HasFDerivAt (cutoff x₀ r R δ)
      (deriv (profile r R δ) ‖x - x₀‖ • fderiv ℝ (fun y : E ↦ ‖y - x₀‖) x) x := by
  rw [deriv_profile]
  exact (hasDerivAt_profile ‖x - x₀‖).comp_hasFDerivAt x
    (((differentiableAt_id.sub_const x₀).norm ℝ hx0).hasFDerivAt)

/-- The cutoff is globally `C¹` (it is constant near `x₀`). -/
theorem contDiff_cutoff (hr : 0 < r) (hpos : 0 < δ * (R - r)) :
    ContDiff ℝ 1 (cutoff x₀ r R δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x - x₀‖ < r
  · exact contDiffAt_const.congr_of_eventuallyEq (cutoff_eventuallyEq_one hpos hx)
  · have hx0 : x - x₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; exact hx hr
    exact contDiff_profile.contDiffAt.comp x
      ((contDiffAt_norm ℝ hx0).comp x (contDiffAt_id.sub contDiffAt_const))

omit [InnerProductSpace ℝ E] in
/-- The derivative of the radial cutoff vanishes inside the ball of radius `r`. -/
theorem fderiv_cutoff_eq_zero_of_lt [NormedSpace ℝ E] (hpos : 0 < δ * (R - r)) (hx : ‖x - x₀‖ < r) :
    fderiv ℝ (cutoff x₀ r R δ) x = 0 := by
  rw [(cutoff_eventuallyEq_one hpos hx).fderiv_eq]
  exact fderiv_const_apply _

omit [InnerProductSpace ℝ E] in
/-- The derivative of the radial cutoff vanishes outside the closed ball of radius `R`. -/
theorem fderiv_cutoff_eq_zero_of_gt [NormedSpace ℝ E]
    (hpos : 0 < δ * (R - r)) (hmass : mass r R δ ≠ 0)
    (hx : R < ‖x - x₀‖) : fderiv ℝ (cutoff x₀ r R δ) x = 0 := by
  rw [(cutoff_eventuallyEq_zero hpos hmass hx).fderiv_eq]
  exact fderiv_const_apply _

/-- **Gradient bound**: `‖D(cutoff)(x)‖ ≤ 1/mass` everywhere. -/
theorem norm_fderiv_cutoff_le (hr : 0 < r) (hpos : 0 < δ * (R - r)) (hmass : 0 < mass r R δ)
    (x : E) : ‖fderiv ℝ (cutoff x₀ r R δ) x‖ ≤ 1 / mass r R δ := by
  have _ := hr
  have _ := hpos
  have h : LipschitzWith (1 / mass r R δ).toNNReal (profile r R δ) :=
    lipschitzWith_of_nnNorm_deriv_le (contDiff_profile.differentiable one_ne_zero) fun t ↦
      NNReal.coe_le_coe.1 ((abs_deriv_profile_le hmass t).trans (Real.le_coe_toNNReal _))
  have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (h.comp (lipschitzWith_norm_sub x₀))
  rwa [mul_one, Real.coe_toNNReal _ (by positivity)] at h1

/-- **Explicit gradient bound**: `‖D(cutoff)(x)‖ ≤ 1/((1 − 2δ)(R − r))`. -/
theorem norm_fderiv_cutoff_le' (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hrR : r < R) (x : E) :
    ‖fderiv ℝ (cutoff x₀ r R δ) x‖ ≤ 1 / ((1 - 2 * δ) * (R - r)) := by
  have hpos : 0 < δ * (R - r) := mul_pos hδ (sub_pos.mpr hrR)
  have hmass := mass_pos hδ hδ' hrR
  have hlow : 0 < (1 - 2 * δ) * (R - r) := mul_pos (by linarith) (sub_pos.mpr hrR)
  calc ‖fderiv ℝ (cutoff x₀ r R δ) x‖ ≤ 1 / mass r R δ := norm_fderiv_cutoff_le hr hpos hmass x
    _ ≤ 1 / ((1 - 2 * δ) * (R - r)) :=
        one_div_le_one_div_of_le hlow (mass_ge hδ hδ' hrR)

/-- Gradient bound in terms of Mathlib's `gradient` (`‖∇φ‖ = ‖Dφ‖`). -/
theorem norm_gradient_cutoff_le [CompleteSpace E] (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hrR : r < R) (x : E) :
    ‖gradient (cutoff x₀ r R δ) x‖ ≤ 1 / ((1 - 2 * δ) * (R - r)) := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (cutoff x₀ r R δ) x)‖ ≤ _
  simpa using norm_fderiv_cutoff_le' hr hδ hδ' hrR x

/-- The gradient of the radial cutoff vanishes inside the ball of radius `r`. -/
theorem gradient_cutoff_eq_zero_of_lt [CompleteSpace E] (hpos : 0 < δ * (R - r))
    (hx : ‖x - x₀‖ < r) : gradient (cutoff x₀ r R δ) x = 0 := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (cutoff x₀ r R δ) x) = 0
  rw [fderiv_cutoff_eq_zero_of_lt hpos hx, map_zero]

/-! ### Coordinate partials on Euclidean space -/

section Euclidean

variable {d : ℕ}

/-- For a linear functional `L` on `ℝᵈ`, `Σᵢ (L eᵢ)² = ‖L‖²` (Riesz representation). In particular
`Σᵢ (∂ᵢη)² = ‖Dη‖²` for the coordinate partials `∂ᵢη = Dη(eᵢ)` of a differentiable `η`. -/
theorem sum_sq_apply_single_eq_norm_sq (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ i, L (EuclideanSpace.single i 1) ^ 2 = ‖L‖ ^ 2 := by
  simp [(EuclideanSpace.basisFun (Fin d) ℝ).norm_dual L]

/-- `Σᵢ (∂ᵢη(x))² ≤ K²` whenever `‖Dη(x)‖ ≤ K`. -/
theorem sum_sq_fderiv_single_le {η : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {K : ℝ} (hK : ‖fderiv ℝ η x‖ ≤ K) :
    ∑ i, fderiv ℝ η x (EuclideanSpace.single i 1) ^ 2 ≤ K ^ 2 := by
  simpa [sum_sq_apply_single_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) hK 2

/-- `|∂ᵢη(x)| ≤ ‖Dη(x)‖`. -/
theorem abs_fderiv_single_le (η : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ η x‖ := by
  simpa using (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i 1)

variable {x₀ x : EuclideanSpace ℝ (Fin d)}

/-- Coordinate-partial bound for the radial cutoff on `ℝᵈ`:
`Σᵢ (∂ᵢ cutoff)² ≤ (1/((1 − 2δ)(R − r)))²`. -/
theorem sum_sq_fderiv_single_cutoff_le (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hrR : r < R)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i, fderiv ℝ (cutoff x₀ r R δ) x (EuclideanSpace.single i 1) ^ 2 ≤
      (1 / ((1 - 2 * δ) * (R - r))) ^ 2 :=
  sum_sq_fderiv_single_le (norm_fderiv_cutoff_le' hr hδ hδ' hrR x)

/-- The coordinate partials of the radial cutoff vanish on the inner ball. -/
theorem fderiv_single_cutoff_eq_zero_of_lt (hpos : 0 < δ * (R - r)) (hx : ‖x - x₀‖ < r)
    (i : Fin d) : fderiv ℝ (cutoff x₀ r R δ) x (EuclideanSpace.single i 1) = 0 := by
  rw [fderiv_cutoff_eq_zero_of_lt hpos hx]; rfl

/-- Uniform bound on the coordinate partials of the radial cutoff. -/
theorem abs_fderiv_single_cutoff_le (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hrR : r < R)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ (cutoff x₀ r R δ) x (EuclideanSpace.single i 1)| ≤ 1 / ((1 - 2 * δ) * (R - r)) :=
  (abs_fderiv_single_le _ x i).trans (norm_fderiv_cutoff_le' hr hδ hδ' hrR x)

end Euclidean

end RadialCutoff
