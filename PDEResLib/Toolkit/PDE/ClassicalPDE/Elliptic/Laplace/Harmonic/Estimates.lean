import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MeanValue.Smoothness
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MeanValue.Subharmonic
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Invariance
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Ball

/-!
# Interior estimates for harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's Laplacian
and `σ = μHE[n - 1]` the surface measure on spheres. For `u` of class `C²` with `Δu = 0` on an open
set `O`:

## Main results

* `PDEResLib.Laplace.laplacian_fderiv_eq_zero`: directional derivatives `∂_w u` of harmonic
  functions are harmonic; `PDEResLib.Laplace.fderiv_apply_mean_value_ball`: the mean value
  property `∂_w u(c) = ⨍_{B(c,r)} ∂_w u`.
* `PDEResLib.Laplace.fderiv_apply_bound_sup`, `PDEResLib.Laplace.norm_gradient_le_sup`: the
  **interior gradient estimate** `|∂_w u(c)| ≤ (n/r) sup_{B̄(c,r)} |u| ‖w‖` (Evans §2.2.3c,
  `k = 1`); `PDEResLib.Laplace.norm_gradient_le_integral`: its `L¹` form
  `‖∇u(c)‖ ≤ (2^{n+1} n / (α r^{n+1})) ∫_{B(c,r)} |u|`, `α = |B(0,1)|`.
* `PDEResLib.Laplace.abs_mul_volume_le_integral_abs`: `|u(c)| |B(c,r)| ≤ ∫_{B(c,r)} |u|`.
* `PDEResLib.Laplace.le_of_mean_value_of_ball_subset`,
  `PDEResLib.Laplace.apply_le_two_pow_mul_apply_center_of_mean_value`,
  `PDEResLib.Laplace.apply_le_two_pow_mul_apply_center`: **Harnack inequalities** for nonnegative
  functions with the mean value property, `u(x) ≤ 2ⁿ u(c)` on `B(c, R/2)`.
* `PDEResLib.Laplace.strong_minimum_principle`: the strong minimum principle on connected open
  sets (the maximum principle is `PDEResLib.Laplace.eq_of_le_of_eq_of_isPreconnected`).
* `PDEResLib.Laplace.integral_mul_radial_eq_center`,
  `PDEResLib.Laplace.integral_radialKernel_mul_of_harmonic`: radial weights only see the centre,
  `∫ η_δ(x − t) w(t) dt = w(x) ∫ η_δ`.
* `PDEResLib.Laplace.exists_affine_on_ball_of_finrank_eq_one`: in dimension one, harmonic
  functions are affine on balls, `w(t) = w(x) + L(t − x)`.

## Implementation notes

A `C²` harmonic function is `C^∞` (`PDEResLib.Laplace.contDiffOn_of_harmonic`), so `∂_w u` is
harmonic and has the mean value property; the gradient estimate follows from the divergence
theorem on balls (`HasCkBoundary.setIntegral_fderiv_apply_eq`) and `n |B(c,r)| = r σ(S(c,r))`
(`PDEResLib.finrank_mul_measureReal_ball`). All results hold in every dimension, `n = 1`
included.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace Bornology
open scoped ENNReal RealInnerProductSpace Laplacian ContDiff

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Balls -/

/-- `|B(c, r)| = rⁿ |B(0, 1)|`. -/
theorem measureReal_ball_eq_mul (c : E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).real (ball c r) =
      r ^ finrank ℝ E * (volume : Measure E).real (ball 0 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume c hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- A ball of positive radius has positive volume. -/
theorem measureReal_ball_pos (c : E) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure E).real (ball c r) :=
  ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne

/-- Translation of a ball integral to the ball centred at the origin. -/
theorem setIntegral_ball_translate (g : E → ℝ) (c : E) (r : ℝ) :
    ∫ y in ball c r, g y = ∫ z in ball (0 : E) r, g (c + z) := by
  have himg : (fun y : E => c + y) '' ball (0 : E) r = ball c r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    · intro hy
      exact ⟨y - c, by rwa [mem_ball, dist_zero_right, ← dist_eq_norm], add_sub_cancel c y⟩
  rw [← himg]
  exact (measurePreserving_add_left volume c).setIntegral_image_emb
    (measurableEmbedding_addLeft c) g _

/-- A continuous function on a closed ball is integrable on the open ball. -/
theorem integrableOn_ball_of_continuousOn {u : E → ℝ} {c : E} {r : ℝ}
    (hu : ContinuousOn u (closedBall c r)) : IntegrableOn u (ball c r) :=
  (hu.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The outward unit normal `(1/r)(x − c)` has norm one on the sphere `S(c, r)`. -/
theorem norm_normal_sphere {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    ‖(1 / r) • (x - c)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr), ← dist_eq_norm,
    mem_sphere.mp hx, one_div_mul_cancel hr.ne']

omit [MeasurableSpace E] [BorelSpace E] in
/-- `‖∇u(x)‖ = ‖Du(x)‖` (the gradient is the Riesz representative of the derivative). -/
theorem norm_gradient_eq_norm_fderiv (u : E → ℝ) (x : E) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ :=
  (toDual ℝ E).symm.norm_map _

/-! ### The mean value property for derivatives -/

/-- **Derivatives of harmonic functions are harmonic**: if `u ∈ C²(O)` is harmonic on the open set
`O`, so is every directional derivative `∂_w u` (`u` is `C^∞`, `contDiffOn_of_harmonic`). -/
theorem laplacian_fderiv_eq_zero {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) (w : E) :
    ∀ x ∈ O, Δ (fun y => fderiv ℝ u y w) x = 0 := by
  intro x hx
  have hsm := contDiffOn_of_harmonic hO hu hharm
  rw [laplacian_fderiv_apply
    ((hsm.contDiffAt (hO.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)) w]
  have hev : Δ u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hharm y hy
  rw [hev.fderiv_eq, fderiv_const_apply]
  rfl

/-- Unnormalised mean value property: `∫_{B(c,r)} u = |B(c,r)| u(c)`. -/
theorem integral_ball_eq_of_harmonic {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ y ∈ O, Δ u y = 0) :
    ∫ y in ball c r, u y = (volume : Measure E).real (ball c r) * u c := by
  rw [mean_value_ball hO (ball_subset_closedBall.trans hB) hu hharm (hu.continuousOn.mono hB) hr,
    ← smul_eq_mul, measure_smul_setAverage _ measure_ball_lt_top.ne]

/-- **Mean value property for directional derivatives** of a `C²` harmonic function:
`∂_w u(c) = ⨍_{B(c,r)} ∂_w u`. -/
theorem fderiv_apply_mean_value_ball {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) (w : E) :
    fderiv ℝ u c w = ⨍ x in ball c r, fderiv ℝ u x w := by
  have hw : ContDiffOn ℝ 2 (fun y => fderiv ℝ u y w) O :=
    ((contDiffOn_of_harmonic hO hu hharm).fderiv_of_isOpen hO
      (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffOn_const
  exact mean_value_ball hO (ball_subset_closedBall.trans hB) hw
    (laplacian_fderiv_eq_zero hO hu hharm w) (hw.continuousOn.mono hB) hr

/-! ### Interior gradient estimates -/

/-- **Interior gradient estimate, directional form** (Evans §2.2.3c, `k = 1`): if `u ∈ C²(O)` is
harmonic on `O ⊇ B̄(c, r)` and `|u| ≤ M` on `B̄(c, r)`, then `|∂_w u(c)| ≤ (n/r) M ‖w‖`. -/
theorem fderiv_apply_bound_sup {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) {M : ℝ} (hM : ∀ x ∈ closedBall c r, |u x| ≤ M) (w : E) :
    |fderiv ℝ u c w| ≤ (finrank ℝ E / r) * M * ‖w‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c (mem_closedBall_self hr.le))
  have hvol := measureReal_ball_pos c hr
  have hVS := finrank_mul_measureReal_ball c hr
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere c r) with hσ_def
  have hdiv : ∫ x in ball c r, fderiv ℝ u x w =
      ∫ x in sphere c r, ⟪w, r⁻¹ • (x - c)⟫ * u x ∂μHE[finrank ℝ E - 1] := by
    rw [(hasCkBoundary_ball c r 1).setIntegral_fderiv_apply_eq isBounded_ball hO
      (by rwa [closure_ball c hr.ne']) (hu.of_le (by norm_num)) w, boundaryMeasure_ball c hr.ne']
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx => ?_
    rw [outwardNormal_ball hr hx, smul_eq_mul]
  have hbound : ‖∫ x in sphere c r, ⟪w, r⁻¹ • (x - c)⟫ * u x ∂μHE[finrank ℝ E - 1]‖ ≤
      ‖w‖ * M * σ := by
    refine norm_setIntegral_le_of_norm_le_const (euclideanHausdorffMeasure_sphere_lt_top c hr)
      fun x hx => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hM x (sphere_subset_closedBall hx)) (abs_nonneg _) (norm_nonneg _)
    calc |⟪w, r⁻¹ • (x - c)⟫| ≤ ‖w‖ * ‖r⁻¹ • (x - c)‖ := abs_real_inner_le_norm _ _
      _ = ‖w‖ := by rw [← one_div, norm_normal_sphere hr hx, mul_one]
  rw [fderiv_apply_mean_value_ball hO hr hB hu hharm w, setAverage_eq, smul_eq_mul, hdiv, abs_mul,
    abs_of_pos (inv_pos.2 hvol)]
  rw [Real.norm_eq_abs] at hbound
  calc ((volume : Measure E).real (ball c r))⁻¹ *
        |∫ x in sphere c r, ⟪w, r⁻¹ • (x - c)⟫ * u x ∂μHE[finrank ℝ E - 1]|
      ≤ ((volume : Measure E).real (ball c r))⁻¹ * (‖w‖ * M * σ) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hvol.le)
    _ = (finrank ℝ E / r) * M * ‖w‖ := by
        rw [show σ = finrank ℝ E * (volume : Measure E).real (ball c r) / r by
          rw [hVS]; field_simp]
        field_simp

/-- **Interior gradient estimate** (Evans §2.2.3c, `k = 1`): `‖∇u(c)‖ ≤ (n/r) sup_{B̄(c,r)} |u|`
for `u ∈ C²(O)` harmonic on `O ⊇ B̄(c, r)`. -/
theorem norm_gradient_le_sup {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) {M : ℝ} (hM : ∀ x ∈ closedBall c r, |u x| ≤ M) :
    ‖gradient u c‖ ≤ (finrank ℝ E / r) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c (mem_closedBall_self hr.le))
  rw [norm_gradient_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hM0) fun w => ?_
  rw [Real.norm_eq_abs]
  exact fderiv_apply_bound_sup hO hr hB hu hharm hM w

/-- **Interior gradient estimate, `L¹` form** (Evans §2.2, Theorem 7, `k = 1`): for `u ∈ C²(O)`
harmonic on `O ⊇ B̄(c, r)`, `‖∇u(c)‖ ≤ (2^{n+1} n / (α r^{n+1})) ∫_{B(c,r)} |u|`, where
`α = |B(0,1)|`. -/
theorem norm_gradient_le_integral {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) :
    ‖gradient u c‖ ≤ (2 ^ (finrank ℝ E + 1) * finrank ℝ E /
        ((volume : Measure E).real (ball 0 1) * r ^ (finrank ℝ E + 1))) *
      ∫ x in ball c r, |u x| := by
  set n := finrank ℝ E with hn
  set α := (volume : Measure E).real (ball 0 1) with hα_def
  have hα : 0 < α := measureReal_ball_pos 0 one_pos
  have hr2 : 0 < r / 2 := by positivity
  have hB2 : closedBall c (r / 2) ⊆ O := (closedBall_subset_closedBall (by linarith)).trans hB
  have hint : IntegrableOn (fun x => |u x|) (ball c r) :=
    integrableOn_ball_of_continuousOn (hu.continuousOn.mono hB).abs
  set I := ∫ x in ball c r, |u x| with hI_def
  have hM : ∀ x ∈ closedBall c (r / 2), |u x| ≤ (1 / ((r / 2) ^ n * α)) * I := by
    intro x hx
    have hxd : dist x c ≤ r / 2 := mem_closedBall.mp hx
    have hBx : closedBall x (r / 2) ⊆ O :=
      (closedBall_subset_closedBall' (by linarith)).trans hB
    have hsub : ball x (r / 2) ⊆ ball c r := ball_subset_ball' (by linarith)
    have hmv := integral_ball_eq_of_harmonic hO hr2 hBx hu hharm
    rw [measureReal_ball_eq_mul x hr2, ← hn, ← hα_def] at hmv
    rw [show u x = (1 / ((r / 2) ^ n * α)) * ∫ y in ball x (r / 2), u y by
      rw [hmv]; field_simp, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ y in ball x (r / 2), u y| ≤ ∫ y in ball x (r / 2), |u y| :=
          abs_integral_le_integral_abs
      _ ≤ I := setIntegral_mono_set hint (ae_of_all _ fun y => abs_nonneg _) (Filter.Eventually.of_forall hsub)
  refine (norm_gradient_le_sup hO hr2 hB2 hu hharm hM).trans (le_of_eq ?_)
  rw [div_pow]
  field_simp
  ring

/-- `|u(c)| |B(c,r)| ≤ ∫_{B(c,r)} |u|` for a harmonic function (mean value property). -/
theorem abs_mul_volume_le_integral_abs {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ y ∈ O, Δ u y = 0) :
    |u c| * (volume : Measure E).real (ball c r) ≤ ∫ y in ball c r, |u y| := by
  calc |u c| * (volume : Measure E).real (ball c r) = |∫ y in ball c r, u y| := by
        rw [integral_ball_eq_of_harmonic hO hr hB hu hharm, abs_mul,
          abs_of_pos (measureReal_ball_pos c hr), mul_comm]
    _ ≤ ∫ y in ball c r, |u y| := abs_integral_le_integral_abs

/-! ### Harnack inequalities from the mean value property -/

/-- **Harnack-type comparison** for a nonnegative function with the mean value property: if
`u ≥ 0` is integrable on `B(c, R)`, `B(x, ρ) ⊆ B(c, R)`, and `u` equals its ball average over
`B(x, ρ)` and over `B(c, R)`, then `u(x) ≤ (R/ρ)ⁿ u(c)`. -/
theorem le_of_mean_value_of_ball_subset {u : E → ℝ} {c x : E} {R ρ : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (hsub : ball x ρ ⊆ ball c R) (hu0 : ∀ y ∈ ball c R, 0 ≤ u y)
    (hint : IntegrableOn u (ball c R)) (hx : u x = ⨍ y in ball x ρ, u y)
    (hc : u c = ⨍ y in ball c R, u y) :
    u x ≤ (R / ρ) ^ finrank ℝ E * u c := by
  set α := (volume : Measure E).real (ball 0 1)
  have hα : 0 < α := measureReal_ball_pos 0 one_pos
  have hmono : ∫ y in ball x ρ, u y ≤ ∫ y in ball c R, u y :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem isOpen_ball.measurableSet hu0)
      (Filter.Eventually.of_forall hsub)
  rw [hx, hc, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, measureReal_ball_eq_mul x hρ,
    measureReal_ball_eq_mul c hR]
  calc (ρ ^ finrank ℝ E * α)⁻¹ * ∫ y in ball x ρ, u y
      ≤ (ρ ^ finrank ℝ E * α)⁻¹ * ∫ y in ball c R, u y :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (R / ρ) ^ finrank ℝ E * ((R ^ finrank ℝ E * α)⁻¹ * ∫ y in ball c R, u y) := by
        rw [div_pow]
        field_simp

/-- **Harnack inequality on the half ball** for a nonnegative function `u` with the mean value
property on all balls `B(y, ρ) ⊆ B(c, R)`: `u(x) ≤ 2ⁿ u(c)` for `x ∈ B(c, R/2)`. -/
theorem apply_le_two_pow_mul_apply_center_of_mean_value {u : E → ℝ} {c : E} {R : ℝ} (hR : 0 < R)
    (hu0 : ∀ y ∈ ball c R, 0 ≤ u y) (hint : IntegrableOn u (ball c R))
    (hmv : ∀ y : E, ∀ ρ : ℝ, 0 < ρ → ball y ρ ⊆ ball c R → u y = ⨍ z in ball y ρ, u z)
    {x : E} (hx : x ∈ ball c (R / 2)) : u x ≤ 2 ^ finrank ℝ E * u c := by
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ball x (R / 2) ⊆ ball c R := ball_subset_ball' (by linarith [mem_ball.mp hx])
  have h := le_of_mean_value_of_ball_subset hR2 hR hsub hu0 hint (hmv x (R / 2) hR2 hsub)
    (hmv c R hR subset_rfl)
  rwa [show R / (R / 2) = 2 by field_simp] at h

/-- **Harnack inequality on the half ball for nonnegative harmonic functions**: if `u ∈ C²(O)` is
harmonic and nonnegative on the open set `O ⊇ B̄(c, R)`, then `u(x) ≤ 2ⁿ u(c)` for every
`x ∈ B(c, R/2)`. -/
theorem apply_le_two_pow_mul_apply_center {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ} (hR : 0 < R)
    (hB : closedBall c R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) (hu0 : ∀ y ∈ O, 0 ≤ u y) {x : E} (hx : x ∈ ball c (R / 2)) :
    u x ≤ 2 ^ finrank ℝ E * u c := by
  have hR2 : 0 < R / 2 := by positivity
  have hsub : ball x (R / 2) ⊆ ball c R := ball_subset_ball' (by linarith [mem_ball.mp hx])
  have hmv : ∀ {y : E} {ρ : ℝ}, 0 < ρ → closedBall y ρ ⊆ O → u y = ⨍ z in ball y ρ, u z :=
    fun hρ hBy => mean_value_ball hO (ball_subset_closedBall.trans hBy) hu hharm
      (hu.continuousOn.mono hBy) hρ
  have h := le_of_mean_value_of_ball_subset hR2 hR hsub
    (fun y hy => hu0 y (hB (ball_subset_closedBall hy)))
    (integrableOn_ball_of_continuousOn (hu.continuousOn.mono hB))
    (hmv hR2 ((closedBall_subset_closedBall' (by linarith [mem_ball.mp hx])).trans hB))
    (hmv hR hB)
  rwa [show R / (R / 2) = 2 by field_simp] at h

/-! ### The strong minimum principle -/

/-- **Strong minimum principle**: if `u ∈ C²(O)` is harmonic on a connected open set `O` and
attains its infimum over `O` at a point `c ∈ O`, then `u ≡ u(c)` on `O`. -/
theorem strong_minimum_principle {O : Set E} (hO : IsOpen O) (hconn : IsPreconnected O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) {c : E} (hc : c ∈ O)
    (hmin : ∀ x ∈ O, u c ≤ u x) : ∀ x ∈ O, u x = u c := by
  have h := eq_of_le_of_eq_of_isPreconnected hO hconn (u := -u) hu.neg
    (fun x hx => by
      rw [laplacian_neg, Pi.neg_apply, hharm x hx, neg_zero])
    (M := -u c) (fun x hx => neg_le_neg (hmin x hx)) hc rfl
  intro x hx
  simpa using h x hx

/-! ### Harmonic functions against radial weights -/

/-- **Radial weights see only the centre**: if `u ∈ C²(B(0,R))` is harmonic and `f(y) = f₀(‖y‖)`
is continuous with `tsupport f ⊆ B(0,R)`, then `∫_{B(0,R)} u f = (∫_{B(0,R)} f) · u(0)`
(polar coordinates and the spherical mean value property on every sphere `∂B(0,ρ)`, `ρ < R`). -/
theorem integral_mul_radial_eq_center [Nontrivial E] {R : ℝ} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (hharm : ∀ x ∈ ball (0 : E) R, Δ u x = 0) {f₀ : ℝ → ℝ}
    (hf : Continuous (fun y : E => f₀ ‖y‖)) (hsupp : tsupport (fun y : E => f₀ ‖y‖) ⊆ ball 0 R) :
    ∫ y in ball (0 : E) R, u y * f₀ ‖y‖ = (∫ y in ball (0 : E) R, f₀ ‖y‖) * u 0 := by
  -- `u f` is continuous on the closed ball: it vanishes near the sphere
  have hg : ContinuousOn (fun y => u y * f₀ ‖y‖) (closedBall (0 : E) R) := by
    intro x hx
    by_cases hxs : x ∈ tsupport (fun y : E => f₀ ‖y‖)
    · exact ((hu.continuousOn.mul hf.continuousOn).continuousAt
        (isOpen_ball.mem_nhds (hsupp hxs))).continuousWithinAt
    · have hnhds : ∀ᶠ y in 𝓝 x, (0 : ℝ) = u y * f₀ ‖y‖ := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxs] with y hy
        have h0 := image_eq_zero_of_notMem_tsupport (f := fun y : E => f₀ ‖y‖) hy
        beta_reduce at h0
        rw [h0, mul_zero]
      exact ((continuousAt_const : ContinuousAt (fun _ : E => (0 : ℝ)) x).congr
        hnhds).continuousWithinAt
  rw [setIntegral_ball_eq_integral_Ioo_integral_sphere 0 (f := fun y => u y * f₀ ‖y‖)
      (integrableOn_ball_of_continuousOn hg),
    setIntegral_ball_eq_integral_Ioo_integral_sphere 0 (f := fun y => f₀ ‖y‖)
      (integrableOn_ball_of_continuousOn hf.continuousOn), ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  have hS : MeasurableSet (sphere (0 : E) ρ) := isClosed_sphere.measurableSet
  have hsph : ∀ y ∈ sphere (0 : E) ρ, f₀ ‖y‖ = f₀ ρ := fun y hy => by
    rw [mem_sphere_zero_iff_norm.mp hy]
  have hmv := mean_value_sphere isOpen_ball (closedBall_subset_ball hρ.2) hu hharm hρ.1
  rw [setIntegral_congr_fun hS fun y hy => by rw [hsph y hy], integral_mul_const,
    setIntegral_congr_fun hS hsph, setIntegral_const, smul_eq_mul,
    ← measure_smul_setAverage _ (euclideanHausdorffMeasure_sphere_lt_top 0 hρ.1).ne,
    ← hmv, smul_eq_mul]
  ring

/-- **Mean value property with a radial weight**: if `w ∈ C²(O)` is harmonic on the open set
`O ⊇ B̄(x, δ)`, then `∫ η_δ(x − t) w(t) dt = w(x) ∫ η_δ` for the radial kernel `η_δ`. -/
theorem integral_radialKernel_mul_of_harmonic {O : Set E} (hO : IsOpen O) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w O) (hharm : ∀ y ∈ O, Δ w y = 0) {x : E} {δ : ℝ} (hδ : 0 < δ)
    (hxO : closedBall x δ ⊆ O) :
    ∫ t, radialKernel δ hδ (x - t) * w t = w x * ∫ t, radialKernel (E := E) δ hδ t := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hw' : ∀ t, w t = w x := fun t => by rw [Subsingleton.elim t x]
    simp_rw [hw', integral_mul_const]
    rw [integral_sub_left_eq_self (radialKernel (E := E) δ hδ) volume x, mul_comm]
  -- the kernel `t ↦ η_δ(x − t)` vanishes off `B(x, δ)`
  have hzero : ∀ t ∉ ball x δ, radialKernel δ hδ (x - t) = 0 := fun t ht =>
    radialKernel_eq_zero δ hδ (by rw [← dist_eq_norm, dist_comm]; exact not_lt.mp ht)
  have hball : ∀ g : E → ℝ, ∫ t in ball x δ, radialKernel δ hδ (x - t) * g t =
      ∫ t, radialKernel δ hδ (x - t) * g t := fun g =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hzero t ht, zero_mul]
  have h := integral_radialKernel_mul_eq hδ (hw.continuousOn.mono hxO) fun ρ hρ hρδ =>
    mean_value_sphere hO ((closedBall_subset_closedBall hρδ.le).trans hxO) hw hharm hρ
  have h1 := hball (fun _ => 1)
  simp only [mul_one] at h1
  rw [hball w, h1, integral_sub_left_eq_self (radialKernel (E := E) δ hδ) volume x] at h
  exact h

/-! ### Dimension one -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Harmonic functions on a line are affine**: if `dim E = 1`, `w` is `C²` on `O ⊇ B(x, δ)` and
`Δw = 0` on `O`, then `w(t) = w(x) + L(t − x)` on `B(x, δ)` for a continuous linear form `L`.

Along a linear isometry `A : E ≃ₗᵢ[ℝ] ℝ` the profile `W = w ∘ A⁻¹` has `W'' = Δw ∘ A⁻¹ = 0` on the
interval `A(B(x, δ))`. -/
theorem exists_affine_on_ball_of_finrank_eq_one (hE : finrank ℝ E = 1) {O : Set E} {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w O) (hharm : ∀ y ∈ O, Δ w y = 0) {x : E} {δ : ℝ}
    (hxO : ball x δ ⊆ O) :
    ∃ L : E →L[ℝ] ℝ, ∀ t ∈ ball x δ, w t = w x + L (t - x) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact ⟨0, fun t ht => absurd ht (by simp [ball_eq_empty.2 hδ])⟩
  set A : E ≃ₗᵢ[ℝ] ℝ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).equiv
    (OrthonormalBasis.singleton (Fin 1) ℝ) (Equiv.refl _) with hA
  set W : ℝ → ℝ := w ∘ A.symm with hW
  set S : Set ℝ := ball (A x) δ with hS
  have hmem : ∀ s, A.symm s ∈ ball x δ ↔ s ∈ S := fun s => by
    rw [hS, mem_ball, mem_ball, ← A.dist_map, A.apply_symm_apply]
  have hSo : IsOpen S := isOpen_ball
  have hSc : IsPreconnected S := (convex_ball (A x) δ).isPreconnected
  have hSO : ∀ s ∈ S, A.symm s ∈ O := fun s hs => hxO ((hmem s).2 hs)
  have hWS : ContDiffOn ℝ 2 W S := hw.comp A.symm.contDiff.contDiffOn hSO
  have hW1 : ContDiffOn ℝ 1 (deriv W) S := hWS.deriv_of_isOpen hSo (by norm_num)
  have hW2 : S.EqOn (deriv (deriv W)) 0 := fun s hs => by
    have h : Δ W s = 0 := by
      rw [hW, laplacian_comp_linearIsometryEquiv]
      exact hharm _ (hSO s hs)
    rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  obtain ⟨b, hb⟩ := hSo.exists_is_const_of_deriv_eq_zero hSc (hW1.differentiableOn one_ne_zero)
    hW2
  obtain ⟨a, ha⟩ := hSo.exists_eq_add_of_deriv_eq hSc (hWS.differentiableOn two_ne_zero)
    (differentiable_id.const_mul b).differentiableOn (g := fun s => b * s)
    (fun s hs => by simp [hb s hs])
  refine ⟨b • (A.toContinuousLinearEquiv : E →L[ℝ] ℝ), fun t ht => ?_⟩
  have h1 := ha ((hmem (A t)).1 (by simpa using ht))
  have h2 := ha (mem_ball_self hδ : A x ∈ S)
  simp only [hW, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at h1 h2
  simp only [_root_.smul_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_sub, smul_eq_mul]
  rw [h1, h2]
  ring

end PDEResLib.Laplace
