import PDE.Basics.Laplace.MeanValuePropertyND
import PDE.Basics.Laplace.LaplacianDerivativeCommute
import PDE.Background.CalculusMeasureTheory.TaylorPolynomialVanishingDerivative

/-!
# Consequences of the mean value property for harmonic functions in every dimension

This module collects the classical consequences of the mean value property
(`MeanValueND.mean_value_ball`) for harmonic functions on the divergence-theorem model space
`EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`), with `laplacian = div ∘ gradient` the Laplacian
of `GeneralizedDivergenceStandalone`.

Main results (`u : EN m → ℝ`):

* `HarmonicND.laplacian_fderiv_apply`, `HarmonicND.laplacian_fderiv_eq_zero` — for `C³` `u`,
  `Δ(∂_w u) = ∂_w(Δu)`; in particular directional derivatives of harmonic functions are harmonic;
* `HarmonicND.fderiv_apply_mean_value_ball` — the mean value property for `∂_w u`,
  `∂_w u(x₀) = (1/|B_r|) ∫_{B(x₀,r)} ∂_w u`, for `u ∈ C²` harmonic (by differentiating the
  mean value property of `u` under the integral sign);
* `HarmonicND.fderiv_apply_bound_sup`, `HarmonicND.norm_gradient_le_sup` — the **interior
  gradient estimate** `|∂_w u(x₀)| ≤ ((m+1)/r) · sup_{B̄(x₀,r)} |u| · ‖w‖` (Evans §2.2.3c, `k = 1`);
* `HarmonicND.norm_gradient_le_integral` — its `L¹` form
  `‖∇u(x₀)‖ ≤ (2^{m+2} (m+1) / (α r^{m+2})) ∫_{B(x₀,r)} |u|`, `α = |B(0,1)|`;
* `HarmonicND.liouville_bounded` — **Liouville**: a bounded harmonic function on `EN m` is
  constant; `HarmonicND.eq_zero_of_integrable`, `HarmonicND.eq_zero_of_memLp_two` — an `L¹` or
  `L²` harmonic function on `EN m` vanishes identically;
* `HarmonicND.le_of_mean_value_of_ball_subset`, `HarmonicND.harnack_half_ball`,
  `HarmonicND.harnack_half_ball_of_harmonic` — **Harnack** inequalities for nonnegative functions
  with the mean value property: `u(x) ≤ 2^{m+1} u(x₀)` for `x ∈ B(x₀, R/2)`;
* `HarmonicND.liouville_of_sublinear` — Liouville for sublinear growth `|u(x)| ≤ φ(‖x‖)`,
  `φ(R)/R → 0`;
* `HarmonicND.iteratedFDeriv_eq_zero_of_polynomial_growth`,
  `HarmonicND.exists_mvPolynomial_of_polynomial_growth` — a smooth harmonic function with
  `|u(x)| ≤ C (1 + ‖x‖)^k` has `D^{k+1} u ≡ 0` and is a polynomial of degree `≤ k`;
* `HarmonicND.strong_maximum_principle`, `HarmonicND.strong_minimum_principle` — the **strong
  maximum principle** on connected open sets, via local constancy on balls
  (`HarmonicND.eqOn_ball_of_le`) and connectedness;
* `*_mathlib` — restatements of the headline results with Mathlib's `Δ`.
-/

namespace GeneralizedDivergenceStandalone

namespace HarmonicND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The Laplacian as a sum of second directional derivatives -/

/-- **Basis expansion of the Laplacian**: `Δu(x) = Σᵢ D²u(x)[eᵢ, eᵢ]` for the standard
orthonormal basis `eᵢ` of `EN m` (unconditional, via the bridge to Mathlib's `Δ`). -/
theorem laplacian_eq_sum_fderiv2 (u : EN m → ℝ) (x : EN m) :
    laplacian u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (stdOrthonormalBasis ℝ (EN m) i)
      (stdOrthonormalBasis ℝ (EN m) i) := by
  rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

/-- `Σᵢ D³u(x)[eᵢ][eᵢ][w] = D(Δu)(x)[w]` for `C³` `u`. -/
theorem sum_fderiv3_eq_fderiv_laplacian {u : EN m → ℝ} {x : EN m}
    (hu : ContDiffAt ℝ 3 u x) (w : EN m) :
    ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (stdOrthonormalBasis ℝ (EN m) i)
        (stdOrthonormalBasis ℝ (EN m) i) w =
      fderiv ℝ (laplacian u) x w := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hlap : laplacian u = fun y => ∑ i, fderiv ℝ (fderiv ℝ u) y (stdOrthonormalBasis ℝ (EN m) i)
      (stdOrthonormalBasis ℝ (EN m) i) := funext fun y => laplacian_eq_sum_fderiv2 u y
  have hA : ∀ i : Fin (Module.finrank ℝ (EN m)), DifferentiableAt ℝ
      (fun y => fderiv ℝ (fderiv ℝ u) y (stdOrthonormalBasis ℝ (EN m) i)
        (stdOrthonormalBasis ℝ (EN m) i)) x :=
    fun i => (h2.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hA i).hasFDerivAt)
  rw [hlap, hsum.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Laplace.fderiv_apply_const (h2.clm_apply (differentiableAt_const _)),
    Laplace.fderiv_apply_const h2]
  exact Laplace.fderiv3_cycle hu _ _ _

/-- **The Laplacian commutes with directional derivatives**: for `C³` `u` and any direction `w`,
`Δ(∂_w u)(x) = ∂_w(Δu)(x)`, where `∂_w u x = fderiv ℝ u x w`. -/
theorem laplacian_fderiv_apply {u : EN m → ℝ} {x : EN m} (hu : ContDiffAt ℝ 3 u x) (w : EN m) :
    laplacian (fun y => fderiv ℝ u y w) x = fderiv ℝ (laplacian u) x w := by
  rw [laplacian_eq_sum_fderiv2, ← sum_fderiv3_eq_fderiv_laplacian hu w]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Laplace.fderiv2_fderiv_apply hu _ _ w

/-- **Derivatives of harmonic functions are harmonic**: if `u ∈ C³(O)` is harmonic on the open
set `O`, so is every directional derivative `∂_w u`. -/
theorem laplacian_fderiv_eq_zero {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 3 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) (w : EN m) :
    ∀ x ∈ O, laplacian (fun y => fderiv ℝ u y w) x = 0 := by
  intro x hx
  rw [laplacian_fderiv_apply (hu.contDiffAt (hO.mem_nhds hx)) w]
  have hev : laplacian u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hharm y hy
  rw [hev.fderiv_eq, fderiv_const_apply]
  rfl

/-- A directional derivative of a `C^{k+1}` function on an open set is `C^k` there. -/
theorem contDiffOn_fderiv_apply {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ (k + 1) u O) (w : EN m) :
    ContDiffOn ℝ k (fun y => fderiv ℝ u y w) O :=
  (hu.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const

/-! ### Volumes of balls -/

/-- `|B(x, r)| = α r^{m+1}` with `α = |B(0,1)|`, as real numbers. -/
theorem volume_ball_toReal (x : EN m) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal
      = r ^ (m + 1) * (volume (Metric.ball (0 : EN m) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume x hr, MeanValueND.finrank_EN, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- The volume of the unit ball is positive. -/
theorem volume_unitBall_pos : 0 < (volume (Metric.ball (0 : EN m) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The volume of a ball of positive radius is positive. -/
theorem volume_ball_pos (x : EN m) {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.ball x r)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-! ### The mean value property for derivatives -/

/-- Translation of a ball integral to the ball centred at the origin. -/
theorem setIntegral_ball_translate (g : EN m → ℝ) (x : EN m) (r : ℝ) :
    ∫ y in Metric.ball x r, g y = ∫ z in Metric.ball (0 : EN m) r, g (x + z) := by
  have himg : (fun y : EN m => x + y) '' Metric.ball (0 : EN m) r = Metric.ball x r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [Metric.mem_ball, dist_zero_right] at hz
    · intro hy
      refine ⟨y - x, ?_, add_sub_cancel x y⟩
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hy
  rw [← himg]
  exact (measurePreserving_add_left volume x).setIntegral_image_emb
    (measurableEmbedding_addLeft x) g _

/-- A continuous function on a closed ball is integrable on the open ball. -/
theorem integrableOn_ball_of_continuousOn {u : EN m → ℝ} {x : EN m} {r : ℝ}
    (hu : ContinuousOn u (Metric.closedBall x r)) : IntegrableOn u (Metric.ball x r) volume :=
  (hu.integrableOn_compact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall

/-- Unnormalized mean value property: `∫_{B(x,r)} u = |B_r| u(x)`. -/
theorem integral_ball_eq_of_harmonic (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ y ∈ O, laplacian u y = 0) :
    ∫ y in Metric.ball x r, u y = (volume (Metric.ball x r)).toReal * u x := by
  have h := MeanValueND.mean_value_ball hm hO hO' hu hharm hr le_rfl
  have hvol : (volume (Metric.ball x r)).toReal ≠ 0 := (volume_ball_pos x hr).ne'
  rw [h]
  field_simp

/-- **Mean value property for directional derivatives** of a `C²` harmonic function:
`∂_w u(x₀) = (1/|B(x₀,r)|) ∫_{B(x₀,r)} ∂_w u`, obtained by differentiating the mean value property
of `u` under the integral sign (no `C³` regularity is needed). -/
theorem fderiv_apply_mean_value_ball (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) (w : EN m) :
    fderiv ℝ u x₀ w
      = (1 / (volume (Metric.ball x₀ r)).toReal) * ∫ x in Metric.ball x₀ r, fderiv ℝ u x w := by
  obtain ⟨R', hrR', hO''⟩ := MeanValueND.exists_closedBall_subset hO hr.le hO'
  set δ : ℝ := R' - r with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  set ε : ℝ := δ / (‖w‖ + 1) with hε_def
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hcont_u : ContinuousOn u O := hu.continuousOn
  have hfd : ContinuousOn (fderiv ℝ u) O := hu1.continuousOn_fderiv_of_isOpen hO le_rfl
  -- points `x₀ + t • w + z` with `|t| < ε`, `‖z‖ ≤ r` lie in `closedBall x₀ R' ⊆ O`
  have hmem : ∀ t ∈ Ioo (-ε) ε, ∀ z ∈ Metric.closedBall (0 : EN m) r,
      x₀ + t • w + z ∈ Metric.closedBall x₀ R' := by
    intro t ht z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : |t| < ε := abs_lt.mpr ht
    have h2 : |t| * ‖w‖ < δ := by
      calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        _ < ε * (‖w‖ + 1) := by exact mul_lt_mul_of_pos_right h1 (by positivity)
        _ = δ := by rw [hε_def]; field_simp
    have hz' : ‖z‖ ≤ r := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    calc ‖x₀ + t • w + z - x₀‖ = ‖t • w + z‖ := by congr 1; abel
      _ ≤ ‖t • w‖ + ‖z‖ := norm_add_le _ _
      _ = |t| * ‖w‖ + ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ + r := by linarith
      _ = R' := by rw [hδ_def]; ring
  have hmemO : ∀ t ∈ Ioo (-ε) ε, ∀ z ∈ Metric.closedBall (0 : EN m) r, x₀ + t • w + z ∈ O :=
    fun t ht z hz => hO'' (hmem t ht z hz)
  -- the closed balls `closedBall (x₀ + t • w) r` lie in `O`
  have hball : ∀ t ∈ Ioo (-ε) ε, Metric.closedBall (x₀ + t • w) r ⊆ O := by
    intro t ht y hy
    have : y = x₀ + t • w + (y - (x₀ + t • w)) := by abel
    rw [this]
    refine hmemO t ht _ ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hy
  -- the function `G t = ∫_{B(0,r)} u (x₀ + t • w + z) dz` equals `|B_r| u(x₀ + t • w)`
  have hG : ∀ t ∈ Ioo (-ε) ε, ∫ z in Metric.ball (0 : EN m) r, u (x₀ + t • w + z)
      = (volume (Metric.ball x₀ r)).toReal * u (x₀ + t • w) := by
    intro t ht
    rw [← setIntegral_ball_translate u (x₀ + t • w) r,
      integral_ball_eq_of_harmonic hm hO hr (hball t ht) hu hharm,
      Measure.addHaar_ball_center volume (x₀ + t • w) r, Measure.addHaar_ball_center volume x₀ r]
  -- differentiate under the integral sign
  haveI : IsFiniteMeasure ((volume : Measure (EN m)).restrict (Metric.ball (0 : EN m) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hs : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hφ : ∀ t : ℝ, Continuous (fun z : EN m => x₀ + t • w + z) := fun t =>
    continuous_const.add continuous_id
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun z : EN m => u (x₀ + t • w + z))
      ((volume : Measure (EN m)).restrict (Metric.ball (0 : EN m) r)) := by
    filter_upwards [hs] with t ht
    exact (hcont_u.comp (hφ t).continuousOn
      (fun z hz => hmemO t ht z (Metric.ball_subset_closedBall hz))).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hF_int : Integrable (fun z : EN m => u (x₀ + (0 : ℝ) • w + z))
      ((volume : Measure (EN m)).restrict (Metric.ball (0 : EN m) r)) :=
    integrableOn_ball_of_continuousOn
      (hcont_u.comp (hφ 0).continuousOn (fun z hz => hmemO 0 h0 z hz))
  have hF'_meas : AEStronglyMeasurable (fun z : EN m => fderiv ℝ u (x₀ + (0 : ℝ) • w + z) w)
      ((volume : Measure (EN m)).restrict (Metric.ball (0 : EN m) r)) := by
    have : ContinuousOn (fun z : EN m => fderiv ℝ u (x₀ + (0 : ℝ) • w + z) w)
        (Metric.ball (0 : EN m) r) :=
      (hfd.comp (hφ 0).continuousOn
        (fun z hz => hmemO 0 h0 z (Metric.ball_subset_closedBall hz))).clm_apply continuousOn_const
    exact this.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R').exists_bound_of_continuousOn (hfd.mono hO'')
  have h_bound : ∀ᵐ z ∂((volume : Measure (EN m)).restrict (Metric.ball (0 : EN m) r)),
      ∀ t ∈ Ioo (-ε) ε, ‖fderiv ℝ u (x₀ + t • w + z) w‖ ≤ C * ‖w‖ := by
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz t ht => ?_
    calc ‖fderiv ℝ u (x₀ + t • w + z) w‖
        ≤ ‖fderiv ℝ u (x₀ + t • w + z)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖w‖ := by
          exact mul_le_mul_of_nonneg_right
            (hC _ (hmem t ht z (Metric.ball_subset_closedBall hz))) (norm_nonneg w)
  have h_diff : ∀ᵐ z ∂((volume : Measure (EN m)).restrict (Metric.ball (0 : EN m) r)),
      ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun t' : ℝ => u (x₀ + t' • w + z)) (fderiv ℝ u (x₀ + t • w + z) w) t := by
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz t ht => ?_
    have hdiff : DifferentiableAt ℝ u (x₀ + t • w + z) :=
      differentiableAt_of_contDiffOn hO hu1 (hmemO t ht z (Metric.ball_subset_closedBall hz))
    have hlin : HasDerivAt (fun t' : ℝ => x₀ + t' • w + z) ((1 : ℝ) • w) t :=
      (((hasDerivAt_id t).smul_const w).const_add x₀).add_const z
    rw [one_smul] at hlin
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hlin
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    (integrable_const (C * ‖w‖)) h_diff
  have hG' : HasDerivAt (fun t : ℝ => ∫ z in Metric.ball (0 : EN m) r, u (x₀ + t • w + z))
      (∫ z in Metric.ball (0 : EN m) r, fderiv ℝ u (x₀ + (0 : ℝ) • w + z) w) 0 := key.2
  -- the derivative of `t ↦ |B_r| u (x₀ + t • w)` at `0`
  have hdiff₀ : DifferentiableAt ℝ u x₀ :=
    differentiableAt_of_contDiffOn hO hu1 (hO' (Metric.mem_closedBall_self hr.le))
  have hlin₀ : HasDerivAt (fun t : ℝ => x₀ + t • w) ((1 : ℝ) • w) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
  rw [one_smul] at hlin₀
  have hcomp : HasDerivAt (fun t : ℝ => u (x₀ + t • w)) (fderiv ℝ u (x₀ + (0 : ℝ) • w) w) 0 :=
    (by rw [zero_smul, add_zero]; exact hdiff₀.hasFDerivAt : HasFDerivAt u (fderiv ℝ u (x₀ + (0 : ℝ) • w)) (x₀ + (0 : ℝ) • w)).comp_hasDerivAt 0 hlin₀
  have hH : HasDerivAt (fun t : ℝ => (volume (Metric.ball x₀ r)).toReal * u (x₀ + t • w))
      ((volume (Metric.ball x₀ r)).toReal * fderiv ℝ u (x₀ + (0 : ℝ) • w) w) 0 :=
    hcomp.const_mul _
  have hev : (fun t : ℝ => ∫ z in Metric.ball (0 : EN m) r, u (x₀ + t • w + z))
      =ᶠ[𝓝 (0 : ℝ)] fun t => (volume (Metric.ball x₀ r)).toReal * u (x₀ + t • w) := by
    filter_upwards [hs] with t ht
    exact hG t ht
  have huniq := (hG'.congr_of_eventuallyEq hev.symm).unique hH
  simp only [zero_smul, add_zero] at huniq
  rw [setIntegral_ball_translate (fun x => fderiv ℝ u x w) x₀ r, huniq]
  have hvol : (volume (Metric.ball x₀ r)).toReal ≠ 0 := (volume_ball_pos x₀ hr).ne'
  field_simp

/-! ### Interior gradient estimates -/

/-- The outward unit normal `(1/r)(x − x₀)` has norm one on the sphere `S(x₀, r)`. -/
theorem norm_normal_sphere {x₀ x : EN m} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.sphere x₀ r) :
    ‖(1 / r) • (x - x₀)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr), ← dist_eq_norm,
    Metric.mem_sphere.mp hx]
  field_simp

/-- **Interior gradient estimate, directional form** (Evans §2.2.3c, `k = 1`): if `u ∈ C²(O)` is
harmonic on `O ⊇ B̄(x₀, r)` and `|u| ≤ M` on `B̄(x₀, r)`, then
`|∂_w u(x₀)| ≤ ((m+1)/r) · M · ‖w‖`. -/
theorem fderiv_apply_bound_sup (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) {M : ℝ}
    (hM : ∀ x ∈ Metric.closedBall x₀ r, |u x| ≤ M) (w : EN m) :
    |fderiv ℝ u x₀ w| ≤ (((m : ℝ) + 1) / r) * M * ‖w‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (Metric.mem_closedBall_self hr.le))
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hvol : 0 < (volume (Metric.ball x₀ r)).toReal := volume_ball_pos x₀ hr
  have hVS := MeanValueND.volume_ball_eq_sphereMeasure hm x₀ hr
  unfold MeanValueND.sphereMeasure at hVS
  rw [fderiv_apply_mean_value_ball hm hO hr hO' hu hharm w,
    BallND.divergence_theorem_ball hm x₀ hr hO hO' hu1 w]
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := μHE[m]) (s := Metric.sphere x₀ r)
    (f := fun x => u x * ⟪(1 / r) • (x - x₀), w⟫) (C := M * ‖w‖)
    (MeanValueND.muHE_sphere_lt_top hm x₀ hr) (by
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hM x (Metric.sphere_subset_closedBall hx)) ?_ (abs_nonneg _) hM0
      calc |⟪(1 / r) • (x - x₀), w⟫| ≤ ‖(1 / r) • (x - x₀)‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = ‖w‖ := by rw [norm_normal_sphere hr hx, one_mul])
  rw [measureReal_def, Real.norm_eq_abs] at hbound
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hvol)]
  have hσ : (μHE[m] (Metric.sphere x₀ r)).toReal
      = ((m : ℝ) + 1) * (volume (Metric.ball x₀ r)).toReal / r := by
    field_simp
    linarith
  calc (1 / (volume (Metric.ball x₀ r)).toReal)
        * |∫ x in Metric.sphere x₀ r, u x * ⟪(1 / r) • (x - x₀), w⟫ ∂μHE[m]|
      ≤ (1 / (volume (Metric.ball x₀ r)).toReal)
        * ((M * ‖w‖) * (μHE[m] (Metric.sphere x₀ r)).toReal) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (((m : ℝ) + 1) / r) * M * ‖w‖ := by
        rw [hσ]
        field_simp

/-- `‖∇u(x)‖ = ‖Du(x)‖` (the gradient is the Riesz representative of the derivative). -/
theorem norm_gradient_eq_norm_fderiv (u : EN m → ℝ) (x : EN m) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient]
  exact LinearIsometryEquiv.norm_map _ _

/-- **Interior gradient estimate** (Evans §2.2.3c, `k = 1`): `‖∇u(x₀)‖ ≤ ((m+1)/r) · sup_{B̄(x₀,r)} |u|`
for `u ∈ C²(O)` harmonic on `O ⊇ B̄(x₀, r)`. -/
theorem norm_gradient_le_sup (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) {M : ℝ}
    (hM : ∀ x ∈ Metric.closedBall x₀ r, |u x| ≤ M) :
    ‖gradient u x₀‖ ≤ (((m : ℝ) + 1) / r) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (Metric.mem_closedBall_self hr.le))
  rw [norm_gradient_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hM0) fun w => ?_
  rw [Real.norm_eq_abs]
  exact fderiv_apply_bound_sup hm hO hr hO' hu hharm hM w

/-- **Interior gradient estimate, `L¹` form** (Evans §2.2, Theorem 7, `k = 1`): for `u ∈ C²(O)`
harmonic on `O ⊇ B̄(x₀, r)`,
`‖∇u(x₀)‖ ≤ (2^{m+2} (m+1) / (α r^{m+2})) ∫_{B(x₀,r)} |u|`, where `α = |B(0,1)|` is the volume of
the unit ball of `EN m = ℝ^{m+1}` (so the constant is `2^{n+1} n / α(n)` with `n = m + 1`). -/
theorem norm_gradient_le_integral (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) :
    ‖gradient u x₀‖ ≤ (2 ^ (m + 2) * ((m : ℝ) + 1)
        / ((volume (Metric.ball (0 : EN m) 1)).toReal * r ^ (m + 2)))
      * ∫ x in Metric.ball x₀ r, |u x| := by
  set α := (volume (Metric.ball (0 : EN m) 1)).toReal with hα_def
  have hα : 0 < α := volume_unitBall_pos
  have hr2 : 0 < r / 2 := by positivity
  have hO2 : Metric.closedBall x₀ (r / 2) ⊆ O :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hO'
  have hcont : ContinuousOn u (Metric.closedBall x₀ r) := hu.continuousOn.mono hO'
  have hint : IntegrableOn (fun x => |u x|) (Metric.ball x₀ r) volume :=
    integrableOn_ball_of_continuousOn hcont.abs
  set I := ∫ x in Metric.ball x₀ r, |u x| with hI_def
  have hI : 0 ≤ I := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ => abs_nonneg _
  have hM : ∀ x ∈ Metric.closedBall x₀ (r / 2), |u x| ≤ (1 / ((r / 2) ^ (m + 1) * α)) * I := by
    intro x hx
    have hxd : dist x x₀ ≤ r / 2 := Metric.mem_closedBall.mp hx
    have hOx : Metric.closedBall x (r / 2) ⊆ O :=
      (Metric.closedBall_subset_closedBall' (by linarith)).trans hO'
    have hsub : Metric.ball x (r / 2) ⊆ Metric.ball x₀ r := Metric.ball_subset_ball' (by linarith)
    have hmv := MeanValueND.mean_value_ball hm hO hOx hu hharm hr2 le_rfl
    rw [hmv, abs_mul, abs_of_pos (one_div_pos.mpr (volume_ball_pos x hr2)),
      volume_ball_toReal x hr2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ y in Metric.ball x (r / 2), u y| ≤ ∫ y in Metric.ball x (r / 2), |u y| :=
          abs_integral_le_integral_abs
      _ ≤ I := setIntegral_mono_set hint (ae_of_all _ fun y => abs_nonneg _) hsub.eventuallyLE
  have hgrad := norm_gradient_le_sup hm hO hr2 hO2 hu hharm hM
  refine hgrad.trans (le_of_eq ?_)
  have hr0 : r ≠ 0 := hr.ne'
  rw [div_pow]
  field_simp
  ring

/-! ### Liouville-type theorems -/

/-- A nonnegative real number `a` with `a ≤ K / r` for every `r ≥ 1` vanishes. -/
theorem eq_zero_of_le_div {a K : ℝ} (ha : 0 ≤ a) (h : ∀ r : ℝ, 1 ≤ r → a ≤ K / r) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  set r : ℝ := max 1 ((K + 1) / a) with hr_def
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr2 : (K + 1) / a ≤ r := le_max_right _ _
  have hr : 0 < r := by linarith
  have h1 := h r hr1
  rw [le_div_iff₀ hr] at h1
  rw [div_le_iff₀ hpos] at hr2
  linarith

/-- The derivative of a bounded harmonic function on `EN m` vanishes. -/
theorem fderiv_eq_zero_of_bounded (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) {M : ℝ} (hM : ∀ x, |u x| ≤ M) (x : EN m) :
    fderiv ℝ u x = 0 := by
  ext w
  rw [_root_.zero_apply]
  refine abs_eq_zero.mp (eq_zero_of_le_div (abs_nonneg _) (K := ((m : ℝ) + 1) * M * ‖w‖)
    fun r hr => ?_)
  have h := fderiv_apply_bound_sup hm isOpen_univ (x₀ := x) (r := r) (by linarith)
    (subset_univ _) hu.contDiffOn (fun y _ => hharm y) (fun y _ => hM y) w
  refine h.trans (le_of_eq ?_)
  ring

/-- **Liouville's theorem** in every dimension: a bounded `C²` harmonic function on `EN m` is
constant. -/
theorem liouville_bounded (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) {M : ℝ} (hM : ∀ x, |u x| ≤ M) : ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_bounded hm hu hharm hM)

/-- `|u(x)| · |B(x,r)| ≤ ∫_{B(x,r)} |u|` for a harmonic function (mean value property). -/
theorem abs_mul_volume_le_integral_abs (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ y ∈ O, laplacian u y = 0) :
    |u x| * (volume (Metric.ball x r)).toReal ≤ ∫ y in Metric.ball x r, |u y| := by
  have h := integral_ball_eq_of_harmonic hm hO hr hO' hu hharm
  calc |u x| * (volume (Metric.ball x r)).toReal = |∫ y in Metric.ball x r, u y| := by
        rw [h, abs_mul, abs_of_pos (volume_ball_pos x hr), mul_comm]
    _ ≤ ∫ y in Metric.ball x r, |u y| := abs_integral_le_integral_abs

/-- **An integrable harmonic function on `EN m` vanishes**: `u ∈ C² ∩ L¹`, `Δu = 0` ⇒ `u ≡ 0`. -/
theorem eq_zero_of_integrable (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) (hint : Integrable u volume) : ∀ x, u x = 0 := by
  intro x
  set α := (volume (Metric.ball (0 : EN m) 1)).toReal with hα_def
  have hα : 0 < α := volume_unitBall_pos
  set N := ∫ y, |u y| with hN_def
  refine abs_eq_zero.mp (eq_zero_of_le_div (abs_nonneg _) (K := N / α) fun r hr => ?_)
  have hr0 : 0 < r := by linarith
  have h1 := abs_mul_volume_le_integral_abs hm isOpen_univ (x := x) hr0 (subset_univ _)
    hu.contDiffOn (fun y _ => hharm y)
  have h2 : ∫ y in Metric.ball x r, |u y| ≤ N :=
    setIntegral_le_integral hint.abs (ae_of_all _ fun y => abs_nonneg _)
  rw [volume_ball_toReal x hr0] at h1
  have hpow : r ≤ r ^ (m + 1) := le_self_pow₀ hr (Nat.succ_ne_zero m)
  rw [div_div, le_div_iff₀ (by positivity)]
  calc |u x| * (α * r) ≤ |u x| * (r ^ (m + 1) * α) :=
        mul_le_mul_of_nonneg_left
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow hα.le) (abs_nonneg _)
    _ ≤ N := h1.trans h2

/-- **A square-integrable harmonic function on `EN m` vanishes**: `u ∈ C² ∩ L²`, `Δu = 0` ⇒
`u ≡ 0` (mean value property and the elementary inequality `2a|u| ≤ u² + a²`, i.e.
Cauchy–Schwarz on balls). -/
theorem eq_zero_of_memLp_two (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) (hL2 : MemLp u 2 volume) : ∀ x, u x = 0 := by
  intro x
  set α := (volume (Metric.ball (0 : EN m) 1)).toReal with hα_def
  have hα : 0 < α := volume_unitBall_pos
  set S := ∫ y, u y ^ 2 with hS_def
  have hsq : Integrable (fun y => u y ^ 2) volume := hL2.integrable_sq
  -- key estimate: `|u(x)|² |B(x,r)| ≤ ‖u‖₂²`
  have hkey : ∀ r : ℝ, 0 < r → |u x| ^ 2 * (volume (Metric.ball x r)).toReal ≤ S := by
    intro r hr
    set a := |u x| with ha_def
    set V := (volume (Metric.ball x r)).toReal with hV_def
    have hV : 0 < V := volume_ball_pos x hr
    have h1 : a * V ≤ ∫ y in Metric.ball x r, |u y| :=
      abs_mul_volume_le_integral_abs hm isOpen_univ hr (subset_univ _) hu.contDiffOn
        (fun y _ => hharm y)
    have hint_abs : IntegrableOn (fun y => |u y|) (Metric.ball x r) volume :=
      integrableOn_ball_of_continuousOn hu.continuous.continuousOn.abs
    have hint_sq : IntegrableOn (fun y => u y ^ 2) (Metric.ball x r) volume := hsq.integrableOn
    have h2 : ∫ y in Metric.ball x r, 2 * a * |u y|
        ≤ ∫ y in Metric.ball x r, (u y ^ 2 + a ^ 2) := by
      refine setIntegral_mono_on (hint_abs.const_mul _)
        (hint_sq.add (integrableOn_const measure_ball_lt_top.ne))
        Metric.isOpen_ball.measurableSet fun y _ => ?_
      nlinarith [sq_nonneg (|u y| - a), sq_abs (u y)]
    rw [integral_const_mul, integral_add hint_sq (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, measureReal_def, smul_eq_mul] at h2
    have h3 : ∫ y in Metric.ball x r, u y ^ 2 ≤ S :=
      setIntegral_le_integral hsq (ae_of_all _ fun y => sq_nonneg _)
    have h4 : 2 * a * (a * V) ≤ 2 * a * ∫ y in Metric.ball x r, |u y| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hsq0 : |u x| ^ 2 = 0 := by
    refine eq_zero_of_le_div (sq_nonneg _) (K := S / α) fun r hr => ?_
    have hr0 : 0 < r := by linarith
    have h := hkey r hr0
    rw [volume_ball_toReal x hr0] at h
    have hpow : r ≤ r ^ (m + 1) := le_self_pow₀ hr (Nat.succ_ne_zero m)
    rw [div_div, le_div_iff₀ (by positivity)]
    calc |u x| ^ 2 * (α * r) ≤ |u x| ^ 2 * (r ^ (m + 1) * α) :=
          mul_le_mul_of_nonneg_left
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow hα.le) (sq_nonneg _)
      _ ≤ S := h
  exact abs_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)

/-! ### Harnack inequalities from the mean value property -/

/-- **Harnack-type comparison** for a nonnegative function with the mean value property: if
`u ≥ 0` is integrable on `B(x₀, R)`, `B(x, ρ) ⊆ B(x₀, R)`, and `u` equals its ball average over
`B(x, ρ)` and over `B(x₀, R)`, then `u(x) ≤ (R/ρ)^{m+1} u(x₀)`. -/
theorem le_of_mean_value_of_ball_subset {u : EN m → ℝ} {x₀ x : EN m} {R ρ : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (hu0 : ∀ y ∈ Metric.ball x₀ R, 0 ≤ u y) (hint : IntegrableOn u (Metric.ball x₀ R) volume)
    (hx : u x = (1 / (volume (Metric.ball x ρ)).toReal) * ∫ y in Metric.ball x ρ, u y)
    (hx₀ : u x₀ = (1 / (volume (Metric.ball x₀ R)).toReal) * ∫ y in Metric.ball x₀ R, u y) :
    u x ≤ (R / ρ) ^ (m + 1) * u x₀ := by
  set α := (volume (Metric.ball (0 : EN m) 1)).toReal with hα_def
  have hα : 0 < α := volume_unitBall_pos
  have hmono : ∫ y in Metric.ball x ρ, u y ≤ ∫ y in Metric.ball x₀ R, u y :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hu0) hsub.eventuallyLE
  rw [hx, hx₀, volume_ball_toReal x hρ, volume_ball_toReal x₀ hR]
  have hρm : 0 < ρ ^ (m + 1) := pow_pos hρ _
  have hRm : 0 < R ^ (m + 1) := pow_pos hR _
  calc (1 / (ρ ^ (m + 1) * α)) * ∫ y in Metric.ball x ρ, u y
      ≤ (1 / (ρ ^ (m + 1) * α)) * ∫ y in Metric.ball x₀ R, u y :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (R / ρ) ^ (m + 1) * ((1 / (R ^ (m + 1) * α)) * ∫ y in Metric.ball x₀ R, u y) := by
        rw [div_pow]
        field_simp

/-- **Harnack inequality on the half ball** for a nonnegative function `u` with the mean value
property on all balls `B(y, ρ) ⊆ B(x₀, R)`: `u(x) ≤ 2^{m+1} u(x₀)` for `x ∈ B(x₀, R/2)`. -/
theorem harnack_half_ball {u : EN m → ℝ} {x₀ : EN m} {R : ℝ} (hR : 0 < R)
    (hu0 : ∀ y ∈ Metric.ball x₀ R, 0 ≤ u y) (hint : IntegrableOn u (Metric.ball x₀ R) volume)
    (hmv : ∀ y : EN m, ∀ ρ : ℝ, 0 < ρ → Metric.ball y ρ ⊆ Metric.ball x₀ R →
      u y = (1 / (volume (Metric.ball y ρ)).toReal) * ∫ z in Metric.ball y ρ, u z)
    {x : EN m} (hx : x ∈ Metric.ball x₀ (R / 2)) : u x ≤ 2 ^ (m + 1) * u x₀ := by
  have hR2 : 0 < R / 2 := by positivity
  have hxd : dist x x₀ < R / 2 := Metric.mem_ball.mp hx
  have hsub : Metric.ball x (R / 2) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball' (by linarith)
  have h := le_of_mean_value_of_ball_subset hR2 hR hsub hu0 hint (hmv x (R / 2) hR2 hsub)
    (hmv x₀ R hR subset_rfl)
  have h2 : R / (R / 2) = 2 := by field_simp
  rwa [h2] at h

/-- **Harnack inequality on the half ball for nonnegative harmonic functions**: if `u ∈ C²(O)` is
harmonic and nonnegative on the open set `O ⊇ B̄(x₀, R)`, then `u(x) ≤ 2^{m+1} u(x₀)` for every
`x ∈ B(x₀, R/2)`. -/
theorem harnack_half_ball_of_harmonic (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hR : 0 < R) (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) (hu0 : ∀ y ∈ O, 0 ≤ u y)
    {x : EN m} (hx : x ∈ Metric.ball x₀ (R / 2)) : u x ≤ 2 ^ (m + 1) * u x₀ := by
  have hR2 : 0 < R / 2 := by positivity
  have hxd : dist x x₀ < R / 2 := Metric.mem_ball.mp hx
  have hsub : Metric.ball x (R / 2) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball' (by linarith)
  have hOx : Metric.closedBall x (R / 2) ⊆ O :=
    (Metric.closedBall_subset_closedBall' (by linarith)).trans hO'
  have hint : IntegrableOn u (Metric.ball x₀ R) volume :=
    integrableOn_ball_of_continuousOn (hu.continuousOn.mono hO')
  have h := le_of_mean_value_of_ball_subset hR2 hR hsub
    (fun y hy => hu0 y (hO' (Metric.ball_subset_closedBall hy))) hint
    (MeanValueND.mean_value_ball hm hO hOx hu hharm hR2 le_rfl)
    (MeanValueND.mean_value_ball hm hO hO' hu hharm hR le_rfl)
  have h2 : R / (R / 2) = 2 := by field_simp
  rwa [h2] at h

/-! ### Liouville for sublinear growth -/

/-- If `φ(R)/R → 0` as `R → ∞`, then `φ(c + R)/R → 0` for every shift `c`. -/
theorem tendsto_shift_div {φ : ℝ → ℝ} (hlim : Tendsto (fun R => φ R / R) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun R => φ (c + R) / R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R => φ (c + R) / (c + R)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_add_const_left atTop c tendsto_id)
  have h2 : Tendsto (fun R : ℝ => (c + R) / R) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => c / R + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with R hR
    field_simp
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0, eventually_gt_atTop (-c)] with R hR hcR
  have hcR' : c + R ≠ 0 := by linarith
  field_simp

/-- **Liouville with sublinear growth, derivative form**: if `u` is `C²` harmonic on `EN m` and
`|u(x)| ≤ φ(‖x‖)` with `φ` nondecreasing and `φ(R)/R → 0`, then `Du ≡ 0`. -/
theorem fderiv_eq_zero_of_sublinear (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hgrowth : ∀ x, |u x| ≤ φ ‖x‖) (hlim : Tendsto (fun R => φ R / R) atTop (𝓝 0))
    (x : EN m) : fderiv ℝ u x = 0 := by
  ext w
  rw [_root_.zero_apply]
  set f : ℝ → ℝ := fun R => (((m : ℝ) + 1) * ‖w‖) * (φ (‖x‖ + R) / R) with hf_def
  have hf : Tendsto f atTop (𝓝 0) := by
    have := (tendsto_shift_div hlim ‖x‖).const_mul (((m : ℝ) + 1) * ‖w‖)
    rwa [mul_zero] at this
  have hev : ∀ᶠ R in atTop, |fderiv ℝ u x w| ≤ f R := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hM : ∀ y ∈ Metric.closedBall x R, |u y| ≤ φ (‖x‖ + R) := by
      intro y hy
      refine (hgrowth y).trans (hφ ?_)
      have hd : dist y x ≤ R := Metric.mem_closedBall.mp hy
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + R := by rw [← dist_eq_norm]; linarith
    have h := fderiv_apply_bound_sup hm isOpen_univ (x₀ := x) hR (subset_univ _) hu.contDiffOn
      (fun y _ => hharm y) hM w
    refine h.trans (le_of_eq ?_)
    rw [hf_def]
    ring
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hf hev) (abs_nonneg _))

/-- **Liouville with sublinear growth**: a `C²` harmonic function on `EN m` with
`|u(x)| ≤ φ(‖x‖)`, `φ` nondecreasing and `φ(R)/R → 0`, is constant. -/
theorem liouville_of_sublinear (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, laplacian u x = 0) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hgrowth : ∀ x, |u x| ≤ φ ‖x‖) (hlim : Tendsto (fun R => φ R / R) atTop (𝓝 0)) :
    ∀ x y, u x = u y :=
  is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num))
    (fderiv_eq_zero_of_sublinear hm hu hharm hφ hgrowth hlim)

/-! ### Polynomial growth: vanishing of higher derivatives and polynomiality -/

section PolynomialGrowth

open scoped ContDiff

/-- Directional derivatives of a smooth function are smooth. -/
theorem contDiff_fderiv_apply {u : EN m → ℝ} (hu : ContDiff ℝ ∞ u) (w : EN m) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ u y w) :=
  (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

/-- `D^{k+1} u(x)[v] = D^k(∂_{v_k} u)(x)[v_0, …, v_{k-1}]` for smooth `u`. -/
theorem iteratedFDeriv_succ_eq_iteratedFDeriv_fderiv_apply {u : EN m → ℝ} (hu : ContDiff ℝ ∞ u)
    (k : ℕ) (x : EN m) (v : Fin (k + 1) → EN m) :
    iteratedFDeriv ℝ (k + 1) u x v
      = iteratedFDeriv ℝ k (fun y => fderiv ℝ u y (v (Fin.last k))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hfd : ContDiffAt ℝ k (fderiv ℝ u) x :=
    ((contDiff_infty_iff_fderiv.mp hu).2.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))) hfd (i := k) le_rfl
  have hcomp : (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))) ∘ (fderiv ℝ u)
      = fun y => fderiv ℝ u y (v (Fin.last k)) := by
    ext y
    rfl
  rw [hcomp] at h
  rw [h]
  rfl

/-- **Vanishing of higher derivatives under polynomial growth**: a smooth harmonic `u` on `EN m`
with `|u(x)| ≤ C (1 + ‖x‖)^k` has `D^{k+1} u ≡ 0` (induction on `k` through the interior gradient
estimate applied to the harmonic derivatives `∂_w u`, whose growth is of order `k − 1`). -/
theorem iteratedFDeriv_eq_zero_of_polynomial_growth (hm : 0 < m) {k : ℕ} :
    ∀ {u : EN m → ℝ}, ContDiff ℝ ∞ u → (∀ x, laplacian u x = 0) →
      ∀ {C : ℝ}, (∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k) → ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0 := by
  induction k with
  | zero =>
    intro u hu hharm C hgrowth x
    ext v
    have hM : ∀ y, |u y| ≤ C := fun y => by simpa using hgrowth y
    rw [iteratedFDeriv_one_apply,
      fderiv_eq_zero_of_bounded hm (hu.of_le (WithTop.coe_le_coe.mpr le_top)) hharm hM,
      _root_.zero_apply]
    rfl
  | succ k ih =>
    intro u hu hharm C hgrowth x
    have hC : 0 ≤ C := by
      have h0 := hgrowth 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at h0
      exact (abs_nonneg _).trans h0
    ext v
    rw [iteratedFDeriv_succ_eq_iteratedFDeriv_fderiv_apply hu (k + 1) x v]
    set w := v (Fin.last (k + 1)) with hw_def
    have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
    have hu3 : ContDiff ℝ 3 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
    have hw_smooth : ContDiff ℝ ∞ (fun y => fderiv ℝ u y w) := contDiff_fderiv_apply hu w
    have hw_harm : ∀ y, laplacian (fun y => fderiv ℝ u y w) y = 0 := fun y =>
      laplacian_fderiv_eq_zero isOpen_univ hu3.contDiffOn (fun z _ => hharm z) w y (mem_univ y)
    have hw_growth : ∀ y, |fderiv ℝ u y w|
        ≤ (((m : ℝ) + 1) * C * 2 ^ (k + 1) * ‖w‖) * (1 + ‖y‖) ^ k := by
      intro y
      have hr : 0 < 1 + ‖y‖ := by positivity
      have hM : ∀ z ∈ Metric.closedBall y (1 + ‖y‖), |u z| ≤ C * (2 * (1 + ‖y‖)) ^ (k + 1) := by
        intro z hz
        refine (hgrowth z).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC)
        have hd : dist z y ≤ 1 + ‖y‖ := Metric.mem_closedBall.mp hz
        calc 1 + ‖z‖ = 1 + ‖y + (z - y)‖ := by rw [add_sub_cancel]
          _ ≤ 1 + (‖y‖ + ‖z - y‖) := by linarith [norm_add_le y (z - y)]
          _ ≤ 2 * (1 + ‖y‖) := by rw [← dist_eq_norm]; linarith
      have h := fderiv_apply_bound_sup hm isOpen_univ (x₀ := y) hr (subset_univ _)
        hu2.contDiffOn (fun z _ => hharm z) hM w
      refine h.trans (le_of_eq ?_)
      rw [mul_pow, pow_succ (1 + ‖y‖) k]
      field_simp
    have := ih hw_smooth hw_harm hw_growth x
    rw [this]
    rfl

/-- **Harmonic functions of polynomial growth are polynomials**: a smooth harmonic `u` on `EN m`
with `|u(x)| ≤ C (1 + ‖x‖)^k` is a polynomial of total degree at most `k` in the coordinates
`⟪bᵢ, x⟫` of any orthonormal basis `b`. -/
theorem exists_mvPolynomial_of_polynomial_growth (hm : 0 < m) {u : EN m → ℝ}
    (hu : ContDiff ℝ ∞ u) (hharm : ∀ x, laplacian u x = 0) {C : ℝ} {k : ℕ}
    (hgrowth : ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EN m)) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧
      ∀ x, u x = MvPolynomial.eval (fun i => ⟪b i, x⟫) p :=
  TaylorPolynomial.exists_mvPolynomial_of_iteratedFDeriv_eq_zero_orthonormal b hu
    (iteratedFDeriv_eq_zero_of_polynomial_growth hm hu hharm hgrowth)

end PolynomialGrowth

/-! ### The strong maximum principle via the mean value property -/

/-- **Local constancy at an interior maximum**: if `u ∈ C²(O)` is harmonic on `O ⊇ B̄(x₀, r)` and
`u ≤ u(x₀)` on `B(x₀, r)`, then `u = u(x₀)` on `B(x₀, r)`. -/
theorem eqOn_ball_of_le (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m} {r : ℝ}
    (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, laplacian u x = 0) (hle : ∀ x ∈ Metric.ball x₀ r, u x ≤ u x₀) :
    EqOn u (fun _ => u x₀) (Metric.ball x₀ r) := by
  have hcont : ContinuousOn u (Metric.closedBall x₀ r) := hu.continuousOn.mono hO'
  have hint : IntegrableOn u (Metric.ball x₀ r) volume := integrableOn_ball_of_continuousOn hcont
  have h := integral_ball_eq_of_harmonic hm hO hr hO' hu hharm
  have hconst : IntegrableOn (fun _ : EN m => u x₀) (Metric.ball x₀ r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have h0 : ∫ x in Metric.ball x₀ r, (u x₀ - u x) = 0 := by
    rw [integral_sub hconst hint, setIntegral_const, measureReal_def, smul_eq_mul, h]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ r)] fun x => u x₀ - u x :=
    ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx =>
      sub_nonneg.mpr (hle x hx)
  have hae : (fun x => u x₀ - u x) =ᵐ[volume.restrict (Metric.ball x₀ r)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hconst.sub hint)).mp h0
  have heq := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
    ((continuousOn_const.sub hcont).mono Metric.ball_subset_closedBall) continuousOn_const
  intro x hx
  have hx' := heq hx
  simp only [Pi.zero_apply] at hx'
  show u x = u x₀
  linarith

/-- **Strong maximum principle** via the mean value property: if `u ∈ C²(O)` is harmonic on a
connected open set `O` and attains its supremum over `O` at a point `x₀ ∈ O`, then `u ≡ u(x₀)`
on `O`. -/
theorem strong_maximum_principle (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    (hconn : IsPreconnected O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, laplacian u x = 0) {x₀ : EN m} (hx₀ : x₀ ∈ O)
    (hmax : ∀ x ∈ O, u x ≤ u x₀) : ∀ x ∈ O, u x = u x₀ := by
  set U : Set (EN m) := {x | x ∈ O ∧ u x = u x₀} with hU_def
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxO, hxu⟩
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO x hxO
    have hε2 : 0 < ε / 2 := by positivity
    refine ⟨ε / 2, hε2, fun y hy => ?_⟩
    have hO' : Metric.closedBall x (ε / 2) ⊆ O :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεO
    have hle : ∀ z ∈ Metric.ball x (ε / 2), u z ≤ u x := fun z hz => by
      rw [hxu]
      exact hmax z (hO' (Metric.ball_subset_closedBall hz))
    have heq := eqOn_ball_of_le hm hO hε2 hO' hu hharm hle hy
    refine ⟨hO' (Metric.ball_subset_closedBall hy), ?_⟩
    show u y = u x₀
    rw [← hxu]
    exact heq
  have hclos : closure U ∩ O ⊆ U := by
    rintro y ⟨hy, hyO⟩
    refine ⟨hyO, ?_⟩
    by_contra hne
    have hcont : ContinuousAt u y := hu.continuousOn.continuousAt (hO.mem_nhds hyO)
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff_nhds.mp hy _ (hcont.eventually_ne hne)
    exact hzV hzU.2
  have hsub := hconn.subset_of_closure_inter_subset hUopen ⟨x₀, hx₀, hx₀, rfl⟩ hclos
  exact fun x hx => (hsub hx).2

/-- `Δ(-u) = -Δu` for the layer's Laplacian. -/
theorem laplacian_neg (u : EN m → ℝ) (x : EN m) : laplacian (-u) x = -laplacian u x := by
  rw [Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib,
    Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib, InnerProductSpace.laplacian_neg]
  rfl

/-- **Strong minimum principle** via the mean value property: if `u ∈ C²(O)` is harmonic on a
connected open set `O` and attains its infimum over `O` at a point `x₀ ∈ O`, then `u ≡ u(x₀)`
on `O`. -/
theorem strong_minimum_principle (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    (hconn : IsPreconnected O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, laplacian u x = 0) {x₀ : EN m} (hx₀ : x₀ ∈ O)
    (hmin : ∀ x ∈ O, u x₀ ≤ u x) : ∀ x ∈ O, u x = u x₀ := by
  have h := strong_maximum_principle hm hO hconn (u := -u) hu.neg
    (fun x hx => by rw [laplacian_neg, hharm x hx, neg_zero]) hx₀
    (fun x hx => by simp only [Pi.neg_apply]; linarith [hmin x hx])
  intro x hx
  have hx' := h x hx
  simp only [Pi.neg_apply, neg_inj] at hx'
  exact hx'

/-! ### Restatements with Mathlib's Laplacian `Δ` -/

section MathlibLaplacian

open InnerProductSpace
open scoped Laplacian

/-- Interior gradient estimate, with Mathlib's `Δ`. -/
theorem norm_gradient_le_sup_mathlib (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {r : ℝ} (hr : 0 < r) (hO' : Metric.closedBall x₀ r ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) {M : ℝ}
    (hM : ∀ x ∈ Metric.closedBall x₀ r, |u x| ≤ M) :
    ‖gradient u x₀‖ ≤ (((m : ℝ) + 1) / r) * M :=
  norm_gradient_le_sup hm hO hr hO' hu
    (fun x hx => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans
      (hharm x hx)) hM

/-- Liouville's theorem, with Mathlib's `Δ`. -/
theorem liouville_bounded_mathlib (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) {M : ℝ} (hM : ∀ x, |u x| ≤ M) : ∀ x y, u x = u y :=
  liouville_bounded hm hu
    (fun x => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans (hharm x)) hM

/-- An integrable harmonic function vanishes, with Mathlib's `Δ`. -/
theorem eq_zero_of_integrable_mathlib (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hint : Integrable u volume) : ∀ x, u x = 0 :=
  eq_zero_of_integrable hm hu
    (fun x => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans (hharm x))
    hint

/-- A square-integrable harmonic function vanishes, with Mathlib's `Δ`. -/
theorem eq_zero_of_memLp_two_mathlib (hm : 0 < m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, Δ u x = 0) (hL2 : MemLp u 2 volume) : ∀ x, u x = 0 :=
  eq_zero_of_memLp_two hm hu
    (fun x => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans (hharm x))
    hL2

/-- Strong maximum principle, with Mathlib's `Δ`. -/
theorem strong_maximum_principle_mathlib (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O)
    (hconn : IsPreconnected O) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) {x₀ : EN m} (hx₀ : x₀ ∈ O)
    (hmax : ∀ x ∈ O, u x ≤ u x₀) : ∀ x ∈ O, u x = u x₀ :=
  strong_maximum_principle hm hO hconn hu
    (fun x hx => (Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib u x).trans
      (hharm x hx)) hx₀ hmax

end MathlibLaplacian

/-! ### Harmonic functions against radial weights -/

/-- **Radial weights see only the centre**: if `u ∈ C²(B(0,R))` is harmonic and `f(y) = f₀(‖y‖)`
is continuous with `tsupport f ⊆ B(0,R)`, then `∫_{B(0,R)} u f = (∫_{B(0,R)} f) · u(0)`
(polar coordinates and the spherical mean value property on every sphere `∂B(0,ρ)`, `ρ < R`). -/
theorem integral_mul_radial_eq_center (hm : 0 < m) {R : ℝ} (hR : 0 < R) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball 0 R))
    (hharm : ∀ x ∈ Metric.ball (0 : EN m) R, laplacian u x = 0) {f₀ : ℝ → ℝ}
    (hf : Continuous (fun y : EN m => f₀ ‖y‖))
    (hsupp : tsupport (fun y : EN m => f₀ ‖y‖) ⊆ Metric.ball 0 R) :
    ∫ y in Metric.ball (0 : EN m) R, u y * f₀ ‖y‖
      = (∫ y in Metric.ball (0 : EN m) R, f₀ ‖y‖) * u 0 := by
  -- `u f` is continuous on the closed ball: it vanishes near the sphere
  have hg : ContinuousOn (fun y => u y * f₀ ‖y‖) (Metric.closedBall (0 : EN m) R) := by
    intro x hx
    by_cases hxs : x ∈ tsupport (fun y : EN m => f₀ ‖y‖)
    · exact ((hu.continuousOn.mul hf.continuousOn).continuousAt
        (Metric.isOpen_ball.mem_nhds (hsupp hxs))).continuousWithinAt
    · have hnhds : ∀ᶠ y in 𝓝 x, (0 : ℝ) = u y * f₀ ‖y‖ := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxs] with y hy
        have h0 := image_eq_zero_of_notMem_tsupport (f := fun y : EN m => f₀ ‖y‖) hy
        beta_reduce at h0
        rw [h0, mul_zero]
      exact ((continuousAt_const : ContinuousAt (fun _ : EN m => (0 : ℝ)) x).congr
        hnhds).continuousWithinAt
  rw [MeanValueND.integral_ball_eq_polar hm 0 hR hg,
    MeanValueND.integral_ball_eq_polar hm 0 hR hf.continuousOn, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  have hsph : ∀ y ∈ Metric.sphere (0 : EN m) ρ, ‖y‖ = ρ := fun y hy =>
    mem_sphere_zero_iff_norm.mp hy
  have hB : Metric.closedBall (0 : EN m) ρ ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hρ.2
  have hS : 0 < MeanValueND.sphereMeasure (0 : EN m) ρ := MeanValueND.sphereMeasure_pos hm 0 hρ.1
  have hmv := MeanValueND.mean_value_sphere hm Metric.isOpen_ball hB hu hharm hρ.1 le_rfl
  have hu0 : ∫ y in Metric.sphere (0 : EN m) ρ, u y ∂μHE[m]
      = MeanValueND.sphereMeasure (0 : EN m) ρ * u 0 := by
    rw [hmv, one_div, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  have h1 : ∫ y in Metric.sphere (0 : EN m) ρ, u y * f₀ ‖y‖ ∂μHE[m]
      = (∫ y in Metric.sphere (0 : EN m) ρ, u y ∂μHE[m]) * f₀ ρ := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 ρ) fun y hy => by
      rw [hsph y hy]
  have h2 : ∫ y in Metric.sphere (0 : EN m) ρ, f₀ ‖y‖ ∂μHE[m]
      = MeanValueND.sphereMeasure (0 : EN m) ρ * f₀ ρ := by
    rw [setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 ρ)
      (fun y hy => by rw [hsph y hy] : ∀ y ∈ Metric.sphere (0 : EN m) ρ, f₀ ‖y‖ = f₀ ρ),
      setIntegral_const, measureReal_def, smul_eq_mul]
    rfl
  rw [h1, h2, hu0]
  ring

end HarmonicND

end GeneralizedDivergenceStandalone
