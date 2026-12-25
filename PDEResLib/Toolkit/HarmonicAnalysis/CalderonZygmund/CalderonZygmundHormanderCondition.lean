import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.HomogeneousKernelAnnulusBounds

/-!
# The Hörmander condition from the gradient bound of a Calderón–Zygmund kernel

Let `K : ℝⁿ → ℂ` be differentiable with the standard gradient bound
`‖∇K(z)‖ ≤ A / ‖z‖^(n+1)` for `z ≠ 0`. We prove:

* `norm_sub_le_of_fderiv_bound` — the **mean value estimate**: for `‖x‖ > 2‖y‖`,
  `‖K(x − y) − K(x)‖ ≤ 2^(n+1) A ‖y‖ / ‖x‖^(n+1)` (the segment from `x − y` to `x` stays in the
  region `‖z‖ > ‖x‖/2`, where the gradient is bounded by `2^(n+1) A / ‖x‖^(n+1)`);
* `lintegral_enorm_sub_le` — the **Hörmander condition** (centered form): for `n ≥ 1`, `r > 0`
  and `‖y − c‖ ≤ r`,
  `∫_{‖x − c‖ > 2r} ‖K(x − y) − K(x − c)‖ dx ≤ 2^n σ_n A`, where `σ_n = unitSphereArea n` is the
  total surface measure of the unit sphere. After translating by `c`, the integrand is bounded by
  `2^(n+1) A ‖y − c‖ ‖z‖^(−n−1)` on `{‖z‖ > 2r}`, and the radial integral
  `∫_{‖z‖>2r} ‖z‖^(−n−1) = σ_n / (2r)` (`HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm_eq_E`)
  closes the estimate.

Blueprint: Calderón–Zygmund theory, Hörmander condition for kernels with gradient bounds.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace CZKernel

variable {n : ℕ}

/-- Every point of the segment from `x − y` to `x` has norm `> ‖x‖/2` when `2‖y‖ < ‖x‖`. -/
theorem half_norm_lt_of_mem_segment {x y z : EuclideanSpace ℝ (Fin n)} (hxy : 2 * ‖y‖ < ‖x‖)
    (hz : z ∈ segment ℝ (x - y) x) : ‖x‖ / 2 < ‖z‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
  have h1 : ‖x - (x - y + θ • (x - (x - y)))‖ ≤ ‖y‖ := by
    have : x - (x - y + θ • (x - (x - y))) = (1 - θ) • y := by
      rw [sub_sub_cancel, sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have := norm_sub_norm_le x (x - y + θ • (x - (x - y)))
  linarith

/-- Mean value estimate: if `‖∇K(z)‖ ≤ A/‖z‖^(n+1)` for `z ≠ 0`, then for `‖x‖ > 2‖y‖`,
`‖K(x−y) − K(x)‖ ≤ 2^(n+1) A ‖y‖ / ‖x‖^(n+1)`. -/
theorem norm_sub_le_of_fderiv_bound {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Differentiable ℝ K)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : 2 * ‖y‖ < ‖x‖) :
    ‖K (x - y) - K x‖ ≤ 2 ^ (n + 1) * A * ‖y‖ / ‖x‖ ^ (n + 1) := by
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hxy
  have hbound : ∀ z ∈ segment ℝ (x - y) x,
      ‖fderiv ℝ K z‖ ≤ 2 ^ (n + 1) * A / ‖x‖ ^ (n + 1) := by
    intro z hz
    have hz' : ‖x‖ / 2 < ‖z‖ := half_norm_lt_of_mem_segment hxy hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz'; linarith
    refine (hA z hz0).trans ?_
    have hpos : 0 < (‖x‖ / 2) ^ (n + 1) := by positivity
    calc A / ‖z‖ ^ (n + 1) ≤ A / (‖x‖ / 2) ^ (n + 1) := by
          apply div_le_div_of_nonneg_left hA0 hpos
          exact pow_le_pow_left₀ (by positivity) hz'.le _
      _ = 2 ^ (n + 1) * A / ‖x‖ ^ (n + 1) := by
          rw [div_pow]; field_simp
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hK z) hbound
    (convex_segment _ _) (right_mem_segment ℝ (x - y) x) (left_mem_segment ℝ (x - y) x)
  rwa [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div] at h

/-- Pointwise bound on the exterior region, in the form used for the integral: for `2‖w‖ < ‖z‖`,
`‖K(z − w) − K(z)‖ₑ ≤ ofReal (2^(n+1) A ‖w‖ · ‖z‖^(0 − n − 1))`. -/
theorem enorm_sub_le_ofReal_mul_rpow {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Differentiable ℝ K)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    {z w : EuclideanSpace ℝ (Fin n)} (hzw : 2 * ‖w‖ < ‖z‖) :
    ‖K (z - w) - K z‖ₑ ≤
      ENNReal.ofReal (2 ^ (n + 1) * A * ‖w‖ * ‖z‖ ^ ((0 : ℝ) - n - 1)) := by
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hzw
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sub_le_of_fderiv_bound hK hA0 hA hzw).trans_eq ?_)
  rw [show ((0 : ℝ) - n - 1) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hz0.le,
    Real.rpow_natCast, div_eq_mul_inv]

/-- **Hörmander condition** (centered form): for `n ≥ 1`, `r > 0`, `‖y − c‖ ≤ r`,
`∫_{‖x − c‖ > 2r} ‖K(x − y) − K(x − c)‖ dx ≤ 2^n σ_n A`, where `σ_n = unitSphereArea n`. -/
theorem lintegral_enorm_sub_le (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Differentiable ℝ K) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (c y : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (hy : ‖y - c‖ ≤ r) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤
      ENNReal.ofReal (2 ^ n * UnitSphereArea.unitSphereArea n * A) := by
  have h2r : 0 < 2 * r := by linarith
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hmeas' : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  set C : ℝ := 2 ^ (n + 1) * A * ‖y - c‖ with hC
  have hC0 : 0 ≤ C := by positivity
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z =>
    {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖}.indicator
      (fun z => ‖K (z - (y - c)) - K z‖ₑ) z with hF
  have heq : ∀ x : EuclideanSpace ℝ (Fin n),
      {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}.indicator
        (fun x => ‖K (x - y) - K (x - c)‖ₑ) x = F (x - c) := by
    intro x
    simp only [hF, Set.indicator, Set.mem_setOf_eq]
    have : x - c - (y - c) = x - y := by abel
    rw [this]
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) => C * ‖z‖ ^ ((0 : ℝ) - n - 1))
      {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖} :=
    (HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm_E hn (by norm_num) h2r).const_mul C
  calc ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ
      = ∫⁻ x, F (x - c) := by
        rw [← lintegral_indicator hmeas]
        exact lintegral_congr heq
    _ = ∫⁻ z, F z := lintegral_sub_right_eq_self F c
    _ = ∫⁻ z in {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖}, ‖K (z - (y - c)) - K z‖ₑ :=
        lintegral_indicator hmeas' _
    _ ≤ ∫⁻ z in {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖},
          ENNReal.ofReal (C * ‖z‖ ^ ((0 : ℝ) - n - 1)) := by
        refine setLIntegral_mono' hmeas' fun z hz => ?_
        have hz : 2 * r < ‖z‖ := hz
        exact enorm_sub_le_ofReal_mul_rpow hK hA0 hA (by linarith)
    _ = ENNReal.ofReal (∫ z in {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖},
          C * ‖z‖ ^ ((0 : ℝ) - n - 1)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z => by positivity)]
    _ = ENNReal.ofReal (C * (UnitSphereArea.unitSphereArea n *
          ((2 * r) ^ ((0 : ℝ) - 1) / (1 - 0)))) := by
        rw [integral_const_mul,
          HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm_eq_E hn (by norm_num) h2r]
    _ ≤ ENNReal.ofReal (2 ^ n * UnitSphereArea.unitSphereArea n * A) := by
        apply ENNReal.ofReal_le_ofReal
        have hσ := UnitSphereArea.unitSphereArea_nonneg n
        rw [show ((0 : ℝ) - 1) = -1 by ring, Real.rpow_neg_one, hC]
        calc 2 ^ (n + 1) * A * ‖y - c‖ *
              (UnitSphereArea.unitSphereArea n * ((2 * r)⁻¹ / (1 - 0)))
            = 2 ^ n * UnitSphereArea.unitSphereArea n * A * (‖y - c‖ / r) := by
              field_simp
              ring
          _ ≤ 2 ^ n * UnitSphereArea.unitSphereArea n * A * 1 := by
              gcongr
              exact (div_le_one hr).mpr hy
          _ = 2 ^ n * UnitSphereArea.unitSphereArea n * A := mul_one _

end CZKernel

end
