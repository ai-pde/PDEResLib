import PDEResearchLib.KineticTheory.Landau.Linearized
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Landau trilinear estimates: kernel and diffusion-matrix bounds (BCGJVY §5.1)

Part of `KineticTheory/Equations/Landau/Trilinear.lean` (see there for the overview). Weights and
pointwise kernel bounds, bounds on `A[f]` and `b[f]`, the radial direction, the weighted `L²`
form (5.5), the lower bound for `A[M]` and the derivative of the diffusion matrix ((5.3),
`i = 1`).
-/

open MeasureTheory Real Filter Metric

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Weights and pointwise kernel bounds -/

/-- `|v − w|^q ≤ (1 + |v − a|)^p (1 + |w − a|)^p` for `0 ≤ q ≤ p`. -/
theorem norm_sub_rpow_le_center {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (a v w : Vel d) :
    ‖v - w‖ ^ q ≤ (1 + ‖v - a‖) ^ p * (1 + ‖w - a‖) ^ p := by
  have := norm_sub_rpow_le hq hqp (v - a) (w - a)
  rwa [sub_sub_sub_cancel_right] at this

/-- `fun z : Vel d => kernel γ z e` is measurable. -/
theorem measurable_kernel_apply (γ : ℝ) (e : Vel d) : Measurable fun z : Vel d => kernel γ z e := by
  simp only [kernel, perpProj]; fun_prop

/-- `fun z : Vel d => kernelDiv γ z` is measurable. -/
theorem measurable_kernelDiv (γ : ℝ) : Measurable fun z : Vel d => kernelDiv γ z := by
  simp only [kernelDiv]; fun_prop

/-- `Φ(v − w)(v − a) = Φ(v − w)(w − a)`, since `Φ(z) z = 0`. -/
theorem kernel_sub_apply_sub (γ : ℝ) (a v w : Vel d) :
    kernel γ (v - w) (v - a) = kernel γ (v - w) (w - a) := by
  rw [show v - a = (v - w) + (w - a) by abel, ← kernelLin_apply, map_add, kernelLin_apply,
    kernel_apply_self, zero_add, kernelLin_apply]

/-- The absolute value of `⟪kernel γ z x, y⟫` is bounded above by `2 * ‖z‖ ^ (γ + 2) * ‖x‖ * ‖y‖`.
-/
theorem abs_inner_kernel_le (γ : ℝ) (z x y : Vel d) :
    |⟪kernel γ z x, y⟫| ≤ 2 * ‖z‖ ^ (γ + 2) * ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_kernel_le γ z x)

/-- `|(∇ · Φ)(z)| ≤ |d − 1| |z|^{γ+1}` for `γ ≥ −1`. -/
theorem norm_kernelDiv_le {γ : ℝ} (_hγ : -1 ≤ γ) (z : Vel d) :
    ‖kernelDiv γ z‖ ≤ |(d : ℝ) - 1| * ‖z‖ ^ (γ + 1) := by
  by_cases hz : z = 0
  · subst hz; simp only [kernelDiv, smul_zero, norm_zero]; positivity
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [kernelDiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (rpow_nonneg hpos.le _), rpow_add_one hpos.ne', mul_assoc]

/-- If `-2 ≤ γ`, then the norm of `c • kernel γ (v - w) e` is bounded above by `2 * (1 + ‖v - a‖)
^ (γ + 2) * ‖e‖ * ((1 + ‖w - a‖) ^ (γ + 2) * |c|)`. -/
theorem norm_smul_kernel_le {γ : ℝ} (hγ : -2 ≤ γ) (c : ℝ) (a v w e : Vel d) :
    ‖c • kernel γ (v - w) e‖ ≤
      2 * (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖ * ((1 + ‖w - a‖) ^ (γ + 2) * |c|) := by
  have hb := norm_sub_rpow_le_center (q := γ + 2) (p := γ + 2) (by linarith) le_rfl a v w
  rw [norm_smul, Real.norm_eq_abs]
  calc |c| * ‖kernel γ (v - w) e‖
      ≤ |c| * (2 * ((1 + ‖v - a‖) ^ (γ + 2) * (1 + ‖w - a‖) ^ (γ + 2)) * ‖e‖) := by
        gcongr; exact (norm_kernel_le γ _ e).trans (by gcongr)
    _ = _ := by ring

/-- If `-1 ≤ γ`, then the norm of `c • kernelDiv γ (v - w)` is bounded above by `|(d : ℝ) - 1| *
(1 + ‖v - a‖) ^ (γ + 1) * ((1 + ‖w - a‖) ^ (γ + 1) * |c|)`. -/
theorem norm_smul_kernelDiv_le {γ : ℝ} (hγ : -1 ≤ γ) (c : ℝ) (a v w : Vel d) :
    ‖c • kernelDiv γ (v - w)‖ ≤
      |(d : ℝ) - 1| * (1 + ‖v - a‖) ^ (γ + 1) * ((1 + ‖w - a‖) ^ (γ + 1) * |c|) := by
  have hb := norm_sub_rpow_le_center (q := γ + 1) (p := γ + 1) (by linarith) le_rfl a v w
  rw [norm_smul, Real.norm_eq_abs]
  calc |c| * ‖kernelDiv γ (v - w)‖
      ≤ |c| * (|(d : ℝ) - 1| * ((1 + ‖v - a‖) ^ (γ + 1) * (1 + ‖w - a‖) ^ (γ + 1))) := by
        gcongr; exact (norm_kernelDiv_le hγ _).trans (by gcongr)
    _ = _ := by ring

/-- From `∫ ⟨w⟩^k f` integrable to `∫ ⟨w⟩^k |f|` integrable. -/
theorem integrable_weight_mul_abs {k : ℝ} {f : Vel d → ℝ} {a : Vel d}
    (hfi : Integrable fun w => (1 + ‖w - a‖) ^ k * f w) :
    Integrable fun w => (1 + ‖w - a‖) ^ k * |f w| := by
  refine hfi.abs.congr (Eventually.of_forall fun w => ?_)
  simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖w - a‖) ^ k)]

/-- `w ↦ f(w) Φ(v − w) e` is integrable when `⟨w⟩_a^{γ+2} f` is (`γ ≥ −2`). -/
theorem integrable_smul_kernel_center {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (v e : Vel d) : Integrable fun w => f w • kernel γ (v - w) e :=
  ((integrable_weight_mul_abs hfi).const_mul (2 * (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖)).mono'
    (hf.smul ((measurable_kernel_apply γ e).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => norm_smul_kernel_le hγ _ a v w e)

/-! ### Bounds on `A[f]` and `b[f]` -/

/-- **Bound on the diffusion matrix** (paper (5.5)):
`|A[f](v) e| ≤ 2 ⟨v⟩_a^{γ+2} |e| ∫ ⟨w⟩_a^{γ+2} |f(w)| dw` for `γ ≥ −2`. -/
theorem norm_diffMatrix_le {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w) (v e : Vel d) :
    ‖diffMatrix γ f v e‖ ≤
      2 * (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖ * ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * |f w| := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_weight_mul_abs hfi).const_mul _)
    (Eventually.of_forall fun w => norm_smul_kernel_le hγ _ a v w e)

/-- **Bound on the drift**: `|b[f](v)| ≤ |d − 1| ⟨v⟩_a^{γ+1} ∫ ⟨w⟩_a^{γ+1} |f(w)| dw` for
`γ ≥ −1`. -/
theorem norm_drift_le {γ : ℝ} (hγ : -1 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 1) * f w) (v : Vel d) :
    ‖drift γ f v‖ ≤
      |(d : ℝ) - 1| * (1 + ‖v - a‖) ^ (γ + 1) * ∫ w, (1 + ‖w - a‖) ^ (γ + 1) * |f w| := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_weight_mul_abs hfi).const_mul _)
    (Eventually.of_forall fun w => norm_smul_kernelDiv_le hγ _ a v w)

/-- `⟪A[f](v) ξ, η⟫ = ∫ f(w) ⟪Φ(v − w) ξ, η⟫ dw`. -/
theorem inner_diffMatrix_eq_integral {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (v ξ η : Vel d) :
    ⟪diffMatrix γ f v ξ, η⟫ = ∫ w, f w * ⟪kernel γ (v - w) ξ, η⟫ := by
  rw [real_inner_comm, diffMatrix, ← integral_inner (integrable_smul_kernel_center hγ hf hfi v ξ)]
  simp only [real_inner_smul_right, real_inner_comm η]

/-- `A[f](v)` is symmetric. -/
theorem inner_diffMatrix_comm {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (v ξ η : Vel d) : ⟪diffMatrix γ f v ξ, η⟫ = ⟪ξ, diffMatrix γ f v η⟫ := by
  rw [inner_diffMatrix_eq_integral hγ hf hfi, real_inner_comm,
    inner_diffMatrix_eq_integral hγ hf hfi]
  simp only [inner_kernel_comm, real_inner_comm ξ]

/-- `A[f](v)` is positive semidefinite for `f ≥ 0` (no integrability needed: a non-integrable
integrand has Bochner integral `0`). -/
theorem inner_diffMatrix_self_nonneg (γ : ℝ) {f : Vel d → ℝ} (hf : ∀ w, 0 ≤ f w) (v ξ : Vel d) :
    0 ≤ ⟪diffMatrix γ f v ξ, ξ⟫ := by
  by_cases hi : Integrable fun w => f w • kernel γ (v - w) ξ
  · rw [real_inner_comm, diffMatrix, ← integral_inner hi]
    exact integral_nonneg fun w => by
      rw [real_inner_smul_right, real_inner_comm]
      exact mul_nonneg (hf w) (inner_kernel_self_nonneg γ _ ξ)
  · simp [diffMatrix, integral_undef hi]

/-! ### The radial direction -/

/-- **Radial identity**: `⟪A[f](v)(v − a), v − a⟫ = ∫ f(w) ⟪Φ(v − w)(w − a), w − a⟫ dw`. -/
theorem inner_diffMatrix_sub_eq {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (v : Vel d) :
    ⟪diffMatrix γ f v (v - a), v - a⟫ = ∫ w, f w * ⟪kernel γ (v - w) (w - a), w - a⟫ := by
  rw [inner_diffMatrix_eq_integral hγ hf hfi]
  congr 1; funext w
  rw [kernel_sub_apply_sub, inner_kernel_comm, kernel_sub_apply_sub, real_inner_comm]

/-- **Radial bound**: `|⟪A[f](v)(v − a), v − a⟫| ≤ 2 ⟨v⟩_a^{γ+2} ∫ ⟨w⟩_a^{γ+2} |w − a|² |f|`. -/
theorem abs_inner_diffMatrix_sub_le {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (hfi2 : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * f w)) (v : Vel d) :
    |⟪diffMatrix γ f v (v - a), v - a⟫| ≤
      2 * (1 + ‖v - a‖) ^ (γ + 2) * ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|) := by
  rw [inner_diffMatrix_sub_eq hγ hf hfi, ← Real.norm_eq_abs, ← integral_const_mul]
  have hi := (integrable_weight_mul_abs hfi2).const_mul (2 * (1 + ‖v - a‖) ^ (γ + 2))
  simp only [abs_mul, abs_pow, abs_norm] at hi
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le_center (q := γ + 2) (p := γ + 2) (by linarith) le_rfl a v w
  rw [Real.norm_eq_abs, abs_mul]
  calc |f w| * |⟪kernel γ (v - w) (w - a), w - a⟫|
      ≤ |f w| * (2 * ((1 + ‖v - a‖) ^ (γ + 2) * (1 + ‖w - a‖) ^ (γ + 2)) * ‖w - a‖
          * ‖w - a‖) := by
        gcongr; exact (abs_inner_kernel_le γ _ _ _).trans (by gcongr)
    _ = _ := by ring

/-- **Anisotropic bound, split form.** For `ξ = s (v − a) + η`,
`|⟪A[f](v) ξ, ξ⟫| ≤ 4 ⟨v⟩_a^{γ+2} (s² ∫ ⟨w⟩_a^{γ+2}|w − a|²|f| + |η|² ∫ ⟨w⟩_a^{γ+2}|f|)`. -/
theorem abs_inner_diffMatrix_le_split {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (hfi2 : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * f w))
    (v : Vel d) (s : ℝ) (η : Vel d) :
    |⟪diffMatrix γ f v (s • (v - a) + η), s • (v - a) + η⟫| ≤
      4 * (1 + ‖v - a‖) ^ (γ + 2) *
        (s ^ 2 * (∫ w, (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|))
          + ‖η‖ ^ 2 * ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * |f w|) := by
  have hk : ∀ w, kernel γ (v - w) (s • (v - a) + η) = kernel γ (v - w) (s • (w - a) + η) := by
    intro w
    simp only [← kernelLin_apply, map_add, map_smul]
    simp only [kernelLin_apply]
    rw [kernel_sub_apply_sub]
  have hint : ∀ w, ⟪kernel γ (v - w) (s • (v - a) + η), s • (v - a) + η⟫ =
      ⟪kernel γ (v - w) (s • (w - a) + η), s • (w - a) + η⟫ := by
    intro w; rw [hk, inner_kernel_comm, hk, real_inner_comm]
  rw [inner_diffMatrix_eq_integral hγ hf hfi, ← Real.norm_eq_abs]
  simp only [hint]
  have h0 := integrable_weight_mul_abs hfi
  have h2 := integrable_weight_mul_abs hfi2
  simp only [abs_mul, abs_pow, abs_norm] at h2
  have hsum : Integrable fun w => 4 * (1 + ‖v - a‖) ^ (γ + 2) *
      (s ^ 2 * ((1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|))
        + ‖η‖ ^ 2 * ((1 + ‖w - a‖) ^ (γ + 2) * |f w|)) := by
    refine Integrable.const_mul ?_ _
    exact (h2.const_mul _).add (h0.const_mul _)
  have heq : ∫ w, 4 * (1 + ‖v - a‖) ^ (γ + 2) *
      (s ^ 2 * ((1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|))
        + ‖η‖ ^ 2 * ((1 + ‖w - a‖) ^ (γ + 2) * |f w|)) =
      4 * (1 + ‖v - a‖) ^ (γ + 2) *
        (s ^ 2 * (∫ w, (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|))
          + ‖η‖ ^ 2 * ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * |f w|) := by
    rw [integral_const_mul, integral_add (h2.const_mul _) (h0.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [← heq]
  refine norm_integral_le_of_norm_le hsum (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le_center (q := γ + 2) (p := γ + 2) (by linarith) le_rfl a v w
  have hx : ‖s • (w - a) + η‖ ^ 2 ≤ 2 * (s ^ 2 * ‖w - a‖ ^ 2 + ‖η‖ ^ 2) := by
    have h1 := norm_add_le (s • (w - a)) η
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h3 : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [norm_nonneg (s • (w - a) + η), abs_nonneg s, norm_nonneg (w - a), norm_nonneg η,
      sq_nonneg (|s| * ‖w - a‖ - ‖η‖)]
  have hW : 0 ≤ (1 + ‖v - a‖) ^ (γ + 2) * (1 + ‖w - a‖) ^ (γ + 2) := by positivity
  rw [Real.norm_eq_abs, abs_mul]
  calc |f w| * |⟪kernel γ (v - w) (s • (w - a) + η), s • (w - a) + η⟫|
      ≤ |f w| * (2 * ((1 + ‖v - a‖) ^ (γ + 2) * (1 + ‖w - a‖) ^ (γ + 2))
          * ‖s • (w - a) + η‖ ^ 2) := by
        gcongr
        refine (abs_inner_kernel_le γ _ _ _).trans ?_
        rw [mul_assoc _ ‖s • (w - a) + η‖, ← sq]
        gcongr
    _ ≤ |f w| * (2 * ((1 + ‖v - a‖) ^ (γ + 2) * (1 + ‖w - a‖) ^ (γ + 2))
          * (2 * (s ^ 2 * ‖w - a‖ ^ 2 + ‖η‖ ^ 2))) := by gcongr
    _ = _ := by ring

/-- The unit radial direction `n = (v − a)/|v − a|` (`0` at `v = a`). -/
def unitDir (a v : Vel d) : Vel d := ‖v - a‖⁻¹ • (v - a)

/-- The squared norm of `ξ` equals `⟪ξ, unitDir a v⟫ ^ 2 + ‖ξ - ⟪ξ, unitDir a v⟫ • unitDir a v‖ ^
2`. -/
theorem norm_sq_eq_inner_unitDir_sq_add (a v ξ : Vel d) :
    ‖ξ‖ ^ 2 = ⟪ξ, unitDir a v⟫ ^ 2 + ‖ξ - ⟪ξ, unitDir a v⟫ • unitDir a v‖ ^ 2 := by
  by_cases hv : v - a = 0
  · simp [unitDir, hv]
  have hn : ‖unitDir a v‖ = 1 := by
    rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
  ring

/-- Assume `0 ≤ A`, `0 ≤ B`, `B ≤ 4`, `0 ≤ c2`, `0 ≤ e`, `0 ≤ m0`, and `0 ≤ m2`. Then `4 * (A * B)
* ((c2 + e) * m0)` is bounded above by `16 * (m0 + m2) * (A * c2 + A * B * e)`. -/
theorem aniso_aux_small {A B c2 e m0 m2 : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B) (hB : B ≤ 4)
    (hc : 0 ≤ c2) (he : 0 ≤ e) (hm0 : 0 ≤ m0) (hm2 : 0 ≤ m2) :
    4 * (A * B) * ((c2 + e) * m0) ≤ 16 * (m0 + m2) * (A * c2 + A * B * e) := by
  have h1 : A * c2 * m0 * B ≤ A * c2 * m0 * 4 :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h2 : 0 ≤ A * c2 * m2 := by positivity
  have h3 : 0 ≤ A * B * e * m0 := by positivity
  have h4 : 0 ≤ A * B * e * m2 := by positivity
  nlinarith

/-- Assume `0 ≤ A`, `0 ≤ B`, `B * q ≤ 4 * c2`, `0 ≤ c2`, `0 ≤ e`, `0 ≤ m0`, and `0 ≤ m2`. Then `4
* (A * B) * (q * m2 + e * m0)` is bounded above by `16 * (m0 + m2) * (A * c2 + A * B * e)`. -/
theorem aniso_aux_large {A B c2 q e m0 m2 : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B) (hq : B * q ≤ 4 * c2)
    (hc : 0 ≤ c2) (he : 0 ≤ e) (hm0 : 0 ≤ m0) (hm2 : 0 ≤ m2) :
    4 * (A * B) * (q * m2 + e * m0) ≤ 16 * (m0 + m2) * (A * c2 + A * B * e) := by
  have h1 : A * m2 * (B * q) ≤ A * m2 * (4 * c2) := mul_le_mul_of_nonneg_left hq (by positivity)
  have h2 : 0 ≤ A * c2 * m0 := by positivity
  have h3 : 0 ≤ A * B * e * m0 := by positivity
  have h4 : 0 ≤ A * B * e * m2 := by positivity
  nlinarith

/-- **Anisotropic upper bound** (paper (5.2), `±A[f] ⪯ C Σ`): with `n = (v − a)/|v − a|`,
`|⟪A[f](v) ξ, ξ⟫| ≤ 16 (m₀ + m₂) (⟨v⟩_a^γ ⟪ξ, n⟫² + ⟨v⟩_a^{γ+2} |ξ − ⟪ξ, n⟫ n|²)`, where
`m₀ = ∫ ⟨w⟩_a^{γ+2} |f|` and `m₂ = ∫ ⟨w⟩_a^{γ+2} |w − a|² |f|`. -/
theorem abs_inner_diffMatrix_le_aniso {γ : ℝ} (hγ : -2 ≤ γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * f w)
    (hfi2 : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * f w)) (v ξ : Vel d) :
    |⟪diffMatrix γ f v ξ, ξ⟫| ≤
      16 * ((∫ w, (1 + ‖w - a‖) ^ (γ + 2) * |f w|)
          + ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|)) *
        ((1 + ‖v - a‖) ^ γ * ⟪ξ, unitDir a v⟫ ^ 2
          + (1 + ‖v - a‖) ^ (γ + 2) * ‖ξ - ⟪ξ, unitDir a v⟫ • unitDir a v‖ ^ 2) := by
  have hm0 : 0 ≤ ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * |f w| := integral_nonneg fun w => by positivity
  have hm2 : 0 ≤ ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * (‖w - a‖ ^ 2 * |f w|) :=
    integral_nonneg fun w => by positivity
  have hr0 : 0 ≤ ‖v - a‖ := norm_nonneg _
  have h1r : 0 < 1 + ‖v - a‖ := by linarith
  have hpow : (1 + ‖v - a‖) ^ (γ + 2) = (1 + ‖v - a‖) ^ γ * (1 + ‖v - a‖) ^ 2 := by
    rw [rpow_add h1r, rpow_two]
  have hpy := norm_sq_eq_inner_unitDir_sq_add a v ξ
  rw [hpow]
  rcases lt_or_ge ‖v - a‖ 1 with hr1 | hr1
  · -- `|v − a| < 1`: no anisotropy needed
    have h := abs_inner_diffMatrix_le_split hγ hf hfi hfi2 v 0 ξ
    simp only [zero_smul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at h
    rw [hpow, hpy] at h
    exact h.trans (aniso_aux_small (by positivity) (sq_nonneg _) (by nlinarith) (sq_nonneg _)
      (sq_nonneg _) hm0 hm2)
  · -- `|v − a| ≥ 1`: split `ξ = (c/r)(v − a) + η`
    have hrpos : 0 < ‖v - a‖ := by linarith
    have hξ : ξ = (⟪ξ, unitDir a v⟫ / ‖v - a‖) • (v - a)
        + (ξ - ⟪ξ, unitDir a v⟫ • unitDir a v) := by
      rw [unitDir, smul_smul, div_eq_mul_inv]; abel
    have h := abs_inner_diffMatrix_le_split hγ hf hfi hfi2 v (⟪ξ, unitDir a v⟫ / ‖v - a‖)
      (ξ - ⟪ξ, unitDir a v⟫ • unitDir a v)
    rw [← hξ, hpow] at h
    refine h.trans (aniso_aux_large (by positivity) (sq_nonneg _) ?_ (sq_nonneg _)
      (sq_nonneg _) hm0 hm2)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h4 : (1 + ‖v - a‖) ^ 2 ≤ 4 * ‖v - a‖ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ⟪ξ, unitDir a v⟫)]

/-! ### Weighted `L²` form: the paper's (5.5) -/

/-- `⟨w⟩_a^k M_{ρ,a,θ}` is integrable (`k ≥ 0`). -/
theorem integrable_weight_center_mul_maxwellian {ρ θ k : ℝ} (hθ : 0 < θ) (hk : 0 ≤ k)
    (a : Vel d) : Integrable fun w => (1 + ‖w - a‖) ^ k * maxwellian ρ a θ w := by
  refine ((integrable_weight_mul_maxwellian (ρ := ρ) (u := (0 : Vel d)) hθ hk).comp_sub_right
    a).congr (Eventually.of_forall fun w => ?_)
  simp only [maxwellian, sub_zero]

/-- **Cauchy–Schwarz with Gaussian weights**: for `k + N ≥ 0`,
`∫ ⟨w⟩_a^k |M₁^{1/2} f| ≤ (∫ ⟨w⟩_a^{2(k+N)} M₁)^{1/2} (∫ ⟨w⟩_a^{−2N} f²)^{1/2}`,
`M₁ = M_{1,a,θ}`; the integrand on the left is integrable. -/
theorem integral_weight_mul_abs_sqrt_maxwellian_mul_le {θ k N : ℝ} (hθ : 0 < θ)
    (hkN : 0 ≤ k + N) {f : Vel d → ℝ} {a : Vel d} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2) :
    Integrable (fun w => (1 + ‖w - a‖) ^ k * (√(maxwellian 1 a θ w) * f w)) ∧
    ∫ w, (1 + ‖w - a‖) ^ k * |√(maxwellian 1 a θ w) * f w| ≤
      √(∫ w, (1 + ‖w - a‖) ^ (2 * (k + N)) * maxwellian 1 a θ w) *
        √(∫ w, (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2) := by
  set F1 : Vel d → ℝ := fun w => (1 + ‖w - a‖) ^ (k + N) * √(maxwellian 1 a θ w)
  set F2 : Vel d → ℝ := fun w => (1 + ‖w - a‖) ^ (-N) * |f w|
  have hW : ∀ w : Vel d, 0 < 1 + ‖w - a‖ := fun w => by positivity
  have hM : Continuous (maxwellian 1 a θ (d := d)) :=
    (maxwellian_differentiable hθ.ne').continuous
  have hrp : ∀ (w : Vel d) (s : ℝ), ((1 + ‖w - a‖) ^ s) ^ 2 = (1 + ‖w - a‖) ^ (2 * s) := by
    intro w s
    rw [← rpow_natCast, ← rpow_mul (hW w).le]; push_cast; ring_nf
  have hF1sq : ∀ w, F1 w ^ 2 = (1 + ‖w - a‖) ^ (2 * (k + N)) * maxwellian 1 a θ w := by
    intro w
    simp only [F1, mul_pow, hrp, Real.sq_sqrt (maxwellian_pos one_pos hθ w).le]
  have hF2sq : ∀ w, F2 w ^ 2 = (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2 := by
    intro w
    simp only [F2, mul_pow, hrp, sq_abs]; ring_nf
  have hF1m : AEStronglyMeasurable F1 :=
    (((continuous_const.add (continuous_norm.comp (continuous_id.sub continuous_const))).rpow_const
      fun w => Or.inl (hW w).ne').mul hM.sqrt).aestronglyMeasurable
  have hF2m : AEStronglyMeasurable F2 :=
    ((((continuous_const.add (continuous_norm.comp (continuous_id.sub
      continuous_const))).rpow_const fun w => Or.inl (hW w).ne').aestronglyMeasurable).mul
      (continuous_abs.comp_aestronglyMeasurable hf))
  have hF1 : MemLp F1 2 := by
    rw [memLp_two_iff_integrable_sq hF1m]; simp only [hF1sq]
    exact integrable_weight_center_mul_maxwellian hθ (by linarith) a
  have hF2 : MemLp F2 2 := by
    rw [memLp_two_iff_integrable_sq hF2m]; simp only [hF2sq]; exact hfi
  have hprod : ∀ w, (1 + ‖w - a‖) ^ k * |√(maxwellian 1 a θ w) * f w| = F1 w * F2 w := by
    intro w
    simp only [F1, F2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (1 + ‖w - a‖) ^ k = (1 + ‖w - a‖) ^ (k + N) * (1 + ‖w - a‖) ^ (-N) := by
      rw [← rpow_add (hW w)]; ring_nf
    rw [this]; ring
  have hint : Integrable fun w => F1 w * F2 w := hF1.integrable_mul hF2
  refine ⟨?_, ?_⟩
  · refine hint.mono' ((((continuous_const.add (continuous_norm.comp (continuous_id.sub
      continuous_const))).rpow_const fun w => Or.inl (hW w).ne').aestronglyMeasurable).mul
      (hM.sqrt.aestronglyMeasurable.mul hf))
      (Eventually.of_forall fun w => ?_)
    rw [← hprod, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  · simp only [hprod]
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (f := F1) (g := F2)
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun w => by positivity) (Eventually.of_forall fun w => by positivity)
      (by rw [ENNReal.ofReal_ofNat]; exact hF1) (by rw [ENNReal.ofReal_ofNat]; exact hF2)
    simp only [rpow_two, hF1sq, hF2sq, ← Real.sqrt_eq_rpow] at h
    exact h

/-- **Paper (5.5)**: `|A[M₁^{1/2} f](v) e| ≤ 2 C_N ⟨v⟩_a^{γ+2} |e| ‖⟨w⟩_a^{−N} f‖_{L²}` with
`C_N = ‖⟨w⟩_a^{γ+2+N} M₁^{1/2}‖_{L²}`, `M₁ = M_{1,a,θ}`, for `γ ≥ −2`, `N ≥ 0`. -/
theorem norm_diffMatrix_sqrt_maxwellian_mul_le {γ θ N : ℝ} (hγ : -2 ≤ γ) (hθ : 0 < θ)
    (hN : 0 ≤ N) {f : Vel d → ℝ} {a : Vel d} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2) (v e : Vel d) :
    ‖diffMatrix γ (fun w => √(maxwellian 1 a θ w) * f w) v e‖ ≤
      2 * √(∫ w, (1 + ‖w - a‖) ^ (2 * (γ + 2 + N)) * maxwellian 1 a θ w) *
        (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖ * √(∫ w, (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2) := by
  obtain ⟨hi, hle⟩ := integral_weight_mul_abs_sqrt_maxwellian_mul_le (k := γ + 2) hθ
    (by linarith) hf hfi
  refine (norm_diffMatrix_le hγ hi v e).trans ?_
  have h0 : 0 ≤ 2 * (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖ := by positivity
  calc 2 * (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖ *
        ∫ w, (1 + ‖w - a‖) ^ (γ + 2) * |√(maxwellian 1 a θ w) * f w|
      ≤ 2 * (1 + ‖v - a‖) ^ (γ + 2) * ‖e‖ *
        (√(∫ w, (1 + ‖w - a‖) ^ (2 * (γ + 2 + N)) * maxwellian 1 a θ w) *
          √(∫ w, (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2)) := mul_le_mul_of_nonneg_left hle h0
    _ = _ := by ring

/-- Drift analogue of (5.5): `|b[M₁^{1/2} f](v)| ≤ |d − 1| C'_N ⟨v⟩_a^{γ+1} ‖⟨w⟩_a^{−N} f‖_{L²}`,
`C'_N = ‖⟨w⟩_a^{γ+1+N} M₁^{1/2}‖_{L²}`, for `γ ≥ −1`, `N ≥ 0`. -/
theorem norm_drift_sqrt_maxwellian_mul_le {γ θ N : ℝ} (hγ : -1 ≤ γ) (hθ : 0 < θ)
    (hN : 0 ≤ N) {f : Vel d → ℝ} {a : Vel d} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2) (v : Vel d) :
    ‖drift γ (fun w => √(maxwellian 1 a θ w) * f w) v‖ ≤
      |(d : ℝ) - 1| * √(∫ w, (1 + ‖w - a‖) ^ (2 * (γ + 1 + N)) * maxwellian 1 a θ w) *
        (1 + ‖v - a‖) ^ (γ + 1) * √(∫ w, (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2) := by
  obtain ⟨hi, hle⟩ := integral_weight_mul_abs_sqrt_maxwellian_mul_le (k := γ + 1) hθ
    (by linarith) hf hfi
  refine (norm_drift_le hγ hi v).trans ?_
  have h0 : 0 ≤ |(d : ℝ) - 1| * (1 + ‖v - a‖) ^ (γ + 1) := by positivity
  calc |(d : ℝ) - 1| * (1 + ‖v - a‖) ^ (γ + 1) *
        ∫ w, (1 + ‖w - a‖) ^ (γ + 1) * |√(maxwellian 1 a θ w) * f w|
      ≤ |(d : ℝ) - 1| * (1 + ‖v - a‖) ^ (γ + 1) *
        (√(∫ w, (1 + ‖w - a‖) ^ (2 * (γ + 1 + N)) * maxwellian 1 a θ w) *
          √(∫ w, (1 + ‖w - a‖) ^ (-2 * N) * f w ^ 2)) := mul_le_mul_of_nonneg_left hle h0
    _ = _ := by ring

/-! ### The lower bound for `A[M]` -/

/-- If `0 ≤ γ`, then `⟪kernel γ z ξ, ξ⟫` equals `‖z‖ ^ γ * (‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2)`. -/
theorem inner_kernel_self_eq {γ : ℝ} (hγ : 0 ≤ γ) (z ξ : Vel d) :
    ⟪kernel γ z ξ, ξ⟫ = ‖z‖ ^ γ * (‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2) := by
  rw [kernel_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  by_cases hz : z = 0
  · subst hz; simp [zero_rpow (by linarith : γ + 2 ≠ 0)]
  rw [rpow_add (norm_pos_iff.2 hz), rpow_two]
  ring

/-- `⟪z, ξ⟫ ^ 2` is bounded above by `‖z‖ ^ 2 * ‖ξ‖ ^ 2`. -/
theorem inner_sq_le (z ξ : Vel d) : ⟪z, ξ⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
  have := abs_real_inner_le_norm z ξ
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Second moment of the quadratic form against a Maxwellian:
`∫ M(w)(|v − w|²|ξ|² − ⟪v − w, ξ⟫²) dw = ρ((|v − a|² + (d − 1)θ)|ξ|² − ⟪v − a, ξ⟫²)`. -/
theorem integral_maxwellian_mul_quad {ρ θ : ℝ} (hθ : 0 < θ) (a v ξ : Vel d) :
    ∫ w, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) =
      ρ * ((‖v - a‖ ^ 2 + ((d : ℝ) - 1) * θ) * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = v - a := ⟨_, rfl⟩
  rw [← hx]
  have e : ∀ w, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) =
      (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2) * maxwellian ρ a θ w
      + (-2 * ‖ξ‖ ^ 2) * (maxwellian ρ a θ w * ⟪x, w - a⟫)
      + ‖ξ‖ ^ 2 * (maxwellian ρ a θ w * ‖w - a‖ ^ 2)
      + (2 * ⟪x, ξ⟫) * (maxwellian ρ a θ w * ⟪ξ, w - a⟫)
      - maxwellian ρ a θ w * (⟪ξ, w - a⟫ * ⟪ξ, w - a⟫) := by
    intro w
    have hvw : v - w = x - (w - a) := by rw [hx]; abel
    rw [hvw, norm_sub_sq_real x (w - a), inner_sub_left x (w - a) ξ, real_inner_comm ξ (w - a)]
    ring
  simp_rw [e]
  rw [integral_sub, integral_add, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_maxwellian hθ,
    integral_maxwellian_mul_inner_sub hθ, integral_maxwellian_mul_norm_sub_sq hθ,
    integral_maxwellian_mul_inner_sub hθ, integral_maxwellian_mul_inner_sub_mul_inner_sub hθ,
    real_inner_self_eq_norm_sq]
  · ring
  all_goals maxwellian_integrable

/-- **Restriction bound.** If `|v − w|^γ ≥ λ ≥ 0` on a measurable set `S`, then
`⟪A[M](v)ξ, ξ⟫ ≥ λ (∫ M q − ∫_{Sᶜ} M q)`, `q(w) = |v − w|²|ξ|² − ⟪v − w, ξ⟫²`. -/
theorem le_inner_diffMatrix_of_restrict {γ ρ θ lam : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (a v ξ : Vel d) {S : Set (Vel d)} (hS : MeasurableSet S)
    (hl : ∀ w ∈ S, lam ≤ ‖v - w‖ ^ γ) :
    lam * ((∫ w, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) -
        ∫ w in Sᶜ, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) ≤
      ⟪diffMatrix γ (maxwellian ρ a θ) v ξ, ξ⟫ := by
  have hM0 : ∀ w, 0 ≤ maxwellian ρ a θ w := fun w => maxwellian_nonneg hρ hθ.le w
  have hq0 : ∀ w : Vel d, 0 ≤ ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 := fun w =>
    sub_nonneg.2 (inner_sq_le _ _)
  have hMq : Integrable fun w =>
      maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) := by
    maxwellian_integrable
  have hMm : AEStronglyMeasurable (maxwellian (d := d) ρ a θ) :=
    continuous_maxwellian.aestronglyMeasurable
  have hMi : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 2) * maxwellian ρ a θ w :=
    integrable_weight_center_mul_maxwellian hθ (by linarith) a
  have hF : Integrable fun w => maxwellian ρ a θ w * ⟪kernel γ (v - w) ξ, ξ⟫ :=
    ((integrable_smul_kernel_center (by linarith) hMm hMi v ξ).inner_const ξ).congr
      (Eventually.of_forall fun w => by simp only [real_inner_smul_left])
  rw [inner_diffMatrix_eq_integral (a := a) (by linarith) hMm hMi]
  have h1 : lam * ((∫ w, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) -
        ∫ w in Sᶜ, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) =
      ∫ w, (lam * (maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) -
        Sᶜ.indicator (fun w =>
          lam * (maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2))) w) := by
    rw [integral_sub (hMq.const_mul lam) ((hMq.const_mul lam).indicator hS.compl),
      integral_const_mul, integral_indicator hS.compl, integral_const_mul]
    ring
  rw [h1]
  refine integral_mono ((hMq.const_mul lam).sub ((hMq.const_mul lam).indicator hS.compl)) hF
    fun w => ?_
  by_cases hw : w ∈ S
  · rw [Set.indicator_of_notMem (by simpa using hw), sub_zero, inner_kernel_self_eq hγ]
    have := mul_le_mul_of_nonneg_right (hl w hw) (mul_nonneg (hM0 w) (hq0 w))
    linarith
  · rw [Set.indicator_of_mem (by simpa using hw), sub_self]
    exact mul_nonneg (hM0 w) (inner_kernel_self_nonneg γ _ ξ)

/-- If `0 ≤ ρ` and `0 ≤ θ`, then `maxwellian ρ a θ w` is bounded above by `ρ * (2 * π * θ) ^ (-(d
: ℝ) / 2)`. -/
theorem maxwellian_le {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (a w : Vel d) :
    maxwellian ρ a θ w ≤ ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) := by
  rw [maxwellian]
  have hc : 0 ≤ ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) := by positivity
  have he : exp (-‖w - a‖ ^ 2 / (2 * θ)) ≤ 1 :=
    exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖w - a‖])
      (by positivity))
  nlinarith

/-- **Uniform lower bound** `⟪A[M](v)ξ, ξ⟫ ≥ c₁ |ξ|²` (`d ≥ 2`, `γ ≥ 0`): restrict the
integral to `|v − w| ≥ r` with `r` so small that the ball `B(v, r)` carries little mass. -/
theorem exists_inner_diffMatrix_maxwellian_ge_norm_sq (hd : 2 ≤ d) {γ ρ θ : ℝ} (hγ : 0 ≤ γ)
    (hρ : 0 < ρ) (hθ : 0 < θ) (a : Vel d) :
    ∃ c > 0, ∀ v ξ : Vel d, c * ‖ξ‖ ^ 2 ≤ ⟪diffMatrix γ (maxwellian ρ a θ) v ξ, ξ⟫ := by
  set K : ℝ := ρ * ((d : ℝ) - 1) * θ with hK
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hKpos : 0 < K := by positivity
  set Mx : ℝ := ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) with hMx
  have hMx0 : 0 ≤ Mx := by positivity
  set V1 : ℝ := (volume (ball (0 : Vel d) 1)).toReal with hV1
  have hV10 : 0 ≤ V1 := ENNReal.toReal_nonneg
  set r : ℝ := min 1 (K / (2 * (Mx * V1 + 1))) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrK : Mx * V1 * r ≤ K / 2 := by
    have h1 : r ≤ K / (2 * (Mx * V1 + 1)) := min_le_right _ _
    have h2 : Mx * V1 * r ≤ (Mx * V1 + 1) * (K / (2 * (Mx * V1 + 1))) := by
      apply mul_le_mul (by linarith) h1 hr0.le (by positivity)
    have h3 : (Mx * V1 + 1) * (K / (2 * (Mx * V1 + 1))) = K / 2 := by
      field_simp
    linarith
  refine ⟨r ^ γ * (K / 2), by positivity, fun v ξ => ?_⟩
  have hres := le_inner_diffMatrix_of_restrict (lam := r ^ γ) hγ hρ.le hθ a v ξ
    (S := (ball v r)ᶜ) measurableSet_ball.compl (fun w hw => by
      have : r ≤ ‖v - w‖ := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw
      exact rpow_le_rpow hr0.le this hγ)
  rw [compl_compl, integral_maxwellian_mul_quad hθ] at hres
  have hball : ∫ w in ball v r, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) ≤
      K / 2 * ‖ξ‖ ^ 2 := by
    have hvol : (volume (ball v r)).toReal = r ^ d * V1 := by
      rw [Measure.addHaar_ball_of_pos _ _ hr0, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (by positivity)]
    calc ∫ w in ball v r, maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)
        ≤ ∫ w in ball v r, Mx * (r ^ 2 * ‖ξ‖ ^ 2) := by
          refine setIntegral_mono_on ?_ (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun w hw => ?_
          · exact Integrable.integrableOn (by maxwellian_integrable)
          · have hvw : ‖v - w‖ ≤ r := by
              have := mem_ball.1 hw
              rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
            have hq : ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 ≤ r ^ 2 * ‖ξ‖ ^ 2 := by
              have := sq_nonneg ⟪v - w, ξ⟫
              have : ‖v - w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvw 2
              nlinarith [sq_nonneg ‖ξ‖]
            exact mul_le_mul (maxwellian_le hρ.le hθ.le a w) hq
              (sub_nonneg.2 (inner_sq_le _ _)) hMx0
      _ = r ^ d * V1 * (Mx * (r ^ 2 * ‖ξ‖ ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ ≤ K / 2 * ‖ξ‖ ^ 2 := by
          have hrd : r ^ d * r ^ 2 ≤ r := by
            calc r ^ d * r ^ 2 ≤ 1 * r := by
                  rw [sq, ← mul_assoc]
                  exact mul_le_mul (mul_le_one₀ (pow_le_one₀ hr0.le hr1) hr0.le hr1) le_rfl
                    hr0.le zero_le_one
              _ = r := one_mul r
          have : r ^ d * V1 * (Mx * (r ^ 2 * ‖ξ‖ ^ 2)) = (Mx * V1) * (r ^ d * r ^ 2) * ‖ξ‖ ^ 2 := by
            ring
          rw [this]
          have h5 : (Mx * V1) * (r ^ d * r ^ 2) ≤ Mx * V1 * r :=
            mul_le_mul_of_nonneg_left hrd (by positivity)
          nlinarith [sq_nonneg ‖ξ‖]
  have hcs := inner_sq_le (v - a) ξ
  have hγr : 0 ≤ r ^ γ := by positivity
  have : r ^ γ * (K / 2) * ‖ξ‖ ^ 2 ≤ r ^ γ * (ρ * ((‖v - a‖ ^ 2 + ((d : ℝ) - 1) * θ) *
      ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) - ∫ w in ball v r,
        maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hγr
    have : ρ * ((‖v - a‖ ^ 2 + ((d : ℝ) - 1) * θ) * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) =
        ρ * (‖v - a‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) + K * ‖ξ‖ ^ 2 := by rw [hK]; ring
    rw [this]
    nlinarith [mul_nonneg hρ.le (sub_nonneg.2 hcs)]
  linarith

/-- **Large velocities.** For `|v − a| ≥ R`: restricting to `|w − a| ≤ |v − a|/2`, where
`|v − w| ≥ |v − a|/2`, gives
`⟪A[M](v)ξ, ξ⟫ ≥ (|v − a|/2)^γ (ρ(|v − a|²|ξ|² − ⟪v − a, ξ⟫²) + ρ(d − 1)θ|ξ|²/2)`. -/
theorem exists_inner_diffMatrix_maxwellian_ge_large (hd : 2 ≤ d) {γ ρ θ : ℝ} (hγ : 0 ≤ γ)
    (hρ : 0 < ρ) (hθ : 0 < θ) (a : Vel d) :
    ∃ R ≥ 1, ∀ v ξ : Vel d, R ≤ ‖v - a‖ →
      (‖v - a‖ / 2) ^ γ * (ρ * (‖v - a‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) +
        ρ * ((d : ℝ) - 1) * θ / 2 * ‖ξ‖ ^ 2) ≤ ⟪diffMatrix γ (maxwellian ρ a θ) v ξ, ξ⟫ := by
  set K : ℝ := ρ * ((d : ℝ) - 1) * θ with hK
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hKpos : 0 < K := by positivity
  set m4 : ℝ := ρ * d * (d + 2) * θ ^ 2 with hm4
  have hm40 : 0 ≤ m4 := by positivity
  refine ⟨max 1 (72 * m4 / K), le_max_left _ _, fun v ξ hR => ?_⟩
  set X := ‖v - a‖ with hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hR
  have hX0 : 0 < X := by linarith
  have hXK : 72 * m4 ≤ K * X ^ 2 := by
    have h1 : 72 * m4 / K ≤ X := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hKpos] at h1
    nlinarith
  have hres := le_inner_diffMatrix_of_restrict (lam := (X / 2) ^ γ) hγ hρ.le hθ a v ξ
    (S := closedBall a (X / 2)) measurableSet_closedBall (fun w hw => by
      have hw' : ‖w - a‖ ≤ X / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have : X / 2 ≤ ‖v - w‖ := by
        have := norm_sub_norm_le (v - a) (w - a)
        rw [sub_sub_sub_cancel_right] at this
        linarith
      exact rpow_le_rpow (by positivity) this hγ)
  rw [integral_maxwellian_mul_quad hθ] at hres
  have htail : ∫ w in (closedBall a (X / 2))ᶜ,
      maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) ≤ K / 2 * ‖ξ‖ ^ 2 := by
    have hM4 : Integrable fun w => maxwellian ρ a θ w * ‖w - a‖ ^ 4 := by maxwellian_integrable
    calc ∫ w in (closedBall a (X / 2))ᶜ,
          maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)
        ≤ ∫ w in (closedBall a (X / 2))ᶜ,
          36 * ‖ξ‖ ^ 2 / X ^ 2 * (maxwellian ρ a θ w * ‖w - a‖ ^ 4) := by
          refine setIntegral_mono_on (Integrable.integrableOn (by maxwellian_integrable))
            (hM4.const_mul _).integrableOn measurableSet_closedBall.compl fun w hw => ?_
          have ht : X / 2 < ‖w - a‖ := by
            simpa [mem_closedBall, dist_eq_norm] using hw
          have hvw : ‖v - w‖ ≤ X + ‖w - a‖ := by
            have := norm_sub_le (v - a) (w - a)
            rwa [sub_sub_sub_cancel_right] at this
          have key : ‖v - w‖ ^ 2 ≤ 36 * ‖w - a‖ ^ 4 / X ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : ‖v - w‖ ≤ 3 * ‖w - a‖ := by linarith
            have h9 : ‖v - w‖ ^ 2 ≤ 9 * ‖w - a‖ ^ 2 := by
              nlinarith [norm_nonneg (v - w)]
            have h4 : X ^ 2 ≤ 4 * ‖w - a‖ ^ 2 := by nlinarith
            nlinarith [sq_nonneg ‖w - a‖, sq_nonneg X]
          have hM := maxwellian_nonneg (u := a) (ρ := ρ) hρ.le hθ.le w
          have hq : ‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2 ≤
              36 * ‖ξ‖ ^ 2 / X ^ 2 * ‖w - a‖ ^ 4 := by
            have : 36 * ‖ξ‖ ^ 2 / X ^ 2 * ‖w - a‖ ^ 4 = 36 * ‖w - a‖ ^ 4 / X ^ 2 * ‖ξ‖ ^ 2 := by
              ring
            rw [this]
            nlinarith [sq_nonneg ⟪v - w, ξ⟫, sq_nonneg ‖ξ‖]
          calc maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)
              ≤ maxwellian ρ a θ w * (36 * ‖ξ‖ ^ 2 / X ^ 2 * ‖w - a‖ ^ 4) :=
                mul_le_mul_of_nonneg_left hq hM
            _ = _ := by ring
      _ = 36 * ‖ξ‖ ^ 2 / X ^ 2 *
          ∫ w in (closedBall a (X / 2))ᶜ, maxwellian ρ a θ w * ‖w - a‖ ^ 4 :=
          integral_const_mul _ _
      _ ≤ 36 * ‖ξ‖ ^ 2 / X ^ 2 * ∫ w, maxwellian ρ a θ w * ‖w - a‖ ^ 4 := by
          refine mul_le_mul_of_nonneg_left (setIntegral_le_integral hM4
            (Eventually.of_forall fun w => ?_)) (by positivity)
          exact mul_nonneg (maxwellian_nonneg hρ.le hθ.le w) (by positivity)
      _ = 36 * ‖ξ‖ ^ 2 / X ^ 2 * m4 := by rw [integral_maxwellian_mul_norm_sub_pow_four hθ]
      _ ≤ K / 2 * ‖ξ‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg ‖ξ‖, mul_le_mul_of_nonneg_left hXK (sq_nonneg ‖ξ‖)]
  have hγr : 0 ≤ (X / 2) ^ γ := by positivity
  have : (X / 2) ^ γ * (ρ * (X ^ 2 * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) + K / 2 * ‖ξ‖ ^ 2) ≤
      (X / 2) ^ γ * (ρ * ((X ^ 2 + ((d : ℝ) - 1) * θ) * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) -
        ∫ w in (closedBall a (X / 2))ᶜ,
          maxwellian ρ a θ w * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hγr
    have : ρ * ((X ^ 2 + ((d : ℝ) - 1) * θ) * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) =
        ρ * (X ^ 2 * ‖ξ‖ ^ 2 - ⟪v - a, ξ⟫ ^ 2) + K * ‖ξ‖ ^ 2 := by rw [hK]; ring
    rw [this]
    linarith
  rw [hK] at this
  linarith

/-- **Lower bound for the Maxwellian diffusion matrix** (paper Lemma 5.1, lower half of (5.2b);
Degond–Lemou, Guo [47, Lemma 3]): for `d ≥ 2`, `γ ≥ 0` and `M = M_{ρ,a,θ}` (`ρ, θ > 0`) there is
`c > 0` with `c (⟨v⟩_a^γ ⟪ξ, n⟫² + ⟨v⟩_a^{γ+2} |ξ − ⟪ξ, n⟫ n|²) ≤ ⟪A[M](v) ξ, ξ⟫`,
`n = (v − a)/|v − a|`, i.e. `A[M] ⪰ c Σ`. -/
theorem exists_inner_diffMatrix_maxwellian_ge (hd : 2 ≤ d) {γ ρ θ : ℝ} (hγ : 0 ≤ γ)
    (hρ : 0 < ρ) (hθ : 0 < θ) (a : Vel d) :
    ∃ c > 0, ∀ v ξ : Vel d,
      c * ((1 + ‖v - a‖) ^ γ * ⟪ξ, unitDir a v⟫ ^ 2
          + (1 + ‖v - a‖) ^ (γ + 2) * ‖ξ - ⟪ξ, unitDir a v⟫ • unitDir a v‖ ^ 2) ≤
        ⟪diffMatrix γ (maxwellian ρ a θ) v ξ, ξ⟫ := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_inner_diffMatrix_maxwellian_ge_norm_sq hd hγ hρ hθ a
  obtain ⟨R, hR1, h2⟩ := exists_inner_diffMatrix_maxwellian_ge_large hd hγ hρ hθ a
  set K : ℝ := ρ * ((d : ℝ) - 1) * θ with hK
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hKpos : 0 < K := by positivity
  set m : ℝ := min (K / 2) (ρ / 4) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have h4γ : 0 < (4 : ℝ) ^ γ := by positivity
  have hRγ : 0 < (1 + R) ^ (γ + 2) := by positivity
  refine ⟨min (c₁ / (1 + R) ^ (γ + 2)) (m / 4 ^ γ), lt_min (by positivity) (by positivity),
    fun v ξ => ?_⟩
  set c := min (c₁ / (1 + R) ^ (γ + 2)) (m / 4 ^ γ) with hc
  have hc0 : 0 ≤ c := (lt_min (by positivity) (by positivity) : 0 < c).le
  set X := ‖v - a‖ with hX
  set s := ⟪ξ, unitDir a v⟫ with hs
  set η := ξ - s • unitDir a v with hη
  have hpy : ‖ξ‖ ^ 2 = s ^ 2 + ‖η‖ ^ 2 := norm_sq_eq_inner_unitDir_sq_add a v ξ
  have hX0 : 0 ≤ X := norm_nonneg _
  rcases lt_or_ge X R with hXR | hXR
  · -- bounded velocities
    have hb1 : (1 + X) ^ γ ≤ (1 + R) ^ (γ + 2) :=
      (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
        (rpow_le_rpow (by positivity) (by linarith) (by linarith))
    have hb2 : (1 + X) ^ (γ + 2) ≤ (1 + R) ^ (γ + 2) :=
      rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hT : (1 + X) ^ γ * s ^ 2 + (1 + X) ^ (γ + 2) * ‖η‖ ^ 2 ≤
        (1 + R) ^ (γ + 2) * ‖ξ‖ ^ 2 := by
      rw [hpy]
      nlinarith [mul_le_mul_of_nonneg_right hb1 (sq_nonneg s),
        mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖η‖)]
    have hcc : c * (1 + R) ^ (γ + 2) ≤ c₁ := by
      have := mul_le_mul_of_nonneg_right (min_le_left (c₁ / (1 + R) ^ (γ + 2)) (m / 4 ^ γ))
        hRγ.le
      rwa [div_mul_cancel₀ _ hRγ.ne'] at this
    calc c * ((1 + X) ^ γ * s ^ 2 + (1 + X) ^ (γ + 2) * ‖η‖ ^ 2)
        ≤ c * ((1 + R) ^ (γ + 2) * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hT hc0
      _ = (c * (1 + R) ^ (γ + 2)) * ‖ξ‖ ^ 2 := by ring
      _ ≤ c₁ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      _ ≤ _ := h1 v ξ
  · -- large velocities
    have hX1 : 1 ≤ X := hR1.trans hXR
    have hXpos : 0 < X := by linarith
    set P := (X / 2) ^ γ with hP
    have hP0 : 0 ≤ P := by positivity
    have hg1 : (1 + X) ^ γ ≤ 4 ^ γ * P := by
      rw [hP, ← mul_rpow (by norm_num) (by positivity)]
      exact rpow_le_rpow (by positivity) (by linarith) hγ
    have hg2 : (1 + X) ^ (γ + 2) ≤ 4 ^ γ * P * (4 * X ^ 2) := by
      rw [rpow_add (by positivity), rpow_two]
      exact mul_le_mul hg1 (by nlinarith) (by positivity) (by positivity)
    have hT : (1 + X) ^ γ * s ^ 2 + (1 + X) ^ (γ + 2) * ‖η‖ ^ 2 ≤
        4 ^ γ * P * (s ^ 2 + 4 * X ^ 2 * ‖η‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hg1 (sq_nonneg s),
        mul_le_mul_of_nonneg_right hg2 (sq_nonneg ‖η‖)]
    have hxs : ⟪v - a, ξ⟫ = X * s := by
      rw [hs, unitDir, real_inner_smul_right, real_inner_comm, ← mul_assoc,
        mul_inv_cancel₀ hXpos.ne', one_mul]
    have hlow := h2 v ξ hXR
    rw [hxs] at hlow
    have hcm : c * 4 ^ γ ≤ m := by
      have := mul_le_mul_of_nonneg_right (min_le_right (c₁ / (1 + R) ^ (γ + 2)) (m / 4 ^ γ))
        h4γ.le
      rwa [div_mul_cancel₀ _ h4γ.ne'] at this
    have hmK : m ≤ K / 2 := min_le_left _ _
    have hmρ : m ≤ ρ / 4 := min_le_right _ _
    have hin : m * (s ^ 2 + 4 * X ^ 2 * ‖η‖ ^ 2) ≤
        ρ * (X ^ 2 * ‖ξ‖ ^ 2 - (X * s) ^ 2) + K / 2 * ‖ξ‖ ^ 2 := by
      rw [hpy]
      have e1 : m * s ^ 2 ≤ K / 2 * s ^ 2 := mul_le_mul_of_nonneg_right hmK (sq_nonneg s)
      have e2 : m * (4 * X ^ 2 * ‖η‖ ^ 2) ≤ ρ / 4 * (4 * X ^ 2 * ‖η‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hmρ (by positivity)
      nlinarith [sq_nonneg ‖η‖, hKpos]
    calc c * ((1 + X) ^ γ * s ^ 2 + (1 + X) ^ (γ + 2) * ‖η‖ ^ 2)
        ≤ c * (4 ^ γ * P * (s ^ 2 + 4 * X ^ 2 * ‖η‖ ^ 2)) := mul_le_mul_of_nonneg_left hT hc0
      _ = P * ((c * 4 ^ γ) * (s ^ 2 + 4 * X ^ 2 * ‖η‖ ^ 2)) := by ring
      _ ≤ P * (m * (s ^ 2 + 4 * X ^ 2 * ‖η‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcm (by positivity)) hP0
      _ ≤ P * (ρ * (X ^ 2 * ‖ξ‖ ^ 2 - (X * s) ^ 2) + K / 2 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hin hP0
      _ ≤ _ := hlow

/-! ### Derivative of the diffusion matrix: the paper's (5.3) with `i = 1` -/

/-- **Paper (5.3), `i = 1`**: for `γ > −1` the map `v ↦ A[f](v) e` is differentiable and
`|∇_v A[f](v) e| ≤ (|γ + 2| + |γ| + 2) ⟨v⟩_a^{γ+1} |e| ∫ ⟨w⟩_a^{γ+1} |f|`. -/
theorem norm_fderiv_diffMatrix_le {γ : ℝ} (hγ : -1 < γ) {f : Vel d → ℝ} {a : Vel d}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (hfa : Integrable fun w => (1 + ‖w - a‖) ^ (γ + 1) * f w) (v e : Vel d) :
    DifferentiableAt ℝ (fun x => diffMatrix γ f x e) v ∧
    ‖fderiv ℝ (fun x => diffMatrix γ f x e) v‖ ≤
      (|γ + 2| + |γ| + 2) * (1 + ‖v - a‖) ^ (γ + 1) * ‖e‖ *
        ∫ w, (1 + ‖w - a‖) ^ (γ + 1) * |f w| := by
  have hD := hasFDerivAt_integral_smul_kernel hγ hf hfi e v
  refine ⟨hD.differentiableAt, ?_⟩
  set K := |γ + 2| + |γ| + 2
  have hK : 0 ≤ K := by positivity
  rw [show (fun x => diffMatrix γ f x e) = fun x => ∫ w, f w • kernel γ (x - w) e from rfl,
    hD.fderiv, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hfa.norm.const_mul
    (K * (1 + ‖v - a‖) ^ (γ + 1) * ‖e‖)).congr (Eventually.of_forall fun w => ?_))
    (Eventually.of_forall fun w => ?_)
  · have hW : 0 ≤ (1 + ‖w - a‖) ^ (γ + 1) := by positivity
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hW]
  · have hb := norm_sub_rpow_le_center (q := γ + 1) (p := γ + 1) (by linarith) le_rfl a v w
    rw [norm_smul, Real.norm_eq_abs]
    calc |f w| * ‖kernelDeriv γ (v - w) e‖
        ≤ |f w| * (K * ((1 + ‖v - a‖) ^ (γ + 1) * (1 + ‖w - a‖) ^ (γ + 1)) * ‖e‖) := by
          gcongr; exact (norm_kernelDeriv_le γ _ e).trans (by gcongr)
      _ = _ := by ring

end KineticTheory.Landau

end
