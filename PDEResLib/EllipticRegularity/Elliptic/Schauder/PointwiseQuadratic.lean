import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBoundPatching

/-!
# Second derivatives from pointwise quadratic approximation

If a function `u` is approximated at every point `z` of an open set by a polynomial of degree two
with the error `M |y − z|^{2+α}`, uniformly in `z`, then `u` is twice differentiable, the
polynomials are the Taylor polynomials, and the second derivative is Hölder continuous with the
exponent `α`. No equation is needed, and the space is an arbitrary normed space.

## Main results

* `coeff_le_of_abs_quadPoly_le`: the coefficients of a polynomial are bounded by its supremum.
* `hasFDerivAt_of_norm_sub_le_rpow`: differentiability from a bound of the order `1 + α`.
* `hasFDerivAt_fderiv_of_quadratic_approx`: the second derivatives.
* `contDiffOn_of_quadratic_approx`: the class `C^{2,α}`, with the Hölder bound.
-/

open Metric Filter Topology Set PDEResLib

namespace EllipticRegularity

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **The coefficients of a polynomial of degree two** are bounded by its supremum over a ball. -/
theorem coeff_le_of_abs_quadPoly_le {z : E} {c A r : ℝ} {l : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) (hr : 0 < r) (h : ∀ y, ‖y - z‖ ≤ r → |quadPoly z c l B y| ≤ A) :
    |c| ≤ A ∧ r * ‖l‖ ≤ A ∧ r ^ 2 * ‖B‖ ≤ 8 * A := by
  have h0 : |c| ≤ A := by simpa [quadPoly] using h z (by simpa using hr.le)
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  have h1 : ∀ v : E, ‖v‖ ≤ r → |l v| ≤ A ∧ |B v v| ≤ 4 * A := fun v hv ↦ by
    have h2 := abs_le.1 (h (z + v) (by simpa using hv))
    have h3 := abs_le.1 (h (z + -v) (by simpa using hv))
    have h4 := abs_le.1 h0
    simp only [quadPoly, add_sub_cancel_left, map_neg, _root_.neg_apply, neg_neg] at h2 h3
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h2 : ∀ v : E, v ≠ 0 → ‖(r * ‖v‖⁻¹) • v‖ ≤ r := fun v hv ↦ by
    have := norm_pos_iff.2 hv
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ this.ne',
      mul_one]
  have h3 : ∀ v : E, |B v v| ≤ 4 * A / r ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 := norm_pos_iff.2 hv
    have h4 := (h1 _ (h2 v hv)).2
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h4
    rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity)] at h4
    calc |B v v| = r * ‖v‖⁻¹ * (r * ‖v‖⁻¹) * |B v v| * (‖v‖ ^ 2 / r ^ 2) := by field_simp
      _ ≤ 4 * A * (‖v‖ ^ 2 / r ^ 2) := by gcongr
      _ = _ := by ring
  refine ⟨h0, ?_, ?_⟩
  · rw [← le_div_iff₀' hr]
    refine l.opNorm_le_bound (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 := norm_pos_iff.2 hv
    have h4 := (h1 _ (h2 v hv)).1
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)] at h4
    rw [Real.norm_eq_abs]
    calc |l v| = r * ‖v‖⁻¹ * |l v| * (‖v‖ / r) := by field_simp
      _ ≤ A * (‖v‖ / r) := by gcongr
      _ = _ := by ring
  · rw [← le_div_iff₀' (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hv0 := norm_pos_iff.2 hv
    have hw0 := norm_pos_iff.2 hw
    set a := ‖v‖⁻¹ • v
    set b := ‖w‖⁻¹ • w
    have ha : ‖a‖ = 1 := norm_smul_inv_norm hv
    have hb : ‖b‖ = 1 := norm_smul_inv_norm hw
    have hab : 4 * B a b = B (a + b) (a + b) - B (a - b) (a - b) := by
      simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
      rw [hB b a]
      ring
    have h4 := (h3 (a + b)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le a b).trans_eq (by rw [ha, hb])) 2)
      (by positivity))
    have h5 := (h3 (a - b)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le a b).trans_eq (by rw [ha, hb])) 2)
      (by positivity))
    have h6 : |B a b| ≤ 8 * A / r ^ 2 := by
      have h7 : 8 * A / r ^ 2 = 2 * (4 * A / r ^ 2) := by ring
      rw [abs_le] at h4 h5 ⊢
      constructor <;> linarith
    have h7 : B v w = ‖v‖ * ‖w‖ * B a b := by
      simp only [a, b, map_smul, _root_.smul_apply, smul_eq_mul]
      field_simp
    rw [h7, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc ‖v‖ * ‖w‖ * |B a b| ≤ ‖v‖ * ‖w‖ * (8 * A / r ^ 2) := by gcongr
      _ = _ := by ring

/-- A map with a first-order expansion whose error is of the order `1 + α` is differentiable. -/
theorem hasFDerivAt_of_norm_sub_le_rpow {f : E → G} {L : E →L[ℝ] G} {z : E} {K α : ℝ} (hα : 0 < α)
    (h : ∀ᶠ y in 𝓝 z, ‖f y - f z - L (y - z)‖ ≤ K * ‖y - z‖ ^ (1 + α)) : HasFDerivAt f L z := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : Tendsto (fun y ↦ K * ‖y - z‖ ^ α) (𝓝 z) (𝓝 0) := by
    have h2 : Continuous fun y ↦ K * ‖y - z‖ ^ α :=
      continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (by fun_prop))
    exact h2.tendsto' _ _ (by simp [Real.zero_rpow hα.ne'])
  filter_upwards [h, h1.eventually (gt_mem_nhds hε)] with y hy hy1
  refine hy.trans ?_
  rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hα.le, Real.rpow_one]
  nlinarith [norm_nonneg (y - z)]

variable {α M ρ : ℝ} {S : Set E} {u c : E → ℝ} {l : E → E →L[ℝ] ℝ} {B : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **Comparison of the approximating polynomials** at two points `z` and `w`. -/
theorem compare_of_quadratic_approx (hα : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hB : ∀ z ∈ S, ∀ v w, B z v w = B z w v)
    (h : ∀ z ∈ S, ∀ y, ‖y - z‖ ≤ ρ →
      |u y - quadPoly z (c z) (l z) (B z) y| ≤ M * ‖y - z‖ ^ (2 + α)) {z w : E} (hz : z ∈ S)
    (hw : w ∈ S) (hzw : ‖w - z‖ ≤ ρ / 2) :
    ‖l w - l z - B z (w - z)‖ ≤ 9 * M * ‖w - z‖ ^ (1 + α) ∧
      ‖B w - B z‖ ≤ 72 * M * ‖w - z‖ ^ α := by
  rcases eq_or_ne w z with rfl | hne
  · have h1 : l w - l w - B w (w - w) = 0 := by simp
    have h2 : B w - B w = 0 := by
      ext
      simp
    rw [h1, h2, sub_self, norm_zero, norm_zero]
    exact ⟨by positivity, ContinuousLinearMap.opNorm_zero.trans_le (by positivity)⟩
  set r := ‖w - z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have key : ∀ y, ‖y - w‖ ≤ r → |quadPoly w (c w - quadPoly z (c z) (l z) (B z) w)
      (l w - (l z + B z (w - z))) (B w - B z) y| ≤ 9 * M * r ^ (2 + α) := fun y hy ↦ by
    have h1 : ‖y - z‖ ≤ 2 * r := (norm_sub_le_norm_sub_add_norm_sub y w z).trans (by linarith)
    have h2 := h z hz y (h1.trans (by linarith))
    have h3 := h w hw y (by linarith)
    have h4 : M * ‖y - z‖ ^ (2 + α) ≤ M * (8 * r ^ (2 + α)) := by
      gcongr
      calc ‖y - z‖ ^ (2 + α) ≤ (2 * r) ^ (2 + α) := by gcongr
        _ = 2 ^ (2 + α) * r ^ (2 + α) := Real.mul_rpow zero_le_two hr0.le
        _ ≤ 2 ^ (3 : ℝ) * r ^ (2 + α) := by
          gcongr
          · exact one_le_two
          · linarith
        _ = _ := by norm_num
    have h5 : M * ‖y - w‖ ^ (2 + α) ≤ M * r ^ (2 + α) := by gcongr
    rw [← quadPoly_sub, ← quadPoly_eq_quadPoly (hB z hz) w, Pi.sub_apply]
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  obtain ⟨-, h1, h2⟩ := coeff_le_of_abs_quadPoly_le (fun v v' ↦ by
    simp only [_root_.sub_apply, hB z hz v v', hB w hw v v']) hr0 key
  have h3 : r ^ (2 + α) = r * r ^ (1 + α) := by
    rw [show 2 + α = 1 + (1 + α) by ring, Real.rpow_add hr0, Real.rpow_one]
  have h4 : r ^ (2 + α) = r ^ 2 * r ^ α := by
    rw [Real.rpow_add hr0, Real.rpow_two]
  rw [sub_sub]
  constructor
  · refine le_of_mul_le_mul_left (h1.trans_eq ?_) hr0
    rw [h3]
    ring
  · refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos hr0 2)
    rw [h4]
    ring

/-- **Second derivatives from pointwise quadratic approximation.** If `u` is approximated at every
point `z` of an open set `S` by a polynomial of degree two with the error `M |y − z|^{2+α}`, then
the polynomials are the Taylor polynomials of `u`. The Hölder bound of the second derivative is
given by `compare_of_quadratic_approx`. -/
theorem hasFDerivAt_fderiv_of_quadratic_approx (hS : IsOpen S) (hα : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hB : ∀ z ∈ S, ∀ v w, B z v w = B z w v)
    (h : ∀ z ∈ S, ∀ y, ‖y - z‖ ≤ ρ →
      |u y - quadPoly z (c z) (l z) (B z) y| ≤ M * ‖y - z‖ ^ (2 + α)) {z : E} (hz : z ∈ S) :
    c z = u z ∧ HasFDerivAt u (l z) z ∧ HasFDerivAt (fderiv ℝ u) (B z) z := by
  have hc : ∀ x ∈ S, c x = u x := fun x hx ↦ by
    have h1 := h x hx x (by simpa using hρ.le)
    rw [sub_self, norm_zero, Real.zero_rpow (by positivity), mul_zero] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [quadPoly, sub_self, map_zero, mul_zero, add_zero] at h2
    linarith
  have hu : ∀ x ∈ S, HasFDerivAt u (l x) x := fun x hx ↦ by
    refine hasFDerivAt_of_norm_sub_le_rpow (K := M + ‖B x‖) hα ?_
    filter_upwards [closedBall_mem_nhds x (lt_min hρ one_pos)] with y hy
    rw [mem_closedBall, dist_eq_norm, le_min_iff] at hy
    have h1 := h x hx y hy.1
    have h2 : |B x (y - x) (y - x)| ≤ ‖B x‖ * ‖y - x‖ ^ (2 : ℝ) := by
      have h3 := (B x).le_opNorm₂ (y - x) (y - x)
      rw [Real.norm_eq_abs, mul_assoc, ← sq] at h3
      rwa [Real.rpow_two]
    have h3 : ‖y - x‖ ^ (2 + α) ≤ ‖y - x‖ ^ (1 + α) :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hy.2 (by positivity) (by linarith)
    have h4 : ‖y - x‖ ^ (2 : ℝ) ≤ ‖y - x‖ ^ (1 + α) :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hy.2 (by positivity) (by linarith)
    have h5 : M * ‖y - x‖ ^ (2 + α) ≤ M * ‖y - x‖ ^ (1 + α) := by gcongr
    have h6 : ‖B x‖ * ‖y - x‖ ^ (2 : ℝ) ≤ ‖B x‖ * ‖y - x‖ ^ (1 + α) := by gcongr
    have h7 : 0 ≤ ‖B x‖ * ‖y - x‖ ^ (2 : ℝ) := by positivity
    simp only [quadPoly, hc x hx] at h1
    rw [Real.norm_eq_abs, add_mul]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  refine ⟨hc z hz, hu z hz, hasFDerivAt_of_norm_sub_le_rpow (K := 9 * M) hα ?_⟩
  filter_upwards [hS.mem_nhds hz, closedBall_mem_nhds z (half_pos hρ)] with w hw hwz
  rw [mem_closedBall, dist_eq_norm] at hwz
  rw [(hu w hw).fderiv, (hu z hz).fderiv]
  exact (compare_of_quadratic_approx hα.le hα1 hM hB h hz hw hwz).1

/-- **The class `C^{2,α}` from pointwise quadratic approximation.** If `u` is approximated at every
point `z` of an open set `S` by a polynomial of degree two with the error `M |y − z|^{2+α}` for
`|y − z| ≤ ρ`, and the quadratic parts are bounded by `A`, then `u` is of class `C²` in `S`, and its
second derivative is Hölder continuous. -/
theorem contDiffOn_of_quadratic_approx {A : ℝ} (hS : IsOpen S) (hα : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : ∀ z ∈ S, ∀ v w, B z v w = B z w v)
    (hBA : ∀ z ∈ S, ‖B z‖ ≤ A)
    (h : ∀ z ∈ S, ∀ y, ‖y - z‖ ≤ ρ →
      |u y - quadPoly z (c z) (l z) (B z) y| ≤ M * ‖y - z‖ ^ (2 + α)) :
    ContDiffOn ℝ 2 u S ∧ (∀ z ∈ S, fderiv ℝ (fderiv ℝ u) z = B z) ∧
      HolderBound α ((1 + 2 * ((ρ / 2) ^ α)⁻¹) * (A + 72 * M)) (fderiv ℝ (fderiv ℝ u)) S := by
  have h1 := fun z hz ↦ hasFDerivAt_fderiv_of_quadratic_approx hS hα hα1 hM hρ hB h (z := z) hz
  have h2 : ∀ z ∈ S, fderiv ℝ (fderiv ℝ u) z = B z := fun z hz ↦ (h1 z hz).2.2.fderiv
  have h3 : HolderBound α ((1 + 2 * ((ρ / 2) ^ α)⁻¹) * (A + 72 * M)) (fderiv ℝ (fderiv ℝ u)) S := by
    refine holderBound_of_local (half_pos hρ) hα (by positivity) (fun z hz ↦ ?_)
      fun z hz w hw hzw ↦ ?_
    · rw [h2 z hz]
      linarith [hBA z hz]
    · rw [h2 z hz, h2 w hw, dist_eq_norm]
      rw [dist_eq_norm] at hzw
      refine (compare_of_quadratic_approx hα.le hα1 hM hB h hw hz hzw.le).2.trans ?_
      gcongr
      linarith
  refine ⟨?_, h2, h3⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun z hz ↦ (h1 z hz).2.1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  exact ⟨fun z hz ↦ (h1 z hz).2.2.differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.2 (h3.continuousOn hα)⟩

end EllipticRegularity
