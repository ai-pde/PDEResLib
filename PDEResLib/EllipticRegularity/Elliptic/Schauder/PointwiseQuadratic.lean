import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.Toolkit.Calculus.Differentiation.HolderLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBoundPatching

/-!
# Second derivatives from pointwise quadratic approximation

If a function `u` is approximated at every point `z` of an open set by a polynomial of degree two
with the error `M |y − z|^{2+α}`, uniformly in `z`, then `u` is twice differentiable, the
polynomials are the Taylor polynomials, and the second derivative is Hölder continuous with the
exponent `α`. No equation is needed, and the space is an arbitrary normed space.

## Main results

* `contDiffOn_one_of_hasFDerivAt`: functions with a continuous differential are `C¹`.
* `hasFDerivAt_of_norm_sub_le_rpow`: differentiability from a bound of the order `1 + α`.
* `hasFDerivAt_fderiv_of_quadratic_approx`: the second derivatives.
* `contDiffOn_of_quadratic_approx`: the class `C^{2,α}`, with the Hölder bound.
-/

open Metric Filter Topology Set PDEResLib

namespace EllipticRegularity

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A function on an open set with a continuous differential is of class `C¹`. -/
theorem contDiffOn_one_of_hasFDerivAt {S : Set E} (hS : IsOpen S) {f : E → G} {f' : E → E →L[ℝ] G}
    (h : ∀ x ∈ S, HasFDerivAt f (f' x) x) (hf' : ContinuousOn f' S) : ContDiffOn ℝ 1 f S :=
  (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hS).2
    ⟨fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hf'.congr fun x hx ↦ (h x hx).fderiv)⟩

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
  · rw [sub_self w, map_zero, sub_self (l w), sub_self (B w), sub_zero, norm_zero, norm_zero]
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
    rw [sub_self, norm_zero, Real.zero_rpow (by positivity), mul_zero, abs_nonpos_iff] at h1
    simpa [quadPoly, sub_eq_zero, eq_comm] using h1
  have hu : ∀ x ∈ S, HasFDerivAt u (l x) x := fun x hx ↦ by
    have h1 : HasFDerivAt (u - quadPoly x (c x) (l x) (B x)) (0 : E →L[ℝ] ℝ) x := by
      refine hasFDerivAt_of_norm_sub_le_rpow (α := 1 + α) (K := M) (by positivity) ?_
      filter_upwards [closedBall_mem_nhds x hρ] with y hy
      have h2 := h x hx y (mem_closedBall_iff_norm.1 hy)
      simpa [quadPoly, hc x hx, ← add_assoc, one_add_one_eq_two] using h2
    simpa using h1.add (hasFDerivAt_quadPoly (z := x) (c := c x) (l := l x) (hB x hx) x)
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
  exact ⟨(contDiffOn_two_of_hasFDerivAt hS
    (fun z hz ↦ (h1 z hz).2.1.differentiableAt.hasFDerivAt)
    (fun z hz ↦ (h1 z hz).2.2.differentiableAt.hasFDerivAt) (h3.continuousOn hα)).1, h2, h3⟩

end EllipticRegularity
