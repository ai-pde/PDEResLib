import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation between a function and its derivatives

The derivatives of a function at a point are bounded by the size of the function on a ball and by
the oscillation of the highest derivative on that ball. The radius of the ball is free, so the
factor of the highest derivative can be made small.

## Main results

* `norm_fderiv_le_of_norm_fderiv_sub_le`: `|Df(x)| ≤ 2 S/h + ω`, where `|f| ≤ S` on `B_h(x)` and
  `ω` is the oscillation of `Df`.
* `norm_fderiv_le_of_norm_fderiv_fderiv_le`: `|Df(x)| ≤ 2 S/h + K h` for `|D²f| ≤ K`.
* `norm_fderiv_fderiv_le_of_norm_sub_le`: `|D²f(x)| ≤ 32 S/h² + 3 ω`, where `ω` is the oscillation
  of `D²f` on `B_{2h}(x)`.
* `exists_norm_fderiv_le_of_holder`: the **interpolation inequalities** in Hölder spaces, for
  `Df` and `D²f` between `sup |f|` and the Hölder seminorm of `D²f`.
* `norm_fderiv_fderiv_sub_le`: the oscillation of `D²f` for bounded third derivatives.
* `norm_sub_taylor_two_le_of_hasFDerivWithinAt`: the second-order Taylor polynomial with a
  prescribed second derivative at the centre.
* `norm_sub_taylor_two_le`: the second-order Taylor polynomial, with the oscillation of `D²f`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 6.8.
-/

open Metric Set

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {x : E} {h S ω : ℝ}

/-- If `|f| ≤ S` and `|Df − Df(x)| ≤ ω` on the ball `B_h(x)`, then `|Df(x)| ≤ 2 S/h + ω`. -/
theorem norm_fderiv_le_of_norm_fderiv_sub_le (hh : 0 < h)
    (hf : ∀ y ∈ closedBall x h, DifferentiableAt ℝ f y) (hS : ∀ y ∈ closedBall x h, ‖f y‖ ≤ S)
    (hω : ∀ y ∈ closedBall x h, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ω) :
    ‖fderiv ℝ f x‖ ≤ 2 * S / h + ω := by
  have hx : x ∈ closedBall x h := mem_closedBall_self hh.le
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x hx)
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hω x hx)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  have hy : x + h • v ∈ closedBall x h := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg hh.le]
  have h1 := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le' hf hω hx hy
  rw [add_sub_cancel_left, map_smul, norm_smul, hv, mul_one, Real.norm_of_nonneg hh.le] at h1
  have h2 : ‖h • fderiv ℝ f x v‖ ≤ 2 * S + ω * h := by
    calc ‖h • fderiv ℝ f x v‖ =
          ‖f (x + h • v) - f x - (f (x + h • v) - f x - h • fderiv ℝ f x v)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖f (x + h • v)‖ + ‖f x‖ + ω * h :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h1)
      _ ≤ _ := by linarith [hS _ hy, hS x hx]
  rw [norm_smul, Real.norm_of_nonneg hh.le] at h2
  rw [← mul_le_mul_iff_right₀ hh]
  refine h2.trans_eq ?_
  field_simp

/-- If `|f| ≤ S` and `|D²f| ≤ K` on the ball `B_h(x)`, then `|Df(x)| ≤ 2 S/h + K h`. -/
theorem norm_fderiv_le_of_norm_fderiv_fderiv_le {K : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ closedBall x h, DifferentiableAt ℝ f y)
    (hf2 : ∀ y ∈ closedBall x h, DifferentiableAt ℝ (fderiv ℝ f) y)
    (hS : ∀ y ∈ closedBall x h, ‖f y‖ ≤ S)
    (hK : ∀ y ∈ closedBall x h, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K) :
    ‖fderiv ℝ f x‖ ≤ 2 * S / h + K * h := by
  have hx : x ∈ closedBall x h := mem_closedBall_self hh.le
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (hK x hx)
  refine norm_fderiv_le_of_norm_fderiv_sub_le hh hf hS fun y hy ↦ ?_
  refine ((convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le hf2 hK hx hy).trans ?_
  gcongr
  exact mem_closedBall_iff_norm.1 hy

/-- If `|f| ≤ S` and `|D²f − D²f(x)| ≤ ω` on the ball `B_{2h}(x)`, then
`|D²f(x)| ≤ 32 S/h² + 3 ω`. -/
theorem norm_fderiv_fderiv_le_of_norm_sub_le (hh : 0 < h)
    (hf : ∀ y ∈ closedBall x (2 * h), DifferentiableAt ℝ f y)
    (hf2 : ∀ y ∈ closedBall x (2 * h), DifferentiableAt ℝ (fderiv ℝ f) y)
    (hS : ∀ y ∈ closedBall x (2 * h), ‖f y‖ ≤ S)
    (hω : ∀ y ∈ closedBall x (2 * h),
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ ω) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 32 * S / h ^ 2 + 3 * ω := by
  set K := ‖fderiv ℝ (fderiv ℝ f) x‖ with hK
  have hsub : closedBall x h ⊆ closedBall x (2 * h) := closedBall_subset_closedBall (by linarith)
  have h1 : ∀ y ∈ closedBall x h, ‖fderiv ℝ f y‖ ≤ 2 * S / (h / 4) + (K + ω) * (h / 4) :=
    fun y hy ↦ by
      have hy' : closedBall y (h / 4) ⊆ closedBall x (2 * h) := closedBall_subset_closedBall' (by
        linarith [mem_closedBall.1 hy])
      refine norm_fderiv_le_of_norm_fderiv_fderiv_le (by positivity) (fun w hw ↦ hf w (hy' hw))
        (fun w hw ↦ hf2 w (hy' hw)) (fun w hw ↦ hS w (hy' hw)) fun w hw ↦ ?_
      have h2 := norm_le_norm_add_norm_sub' (fderiv ℝ (fderiv ℝ f) w) (fderiv ℝ (fderiv ℝ f) x)
      linarith [hω w (hy' hw)]
  have h2 := norm_fderiv_le_of_norm_fderiv_sub_le hh (fun y hy ↦ hf2 y (hsub hy)) h1
    fun y hy ↦ hω y (hsub hy)
  have h3 : 2 * (2 * S / (h / 4) + (K + ω) * (h / 4)) / h = 16 * S / h ^ 2 + (K + ω) / 2 := by
    field_simp
    ring
  have h4 : 32 * S / h ^ 2 = 2 * (16 * S / h ^ 2) := by ring
  linarith

/-- **Interpolation in Hölder spaces.** For every `ε > 0` there is a constant `C`, depending only on
`ε` and `α`, such that `R |Df(x)|` and `R² |D²f(x)|` are at most `C sup |f| + ε K R^{2+α}`, where
`|D²f(y) − D²f(x)| ≤ K |y − x|^α` and the supremum are taken over the ball `B_R(x)`. -/
theorem exists_norm_fderiv_le_of_holder {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → F) (x : E) (R S K : ℝ), 0 < R → 0 ≤ K →
      (∀ y ∈ closedBall x R, DifferentiableAt ℝ f y) →
      (∀ y ∈ closedBall x R, DifferentiableAt ℝ (fderiv ℝ f) y) →
      (∀ y ∈ closedBall x R, ‖f y‖ ≤ S) →
      (∀ y ∈ closedBall x R,
        ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ K * ‖y - x‖ ^ α) →
      R * ‖fderiv ℝ f x‖ ≤ C * S + ε * (K * R ^ (2 + α)) ∧
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C * S + ε * (K * R ^ (2 + α)) := by
  -- the radius `t R` with `4 t^α ≤ ε`
  set t := min 1 ((ε / 4) ^ (1 / α)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htα : 4 * t ^ α ≤ ε := by
    have h1 : t ^ α ≤ ((ε / 4) ^ (1 / α)) ^ α :=
      Real.rpow_le_rpow ht0.le (min_le_right _ _) hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
    linarith
  refine ⟨2 / t + 128 / t ^ 2, by positivity, fun f x R S K hR hK hf hf2 hS hω ↦ ?_⟩
  have hr : 0 < t * R := by positivity
  have hrR : t * R ≤ R := mul_le_of_le_one_left hR.le ht1
  have hsub : closedBall x (t * R) ⊆ closedBall x R := closedBall_subset_closedBall hrR
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x (mem_closedBall_self hR.le))
  set ω := K * (t * R) ^ α with hωd
  have hω' : ∀ y ∈ closedBall x (t * R),
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ ≤ ω := fun y hy ↦
    (hω y (hsub hy)).trans (by
      rw [hωd]
      gcongr
      exact mem_closedBall_iff_norm.1 hy)
  have hRω : 4 * (R ^ 2 * ω) ≤ ε * (K * R ^ (2 + α)) := by
    have h1 : R ^ (2 + α) = R ^ 2 * R ^ α := by rw [Real.rpow_add hR, Real.rpow_two]
    rw [hωd, Real.mul_rpow ht0.le hR.le, h1]
    calc 4 * (R ^ 2 * (K * (t ^ α * R ^ α))) = 4 * t ^ α * (K * (R ^ 2 * R ^ α)) := by ring
      _ ≤ _ := by gcongr
  have h2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 32 * S / (t * R / 2) ^ 2 + 3 * ω := by
    have h3 : 2 * (t * R / 2) = t * R := by ring
    refine norm_fderiv_fderiv_le_of_norm_sub_le (by positivity) ?_ ?_ ?_ ?_ <;> rw [h3]
    exacts [fun y hy ↦ hf y (hsub hy), fun y hy ↦ hf2 y (hsub hy), fun y hy ↦ hS y (hsub hy), hω']
  have h3 : R ^ 2 * ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 128 / t ^ 2 * S + 3 * (R ^ 2 * ω) := by
    calc R ^ 2 * ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ R ^ 2 * (32 * S / (t * R / 2) ^ 2 + 3 * ω) := by
          gcongr
      _ = _ := by
          field_simp
          ring
  have h4 : ‖fderiv ℝ f x‖ ≤ 2 * S / (t * R) + (‖fderiv ℝ (fderiv ℝ f) x‖ + ω) * (t * R) :=
    norm_fderiv_le_of_norm_fderiv_fderiv_le hr (fun y hy ↦ hf y (hsub hy))
      (fun y hy ↦ hf2 y (hsub hy)) (fun y hy ↦ hS y (hsub hy)) fun y hy ↦ by
        have h5 := norm_le_norm_add_norm_sub' (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) x)
        linarith [hω' y hy]
  have hR2 : 0 ≤ R ^ 2 * ω := by positivity
  constructor
  · calc R * ‖fderiv ℝ f x‖ ≤
          R * (2 * S / (t * R) + (‖fderiv ℝ (fderiv ℝ f) x‖ + ω) * (t * R)) := by gcongr
      _ = 2 / t * S + t * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ f) x‖ + R ^ 2 * ω) := by
          field_simp
      _ ≤ 2 / t * S + 1 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ f) x‖ + R ^ 2 * ω) := by gcongr
      _ ≤ _ := by linarith
  · have h5 : 0 ≤ 2 / t * S := by positivity
    linarith

/-- A bound of the first derivative on a ball controls the distance to the value at the center. -/
theorem norm_sub_le_of_norm_iteratedFDeriv_one_le {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {z : E} {r K : ℝ} (hr : closedBall z r ⊆ U)
    (hK : ∀ y ∈ closedBall z r, ‖iteratedFDeriv ℝ 1 f y‖ ≤ K) {y : E} (hy : y ∈ closedBall z r) :
    ‖f y - f z‖ ≤ K * r := by
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 hy)
  have hz : z ∈ closedBall z r := mem_closedBall_self hr0
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z hz)
  refine ((convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := K)
    (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds (hr hx))).differentiableAt one_ne_zero)
    (fun x hx ↦ ?_) hz hy).trans ?_
  · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hK x hx
  · gcongr
    exact mem_closedBall_iff_norm.1 hy

/-- A bound of the third derivative controls the oscillation of the second differential. -/
theorem norm_fderiv_fderiv_sub_le {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {z : E}
    {r K : ℝ} (hr : closedBall z r ⊆ U)
    (hK : ∀ y ∈ closedBall z r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ K) {y : E} (hy : y ∈ closedBall z r) :
    ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤ K * r := by
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  refine norm_sub_le_of_norm_iteratedFDeriv_one_le (F := E →L[ℝ] E →L[ℝ] F) hU
    (h1.fderiv_of_isOpen hU (by norm_num)) hr (fun x hx ↦ ?_) hy
  simpa [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] using hK x hx

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Continuity at a point in terms of the norm. -/
theorem exists_norm_sub_le_of_continuousAt {z : E} (hf : ContinuousAt f z) {η : ℝ} (hη : 0 < η) :
    ∃ r, 0 < r ∧ ∀ w, ‖w - z‖ < r → ‖f w - f z‖ ≤ η := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 hf η hη
  refine ⟨r, hr, fun w hw ↦ ?_⟩
  rw [← dist_eq_norm] at hw ⊢
  exact (h hw).le

/-- The second differential of a `C²` function has a small oscillation on small balls. -/
theorem exists_norm_fderiv_fderiv_sub_le {z : E} (hf : ContDiffAt ℝ 2 f z) {η : ℝ} (hη : 0 < η) :
    ∃ r, 0 < r ∧ ∀ w, ‖w - z‖ < r → ‖fderiv ℝ (fderiv ℝ f) w - fderiv ℝ (fderiv ℝ f) z‖ ≤ η := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) z := h1.fderiv_right (by norm_num)
  exact exists_norm_sub_le_of_continuousAt (F := E →L[ℝ] E →L[ℝ] F) h2.continuousAt hη

/-- The norm of the second differential of a `C²` function is continuous. -/
theorem continuousOn_norm_fderiv_fderiv {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ f) x‖) U := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ 2 f) U :=
    ContinuousOn.continuousOn_iteratedFDeriv hf hU (by norm_num)
  refine h1.norm.congr fun x _ ↦ ?_
  change ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

/-- **Second-order Taylor polynomial, for a prescribed second derivative**: if `f` has the
derivative `f'` on a convex set `s` and `‖f' z - f' x - Q (z - x)‖ ≤ C` for `z ∈ s`, `Q` a symmetric
bilinear map, then `‖f y - f x - f' x (y - x) - Q (y - x, y - x) / 2‖ ≤ C ‖y - x‖` on `s`. -/
theorem norm_sub_taylor_two_le_of_hasFDerivWithinAt {s : Set E} (hs : Convex ℝ s)
    {f' : E → E →L[ℝ] F} {Q : E →L[ℝ] E →L[ℝ] F} (hQ : ∀ v w, Q v w = Q w v) {C : ℝ} {y : E}
    (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hC : ∀ z ∈ s, ‖f' z - f' x - Q (z - x)‖ ≤ C) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - f' x (y - x) - (1 / 2 : ℝ) • Q (y - x) (y - x)‖ ≤ C * ‖y - x‖ := by
  have hd (z : E) (hz : z ∈ s) : HasFDerivWithinAt
      (fun w ↦ f w - (1 / 2 : ℝ) • Q (w - x) (w - x)) (f' z - Q (z - x)) s z := by
    have h1 : HasFDerivAt (fun w ↦ w - x) (.id ℝ E) z := (hasFDerivAt_id z).sub_const x
    refine ((hf z hz).sub (((Q.hasFDerivAt.comp z h1).clm_apply h1).const_smul
      (1 / 2 : ℝ)).hasFDerivWithinAt).congr_fderiv ?_
    ext v
    simp [hQ v, ← two_smul ℝ, smul_smul]
  convert hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hd (φ := f' x)
    (fun z hz ↦ (sub_right_comm (f' z) _ _).symm ▸ hC z hz) hx hy using 2
  simp only [sub_self, map_zero, smul_zero, sub_zero]
  abel

/-- **Second-order Taylor polynomial.** If `|D²f − D²f(z)| ≤ ω` on the ball `B_r(z)`, then `f`
differs there from its Taylor polynomial of degree two at `z` by at most `ω r²`. -/
theorem norm_sub_taylor_two_le {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : E}
    {r : ℝ} (hr : closedBall z r ⊆ U)
    (hω : ∀ y ∈ closedBall z r,
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤ ω) {y : E}
    (hy : y ∈ closedBall z r) :
    ‖f y - (f z + fderiv ℝ f z (y - z) + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) z (y - z) (y - z))‖ ≤
      ω * r ^ 2 := by
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 hy)
  have hz : z ∈ closedBall z r := mem_closedBall_self hr0
  have hω0 : 0 ≤ ω :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z)).trans (hω z hz)
  have hCz : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds (hr hz))
  have hd2 (w : E) (hw : w ∈ closedBall z r) : DifferentiableAt ℝ (fderiv ℝ f) w :=
    ((hf.contDiffAt (hU.mem_nhds (hr hw))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  rw [← sub_sub, ← sub_sub]
  refine (norm_sub_taylor_two_le_of_hasFDerivWithinAt (convex_closedBall z r)
    (hCz.isSymmSndFDerivAt (by simp)) (C := ω * r) (fun w hw ↦ ((hf.contDiffAt (hU.mem_nhds
      (hr hw))).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt) (fun w hw ↦ ?_)
    hz hy).trans ?_
  · refine ((convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le' hd2 hω hz hw).trans ?_
    gcongr
    exact mem_closedBall_iff_norm.1 hw
  · rw [sq, ← mul_assoc]
    gcongr
    exact mem_closedBall_iff_norm.1 hy

end PDEResLib
