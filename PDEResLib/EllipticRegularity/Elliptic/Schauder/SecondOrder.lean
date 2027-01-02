import PDEResLib.EllipticRegularity.Elliptic.Schauder.QuadraticDecay
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Representative
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.WeightedAbsorption

/-!
# The interior `C^{2,α}` estimate for equations in non-divergence form

Let `u ∈ C²` solve `tr(A D²u) + b·∇u + c u = f` with Hölder continuous coefficients and data. Then
the second derivatives of `u` are Hölder continuous in the interior, with a bound by the maximum of
`|u|` and the Hölder norm of `f`.

The coefficients are frozen at each point `z`, and `u` is approximated by polynomials of degree two
near `z`. The approximating polynomial is the Taylor polynomial, and the comparison of the Taylor
polynomials at two points gives the Hölder bound. The error made by freezing contains `|D²u|`, which
is absorbed in the weighted norm `dist(x, ∂B)² |D²u(x)|`. No a priori Hölder bound of `D²u` is
assumed.

## Main definitions

* `IsSchauderCoeff`: elliptic coefficients with Hölder bounds, normalized at a scale `R`.
* `HasHessianEstimate`: the estimate of the second derivatives at one point, for all small scales.

## Main results

* `quadPoly_eq_taylor_of_approx`: an approximating polynomial of degree two of a `C²` function is
  its Taylor polynomial.
* `exists_hessian_sub_le_of_approx`: comparison of the second differentials at two points.
* `exists_quadratic_coeff_le_within`, `quadPoly_eq_taylor_of_approx_within`,
  `exists_hessian_sub_le_of_approx_within`: the versions for averages over a domain.
* `abs_hessianTrace_frozen_sub_le`, `frozen_data_le`: the error of freezing the coefficients.
* `sq_mul_abs_frozen_error_le`: the error of freezing the coefficients, for given vectors.
* `mul_norm_fderiv_le_of_closedBall`: interpolation for the first derivatives.
* `norm_fderiv_le_of_closedBall_subset`, `mul_norm_fderiv_le_within`: interpolation on convex sets.
* `exists_absorption_scale`: the choice of the scales for the absorption of the second derivatives.
* `exists_local_hessian_estimate_of_approx`: the estimate at one point relative to a convex domain,
  from the approximation for constant coefficients.
* `HasHessianEstimate.exists_absorption`, `HasHessianEstimate.exists_bound`,
  `HasHessianEstimate.exists_holder_estimate`: the bounds relative to a convex domain which follow
  from the estimate at every point.
* `exists_local_hessian_estimate`: the estimate at one point, by the bounds of the derivatives.
* `exists_hessian_bound`: the interior bound of the second derivatives.
* `exists_hessian_holder_of_approx_within`: the Hölder bound of the second derivatives from the
  approximation at every point of a domain.
* `exists_hessian_holder_estimate`: the **interior `C^{2,α}` estimate**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### Taylor polynomials -/

/-- **Uniqueness of the approximating polynomial.** If the averages of `|u − p|` over `B_r(z)` are
`O(r^{2+α})` for a polynomial `p` of degree two and `u` is `C²`, then `p` is the Taylor polynomial
of `u` at `z`. -/
theorem quadPoly_eq_taylor_of_approx {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α) {U : Set (𝔼 d)}
    (hU : IsOpen U) {u : (𝔼 d) → ℝ} (hu : ContDiffOn ℝ 2 u U) {z : 𝔼 d} (hz : z ∈ U) {ρ M c : ℝ}
    {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s ((euclidean d).avgMeasure z r) ≤
      ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) :
    c = u z ∧ l = fderiv ℝ u z ∧ B = fderiv ℝ (fderiv ℝ u) z := by
  set B₁ := fderiv ℝ (fderiv ℝ u) z with hB₁
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
  have hsymm : ∀ v v', (B - B₁) v v' = (B - B₁) v' v := fun v v' ↦ by
    simp only [sub_apply, hB v v', hB₁, hu2.isSymmSndFDerivAt (by simp) v v']
  -- the averages of the difference of the two polynomials are `o(r²)`
  have hq0 : eLpNorm (quadPoly z (c - u z) (l - fderiv ℝ u z) (B - B₁)) s
      ((euclidean d).avgMeasure z 1) = 0 := by
    refine (quadraticSpace d hs).eLpNorm_eq_zero_of_small
      ((mem_quadraticSpace z).2 ⟨_, _, _, hsymm, rfl⟩) (fun ε hε ↦ ?_) one_pos
    obtain ⟨r₁, hr₁, hη₁⟩ := exists_norm_fderiv_fderiv_sub_le hu2 (half_pos hε)
    obtain ⟨r₂, hr₂, hη₂⟩ := Metric.isOpen_iff.1 hU z hz
    have h1 : Tendsto (fun r : ℝ ↦ M * (r ^ α / ρ ^ (2 + α))) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ((Real.continuous_rpow_const hα.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hα.ne'] using (h2.div_const (ρ ^ (2 + α))).const_mul M
    filter_upwards [h1.eventually_le_const (half_pos hε),
      Ioo_mem_nhdsGT (lt_min (lt_min hr₁ hr₂) hρ)] with r h2 hr
    obtain ⟨⟨hrr₁, hrr₂⟩, hrρ⟩ : (r < r₁ ∧ r < r₂) ∧ r < ρ := by simpa using hr.2
    have hr0 : 0 < r := hr.1
    have hsub : closedBall z r ⊆ U := (closedBall_subset_ball hrr₂).trans hη₂
    have hT := CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) (s := s) hr0
      (((hu.continuousOn.mono (ball_subset_closedBall.trans hsub)).sub
        (continuous_quadPoly (z := z) (c := u z) (l := fderiv ℝ u z) (B := B₁)).continuousOn
          ).aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
        norm_sub_taylor_two_le hU hu hsub (fun w hw ↦
          hη₁ w ((mem_closedBall_iff_norm.1 hw).trans_lt hrr₁)) (ball_subset_closedBall hy))
    rw [← quadPoly_sub, ← sub_sub_sub_cancel_left _ _ u]
    refine ((eLpNorm_sub_le hs).trans (add_le_add hT (h r hr0 hrρ.le))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.div_rpow hr0.le hρ.le,
      Real.rpow_add hr0, Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = r ^ 2 * (ε / 2 + M * (r ^ α / ρ ^ (2 + α))) := by ring
      _ ≤ r ^ 2 * (ε / 2 + ε / 2) := by gcongr
      _ = _ := by rw [add_halves, mul_comm]
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le d hs
  have h1 := hcoeff z 1 (c - u z) (l - fderiv ℝ u z) (B - B₁) one_pos hsymm
  rw [hq0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, max_le_iff, max_le_iff, one_mul,
    one_pow, one_mul] at h1
  exact ⟨sub_eq_zero.1 (abs_nonpos_iff.1 h1.1), sub_eq_zero.1 (norm_le_zero_iff.1 h1.2.1),
    sub_eq_zero.1 (norm_le_zero_iff.1 h1.2.2)⟩

/-- The version of `quadPoly_eq_taylor_of_approx` for averages over the intersection with a domain
`Ω` which contains a neighborhood of `z`. -/
theorem quadPoly_eq_taylor_of_approx_within {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α)
    {U Ω : Set (𝔼 d)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {u : (𝔼 d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {z : 𝔼 d} (hz : z ∈ U) {ρ M c : ℝ} {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s
      (((euclidean d).avgMeasure z r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) :
    c = u z ∧ l = fderiv ℝ u z ∧ B = fderiv ℝ (fderiv ℝ u) z := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU z hz
  have hm : 0 < min δ ρ := lt_min hδ hρ
  refine quadPoly_eq_taylor_of_approx hs hα hU hu hz hm (M := M * (min δ ρ / ρ) ^ (2 + α))
    (by positivity) hB fun r hr hrm ↦ ?_
  have h2 := h r hr (hrm.trans (min_le_right _ _))
  rw [CylinderGeometry.restrict_avgMeasure_of_subset (G := euclidean d)
    (((ball_subset_ball (hrm.trans (min_le_left _ _))).trans hδU).trans hUΩ)] at h2
  refine h2.trans_eq ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 3
  field_simp

/-- **The coefficients of a polynomial of degree two** are bounded by its average over
`B_r(z) ∩ Ω`. -/
theorem exists_quadratic_coeff_le_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω S : Set (𝔼 d)) (ρ : ℝ), HasInteriorBalls η ρ Ω S → ∀ z ∈ S,
      ∀ (r c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ) (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < r → r ≤ ρ →
      (∀ v w, B v w = B w v) →
      ENNReal.ofReal (max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖))) ≤ ENNReal.ofReal K *
        eLpNorm (quadPoly z c l B) s (((euclidean d).avgMeasure z r).restrict Ω) := by
  obtain ⟨K, hK0, hK⟩ := exists_quadratic_coeff_le d hs
  obtain ⟨K', hK'0, hK'⟩ := (quadraticSpace d hs).exists_eLpNorm_le_within hs hη hη1
  refine ⟨K * K', by positivity, fun Ω S ρ hΩ z hz r c l B hr hrρ hB ↦ ?_⟩
  obtain ⟨m, hm⟩ := hΩ z hz r hr hrρ
  rw [ENNReal.ofReal_mul hK0.le, mul_assoc]
  exact (hK z r c l B hr hB).trans
    (mul_le_mul_right (hK' Ω z m r hr hm _ ((mem_quadraticSpace z).2 ⟨c, l, B, hB, rfl⟩)) _)

/-- **Comparison of the second differentials** for averages over a domain. If polynomials of degree
two approximate `u` at two points `z` and `w` with the averaged error `M (r/ρ)^{2+α}`, then their
quadratic parts differ by at most `C M ρ^{-2} (|z − w|/ρ)^α`. -/
theorem exists_hessian_sub_le_of_approx_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set (𝔼 d)) (z w : 𝔼 d) (ρ M c c' : ℝ) (l l' : (𝔼 d) →L[ℝ] ℝ)
      (B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : (𝔼 d) → ℝ), HasInteriorBalls η ρ Ω S → z ∈ S →
      w ∈ S → 0 < ρ → 0 ≤ M → (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s
        (((euclidean d).avgMeasure z r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly w c' l' B') s
        (((euclidean d).avgMeasure w r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      0 < dist z w → dist z w ≤ ρ / 2 →
      ρ ^ 2 * ‖B - B'‖ ≤ C * M * (dist z w / ρ) ^ α := by
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le_within d hs hη hη1
  refine ⟨K * (1 + 2 ^ (d : ℝ) * 2 ^ (2 + α)), by positivity,
    fun Ω S z w ρ M c c' l l' B B' u hΩ hzS hwS hρ hM hB hB' hz hw hr hrρ ↦ ?_⟩
  set r := dist z w with hrd
  have hsub : ball w r ⊆ ball z (2 * r) := ball_subset_ball' (by
    rw [dist_comm w z, ← hrd]
    linarith)
  have h1 := hcoeff Ω S ρ hΩ w hwS r (quadPoly z c l B w - c') (l + B (w - z) - l') (B - B') hr
    (by linarith) fun v v' ↦ by simp only [sub_apply, hB v v', hB' v v']
  rw [← quadPoly_sub, ← quadPoly_eq_quadPoly hB w] at h1
  have h2 := CylinderGeometry.le_of_two_approximations (G := euclidean d) hs hr hρ hsub hK.le hM
    (hz (2 * r) (by positivity) (by linarith)) (hw r hr (by linarith)) h1
  exact sq_mul_le_rpow_of_sq_mul_le_rpow hr hρ
    (((le_max_right _ _).trans (le_max_right _ _)).trans h2)

/-- **Comparison of the second differentials.** If polynomials of degree two approximate `u` at two
points `z` and `w` with the averaged error `M (r/ρ)^{2+α}`, then their quadratic parts differ by at
most `C M ρ^{-2} (|z − w|/ρ)^α`. -/
theorem exists_hessian_sub_le_of_approx (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z w : 𝔼 d) (ρ M c c' : ℝ) (l l' : (𝔼 d) →L[ℝ] ℝ)
      (B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : (𝔼 d) → ℝ), 0 < ρ → 0 ≤ M →
      (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s ((euclidean d).avgMeasure z r) ≤
        ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly w c' l' B') s ((euclidean d).avgMeasure w r) ≤
        ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      0 < dist z w → dist z w ≤ ρ / 2 →
      ρ ^ 2 * ‖B - B'‖ ≤ C * M * (dist z w / ρ) ^ α := by
  obtain ⟨C, hC, h⟩ := exists_hessian_sub_le_of_approx_within d hs α one_pos le_rfl
  refine ⟨C, hC, fun z w ρ M c c' l l' B B' u hρ hM hB hB' hz hw ↦
    h univ univ z w ρ M c c' l l' B B' u (hasInteriorBalls_univ ρ univ) (mem_univ z) (mem_univ w) hρ
      hM hB hB' ?_ ?_⟩
  · simpa only [Measure.restrict_univ] using hz
  · simpa only [Measure.restrict_univ] using hw

/-! ### The coefficients -/

/-- **Coefficients of the Schauder theory** on a set `U`, normalized at the scale `R`: the matrix
`A` is elliptic, `R |b|` and `R² |c|` are bounded by `κ`, and `A`, `R b`, `R² c` are Hölder
continuous with `|A(x) − A(y)| ≤ κ (|x − y|/R)^α`, and similarly for `b` and `c`. -/
structure IsSchauderCoeff (U : Set (𝔼 d)) (α lam Lam κ R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
    (b : (𝔼 d) → 𝔼 d) (c : (𝔼 d) → ℝ) : Prop where
  /-- The lower ellipticity bound. -/
  lower : ∀ x ∈ U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ
  /-- The upper ellipticity bound. -/
  upper : ∀ x ∈ U, ‖A x‖ ≤ Lam
  /-- The bound of the drift. -/
  norm_drift_le : ∀ x ∈ U, R * ‖b x‖ ≤ κ
  /-- The bound of the zeroth-order coefficient. -/
  abs_potential_le : ∀ x ∈ U, R ^ 2 * |c x| ≤ κ
  /-- The Hölder bound of the matrix. -/
  matrix_sub_le : ∀ x ∈ U, ∀ y ∈ U, ‖A x - A y‖ ≤ κ * (‖x - y‖ / R) ^ α
  /-- The Hölder bound of the drift. -/
  drift_sub_le : ∀ x ∈ U, ∀ y ∈ U, R * ‖b x - b y‖ ≤ κ * (‖x - y‖ / R) ^ α
  /-- The Hölder bound of the zeroth-order coefficient. -/
  potential_sub_le : ∀ x ∈ U, ∀ y ∈ U, R ^ 2 * |c x - c y| ≤ κ * (‖x - y‖ / R) ^ α

/-- The normalized bounds improve on smaller sets and at smaller scales. -/
theorem IsSchauderCoeff.mono {U V : Set (𝔼 d)} {α lam Lam κ R D : ℝ}
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c : (𝔼 d) → ℝ}
    (h : IsSchauderCoeff U α lam Lam κ R A b c) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hVU : V ⊆ U)
    (hD : 0 < D) (hDR : D ≤ R) : IsSchauderCoeff V α lam Lam κ D A b c := by
  have hR : 0 < R := hD.trans_le hDR
  have h1 : ∀ x y : 𝔼 d, κ * (‖x - y‖ / R) ^ α ≤ κ * (‖x - y‖ / D) ^ α := fun x y ↦ by gcongr
  refine ⟨fun x hx ↦ h.lower x (hVU hx), fun x hx ↦ h.upper x (hVU hx), fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx y hy ↦ (h.matrix_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact le_trans (by gcongr) (h.norm_drift_le x (hVU hx))
  · exact le_trans (by gcongr) (h.abs_potential_le x (hVU hx))
  · exact le_trans (by gcongr) ((h.drift_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y))
  · exact le_trans (by gcongr) ((h.potential_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y))

/-- **The right-hand side in the Schauder theory** on a set `U`, normalized at the scale `R`:
`R² |f| ≤ Φ` and `R² |f(x) − f(y)| ≤ Φ (|x − y|/R)^α`. -/
structure IsSchauderData (U : Set (𝔼 d)) (α Φ R : ℝ) (f : (𝔼 d) → ℝ) : Prop where
  /-- The bound of the function. -/
  abs_le : ∀ x ∈ U, R ^ 2 * |f x| ≤ Φ
  /-- The Hölder bound. -/
  abs_sub_le : ∀ x ∈ U, ∀ y ∈ U, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α

/-- The constant in the bounds of the right-hand side is nonnegative. -/
theorem IsSchauderData.nonneg {U : Set (𝔼 d)} {α Φ R : ℝ} {f : (𝔼 d) → ℝ} {x : 𝔼 d}
    (h : IsSchauderData U α Φ R f) (hx : x ∈ U) : 0 ≤ Φ :=
  (by positivity : 0 ≤ R ^ 2 * |f x|).trans (h.abs_le x hx)

/-- The bounds of the right-hand side improve on smaller sets and at smaller scales. -/
theorem IsSchauderData.mono {U V : Set (𝔼 d)} {α Φ R D : ℝ} {f : (𝔼 d) → ℝ}
    (h : IsSchauderData U α Φ R f) (hα : 0 ≤ α) (hVU : V ⊆ U) (hD : 0 < D) (hDR : D ≤ R) :
    IsSchauderData V α Φ D f := by
  refine ⟨fun x hx ↦ le_trans (by gcongr) (h.abs_le x (hVU hx)), fun x hx y hy ↦ ?_⟩
  have hΦ := h.nonneg (hVU hx)
  have hR : 0 < R := hD.trans_le hDR
  exact le_trans (by gcongr) ((h.abs_sub_le x (hVU hx) y (hVU hy)).trans (by gcongr))

/-- **Classical solutions** of `tr(A D²u) + b·∇u + c u = f` on `U`. -/
structure IsClassicalSolution (U : Set (𝔼 d)) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
    (c f u : (𝔼 d) → ℝ) : Prop where
  /-- The solution is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 u U
  /-- The equation holds at every point. -/
  equation : ∀ x ∈ U, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
    c x * u x = f x

/-- Restriction to a smaller set. -/
theorem IsClassicalSolution.mono {U V : Set (𝔼 d)} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d}
    {b : (𝔼 d) → 𝔼 d} {c f u : (𝔼 d) → ℝ} (h : IsClassicalSolution U A b c f u) (hVU : V ⊆ U) :
    IsClassicalSolution V A b c f u :=
  ⟨h.contDiffOn.mono hVU, fun x hx ↦ h.equation x (hVU hx)⟩

/-- The drift term, normalized at the scale `R`. -/
theorem sq_mul_abs_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R P κ : ℝ}
    {l : E →L[ℝ] ℝ} {v : E} (hR : 0 ≤ R) (hl : R * ‖l‖ ≤ P) (hv : R * ‖v‖ ≤ κ) :
    R ^ 2 * |l v| ≤ P * κ := by
  have hP : 0 ≤ P := (by positivity : 0 ≤ R * ‖l‖).trans hl
  calc R ^ 2 * |l v| ≤ R ^ 2 * (‖l‖ * ‖v‖) := by gcongr; exact l.le_opNorm v
    _ = R * ‖l‖ * (R * ‖v‖) := by ring
    _ ≤ _ := mul_le_mul hl hv (by positivity) hP

/-- The trace `tr(A H)`, with a factor `s`. -/
theorem mul_abs_hessianTrace_le {A : (𝔼 d) →L[ℝ] 𝔼 d} {H : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    {s Λ X : ℝ} (hs : 0 ≤ s) (hA : ‖A‖ ≤ Λ) (hH : s * ‖H‖ ≤ X) :
    s * |hessianTrace A H| ≤ d * Λ * X := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hA
  have h1 := abs_hessianTrace_le A H
  rw [finrank_euclideanSpace_fin] at h1
  calc _ ≤ s * (d * (‖A‖ * ‖H‖)) := by gcongr
    _ = d * ‖A‖ * (s * ‖H‖) := by ring
    _ ≤ _ := by gcongr

/-- The lower order terms and the right-hand side, normalized at the scale `R`. -/
theorem sq_mul_abs_lower_order_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R P κ S Φ c w f : ℝ} {l : E →L[ℝ] ℝ} {v : E} (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hl : R * ‖l‖ ≤ P)
    (hv : R * ‖v‖ ≤ κ) (hc : R ^ 2 * |c| ≤ κ) (hw : |w| ≤ S) (hf : R ^ 2 * |f| ≤ Φ) :
    R ^ 2 * |l v + c * w + f| ≤ κ * P + κ * S + Φ := by
  have h1 := mul_le_mul_of_nonneg_left (abs_add_three (l v) (c * w) f) (sq_nonneg R)
  rw [mul_add, mul_add, abs_mul c, ← mul_assoc _ |c|] at h1
  linarith [sq_mul_abs_apply_le hR hl hv, mul_le_mul hc hw (abs_nonneg _) hκ]

/-- **The difference of two linear expressions** `f + ℓ(b) + c u + tr(A H)` with the same `H`, when
the data, the coefficients, `u` and `ℓ` differ by terms of the size `δ`. All quantities are
normalized at the scale `R`. -/
theorem sq_mul_abs_frozen_error_le {R κ δ S T₀ T₁ P₁ P₂ Φ g c c' w w' : ℝ} {l l' : (𝔼 d) →L[ℝ] ℝ}
    {v v' : 𝔼 d} {A A' : (𝔼 d) →L[ℝ] 𝔼 d} {H : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hR : 0 ≤ R)
    (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hg : R ^ 2 * |g| ≤ Φ * δ) (hl : R * ‖l‖ ≤ P₁)
    (hll : R * ‖l - l'‖ ≤ T₁ * δ) (hvv : R * ‖v - v'‖ ≤ κ * δ) (hv : R * ‖v'‖ ≤ κ)
    (hc : R ^ 2 * |c| ≤ κ) (hcc : R ^ 2 * |c - c'| ≤ κ * δ) (hww : |w - w'| ≤ T₀ * δ)
    (hw : |w'| ≤ S) (hA : ‖A - A'‖ ≤ κ * δ) (hH : R ^ 2 * ‖H‖ ≤ P₂) :
    R ^ 2 * |g + (l (v - v') + (l - l') v') + (c * (w - w') + (c - c') * w') +
      hessianTrace (A - A') H| ≤
        (Φ + κ * P₁ + κ * T₁ + κ * T₀ + κ * S + d * κ * P₂) * δ := by
  have e2 := sq_mul_abs_apply_le hR hl hvv
  have e3 := sq_mul_abs_apply_le hR hll hv
  have e4 := mul_le_mul hc hww (abs_nonneg _) hκ
  have e5 := mul_le_mul hcc hw (abs_nonneg _) (by positivity)
  have e6 := mul_abs_hessianTrace_le (sq_nonneg R) hA hH
  rw [mul_assoc, ← abs_mul] at e4 e5
  have h1 := (abs_add_le _ _).trans (add_le_add ((abs_add_three g _ _).trans (add_le_add
    (add_le_add le_rfl (abs_add_le (l (v - v')) ((l - l') v')))
    (abs_add_le (c * (w - w')) ((c - c') * w')))) (le_refl |hessianTrace (A - A') H|))
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg R)).trans ?_
  simp only [mul_add]
  linarith

/-- **Interpolation** for the differential at the scale `δ`: if `|f| ≤ S` and `δ² |D²f| ≤ P` on the
ball with the radius `τ δ`, then `δ |Df| ≤ 2S/τ + τ P` at the center. -/
theorem mul_norm_fderiv_le_of_closedBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hf : ContDiffOn ℝ 2 f U)
    (hU : IsOpen U) {x : E} {τ δ S P : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hsub : closedBall x (τ * δ) ⊆ U) (h0 : ∀ y ∈ closedBall x (τ * δ), ‖f y‖ ≤ S)
    (h2 : ∀ y ∈ closedBall x (τ * δ), δ ^ 2 * ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ P) :
    δ * ‖fderiv ℝ f x‖ ≤ 2 * S / τ + τ * P := by
  have h := norm_fderiv_le_of_norm_fderiv_fderiv_le (K := P / δ ^ 2) (by positivity : 0 < τ * δ)
    (fun y hy ↦ (differentiableAt_and_fderiv_of_contDiffOn hf hU (hsub hy)).1)
    (fun y hy ↦ (differentiableAt_and_fderiv_of_contDiffOn hf hU (hsub hy)).2) h0
    fun y hy ↦ (le_div_iff₀' (by positivity)).2 (h2 y hy)
  calc δ * ‖fderiv ℝ f x‖ ≤ δ * (2 * S / (τ * δ) + P / δ ^ 2 * (τ * δ)) := by gcongr
    _ = _ := by field_simp

/-- **Interpolation of the gradient on a convex set** `V`: if `V` contains a ball of radius `h` with
the center at a distance `≤ t` of `x`, then `|∇u(x)| ≤ 2S/h + K (h + t)`, where `|u| ≤ S` and
`|D²u| ≤ K` on `V`. -/
theorem norm_fderiv_le_of_closedBall_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : Convex ℝ V) {u : E → ℝ} {x m : E} {h t S K : ℝ} (hh : 0 < h)
    (hm : closedBall m h ⊆ V) (hx : x ∈ V) (hxm : ‖x - m‖ ≤ t)
    (hd : ∀ y ∈ V, DifferentiableAt ℝ u y) (hd2 : ∀ y ∈ V, DifferentiableAt ℝ (fderiv ℝ u) y)
    (hS : ∀ y ∈ V, |u y| ≤ S) (hK : ∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K) :
    ‖fderiv ℝ u x‖ ≤ 2 * S / h + K * (h + t) := by
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans (hK x hx)
  have h1 := norm_fderiv_le_of_norm_fderiv_fderiv_le hh (fun y hy ↦ hd y (hm hy))
    (fun y hy ↦ hd2 y (hm hy)) (fun y hy ↦ hS y (hm hy)) fun y hy ↦ hK y (hm hy)
  have h2 := hV.norm_image_sub_le_of_norm_fderiv_le hd2 hK (hm (mem_closedBall_self hh.le)) hx
  have h3 := norm_sub_norm_le (fderiv ℝ u x) (fderiv ℝ u m)
  have h4 : K * ‖x - m‖ ≤ K * t := by gcongr
  linarith

/-- **Interpolation of the gradient on `B̄_{τδ}(x) ∩ W`**, normalized at the scale `δ`, for a convex
set `W` which contains a ball of half the radius in every ball with the center in `W`. -/
theorem mul_norm_fderiv_le_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}
    (hW : Convex ℝ W) (hW' : ∀ ρ, HasInteriorBalls (1 / 2) ρ W W) {u : E → ℝ} {x : E}
    {τ δ S P : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hx : x ∈ W)
    (hd : ∀ y ∈ closedBall x (τ * δ) ∩ W, DifferentiableAt ℝ u y)
    (hd2 : ∀ y ∈ closedBall x (τ * δ) ∩ W, DifferentiableAt ℝ (fderiv ℝ u) y)
    (hS : ∀ y ∈ closedBall x (τ * δ) ∩ W, |u y| ≤ S)
    (hP : ∀ y ∈ closedBall x (τ * δ) ∩ W, δ ^ 2 * ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ P) :
    δ * ‖fderiv ℝ u x‖ ≤ 8 * S / τ + 2 * τ * P := by
  have ht : 0 < τ * δ := by positivity
  have hxV : x ∈ closedBall x (τ * δ) ∩ W := ⟨mem_closedBall_self ht.le, hx⟩
  have hP0 : 0 ≤ P :=
    (by positivity : 0 ≤ δ ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hP x hxV)
  obtain ⟨m, hm⟩ := hW' (τ * δ) x hx (τ * δ) ht le_rfl
  have h := norm_fderiv_le_of_closedBall_subset (K := P / δ ^ 2)
    ((convex_closedBall x (τ * δ)).inter hW) (by positivity : 0 < τ * δ / 4)
    ((closedBall_subset_ball (by linarith)).trans
      (hm.trans (inter_subset_inter_left _ ball_subset_closedBall))) hxV
    (mem_ball_iff_norm'.1 (hm (mem_ball_self (by positivity))).1).le hd hd2 hS
    fun y hy ↦ (le_div_iff₀' (by positivity)).2 (hP y hy)
  calc δ * ‖fderiv ℝ u x‖ ≤ δ * (2 * S / (τ * δ / 4) + P / δ ^ 2 * (τ * δ / 4 + τ * δ)) := by gcongr
    _ = 8 * S / τ + 5 / 4 * (τ * P) := by field_simp; ring
    _ ≤ _ := by linarith [mul_nonneg hτ.le hP0]

/-- **The error of freezing the coefficients.** With `R |∇u| ≤ P₁`, `R² |D²u| ≤ P₂` and `|u| ≤ S` on
a convex set, the function `tr(A(z) D²u)` differs from its value at `z` by a Hölder term. -/
theorem abs_hessianTrace_frozen_sub_le {U V : Set (𝔼 d)} (hU : IsOpen U) (hV : Convex ℝ V)
    (hVU : V ⊆ U) {α lam Lam κ R Φ S P₁ P₂ : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
    {c f u : (𝔼 d) → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hco : IsSchauderCoeff V α lam Lam κ R A b c) (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ V, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
      c x * u x = f x)
    (hf : ∀ x ∈ V, ∀ y ∈ V, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α)
    (h0 : ∀ x ∈ V, |u x| ≤ S) (h1 : ∀ x ∈ V, R * ‖fderiv ℝ u x‖ ≤ P₁)
    (h2 : ∀ x ∈ V, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) {x z : 𝔼 d} (hx : x ∈ V) (hz : z ∈ V)
    (hxz : ‖x - z‖ ≤ R) :
    R ^ 2 * |hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) -
      hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z)| ≤
        (Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂) * (‖x - z‖ / R) ^ α := by
  set δ := ‖x - z‖ / R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδα : δ ≤ δ ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hδ0 ((div_le_one hR).2 hxz) hα hα1
  have hδR : ‖x - z‖ = δ * R := (div_mul_cancel₀ _ hR.ne').symm
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖).trans (h2 z hz)
  have hd := fun y (hy : y ∈ V) ↦ differentiableAt_and_fderiv_of_contDiffOn hu hU (hVU hy)
  -- the oscillation of `u` and of its gradient
  have hosc0 : |u x - u z| ≤ P₁ * δ ^ α := by
    have h3 := hV.norm_image_sub_le_of_norm_fderiv_le (fun y hy ↦ (hd y hy).1) (C := P₁ / R)
      (fun y hy ↦ (le_div_iff₀' hR).2 (h1 y hy)) hz hx
    calc |u x - u z| ≤ P₁ / R * (δ * R) := hδR ▸ h3
      _ = P₁ * δ := by field_simp
      _ ≤ _ := by gcongr
  have hosc1 : R * ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ P₂ * δ ^ α := by
    have h3 := hV.norm_image_sub_le_of_norm_fderiv_le (fun y hy ↦ (hd y hy).2) (C := P₂ / R ^ 2)
      (fun y hy ↦ (le_div_iff₀' (by positivity)).2 (h2 y hy)) hz hx
    calc R * ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ R * (P₂ / R ^ 2 * (δ * R)) := by
          gcongr
          exact hδR ▸ h3
      _ = P₂ * δ := by field_simp
      _ ≤ _ := by gcongr
  have h3 := sq_mul_abs_frozen_error_le (g := f z - f x) hR.le hκ (by positivity)
    (by rw [abs_sub_comm]; exact hf x hx z hz) (h1 x hx) hosc1
    (hco.drift_sub_le x hx z hz) (hco.norm_drift_le z hz) (hco.abs_potential_le x hx)
    (hco.potential_sub_le x hx z hz) hosc0 (h0 z hz) (hco.matrix_sub_le x hx z hz) (h2 x hx)
  have e0 : hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) -
      hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z) =
      -(f z - f x + (fderiv ℝ u x (b x - b z) + (fderiv ℝ u x - fderiv ℝ u z) (b z)) +
        (c x * (u x - u z) + (c x - c z) * u z) +
          hessianTrace (A x - A z) (fderiv ℝ (fderiv ℝ u) x)) := by
    rw [hessianTrace_sub_left, ← heq x hx, ← heq z hz, map_sub, sub_apply]
    ring
  rw [e0, abs_neg]
  exact h3.trans_eq (by ring)

/-- **The data of the frozen equation** on a convex set `V` in `B̄_{σR}(z)`, `σ ≤ 1`: the function
`−tr(A(z) D²u)` is Hölder continuous at `z`, and the sum of the bound of `u`, of its value at `z`
and of its Hölder seminorm, normalized at the scale `σ R`, contains `P₂` only with the factor
`σ^{2+α}`. -/
theorem frozen_data_le {U V : Set (𝔼 d)} (hU : IsOpen U) (hV : Convex ℝ V) (hVU : V ⊆ U)
    {α lam Lam κ R Φ S P₁ P₂ σ : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
    {c f u : (𝔼 d) → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hco : IsSchauderCoeff V α lam Lam κ R A b c) (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ V, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
      c x * u x = f x) (hf : IsSchauderData V α Φ R f)
    (h0 : ∀ x ∈ V, |u x| ≤ S) (h1 : ∀ x ∈ V, R * ‖fderiv ℝ u x‖ ≤ P₁)
    (h2 : ∀ x ∈ V, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) {z : 𝔼 d} (hz : z ∈ V)
    (hVz : V ⊆ closedBall z (σ * R)) :
    (∀ x ∈ V, |-hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) -
      -hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z)| ≤ σ ^ α *
        (Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂) / R ^ 2 * (‖x - z‖ / (σ * R)) ^ α) ∧
    S + (σ * R) ^ 2 * |-hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z)| +
      (σ * R) ^ 2 * (σ ^ α * (Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂) / R ^ 2) ≤
        S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂) := by
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hΦ := hf.nonneg hz
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hz)
  set G := fun x ↦ hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) with hG
  set M' := Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂ with hM'
  -- the frozen equation
  have hosc : ∀ x ∈ V, |-G x - -G z| ≤ σ ^ α * M' / R ^ 2 * (‖x - z‖ / ρ) ^ α := by
    intro x hx
    have hxz : ‖x - z‖ ≤ ρ := mem_closedBall_iff_norm.1 (hVz hx)
    have h3 := abs_hessianTrace_frozen_sub_le hU hV hVU hα hα1 hR hκ hco hu heq hf.abs_sub_le
      h0 h1 h2 hx hz (hxz.trans hρR)
    have h4 : ‖x - z‖ / R = σ * (‖x - z‖ / ρ) := by
      rw [hρ]
      field_simp
    rw [h4, Real.mul_rpow hσ.le (by positivity)] at h3
    rw [neg_sub_neg, abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    refine h3.trans_eq ?_
    ring
  have hGz : R ^ 2 * |-G z| ≤ κ * P₁ + κ * S + Φ := by
    have h3 : -G z = fderiv ℝ u z (b z) + c z * u z + -f z := by
      rw [← heq z hz]
      ring
    rw [h3]
    exact sq_mul_abs_lower_order_le hR.le hκ (h1 z hz) (hco.norm_drift_le z hz)
      (hco.abs_potential_le z hz) (h0 z hz) ((abs_neg (f z)).symm ▸ hf.abs_le z hz)
  refine ⟨hosc, ?_⟩
  have h3 : ρ ^ 2 * |-G z| ≤ σ ^ 2 * (κ * P₁ + κ * S + Φ) := by
    calc ρ ^ 2 * |-G z| = σ ^ 2 * (R ^ 2 * |-G z|) := by rw [hρ]; ring
      _ ≤ _ := by gcongr
  have h4 : ρ ^ 2 * (σ ^ α * M' / R ^ 2) = σ ^ (2 + α) * M' := by
    rw [hρ, Real.rpow_add hσ, Real.rpow_two]
    field_simp
  have h5 : σ ^ (2 + α) ≤ σ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
  have h6 : σ ^ (2 + α) * (Φ + 2 * κ * P₁ + κ * S) ≤ σ ^ 2 * (Φ + 2 * κ * P₁ + κ * S) := by
    gcongr
  rw [h4, hM', mul_add _ _ ((d + 1) * κ * P₂)]
  linarith

/-! ### The estimates -/

/-- The trace of the second differential is continuous. -/
theorem continuousOn_hessianTrace (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) {U : Set (𝔼 d)} (hU : IsOpen U)
    {u : (𝔼 d) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun x ↦ hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x)) U :=
  (continuous_finsetSum _ fun i _ ↦ by fun_prop : Continuous (hessianTrace A₀)).comp_continuousOn
    ((hu.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl)

/-- The square mean over `B_r(z) ∩ W` of a function which is bounded there. -/
theorem eLpNorm_avgMeasure_restrict_le {d : ℕ+} (W : Opens (𝔼 d)) {z : 𝔼 d} {r S : ℝ} (hr : 0 < r)
    {u : (𝔼 d) → ℝ} (hu : ContinuousOn u (ball z r ∩ W)) (hS : ∀ y ∈ ball z r ∩ W, |u y| ≤ S) :
    eLpNorm u 2 (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal S := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hr
  have hm : MeasurableSet (ball z r ∩ W) := measurableSet_ball.inter W.isOpen.measurableSet
  have hμ : ((euclidean d).avgMeasure z r).restrict W =
      (volume (ball z r))⁻¹ • volume.restrict (ball z r ∩ W) := by
    change ((volume (ball z r))⁻¹ • volume.restrict (ball z r)).restrict W = _
    rw [Measure.restrict_smul, Measure.restrict_restrict W.isOpen.measurableSet, inter_comm]
  refine (eLpNorm_le_of_ae_bound (C := S) ?_ ?_).trans (mul_le_of_le_one_left'
    (ENNReal.rpow_le_one ((measure_mono (subset_univ _)).trans
      ((Measure.restrict_apply_le _ _).trans prob_le_one)) (by positivity)))
  · exact hμ ▸ (hu.aestronglyMeasurable hm).smul_measure _
  · exact hμ ▸ Measure.ae_smul_measure (ae_restrict_of_forall_mem hm hS) _

/-- **The estimate at one point** `z`, relative to a domain `W`: for all `σ ≤ 1`, bounds `P₁` of
`R |∇u|` and `P₂` of `R² |D²u|` on `B̄_{σR}(z) ∩ W` give a bound of `D²u(z)` and the approximation
of `u` by its Taylor polynomial of degree two with an averaged error of the order `2 + α`. The size
on the right side contains `P₂` only with the factor `σ^{2+α}`, so that this term can be
absorbed. -/
def HasHessianEstimate (W : Set (𝔼 d)) (α κ Φ S σ₀ C R : ℝ) (u : (𝔼 d) → ℝ) (z : 𝔼 d) : Prop :=
  ∀ σ P₁ P₂ : ℝ, 0 < σ → σ ≤ 1 →
    (∀ x ∈ closedBall z (σ * R) ∩ W, R * ‖fderiv ℝ u x‖ ≤ P₁) →
    (∀ x ∈ closedBall z (σ * R) ∩ W, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) →
    σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) ≤ C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
      2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) ∧
    ∀ r, 0 < r → r ≤ σ₀ * (σ * R) →
      eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
        (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal (C * (S + σ ^ 2 * (2 * Φ +
          3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) * (r / (σ * R)) ^ (2 + α))

/-- **The estimate at one point from the approximation for constant coefficients.** Let `W` be a
convex open set which contains a ball of half the radius in every ball with the center in `W`. If
the polynomials of degree two approximate `u` on `B_{σR}(z) ∩ W` as for a solution with the constant
matrix `A(z)`, then the Taylor polynomial of `u` at `z` has the same approximation property, with a
size which contains the second derivatives only with the factor `σ^{2+α}`. -/
theorem exists_local_hessian_estimate_of_approx (d : ℕ+) {α σ₀ C₁ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ ≤ 1) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Opens (𝔼 d)) (U : Set (𝔼 d)) (z : 𝔼 d) (R σ κ Φ S P₁ P₂ lam Lam : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ),
      Convex ℝ (W : Set (𝔼 d)) → (∀ ρ, HasInteriorBalls (1 / 2) ρ (W : Set (𝔼 d)) W) → IsOpen U →
      closedBall z (σ * R) ∩ W ⊆ U → z ∈ W → 0 < R → 0 < σ → σ ≤ 1 → 0 ≤ κ →
      IsSchauderCoeff (closedBall z (σ * R) ∩ W) α lam Lam κ R A b c → ContDiffOn ℝ 2 u U →
      (∀ x ∈ closedBall z (σ * R) ∩ W, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      IsSchauderData (closedBall z (σ * R) ∩ W) α Φ R f →
      (∀ x ∈ closedBall z (σ * R) ∩ W, |u x| ≤ S) →
      (∀ x ∈ closedBall z (σ * R) ∩ W, R * ‖fderiv ℝ u x‖ ≤ P₁) →
      (∀ x ∈ closedBall z (σ * R) ∩ W, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) →
      (∀ g : (𝔼 d) → ℝ, (g = fun x ↦ -hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x)) →
        ∀ M : ℝ, 0 ≤ M → 0 ≤ S →
        (∀ x ∈ ball z (σ * R) ∩ W, |g x - g z| ≤ M * (‖x - z‖ / (σ * R)) ^ α) →
        eLpNorm u 2 (((euclidean d).avgMeasure z (σ * R)).restrict W) ≤ ENNReal.ofReal S →
        ∃ c₀ l B, (∀ v v', B v v' = B v' v) ∧ ∀ r, 0 < r → r ≤ σ₀ * (σ * R) →
          eLpNorm (u - quadPoly z c₀ l B) 2 (((euclidean d).avgMeasure z r).restrict W) ≤
            ENNReal.ofReal (C₁ * (S + (σ * R) ^ 2 * |g z| + (σ * R) ^ 2 * M) *
              (r / (σ * R)) ^ (2 + α))) →
      σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) ≤ C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
        2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) ∧
      ∀ r, 0 < r → r ≤ σ₀ * (σ * R) →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
          (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal (C * (S + σ ^ 2 * (2 * Φ +
            3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) *
              (r / (σ * R)) ^ (2 + α)) := by
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le_within (d : ℕ) one_le_two one_half_pos
    one_half_lt_one.le
  refine ⟨C₁ + 1 / σ₀ ^ 2 * (K * (1 + C₁)), by positivity, fun W U z R σ κ Φ S P₁ P₂ lam Lam A b c
    f u hW hW' hU hsub hz hR hσ hσ1 hκ hco hu heq hf h0 h1 h2 happ ↦ ?_⟩
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hzV : z ∈ closedBall z ρ ∩ W := ⟨mem_closedBall_self hρ0.le, hz⟩
  have hbV : ∀ r ≤ ρ, ball z r ∩ W ⊆ closedBall z ρ ∩ W := fun r hr ↦
    inter_subset_inter_left _ ((ball_subset_ball hr).trans ball_subset_closedBall)
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hzV)
  have hΦ := hf.nonneg hzV
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hzV)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖).trans (h2 z hzV)
  obtain ⟨hosc, hN⟩ := frozen_data_le hU ((convex_closedBall z ρ).inter hW) hsub hα.le hα1.le hR hκ
    hσ hσ1 hco hu heq hf h0 h1 h2 hzV inter_subset_left
  set Q := S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂) with hQ
  have hSQ : S ≤ Q := by
    rw [hQ, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hQ0 : 0 ≤ Q := hS.trans hSQ
  have huX : ∀ r, 0 < r → r ≤ ρ →
      eLpNorm u 2 (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal S := fun r hr hrρ ↦
    eLpNorm_avgMeasure_restrict_le W hr (hu.continuousOn.mono ((hbV r hrρ).trans hsub))
      fun y hy ↦ h0 y (hbV r hrρ hy)
  obtain ⟨c₀, l₀, B₀, hB₀, hp⟩ := happ _ rfl _ (by positivity) hS
    (fun x hx ↦ hosc x (hbV ρ le_rfl hx)) (huX ρ hρ0 le_rfl)
  have hp' : ∀ r, 0 < r → r ≤ σ₀ * ρ → eLpNorm (u - quadPoly z c₀ l₀ B₀) 2
      (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal (C₁ * Q * (r / ρ) ^ (2 + α)) :=
    fun r hr hrρ ↦ (hp r hr hrρ).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hρ₀ : 0 < σ₀ * ρ := by positivity
  have hρ₀ρ : σ₀ * ρ ≤ ρ := mul_le_of_le_one_left hρ0.le hσ₀1
  obtain ⟨rfl, rfl, rfl⟩ := quadPoly_eq_taylor_of_approx_within one_le_two hα (hU.inter W.isOpen)
    inter_subset_right (hu.mono inter_subset_left) ⟨hsub hzV, hz⟩ hρ₀
    (M := C₁ * Q * σ₀ ^ (2 + α)) (by positivity) hB₀ fun r hr hrρ ↦ (hp' r hr hrρ).trans_eq (by
      rw [mul_assoc (C₁ * Q), ← Real.mul_rpow hσ₀.le (by positivity)]
      congr 3
      field_simp)
  refine ⟨?_, fun r hr hrρ ↦ (hp' r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_mul_add_of_eLpNorm_sub_le
      one_le_two hK.le hS (by positivity) (hcoeff W W (σ₀ * ρ) (hW' _) z hz (σ₀ * ρ) _ _ _ hρ₀
        le_rfl hB₀) (huX _ hρ₀ hρ₀ρ) ((hp' (σ₀ * ρ) hρ₀ le_rfl).trans (ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by positivity)
            ((div_le_one hρ0).2 hρ₀ρ) (by positivity))))))
    calc σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) =
          1 / σ₀ ^ 2 * ((σ₀ * ρ) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) := by rw [hρ]; field_simp
      _ ≤ 1 / σ₀ ^ 2 * (K * (Q + C₁ * Q)) :=
          mul_le_mul_of_nonneg_left (h3.trans (by gcongr)) (by positivity)
      _ ≤ 1 / σ₀ ^ 2 * (K * (Q + C₁ * Q)) + C₁ * Q := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · gcongr
    exact le_add_of_nonneg_right (by positivity)

/-- The whole space contains a ball of half the radius in every ball. -/
theorem hasInteriorBalls_half_univ {X : Type*} [PseudoMetricSpace X] (ρ : ℝ) :
    HasInteriorBalls (1 / 2) ρ (univ : Set X) univ := fun z _ r hr _ ↦
  ⟨z, by rw [inter_univ]; exact ball_subset_ball (by linarith)⟩

/-- **The estimate at one point.** Let `|u| ≤ S`, `R |∇u| ≤ P₁` and `R² |D²u| ≤ P₂` on the ball
`B_{σR}(z)`, `σ ≤ 1`. Then the Taylor polynomial of degree two at `z` approximates `u` on all
smaller balls with an averaged error of the order `2 + α`. The size `Q` contains `P₂` only with the
factor `σ^{2+α}`, so that this term can be absorbed for small `σ`. -/
theorem exists_local_hessian_estimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (𝔼 d)) (z : 𝔼 d) (R σ κ Φ S P₁ P₂ : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), IsOpen U →
      closedBall z (σ * R) ⊆ U → 0 < R → 0 < σ → σ ≤ 1 → 0 ≤ κ →
      IsSchauderCoeff (closedBall z (σ * R)) α lam Lam κ R A b c → ContDiffOn ℝ 2 u U →
      (∀ x ∈ closedBall z (σ * R), hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      IsSchauderData (closedBall z (σ * R)) α Φ R f →
      (∀ x ∈ closedBall z (σ * R), |u x| ≤ S) →
      (∀ x ∈ closedBall z (σ * R), R * ‖fderiv ℝ u x‖ ≤ P₁) →
      (∀ x ∈ closedBall z (σ * R), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) →
      σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) ≤ C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
        2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) ∧
      ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
          ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal (C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
            2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) * (r / (σ * R)) ^ (2 + α)) := by
  obtain ⟨C₁, hC₁, happ⟩ := exists_quadratic_approximation d hα hα1 hlam Lam
  obtain ⟨C, hC, h⟩ := exists_local_hessian_estimate_of_approx d hα hα1 one_pos le_rfl hC₁
  refine ⟨C, hC, fun U z R σ κ Φ S P₁ P₂ A b c f u hU hsub hR hσ hσ1 hκ hco hu heq hf h0 h1 h2 ↦
    ?_⟩
  have key := h ⊤ U z R σ κ Φ S P₁ P₂ lam Lam A b c f u
  simp only [Opens.coe_top, inter_univ, Measure.restrict_univ, one_mul] at key
  have hbU : ball z (σ * R) ⊆ U := ball_subset_closedBall.trans hsub
  have hz : z ∈ closedBall z (σ * R) := mem_closedBall_self (by positivity)
  refine key convex_univ hasInteriorBalls_half_univ hU hsub trivial hR hσ hσ1 hκ hco hu heq hf
    h0 h1 h2 fun g hg M hM hS hgM huS ↦ ?_
  subst hg
  exact happ z _ _ M S (A z) _ u (by positivity) hM hS (hco.lower z hz) (hco.upper z hz)
    (isWeakSolution_of_contDiffOn (A z) (hu.mono hbU) (memWkp_of_contDiffOn_of_isCompact
      (Ω := ⟨U, hU⟩) (hu.of_le one_le_two) (isCompact_closedBall z _) ball_subset_closedBall hsub))
    (((continuousOn_hessianTrace (A z) hU hu).mono hbU).neg.aestronglyMeasurable measurableSet_ball)
    (ae_restrict_of_forall_mem measurableSet_ball hgM) huS

/-- For given `a` there is a small `σ` with `a σ^α ≤ 1/4`. -/
theorem exists_mul_rpow_le {α a : ℝ} (hα : 0 < α) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 4 ∧ a * σ ^ α ≤ 1 / 4 := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_mul_rpow_le_of_pos hα a (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨σ, h1, h2.le, h3⟩

/-- **Absorption.** Let `C > 0` and `θ > 0`. There are small numbers `τ` and `σ` with the following
property. If the second derivatives, of the size `P` near a point and of the size `X` at the point,
satisfy the estimate at one point with the constant `C`, where the first derivatives are bounded by
interpolation, then `X` is bounded by the data and by `θ P`. -/
theorem exists_absorption_scale {α C θ : ℝ} (hα : 0 < α) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ τ σ C' : ℝ, 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < σ ∧ σ ≤ 1 / 4 ∧ 0 < C' ∧ ∀ {S Φ X P : ℝ}, 0 ≤ S →
      0 ≤ Φ → 0 ≤ P → σ ^ 2 * X ≤
        C * (S + Φ + σ ^ 2 * (8 * S / τ + 2 * τ * P) + σ ^ (2 + α) * P) →
      X ≤ C' * (S + Φ) + θ * P := by
  obtain ⟨τ, hτ, hτ1, hτC⟩ := exists_mul_rpow_le (a := 4 * C / θ) one_pos
  obtain ⟨σ, hσ, hσ1, hσC⟩ := exists_mul_rpow_le (a := 4 * C / θ) hα
  rw [Real.rpow_one] at hτC
  rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at hτC hσC
  refine ⟨τ, σ, C * (1 / σ ^ 2 + 8 / τ), hτ, hτ1, hσ, hσ1, by positivity,
    fun {S Φ X P} hS hΦ hP h ↦ ?_⟩
  have h1 : X ≤ C * ((S + Φ) / σ ^ 2 + 8 * S / τ) + 2 * C * τ * P + C * σ ^ α * P := by
    refine le_of_mul_le_mul_left (h.trans_eq ?_) (by positivity : 0 < σ ^ 2)
    rw [Real.rpow_add hσ, Real.rpow_two]
    field_simp
    ring
  have h2 : C * (1 / σ ^ 2 + 8 / τ) * (S + Φ) =
      C * ((S + Φ) / σ ^ 2 + 8 * S / τ) + C * (8 / τ * Φ) := by ring
  have h3 : 0 ≤ C * (8 / τ * Φ) := by positivity
  linarith [mul_le_mul_of_nonneg_right hτC hP, mul_le_mul_of_nonneg_right hσC hP,
    mul_nonneg hθ.le hP]

/-- The size of the frozen data at the scale `σ R`, `σ ≤ 1`, by the sum of the sizes. -/
theorem frozen_size_le_sum {S Φ κ σ α P₁ P₂ : ℝ} (hS : 0 ≤ S) (hΦ : 0 ≤ Φ) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂) ≤
      (2 + 5 * κ + (d + 1) * κ) * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ hσ1
  have h3 : 0 ≤ S * (1 + 3 * κ + (d + 1) * κ) + Φ * (5 * κ + (d + 1) * κ) +
      σ ^ 2 * P₁ * (2 + 2 * κ + (d + 1) * κ) + σ ^ (2 + α) * P₂ * (2 + 5 * κ) := by
    positivity
  linarith [mul_le_mul_of_nonneg_right hσ2 hΦ,
    mul_le_mul_of_nonneg_right hσ2 (mul_nonneg hκ hS)]

/-- **The absorption estimate.** For every `θ > 0` the estimate at one point gives
`R² |D²u(z)| ≤ C (S + Φ) + θ R² sup |D²u|`, where the supremum is over `B̄_R(z) ∩ W` and `|u| ≤ S`
on this set. -/
theorem HasHessianEstimate.exists_absorption (d : ℕ) {α κ θ σ₀ C₁ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hC₁ : 0 < C₁) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W U : Set (𝔼 d)) (z : 𝔼 d) (R Φ S P : ℝ) (u : (𝔼 d) → ℝ), Convex ℝ W →
      (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) → IsOpen U → closedBall z R ∩ W ⊆ U → z ∈ W → 0 < R →
      0 ≤ Φ → ContDiffOn ℝ 2 u U → HasHessianEstimate W α κ Φ S σ₀ C₁ R u z →
      (∀ x ∈ closedBall z R ∩ W, |u x| ≤ S) →
      (∀ x ∈ closedBall z R ∩ W, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P) →
      R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C * (S + Φ) + θ * (R ^ 2 * P) := by
  obtain ⟨τ, σ, C, hτ, hτ1, hσ, hσ1, hC, habs⟩ := exists_absorption_scale hα
    (by positivity : 0 < C₁ * (2 + 5 * κ + (d + 1) * κ)) hθ
  refine ⟨C, hC, fun W U z R Φ S P u hW hW' hU hsub hz hR hΦ hu hloc h0 h2 ↦ ?_⟩
  have hzV : z ∈ closedBall z R ∩ W := ⟨mem_closedBall_self hR.le, hz⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hzV)
  have hP : 0 ≤ R ^ 2 * P :=
    mul_nonneg (sq_nonneg R) ((norm_nonneg (fderiv ℝ (fderiv ℝ u) z)).trans (h2 z hzV))
  have h2' : ∀ x ∈ closedBall z R ∩ W, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ R ^ 2 * P :=
    fun x hx ↦ mul_le_mul_of_nonneg_left (h2 x hx) (sq_nonneg R)
  refine habs hS hΦ hP ((hloc σ (8 * S / τ + 2 * τ * (R ^ 2 * P)) (R ^ 2 * P) hσ (by linarith)
    (fun x hx ↦ ?_) fun x hx ↦ h2' x (inter_subset_inter_left _ (closedBall_subset_closedBall
      (mul_le_of_le_one_left hR.le (by linarith))) hx)).1.trans ?_)
  · have h1 : closedBall x (τ * R) ∩ W ⊆ closedBall z R ∩ W :=
      inter_subset_inter_left _ (closedBall_subset_closedBall' (by
        linarith [mem_closedBall.1 hx.1, mul_le_mul_of_nonneg_right hτ1 hR.le,
          mul_le_mul_of_nonneg_right hσ1 hR.le]))
    have hd := fun w (hw : w ∈ closedBall x (τ * R) ∩ W) ↦
      differentiableAt_and_fderiv_of_contDiffOn hu hU (hsub (h1 hw))
    exact mul_norm_fderiv_le_within hW hW' hτ hR hx.2 (fun w hw ↦ (hd w hw).1)
      (fun w hw ↦ (hd w hw).2) (fun w hw ↦ h0 w (h1 hw)) fun w hw ↦ h2' w (h1 hw)
  · rw [mul_assoc C₁]
    exact mul_le_mul_of_nonneg_left (frozen_size_le_sum hS hΦ hκ hσ.le (by linarith)
      (by positivity) hP) hC₁.le

/-- **The bound of the second derivatives from the estimate at every point** of `B_R(x₀) ∩ W`. The
assumed bound `K` of `D²u` does not enter the estimate. -/
theorem HasHessianEstimate.exists_bound (d : ℕ) {α κ σ₀ C₁ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Set (𝔼 d)) (x₀ : 𝔼 d) (R Φ S K : ℝ) (u : (𝔼 d) → ℝ), Convex ℝ W →
      (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) → IsOpen W → 0 ≤ Φ → ContDiffOn ℝ 2 u (ball x₀ R ∩ W) →
      (∀ z ∈ ball x₀ R ∩ W, ∀ δ, 0 < δ → δ ≤ R → closedBall z δ ⊆ ball x₀ R →
        HasHessianEstimate W α κ Φ S σ₀ C₁ δ u z) →
      (∀ x ∈ ball x₀ R ∩ W, |u x| ≤ S) →
      (∀ x ∈ ball x₀ R ∩ W, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      ∀ x ∈ ball x₀ R ∩ W, (R - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ) := by
  obtain ⟨C, hC, habs⟩ := HasHessianEstimate.exists_absorption d (σ₀ := σ₀) hα hκ hC₁
    (by positivity : (0 : ℝ) < (1 / 2) ^ (2 + 1))
  refine ⟨2 ^ (2 + 1) * C, by positivity, fun W x₀ R Φ S K u hW hW' hWo hΦ hu hloc h0 hK ↦ ?_⟩
  simp only [mul_assoc]
  refine le_of_local_absorption (k := 2) (fun x _ ↦ ContinuousLinearMap.opNorm_nonneg _) hK
    fun z hz δ M hδ hδR hM ↦ ?_
  have hz0 : 0 ≤ dist z x₀ := dist_nonneg
  have hsub : closedBall z δ ⊆ ball x₀ R := closedBall_subset_ball' (by linarith)
  have hsub' := inter_subset_inter_left W hsub
  exact habs W _ z δ Φ S M u hW hW' (isOpen_ball.inter hWo) hsub' hz.2 hδ hΦ hu
    (hloc z hz δ hδ (by linarith) hsub) (fun x hx ↦ h0 x (hsub' hx)) hM

/-- The second differential of a `C²` function, multiplied by the square of a continuous weight, has
a maximum on compact sets. -/
theorem exists_weighted_max {U K : Set (𝔼 d)} (hU : IsOpen U) {u w : (𝔼 d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hKU : K ⊆ U) (hK : K.Nonempty) (hKc : IsCompact K)
    (hw : Continuous w) : ∃ z ∈ K, ∀ x ∈ K,
      w x ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ w z ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ := by
  obtain ⟨z, hz, hmax⟩ := hKc.exists_isMaxOn hK
    ((hw.pow 2).continuousOn.mul ((continuousOn_norm_fderiv_fderiv hU hu).mono hKU))
  exact ⟨z, hz, fun x hx ↦ hmax hx⟩

/-- **The Hölder bound of the second differential from the approximation by Taylor polynomials** on
a set `S`, with averages over `B_r(z) ∩ Ω`. The approximation is assumed for the radii `r ≤ σ R`,
and `D²u` is bounded on `S`. -/
theorem exists_hessian_holder_of_approx_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ}
    (hα : 0 < α) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set (𝔼 d)) (u : (𝔼 d) → ℝ) (σ R M P : ℝ), 0 < σ → 0 < R → 0 ≤ M →
      0 ≤ P → HasInteriorBalls η (σ * R) Ω S → (∀ z ∈ S, ContDiffAt ℝ 2 u z) →
      (∀ z ∈ S, ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) s
          (((euclidean d).avgMeasure z r).restrict Ω) ≤
            ENNReal.ofReal (M * (r / (σ * R)) ^ (2 + α))) →
      (∀ z ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ P) →
      ∀ x ∈ S, ∀ y ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        ((1 / σ) ^ 2 * (C * M) * (1 / σ) ^ α + 2 * P * (2 / σ) ^ α) * (‖x - y‖ / R) ^ α := by
  obtain ⟨C, hC, hcomp⟩ := exists_hessian_sub_le_of_approx_within d hs α hη hη1
  refine ⟨C, hC, fun Ω S u σ R M P hσ hR hM hP hΩ hu happ hbd x hx y hy ↦ ?_⟩
  have hsymm : ∀ z ∈ S, ∀ v v', fderiv ℝ (fderiv ℝ u) z v v' = fderiv ℝ (fderiv ℝ u) z v' v :=
    fun z hz v v' ↦ ((hu z hz).isSymmSndFDerivAt (by simp)) v v'
  rw [show 2 / σ = 1 / (σ / 2) by field_simp, ← dist_eq_norm x y]
  refine le_mul_rpow_of_near hα.le hR (half_pos hσ) (by positivity) hP dist_nonneg ?_ fun h ↦ ?_
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le (fderiv ℝ (fderiv ℝ u) x)
      (fderiv ℝ (fderiv ℝ u) y)) (sq_nonneg R)).trans ?_
    linarith [hbd x hx, hbd y hy]
  rcases eq_or_ne x y with rfl | hxy
  · have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x‖ = 0 := by
      rw [sub_self]
      exact ContinuousLinearMap.opNorm_zero
    rw [h1, mul_zero]
    positivity
  have h1 := hcomp Ω S x y (σ * R) M _ _ _ _ _ _ u hΩ hx hy (by positivity) hM (hsymm x hx)
    (hsymm y hy) (happ x hx) (happ y hy) (dist_pos.2 hxy) (by linarith)
  have h2 : (dist x y / (σ * R)) ^ α = (1 / σ) ^ α * (dist x y / R) ^ α := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, one_mul]
  rw [h2] at h1
  calc _ = (1 / σ) ^ 2 *
        ((σ * R) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖) := by field_simp
    _ ≤ (1 / σ) ^ 2 * (C * M * ((1 / σ) ^ α * (dist x y / R) ^ α)) := by gcongr
    _ = _ := by ring

/-- The size of the frozen data at the scale `τ R`, `τ ≤ 1`, when the derivatives are bounded by
`K (S + Φ)`. -/
theorem frozen_size_le {S Φ κ K τ α : ℝ} (hS : 0 ≤ S) (hΦ : 0 ≤ Φ) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 ≤ α) :
    S + τ ^ 2 * (2 * Φ + 3 * κ * (K * (S + Φ)) + 2 * κ * S) +
      τ ^ (2 + α) * ((d + 1) * κ * (K * (S + Φ))) ≤
        (1 + (2 + 3 * κ * K + 2 * κ) + (d + 1) * κ * K) * (S + Φ) := by
  have h1 : τ ^ (2 + α) ≤ 1 := Real.rpow_le_one hτ hτ1 (by positivity)
  calc _ ≤ S + 1 * (2 * Φ + 3 * κ * (K * (S + Φ)) + 2 * κ * S) +
        1 * ((d + 1) * κ * (K * (S + Φ))) := by
        gcongr
        exact pow_le_one₀ hτ hτ1
    _ ≤ S + 1 * (2 * Φ + 3 * κ * (K * (S + Φ)) + 2 * κ * S) + 1 * ((d + 1) * κ * (K * (S + Φ))) +
          (Φ + 2 * S + 2 * κ * Φ) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- **The `C^{2,α}` estimate from the estimate at every point** of `B_R(x₀) ∩ W`, for functions
whose second derivatives are bounded by `C₂ (S + Φ)` in `B̄_{5R/8}(x₀) ∩ W`. -/
theorem HasHessianEstimate.exists_holder_estimate (d : ℕ) {α κ σ₀ C₁ C₂ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hσ₀ : 0 < σ₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Set (𝔼 d)) (x₀ : 𝔼 d) (R Φ S : ℝ) (u : (𝔼 d) → ℝ), Convex ℝ W →
      (∀ ρ, HasInteriorBalls (1 / 2) ρ W W) → IsOpen W → 0 < R → 0 ≤ S → 0 ≤ Φ →
      ContDiffOn ℝ 2 u (ball x₀ R ∩ W) →
      (∀ z ∈ ball x₀ R ∩ W, ∀ δ, 0 < δ → δ ≤ R → closedBall z δ ⊆ ball x₀ R →
        HasHessianEstimate W α κ Φ S σ₀ C₁ δ u z) →
      (∀ x ∈ ball x₀ R ∩ W, |u x| ≤ S) →
      (∀ x ∈ closedBall x₀ (5 / 8 * R) ∩ W,
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂ * (S + Φ)) →
      (∀ x ∈ ball x₀ (R / 2) ∩ W, R * ‖fderiv ℝ u x‖ ≤ C * (S + Φ)) ∧
      (∀ x ∈ ball x₀ (R / 2) ∩ W, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ)) ∧
      ∀ x ∈ ball x₀ (R / 2) ∩ W, ∀ y ∈ ball x₀ (R / 2) ∩ W,
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (S + Φ) * (‖x - y‖ / R) ^ α := by
  obtain ⟨C₃, hC₃, hhold⟩ := exists_hessian_holder_of_approx_within d one_le_two hα one_half_pos
    one_half_lt_one.le
  set C₄ := 128 + C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₅ := 1 + (2 + 3 * κ * C₄ + 2 * κ) + (d + 1) * κ * C₄
  set C₆ := (1 / (σ₀ / 16)) ^ 2 * (C₃ * (C₁ * C₅ * σ₀ ^ (2 + α))) * (1 / (σ₀ / 16)) ^ α +
    2 * C₄ * (2 / (σ₀ / 16)) ^ α with hC₆
  have hC₆0 : 0 < C₆ := by positivity
  refine ⟨C₄ + C₆, by positivity, fun W x₀ R Φ S u hW hW' hWo hR hS hΦ hu hloc h0 hH ↦ ?_⟩
  have hopen : IsOpen (ball x₀ R ∩ W) := isOpen_ball.inter hWo
  set N := S + Φ
  have hN0 : 0 ≤ N := by positivity
  have hC₂N : 0 ≤ C₂ * N := by positivity
  have hball {z : 𝔼 d} {r s : ℝ} (hz : z ∈ closedBall x₀ r) (h : r + 1 / 16 * R ≤ s) :
      closedBall z (1 / 16 * R) ⊆ closedBall x₀ s :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hz])
  have hG : ∀ x ∈ closedBall x₀ (9 / 16 * R) ∩ W, R * ‖fderiv ℝ u x‖ ≤ C₄ * N ∧
      R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₄ * N := fun x hx ↦ by
    have h1 : closedBall x (1 / 16 * R) ∩ W ⊆ closedBall x₀ (5 / 8 * R) ∩ W :=
      inter_subset_inter_left _ (hball hx.1 (by linarith))
    have h2 := h1.trans (inter_subset_inter_left W
      (closedBall_subset_ball (by linarith : 5 / 8 * R < R)))
    have hd := fun w (hw : w ∈ closedBall x (1 / 16 * R) ∩ W) ↦
      differentiableAt_and_fderiv_of_contDiffOn hu hopen (h2 hw)
    have h3 := mul_norm_fderiv_le_within hW hW' (by norm_num) hR hx.2 (fun w hw ↦ (hd w hw).1)
      (fun w hw ↦ (hd w hw).2) (fun w hw ↦ h0 w (h2 hw)) fun w hw ↦ hH w (h1 hw)
    have h4 := hH x (h1 ⟨mem_closedBall_self (by positivity), hx.2⟩)
    rw [hC₄, add_mul]
    constructor <;> linarith
  have hhalf : ball x₀ (R / 2) ∩ W ⊆ closedBall x₀ (9 / 16 * R) ∩ W := inter_subset_inter_left _
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  -- the approximation by the Taylor polynomials
  have happ : ∀ z ∈ ball x₀ (R / 2) ∩ W, ∀ r, 0 < r → r ≤ σ₀ / 16 * R →
      eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
        (((euclidean d).avgMeasure z r).restrict W) ≤ ENNReal.ofReal
          (C₁ * C₅ * σ₀ ^ (2 + α) * N * (r / (σ₀ / 16 * R)) ^ (2 + α)) := fun z hz r hr hrρ ↦ by
    have hV : closedBall z (1 * (1 / 16 * R)) ∩ W ⊆ closedBall x₀ (9 / 16 * R) ∩ W :=
      inter_subset_inter_left _ (by
        rw [one_mul]
        exact hball (ball_subset_closedBall hz.1) (by linarith))
    refine ((hloc z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩ (1 / 16 * R) (by positivity)
      (by linarith) ((hball (ball_subset_closedBall hz.1) le_rfl).trans
        (closedBall_subset_ball (by linarith))) 1 (C₄ * N) (C₄ * N) one_pos le_rfl
      (fun x hx ↦ le_trans (by gcongr; linarith) (hG x (hV hx)).1)
      fun x hx ↦ le_trans (by gcongr; linarith) (hG x (hV hx)).2).2 r hr
        (hrρ.trans_eq (by ring))).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (r / (1 * (1 / 16 * R))) ^ (2 + α) =
        σ₀ ^ (2 + α) * (r / (σ₀ / 16 * R)) ^ (2 + α) := by
      rw [← Real.mul_rpow hσ₀.le (by positivity)]
      congr 1
      field_simp
    rw [h2]
    calc _ ≤ C₁ * (C₅ * N) * (σ₀ ^ (2 + α) * (r / (σ₀ / 16 * R)) ^ (2 + α)) := by
          gcongr
          exact frozen_size_le hS hΦ hκ hC₄0.le zero_le_one le_rfl hα.le
      _ = _ := by ring
  have hle : C₄ * N ≤ (C₄ + C₆) * N := by
    gcongr
    exact le_add_of_nonneg_right hC₆0.le
  refine ⟨fun x hx ↦ (hG x (hhalf hx)).1.trans hle, fun x hx ↦ (hG x (hhalf hx)).2.trans hle,
    fun x hx y hy ↦ (hhold W (ball x₀ (R / 2) ∩ W) u (σ₀ / 16) R (C₁ * C₅ * σ₀ ^ (2 + α) * N)
      (C₄ * N) (by positivity) hR (by positivity) (by positivity)
      (fun z hz ↦ hW' _ z hz.2) (fun z hz ↦ hu.contDiffAt (hopen.mem_nhds
        ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩)) happ (fun z hz ↦ (hG z (hhalf hz)).2) x hx y
          hy).trans ?_⟩
  gcongr
  have : 0 ≤ C₄ * N := by positivity
  rw [hC₆]
  linarith

/-- The estimate at every point of `B_R(x₀)` and at every scale, for solutions with Hölder
continuous coefficients. -/
theorem exists_hasHessianEstimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), 0 ≤ Φ → IsSchauderCoeff (ball x₀ R) α lam Lam κ R A b c →
      IsClassicalSolution (ball x₀ R) A b c f u → IsSchauderData (ball x₀ R) α Φ R f →
      (∀ x ∈ ball x₀ R, |u x| ≤ S) → ∀ z, ∀ δ, 0 < δ → δ ≤ R → closedBall z δ ⊆ ball x₀ R →
        HasHessianEstimate univ α κ Φ S 1 C δ u z := by
  obtain ⟨C, hC, h⟩ := exists_local_hessian_estimate d hα hα1 hlam Lam
  refine ⟨C, hC, fun x₀ R Φ S A b c f u hΦ hco hu hf h0 z δ hδ hδR hsub σ P₁ P₂ hσ hσ1 ↦ ?_⟩
  have hV : closedBall z (σ * δ) ⊆ ball x₀ R :=
    (closedBall_subset_closedBall (mul_le_of_le_one_left hδ.le hσ1)).trans hsub
  have hR : 0 < R := hδ.trans_le hδR
  simp only [inter_univ, Measure.restrict_univ, one_mul]
  exact h _ z δ σ κ Φ S P₁ P₂ A b c f u isOpen_ball hV hδ hσ hσ1 hκ (hco.mono hα.le hκ hV hδ hδR)
    hu.contDiffOn (fun x hx ↦ hu.equation x (hV hx)) (hf.mono hα.le hV hδ hδR)
    fun x hx ↦ h0 x (hV hx)

/-- **Interior bound of the second derivatives.** With `N = sup |u| + Φ`, where `Φ` is the size of
`f`, the second derivatives satisfy `R² |D²u| ≤ C N` in `B_{5R/8}(x₀)`. The terms with `|D²u|` are
absorbed with the weight `(3R/4 − |x − x₀|)²`. -/
theorem exists_hessian_bound (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), 0 < R → IsSchauderCoeff (ball x₀ R) α lam Lam κ R A b c →
      IsClassicalSolution (ball x₀ R) A b c f u → IsSchauderData (ball x₀ R) α Φ R f →
      (∀ x ∈ ball x₀ R, |u x| ≤ S) →
      ∀ x ∈ closedBall x₀ (5 / 8 * R), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_hasHessianEstimate d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_bound (d : ℕ) (σ₀ := 1) hα hκ hC₁
  refine ⟨64 * C, by positivity, fun x₀ R Φ S A b c f u hR hco hu hf h0 x hx ↦ ?_⟩
  have hΦ := hf.nonneg (mem_ball_self hR)
  have hs : closedBall x₀ (3 / 4 * R) ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
  have hs' := ball_subset_closedBall.trans hs
  obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ (3 / 4 * R)).exists_bound_of_continuousOn
    ((continuousOn_norm_fderiv_fderiv isOpen_ball hu.contDiffOn).mono hs)
  have h1 := h univ x₀ (3 / 4 * R) Φ S K u
  simp only [inter_univ] at h1
  have h2 := h1 convex_univ hasInteriorBalls_half_univ isOpen_univ hΦ (hu.contDiffOn.mono hs')
    (fun z _ δ hδ hδR hsub ↦ hloc x₀ R Φ S A b c f u hΦ hco hu hf h0 z δ hδ (by linarith)
      (hsub.trans hs')) (fun x hx ↦ h0 x (hs' hx))
    (fun x hx ↦ (le_abs_self _).trans (hK x (ball_subset_closedBall hx))) x
    (closedBall_subset_ball (by linarith) hx)
  have h3 : (R / 8) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ) :=
    le_trans (by gcongr; linarith [mem_closedBall.1 hx]) h2
  linarith

/-- **Interior `C^{2,α}` estimate.** Let `u ∈ C²` solve `tr(A D²u) + b·∇u + c u = f` in `B_R(x₀)`,
where the coefficients are elliptic and Hölder continuous with the exponent `α ∈ (0, 1)`. Suppose
that `|u| ≤ S`, `R² |f| ≤ Φ` and `R² |f(x) − f(y)| ≤ Φ (|x − y|/R)^α`. Then in `B_{R/2}(x₀)`

`R |∇u| ≤ C (S + Φ)`, `R² |D²u| ≤ C (S + Φ)`, `R² |D²u(x) − D²u(y)| ≤ C (S + Φ) (|x − y|/R)^α`.

The constant depends only on `d`, `α`, the ellipticity constants and the bound `κ` of the
coefficients. No Hölder bound of `D²u` is assumed. -/
theorem exists_hessian_holder_estimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), 0 < R → IsSchauderCoeff (ball x₀ R) α lam Lam κ R A b c →
      IsClassicalSolution (ball x₀ R) A b c f u → IsSchauderData (ball x₀ R) α Φ R f →
      (∀ x ∈ ball x₀ R, |u x| ≤ S) →
      (∀ x ∈ ball x₀ (R / 2), R * ‖fderiv ℝ u x‖ ≤ C * (S + Φ)) ∧
      (∀ x ∈ ball x₀ (R / 2), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ)) ∧
      ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (S + Φ) * (‖x - y‖ / R) ^ α := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_hasHessianEstimate d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ :=
    HasHessianEstimate.exists_holder_estimate (d : ℕ) hα hκ one_pos hC₁ hC₂
  refine ⟨C, hC, fun x₀ R Φ S A b c f u hR hco hu hf h0 ↦ ?_⟩
  have hx₀ : x₀ ∈ ball x₀ R := mem_ball_self hR
  have hΦ := hf.nonneg hx₀
  have h1 := h univ x₀ R Φ S u
  simp only [inter_univ] at h1
  exact h1 convex_univ hasInteriorBalls_half_univ isOpen_univ hR ((abs_nonneg _).trans (h0 x₀ hx₀))
    hΦ hu.contDiffOn (fun z _ ↦ hloc x₀ R Φ S A b c f u hΦ hco hu hf h0 z) h0
    (hbd x₀ R Φ S A b c f u hR hco hu hf h0)

end EllipticRegularity
