import PDEResLib.EllipticRegularity.Elliptic.Schauder.PointwiseQuadratic
import PDEResLib.EllipticRegularity.Elliptic.Schauder.SecondOrder
import PDEResLib.EllipticRegularity.Kinetic.Schauder.AffineDecay

/-!
# The approximating polynomials are Taylor polynomials

A polynomial which approximates `f` at `z` of the order `2 + α` has the coefficients `f(z)`, `∇ᵥ
f(z)` and `∇ᵥ² f(z)`. The comparison of the affine functions at two points gives the Hölder
continuity of `∇ᵥ f` if `L f` is bounded.

## Main results

* `IsKineticC2On.eq_taylor_of_approx`, `eq_vFDeriv_of_approx`: the coefficients.
* `exists_vFDeriv_sub_le`: the variation of `∇ᵥ f` and of `f` for a bounded right side.
-/

open MeasureTheory Metric Set EllipticRegularity.Parabolic
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- Functions of the kinetic class are of class `C²` in the velocity. -/
theorem IsKineticC2On.contDiffOn_slice {f : Phase d → ℝ} {U : Set (Phase d)}
    (hf : IsKineticC2On f U) (hU : IsOpen U) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ 2 (fun w ↦ f (t, x, w)) ((fun w ↦ (t, x, w)) ⁻¹' U) := by
  have hc : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ((t, x, w) : Phase d) := by fun_prop
  have hV := hU.preimage hc
  have hm := mapsTo_preimage (fun w : EuclideanSpace ℝ (Fin d) ↦ ((t, x, w) : Phase d)) U
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hV).2 ⟨fun w hw ↦
    (hf.differentiableAt_v _ hw).differentiableWithinAt, by simp, ?_⟩
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hV).2 ⟨fun w hw ↦
    (hf.differentiableAt_vFDeriv _ hw).differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.2 (hf.continuousOn_vFDeriv_two.comp hc.continuousOn hm)

/-- The second differential in the velocity is symmetric. -/
theorem IsKineticC2On.vFDeriv_symm {f : Phase d → ℝ} {U : Set (Phase d)} (hf : IsKineticC2On f U)
    (hU : IsOpen U) {z : Phase d} (hz : z ∈ U) (v w : EuclideanSpace ℝ (Fin d)) :
    vFDeriv (vFDeriv f) z v w = vFDeriv (vFDeriv f) z w v :=
  (((hf.contDiffOn_slice hU z.1 z.2.1).contDiffAt ((hU.preimage (by fun_prop)).mem_nhds
    hz)).isSymmSndFDerivAt (by simp)) v w

/-- An approximating polynomial has the value `f(z)` at the center. -/
private theorem eq_of_kinPoly_approx {f : Phase d → ℝ} {β : ℝ} (hβ : 0 < β) {z : Phase d}
    {ρ M c a : ℝ} {l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hρ : 0 < ρ)
    (h : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r, |f y - kinPoly z c l B a y| ≤ M * (r / ρ) ^ β) :
    c = f z := by
  refine (sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto
    (PDEResLib.tendsto_const_mul_rpow_nhdsGT_zero hβ (M * ρ ^ (-β))) ?_))).symm
  filter_upwards [Ioc_mem_nhdsGT hρ] with r ⟨hr, hrρ⟩
  refine (le_of_eq ?_).trans ((h r hr hrρ z (self_mem_cyl z hr)).trans_eq ?_)
  · simp [kinPoly, parabPoly, quadPoly]
  · rw [Real.div_rpow hr.le hρ.le, Real.rpow_neg hρ.le]
    ring

/-- **Uniqueness of the approximating polynomial.** If a polynomial of kinetic degree two
approximates `f` on the cylinders `Q_r(z)` with an error `O(r^{2+α})`, then its coefficients are
`f(z)`, `∇ᵥ f(z)` and `∇ᵥ² f(z)`. -/
theorem IsKineticC2On.eq_taylor_of_approx {f : Phase d → ℝ} {U : Set (Phase d)}
    (hf : IsKineticC2On f U) {α : ℝ} (hα : 0 < α) (hU : IsOpen U) {z : Phase d} {ρ M c a : ℝ}
    {l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hsub : cyl z ρ ⊆ U) (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
      |f y - kinPoly z c l B a y| ≤ M * (r / ρ) ^ (2 + α)) :
    c = f z ∧ l = vFDeriv f z ∧ B = vFDeriv (vFDeriv f) z := by
  have hc : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ((z.1, z.2.1, w) : Phase d) := by fun_prop
  have hmem : ∀ r, 0 < r → ∀ w ∈ ball z.2.2 r, (z.1, z.2.1, w) ∈ cyl z r := fun r hr w hw ↦
    mem_cyl.2 ⟨sub_lt_self _ (by positivity), le_rfl, by simpa using pow_pos hr 3,
      mem_ball_iff_norm.1 hw⟩
  have h1 : ∀ r, 0 < r → r ≤ ρ → ∀ w ∈ ball z.2.2 r,
      |f (z.1, z.2.1, w) - quadPoly z.2.2 c l B w| ≤ M * (r / ρ) ^ (2 + α) := fun r hr hrρ w hw ↦ by
    simpa [kinPoly, parabPoly] using h r hr hrρ _ (hmem r hr w hw)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨?_, ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
    · exact eq_of_kinPoly_approx (by linarith) hρ h
    · rw [Subsingleton.elim v 0, map_zero, map_zero]
    · rw [Subsingleton.elim v 0, map_zero, map_zero]
  · lift d to ℕ+ using hd
    exact quadPoly_eq_taylor_of_approx (s := ⊤) le_top hα (hU.preimage hc)
      (hf.contDiffOn_slice hU z.1 z.2.1) (hsub (self_mem_cyl z hρ)) hρ hM hB fun r hr hrρ ↦
        CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) hr
          ((((hf.contDiffOn_slice hU z.1 z.2.1).continuousOn.mono fun w hw ↦
            hsub ((kinetic _).cyl_mono z hrρ (hmem r hr w hw))).sub
              continuous_quadPoly.continuousOn).aestronglyMeasurable measurableSet_ball)
          (ae_restrict_of_forall_mem measurableSet_ball (h1 r hr hrρ))

/-- **Uniqueness of the approximating affine function.** If an affine function of the velocity
approximates `f` on the cylinders `Q_r(z)` with an error `O(r^{1+α})`, then its coefficients are
`f(z)` and `∇ᵥ f(z)`. -/
theorem eq_vFDeriv_of_approx {f : Phase d → ℝ} {α : ℝ} (hα : 0 < α) {z : Phase d} {ρ M c : ℝ}
    {l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hρ : 0 < ρ)
    (h : ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
      |f y - kinPoly z c l 0 0 y| ≤ M * (r / ρ) ^ (1 + α)) :
    c = f z ∧ l = vFDeriv f z := by
  have h1 : ∀ r, 0 < r → r ≤ ρ → ∀ w ∈ ball z.2.2 r,
      |f (z.1, z.2.1, w) - c - l (w - z.2.2)| ≤ M * (r / ρ) ^ (1 + α) := fun r hr hrρ w hw ↦ by
    simpa [kinPoly, parabPoly, quadPoly, sub_sub] using h r hr hrρ (z.1, z.2.1, w)
      (mem_cyl.2 ⟨sub_lt_self _ (by positivity), le_rfl, by simpa using pow_pos hr 3,
        mem_ball_iff_norm.1 hw⟩)
  have hc := eq_of_kinPoly_approx (by linarith) hρ h
  subst hc
  refine ⟨rfl, (HasFDerivAt.fderiv (hasFDerivAt_of_norm_sub_le_rpow (K := M * (2 / ρ) ^ (1 + α)) hα
    ?_)).symm⟩
  filter_upwards [ball_mem_nhds z.2.2 (half_pos hρ)] with w hw
  rcases eq_or_ne w z.2.2 with rfl | hne
  · simp [Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  have h2 : 0 < ‖w - z.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine (h1 (2 * ‖w - z.2.2‖) (by positivity) (by linarith [mem_ball_iff_norm.1 hw]) w
    (mem_ball_iff_norm.2 (by linarith))).trans_eq ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) h2.le, div_mul_eq_mul_div]

/-- **The gradient for a bounded right side.** Let `f` be a function of the kinetic class with
`|f| ≤ X` and `|L f| ≤ N` on `Q_{2ρ}(z)`. Then `∇ᵥ f` is Hölder continuous at `z` with any exponent
`α < 1`, and the variation of `f` is bounded by the gradient at `z`. -/
theorem exists_vFDeriv_sub_le (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (U : Set (Phase d)) (z : Phase d) (ρ N X : ℝ) (f : Phase d → ℝ),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → IsOpen U → IsKineticC2On f U →
      cyl z (2 * ρ) ⊆ U → 0 < ρ → 0 < N → (∀ y ∈ cyl z (2 * ρ), |kolmogorovOp A f y| ≤ N) →
      (∀ y ∈ cyl z (2 * ρ), |f y| ≤ X) → ∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cyl z r,
        ρ * ‖vFDeriv f y - vFDeriv f z‖ ≤ C * (X + ρ ^ 2 * N) * (r / ρ) ^ α ∧
        |f y - f z| ≤ (ρ * ‖vFDeriv f z‖ + C * (X + ρ ^ 2 * N)) * (r / ρ) ^ α := by
  obtain ⟨C, hC, happ⟩ := exists_kinetic_affine_approximation d hα hα1 hlam Lam
  obtain ⟨K, hK, hcoeff⟩ := exists_kinPoly_coeff_sub_le d
  refine ⟨max (K * (4 * C + C)) (4 * C), by positivity,
    fun A U z ρ N X f hlow hup hU hf hsub hρ hN hε hX r hr hrρ y hy ↦ ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX z (self_mem_cyl z (by positivity)))
  have h0 : 0 < r / ρ := by positivity
  have hyρ : cyl y ρ ⊆ cyl z (2 * ρ) := cyl_subset_cyl_two_mul ((kinetic d).cyl_mono z hrρ hy)
  obtain ⟨c, l, h1⟩ := happ A U z (2 * ρ) N X f hlow hup hU hf hsub (by positivity) hN hε hX
  obtain ⟨rfl, rfl⟩ := eq_vFDeriv_of_approx hα (by positivity) h1
  obtain ⟨c, l, h2⟩ := happ A U y ρ N X f hlow hup hU hf (hyρ.trans hsub) hρ hN
    (fun w hw ↦ hε w (hyρ hw)) fun w hw ↦ hX w (hyρ hw)
  obtain ⟨rfl, rfl⟩ := eq_vFDeriv_of_approx hα hρ h2
  have hpow : (r / ρ) ^ (1 + α) = r / ρ * (r / ρ) ^ α := by
    rw [Real.rpow_add h0, Real.rpow_one]
  have h3 : ∀ w ∈ cyl z (2 * r), |f w - kinPoly z (f z) (vFDeriv f z) 0 0 w| ≤
      4 * C * (X + ρ ^ 2 * N) * (r / ρ) ^ (1 + α) := fun w hw ↦ by
    have h4 := h1 (2 * r) (by positivity) (by linarith) w hw
    rw [mul_div_mul_left _ _ two_ne_zero] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [mul_nonneg hC.le hX0]
  have hT : 0 ≤ X + ρ ^ 2 * N := by positivity
  have hr1 : r / ρ ≤ 1 := (div_le_one hρ).2 hrρ
  constructor
  · have h4 := (hcoeff z y r _ _ _ _ _ _ f _ _ 0 0 hy (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h3
      (h2 r hr hrρ)).1
    rw [zero_apply, add_zero, norm_sub_rev, hpow] at h4
    refine le_trans (le_of_mul_le_mul_left ?_ h0) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hT) (by positivity))
    rw [← mul_assoc, div_mul_cancel₀ _ hρ.ne']
    exact h4.trans_eq (by ring)
  · have h4 := h3 y ((kinetic d).cyl_mono z (by linarith) hy)
    have h5 : |kinPoly z (f z) (vFDeriv f z) 0 0 y - f z| ≤ ‖vFDeriv f z‖ * r := by
      simpa [kinPoly, parabPoly, quadPoly] using
        (vFDeriv f z).le_of_opNorm_le_of_le le_rfl (mem_cyl.1 hy).2.2.2.le
    have h6 : r / ρ ≤ (r / ρ) ^ α := Real.self_le_rpow_of_le_one h0.le hr1 hα1.le
    refine (abs_sub_le _ _ _).trans ((add_comm _ _).trans_le ((add_le_add h5 h4).trans ?_))
    rw [add_mul]
    refine add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hT) ?_
      (by positivity) (by positivity))
    · calc ‖vFDeriv f z‖ * r = ρ * ‖vFDeriv f z‖ * (r / ρ) := by field_simp
        _ ≤ _ := by gcongr
    · rw [hpow]
      exact mul_le_of_le_one_left (by positivity) hr1

end EllipticRegularity.Kinetic
