import PDEResLib.EllipticRegularity.Kinetic.Regularity.Holder
import PDEResLib.EllipticRegularity.Kinetic.Schauder.DivergenceSource
import PDEResLib.EllipticRegularity.Kinetic.Schauder.InteriorEstimate
import PDEResLib.EllipticRegularity.Kinetic.Schauder.TwoSidedCylinders

/-!
# Approximation of smooth solutions by affine functions of the velocity

Smooth solutions of the Kolmogorov equation `L h = 0` with constant coefficients are approximated by
affine functions of the velocity on the two-sided cylinders `Q_θ`, with an error of the order `θ²`
times the size of `h`. The variation in the time and the position has this order because these
variables scale with the powers `2` and `3`.

## Main results

* `kolmogorovOp_eq_transport_sub_vDiv`: the operator in divergence form.
* `exists_abs_le_of_isKolmogorov`: smooth solutions are bounded by their norm in `L²`.
* `exists_affine_approx_of_isKolmogorov`: the approximation by affine functions.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- **The Kolmogorov operator in divergence form**, for smooth functions. -/
theorem kolmogorovOp_eq_transport_sub_vDiv {w : Phase d → ℝ} (hw : ContDiff ℝ ∞ w) (z : Phase d) :
    kolmogorovOp A w z = transport w z - vDiv (fun z ↦ A (vGrad w z)) z := by
  have hw2 : ContDiffAt ℝ 2 w z := (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hG : DifferentiableAt ℝ (vGrad w) z := (contDiff_vGrad hw).differentiable (by simp) z
  have hT (a : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (vGrad w) z (0, 0, a) = dualVector _ (vFDeriv (vFDeriv w) z a) := by
    refine ext_inner_right ℝ fun b ↦ ?_
    have h1 := fderiv_inner_apply ℝ hG (differentiableAt_const b) (0, 0, a)
    simp only [fderiv_fun_const, zero_apply, inner_zero_right, zero_add] at h1
    simp only [inner_vGrad, fderiv_fderiv_apply hw2] at h1
    rw [dualVector_apply, InnerProductSpace.toDual_symm_apply, vFDeriv_vFDeriv_apply hw2, h1]
  rw [kolmogorovOp, flowDeriv_eq_fderiv (hw2.differentiableAt two_ne_zero), transport,
    ← sum_inner_dualVector_eq_hessianTrace A fun a b ↦ by
      rw [vFDeriv_vFDeriv_apply hw2, vFDeriv_vFDeriv_apply hw2]
      exact hw2.isSymmSndFDerivAt (by simp) _ _, vDiv_eq_sum_inner (stdOrthonormalBasis ℝ _),
    show fderiv ℝ (fun z ↦ A (vGrad w z)) z = _ from (A.hasFDerivAt.comp z hG.hasFDerivAt).fderiv]
  simp [hT]

/-- **Smooth solutions are bounded by their `L²` norm.** -/
theorem exists_abs_le_of_isKolmogorov (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ}
    (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → ∀ h : Phase d → ℝ, ContDiff ℝ ∞ h →
      (∀ z ∈ ball 0 R, kolmogorovOp A h z = 0) → ∀ z ∈ ball 0 (R / 2),
        |h z| ≤ C * (eLpNorm h 2 (volume.restrict (ball 0 R))).toReal := by
  rcases lt_or_ge Lam 0 with hL | hL
  · exact ⟨1, one_pos, fun A _ hA ↦ absurd ((norm_nonneg A).trans hA) hL.not_ge⟩
  obtain ⟨C, hC, hb⟩ := exists_ae_abs_le d hlam hL hR
  refine ⟨C, hC, fun A hlow hup h hh h0 ↦ ?_⟩
  have key {h : Phase d → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : ∀ z ∈ ball 0 R, kolmogorovOp A h z = 0) :
      IsEllipticSub (ball 0 R) lam Lam h (vGrad h) (fun z ↦ A (vGrad h z)) fun _ ↦ 0 := by
    have hG := contDiff_vGrad hh
    refine (isKineticSub_of_contDiff hh (A.contDiff.comp hG) contDiff_const (G := fun _ ↦ 0)
      fun z hz ↦ ?_).isEllipticSub ⟨.of_forall fun z ↦ hlow _, .of_forall fun z ↦
        A.le_of_opNorm_le hup _⟩ (fun _ _ _ ↦ integrableOn_zero) (.of_forall fun z ↦ by positivity)
    have h1 := h0 z hz
    rw [kolmogorovOp_eq_transport_sub_vDiv hh, sub_eq_zero] at h1
    exact h1.le.trans_eq (add_zero _).symm
  have hn : vGrad (-h) = -vGrad h := funext fun z ↦ by simp [vGrad, fderiv_neg]
  have h1 := key (h := -h) hh.neg fun z hz ↦ by
    simpa [kolmogorovOp, flowDeriv, vFDeriv, hessianTrace, deriv.fun_neg,
      fderiv_fun_neg, neg_add_eq_zero, sub_eq_zero] using h0 z hz
  rw [hn, show (fun z ↦ A ((-vGrad h) z)) = -fun z ↦ A (vGrad h z) from
    funext fun z ↦ map_neg A _] at h1
  have h2 := hb h _ _ 0 le_rfl (key hh h0) h1 ((PDEResLib.memLp_restrict_of_continuousOn
    (isCompact_closedBall 0 R) hh.continuous.continuousOn).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl))
  rw [add_zero] at h2
  have h3 := Measure.eqOn_open_of_ae_eq (h2.mono fun z ↦ max_eq_right) isOpen_ball
    (hh.continuous.abs.max continuous_const).continuousOn continuousOn_const
  exact fun z hz ↦ max_eq_right_iff.1 (h3 hz)

/-- The full differential of a solution in a ball of phase space. -/
theorem exists_norm_fderiv_le_ball (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ}
    (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ 1 ∧ 0 < C ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (h : Phase d → ℝ) (N : ℝ), IsKolmogorov A h (ball 0 R) → (∀ y ∈ ball 0 R, |h y| ≤ N) →
      ∀ y ∈ ball 0 r, ‖fderiv ℝ h y‖ ≤ C * N := by
  obtain ⟨ρ, hρ, hρR, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 4 * ρ ≤ R ∧ ρ ≤ 1 := ⟨min (R / 4) 1, by positivity,
    by linarith [min_le_left (R / 4) 1], min_le_right _ _⟩
  obtain ⟨C, hC, h1⟩ := exists_norm_fderiv_le d hlam Lam hρ hρ1
  have hρ4 : ρ / 4 ≤ 1 := by linarith
  have h3 := pow_le_pow_of_le_one (by positivity) hρ4 (show 2 ≤ 3 by norm_num)
  have h2 := pow_le_of_le_one (by positivity) hρ4 two_ne_zero
  set r := (ρ / 4) ^ 3 / 2 with hr
  have hr0 : 0 < r := by positivity
  let e : Phase d := (r, 0, 0)
  refine ⟨r, C, hr0, by linarith, by linarith, hC, fun A hlow hup h N hh hN y hy ↦ ?_⟩
  have hT : (kinetic d).map e 1 = fun q ↦ e + q := funext fun q ↦ by
    simp [kinetic, e, Prod.ext_iff]
  have hsub : cyl 0 ρ ⊆ (kinetic d).map e 1 ⁻¹' ball 0 R := fun q hq ↦ by
    have k1 := mem_closedBall_zero_iff.1 (cyl_subset_closedBall (by simp) hρ1 hq).1
    have k2 : ‖e‖ = r := by simp [e, Prod.norm_def, abs_of_pos hr0, hr0.le]
    rw [hT, mem_preimage, mem_ball_zero_iff]
    linarith [norm_add_le e q]
  rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff, Real.norm_eq_abs,
    abs_lt] at hy
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hy
  have h4 := h1 A hlow hup _ _ N (isOpen_ball.preimage (contDiff_kinetic_map e 1).continuous)
    (hh.comp_map e 1) hsub (fun q hq ↦ hN _ (hsub hq)) (y - e) (mem_cyl.2 ?_)
  · rwa [hT, Function.comp_def, fderiv_comp_add_left, add_sub_cancel] at h4
  · simp only [e, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The two-sided cylinder around the origin with the radius `θ ≤ 1` lies in the ball with the same
radius. -/
theorem cylTwo_zero_subset_ball {θ : ℝ} (hθ1 : θ ≤ 1) : cylTwo (0 : Phase d) θ ⊆ ball 0 θ :=
  fun q ⟨h1, h2, h3⟩ ↦ by
    have hθ := ((norm_nonneg _).trans_lt h3).le
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at h1 h2 h3
    exact mem_ball_zero_iff.2 (max_lt (h1.trans_le (pow_le_of_le_one hθ hθ1 two_ne_zero))
      (max_lt (h2.trans_le (pow_le_of_le_one hθ hθ1 three_ne_zero)) h3))

/-- **Solutions are approximated by affine functions of the velocity** on two-sided cylinders, with
an error of the order `θ²`. -/
theorem exists_affine_approx_of_isKolmogorov (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ}
    (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (h : Phase d → ℝ) (N : ℝ), IsKolmogorov A h (ball 0 R) → (∀ y ∈ ball 0 R, |h y| ≤ N) →
      ∃ l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, ∀ θ ≤ r, ∀ y ∈ cylTwo 0 θ,
        |h y - (h 0 + l y.2.2)| ≤ C * N * θ ^ 2 := by
  obtain ⟨r₁, C₁, hr₁, hrR, hr₁1, hC₁, h1⟩ := exists_norm_fderiv_le_ball d hlam Lam hR
  obtain ⟨r, C₂, hr, hrr, hr1, hC₂, h2⟩ := exists_norm_fderiv_le_ball d hlam Lam hr₁
  refine ⟨r, C₁ + C₂ * C₁, hr, hr1, by positivity, fun A hlow hup h N hh hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 (mem_ball_self hR))
  have hD := h1 A hlow hup h N hh hN
  have hd {y : Phase d} (hy : y ∈ ball 0 r₁) : DifferentiableAt ℝ h y :=
    (hh.contDiffAt isOpen_ball (ball_subset_ball hrR hy) 1).differentiableAt one_ne_zero
  refine ⟨(fderiv ℝ h 0).comp (.comp (.inr ℝ ℝ _) (.inr ℝ _ _)), fun θ hθ y hy ↦ ?_⟩
  have hθ1 := hθ.trans hr1
  have hyb := cylTwo_zero_subset_ball hθ1 hy
  obtain ⟨hy1, hy2, hy3⟩ := hy
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at hy1 hy2 hy3
  have hθ0 : 0 < θ := (norm_nonneg _).trans_lt hy3
  let p : Phase d := (0, 0, y.2.2)
  have hp : ‖p‖ < θ := by simpa [p, Prod.norm_def, hθ0] using hy3
  have hsub := ball_subset_ball (x := (0 : Phase d)) (hθ.trans hrr)
  -- the variation in time and space
  have e1 : |h y - h p| ≤ C₁ * N * θ ^ 2 := by
    refine ((convex_ball 0 θ).norm_image_sub_le_of_norm_fderiv_le (fun q hq ↦ hd (hsub hq))
      (fun q hq ↦ hD q (hsub hq)) (mem_ball_zero_iff.2 hp) hyb).trans ?_
    gcongr
    have h3 : ‖y.2.1‖ ≤ θ ^ 2 := hy2.le.trans (pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num))
    exact norm_phase_le_iff.2 ⟨by simpa [p] using hy1.le, by simpa [p] using h3,
      by simpa [p] using sq_nonneg θ⟩
  -- the variation in the velocity
  have hk0 := hh.galileanDeriv isOpen_ball 0 y.2.2
  have hk : IsKolmogorov A _ (ball 0 r₁) := ⟨hk0.contDiffOn.mono (ball_subset_ball hrR),
    fun z hz ↦ hk0.eq_zero z (ball_subset_ball hrR hz)⟩
  have hkN (w : Phase d) (hw : w ∈ ball 0 r₁) :
      |fderiv ℝ h w (0, (w.1 - 0) • y.2.2, y.2.2)| ≤ C₁ * N * θ := by
    refine ContinuousLinearMap.le_of_opNorm_le_of_le _ (hD w hw)
      (norm_phase_le_iff.2 ⟨by simpa using hθ0.le, ?_, hy3.le⟩)
    rw [norm_smul, sub_zero]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (((norm_fst_le w).trans (mem_ball_zero_iff.1 hw).le).trans hr₁1)).trans hy3.le
  have hsp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖s • p‖ < θ := by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg p) hs.2).trans_lt hp
  have e2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ ↦ h (s • p) - s * fderiv ℝ h 0 p)
    (f' := fun s ↦ fderiv ℝ h (s • p) p - fderiv ℝ h 0 p) (C := C₂ * (C₁ * N * θ) * θ)
    (fun s hs ↦ ((((hd (hsub (mem_ball_zero_iff.2 (hsp hs)))).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const p)).sub ((hasDerivAt_id s).mul_const _)).congr_deriv
        (by simp)).hasDerivWithinAt) fun s hs ↦ ?_
  · simp only [one_smul, zero_smul, one_mul, zero_mul, sub_zero] at e2
    refine (le_of_eq (congrArg _ ?_)).trans (((abs_add_le _ _).trans (add_le_add e1 e2)).trans_eq
      (by ring))
    change h y - (h 0 + fderiv ℝ h 0 p) = _
    ring
  · have h4 := (convex_ball (0 : Phase d) r).norm_image_sub_le_of_norm_fderiv_le
      (fun q hq ↦ (hk.contDiffAt isOpen_ball (ball_subset_ball hrr hq) 1).differentiableAt
        one_ne_zero) (h2 A hlow hup _ _ hk hkN) (mem_ball_self hr)
          (mem_ball_zero_iff.2 ((hsp (Ico_subset_Icc_self hs)).trans_le hθ))
    simp only [p, Prod.smul_fst, Prod.fst_zero, smul_zero, sub_zero, zero_smul] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (hsp (Ico_subset_Icc_self hs)).le (by positivity))

end EllipticRegularity.Kinetic
