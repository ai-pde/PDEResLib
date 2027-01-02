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
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (fderiv ℝ (vGrad w) z).toLinearMap ∘ₗ LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inr ℝ _ _
  have hT (a b : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (T a) b = vFDeriv (vFDeriv w) z a b := by
    have h1 : HasFDerivAt (fun z ↦ inner ℝ b (vGrad w z)) _ z :=
      (innerSL ℝ b).hasFDerivAt.comp z hG.hasFDerivAt
    have h2 : (fun z ↦ inner ℝ b (vGrad w z)) = fun z ↦ fderiv ℝ w z (0, 0, b) :=
      funext fun z ↦ by rw [real_inner_comm, inner_vGrad]
    have h3 := ((hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 0, b) : Phase d) z)
    rw [vFDeriv_vFDeriv_apply hw2, real_inner_comm]
    have h4 := congrArg (fun L : Phase d →L[ℝ] ℝ ↦ L (0, 0, a)) ((h2 ▸ h1).unique h3)
    refine h4.trans ?_
    change fderiv ℝ w z 0 + fderiv ℝ (fderiv ℝ w) z (0, 0, a) (0, 0, b) = _
    rw [map_zero, zero_add]
  rw [kolmogorovOp, flowDeriv_eq_fderiv (hw2.differentiableAt two_ne_zero), transport]
  congr 1
  have h1 : vDiv (fun z ↦ A (vGrad w z)) z = (A.toLinearMap * T).trace ℝ _ := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show fderiv ℝ (fun z ↦ A (vGrad w z)) z = _ from
      (A.hasFDerivAt.comp z hG.hasFDerivAt).fderiv]
    simp [T, EuclideanSpace.inner_single_left]
  rw [h1, LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℝ),
    hessianTrace_eq_sum (EuclideanSpace.basisFun _ ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, mul_apply_eq_comp, hT, vFDeriv_vFDeriv_apply hw2,
    vFDeriv_vFDeriv_apply hw2]
  exact hw2.isSymmSndFDerivAt (by simp) _ _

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
    refine ⟨(isKineticSub_of_contDiff hh (A.contDiff.comp hG) contDiff_const (G := fun _ ↦ 0)
      fun z hz ↦ ?_).mono_source (fun K _ hK ↦ ?_) (.of_forall fun z ↦ by positivity),
      .of_forall fun z ↦ hlow _, .of_forall fun z ↦ A.le_of_opNorm_le hup _⟩
    · have h1 := h0 z hz
      rw [kolmogorovOp_eq_transport_sub_vDiv hh] at h1
      exact (sub_eq_zero.1 h1).le.trans_eq (add_zero _).symm
    · exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact hK
  have hn : vGrad (-h) = -vGrad h := funext fun z ↦ by simp [vGrad, fderiv_neg]
  have h1 := key (h := -h) hh.neg fun z hz ↦ by
    have h2 : ContDiffAt ℝ 2 h z := (hh.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    rw [show -h = fun y ↦ h y + -2 * h y from funext fun y ↦ by rw [Pi.neg_apply]; ring,
      kolmogorovOp_add_const_mul _ h2 h2, h0 z hz]
    ring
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
  set ρ := min R 1 / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : 8 * ρ ≤ R := by linarith [min_le_left R 1]
  have hρ1 : 8 * ρ ≤ 1 := by linarith [min_le_right R 1]
  obtain ⟨C, hC, h1⟩ := exists_norm_fderiv_le d hlam Lam hρ0 (by linarith)
  refine ⟨ρ, 2 * C, hρ0, by linarith, by linarith, by positivity,
    fun A hlow hup h N hh hN y hy ↦ ?_⟩
  have hy' := (mem_ball_zero_iff.1 hy).le
  have hT := (contDiff_kinetic_map y 1).continuous
  have hsub : cyl 0 ρ ⊆ (kinetic d).map y 1 ⁻¹' ball 0 R := fun q hq ↦ by
    have h2 := dist_kinetic_map_le zero_le_one le_rfl y q
    have h3 := mem_closedBall_zero_iff.1 (cyl_subset_closedBall (by simp) (by linarith) hq).1
    have h4 : 1 * (1 + ‖y‖) * ‖q‖ ≤ 1 * (1 + 1) * (2 * ρ) := by gcongr; linarith
    rw [mem_preimage, mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' ((kinetic d).map y 1 q) y, dist_eq_norm
      ((kinetic d).map y 1 q) y]
  have h2 := h1 A hlow hup _ _ N (isOpen_ball.preimage hT) (hh.comp_map y 1) hsub
    (fun q hq ↦ hN _ (hsub hq)) 0 (self_mem_cyl 0 (by positivity))
  have hT0 : (kinetic d).map y 1 0 = y := by simp [kinetic]
  have hd : DifferentiableAt ℝ h ((kinetic d).map y 1 0) := hT0.symm ▸
    (hh.contDiffAt isOpen_ball (ball_subset_ball (by linarith) hy) 1).differentiableAt one_ne_zero
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg (fderiv ℝ
    (h ∘ (kinetic d).map y 1) 0)]) fun p ↦ ?_
  have h3 := fderiv_comp_map hd (p.1, p.2.1 - p.1 • y.2.2, p.2.2)
  have h4 : ‖(p.1, p.2.1 - p.1 • y.2.2, p.2.2)‖ ≤ 2 * ‖p‖ := by
    obtain ⟨k1, k2, k3⟩ := norm_phase_le_iff.1 (le_refl ‖p‖)
    have k4 : ‖p.1 • y.2.2‖ ≤ ‖p‖ * 1 := by
      rw [norm_smul]
      gcongr
      · exact k1
      · exact ((norm_snd_le y.2).trans (norm_snd_le y)).trans (by linarith)
    exact norm_phase_le_iff.2 ⟨by linarith [norm_nonneg p], (norm_sub_le _ _).trans
      (by linarith), by linarith [norm_nonneg p]⟩
  simp only [hT0, one_pow, one_mul, one_smul, sub_add_cancel] at h3
  rw [show p = (p.1, p.2.1, p.2.2) from rfl, ← h3]
  exact (ContinuousLinearMap.le_of_opNorm_le_of_le _ h2 h4).trans_eq (by ring)

/-- The differential in the velocity of a solution is Lipschitz continuous in the velocity. -/
private theorem exists_vFDeriv_sub_le_ball (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ}
    (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ 1 ∧ 0 < C ∧
      ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (h : Phase d → ℝ) (N : ℝ), IsKolmogorov A h (ball 0 R) → (∀ y ∈ ball 0 R, |h y| ≤ N) →
      ∀ v e : EuclideanSpace ℝ (Fin d), ‖v‖ < r →
        |fderiv ℝ h (0, 0, v) (0, 0, e) - fderiv ℝ h 0 (0, 0, e)| ≤ C * N * ‖e‖ * ‖v‖ := by
  obtain ⟨r₁, C₁, hr₁, hrR, hr₁1, hC₁, h1⟩ := exists_norm_fderiv_le_ball d hlam Lam hR
  obtain ⟨r, C₂, hr, hrr, hr1, hC₂, h2⟩ := exists_norm_fderiv_le_ball d hlam Lam hr₁
  refine ⟨r, C₂ * C₁, hr, hrr.trans hrR, hr1, by positivity, fun A hlow hup h N hh hN v e hv ↦ ?_⟩
  have hk0 := hh.galileanDeriv isOpen_ball 0 e
  have hk : IsKolmogorov A _ (ball 0 r₁) := ⟨hk0.contDiffOn.mono (ball_subset_ball hrR),
    fun z hz ↦ hk0.eq_zero z (ball_subset_ball hrR hz)⟩
  have hkN (w : Phase d) (hw : w ∈ ball 0 r₁) :
      |fderiv ℝ h w (0, (w.1 - 0) • e, e)| ≤ C₁ * N * ‖e‖ := by
    refine ContinuousLinearMap.le_of_opNorm_le_of_le _ (h1 A hlow hup h N hh hN w hw)
      (norm_phase_le_iff.2 ⟨by simp, ?_, le_rfl⟩)
    rw [norm_smul, sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg e)
      (((norm_fst_le w).trans (mem_ball_zero_iff.1 hw).le).trans hr₁1)
  have hv' : ((0, 0, v) : Phase d) ∈ ball 0 r := by simpa [Prod.norm_def, hr] using hv
  have h3 := (convex_ball (0 : Phase d) r).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq ↦ (hk.contDiffAt isOpen_ball (ball_subset_ball hrr hq) 1).differentiableAt
      one_ne_zero) (h2 A hlow hup _ _ hk hkN) (mem_ball_self hr) hv'
  simpa [Prod.norm_def, mul_assoc] using h3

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
  obtain ⟨r₂, C₂, hr₂, hr₂R, hr₂1, hC₂, h2⟩ := exists_vFDeriv_sub_le_ball d hlam Lam hR
  refine ⟨min r₁ r₂, C₁ + C₂, by positivity, (min_le_left _ _).trans hr₁1, by positivity,
    fun A hlow hup h N hh hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 (mem_ball_self hR))
  have hd {y : Phase d} (hy : y ∈ ball 0 r₁) : DifferentiableAt ℝ h y :=
    (hh.contDiffAt isOpen_ball (ball_subset_ball hrR hy) 1).differentiableAt one_ne_zero
  have hD := h1 A hlow hup h N hh hN
  refine ⟨(fderiv ℝ h 0).comp (.comp (.inr ℝ ℝ _) (.inr ℝ _ _)), fun θ hθ y hy ↦ ?_⟩
  have hθ0 : 0 < θ := (norm_nonneg _).trans_lt hy.2.2
  obtain ⟨hy1, hy2, hy3⟩ := hy
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at hy1 hy2 hy3
  have hθ1 := hθ.trans ((min_le_left _ _).trans hr₁1)
  have hv : ((0, 0, y.2.2) : Phase d) ∈ ball 0 θ := by simpa [Prod.norm_def, hθ0] using hy3
  have hsub := ball_subset_ball (x := (0 : Phase d)) (hθ.trans (min_le_left r₁ r₂))
  have hyb : y ∈ ball (0 : Phase d) θ := mem_ball_zero_iff.2 <| max_lt
    (hy1.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)) (max_lt
      (hy2.trans_le (pow_le_of_le_one hθ0.le hθ1 three_ne_zero)) hy3)
  -- the variation in time and space
  have e1 : |h y - h (0, 0, y.2.2)| ≤ C₁ * N * θ ^ 2 := by
    refine ((convex_ball 0 θ).norm_image_sub_le_of_norm_fderiv_le (fun q hq ↦ hd (hsub hq))
      (fun q hq ↦ hD q (hsub hq)) hv hyb).trans ?_
    gcongr
    have h3 : ‖y.2.1‖ ≤ θ ^ 2 := hy2.le.trans (pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num))
    exact norm_phase_le_iff.2 ⟨by simpa using hy1.le, by simpa using h3, by simpa using sq_nonneg θ⟩
  -- the variation in the velocity
  have e2 : |h (0, 0, y.2.2) - h 0 - fderiv ℝ h 0 (0, 0, y.2.2)| ≤ C₂ * N * θ ^ 2 := by
    let J : EuclideanSpace ℝ (Fin d) →L[ℝ] Phase d := .comp (.inr ℝ ℝ _) (.inr ℝ _ _)
    have h3 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := h ∘ J)
      (f' := fun v ↦ (fderiv ℝ h (J v)).comp J) (φ := (fderiv ℝ h 0).comp J)
      (C := C₂ * N * θ) (s := ball 0 θ) (fun v hv ↦ ((hd (hsub
        (by simpa [J, Prod.norm_def, hθ0] using hv))).hasFDerivAt.comp v
          J.hasFDerivAt).hasFDerivWithinAt) (fun v hv ↦ ?_)
      (convex_ball _ _) (mem_ball_self hθ0) (mem_ball_zero_iff.2 hy3)
    · rw [sub_zero] at h3
      refine h3.trans ((mul_le_mul_of_nonneg_left hy3.le (by positivity)).trans_eq (by ring))
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
      have hv := mem_ball_zero_iff.1 hv
      refine (h2 A hlow hup h N hh hN v e (hv.trans_le (hθ.trans (min_le_right _ _)))).trans ?_
      rw [mul_right_comm]
      gcongr
  have e3 := (abs_add_le _ _).trans (add_le_add e1 e2)
  refine (le_of_eq (congrArg _ ?_)).trans (e3.trans_eq (by ring))
  change h y - (h 0 + fderiv ℝ h 0 (0, 0, y.2.2)) = _
  ring

end EllipticRegularity.Kinetic
