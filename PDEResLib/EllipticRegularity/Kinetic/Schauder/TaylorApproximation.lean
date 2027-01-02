import PDEResLib.EllipticRegularity.Kinetic.Schauder.InteriorBounds
import PDEResLib.EllipticRegularity.Parabolic.Schauder.CaloricApproximation

/-!
# Approximation of solutions of the Kolmogorov equation by polynomials

A bounded solution of `L h = 0` on `Q_1(0)` differs on `Q_θ(0)` from a polynomial in `t` and `v` by
at most `C θ³`. The variable `x` has the kinetic degree three, and so it does not occur.

## Main results

* `exists_hessian_oscillation_le`: the oscillation of the second-order derivatives in `v`.
* `exists_parabPoly_approx_of_isKolmogorov`: the approximation.
-/

open Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {h : Phase d → ℝ}
  {U : Set (Phase d)}

/-- Cylinders around the origin are products. -/
theorem cyl_zero_eq (d : ℕ) (r : ℝ) :
    cyl (0 : Phase d) r = Ioc (-r ^ 2) 0 ×ˢ ball 0 (r ^ 3) ×ˢ ball 0 r := by
  ext y
  rw [mem_cyl]
  simp [and_assoc]

/-- **The oscillation of solutions** around the origin. -/
theorem exists_abs_sub_le_norm_sub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (N : ℝ), IsOpen U → IsKolmogorov A h U →
      cyl 0 R ⊆ U → (∀ y ∈ cyl 0 R, |h y| ≤ N) → ∀ y ∈ cyl 0 (R / 4), ∀ w ∈ cyl 0 (R / 4),
        |h y - h w| ≤ C * N * ‖y - w‖ := by
  obtain ⟨C, hC, h1⟩ := exists_norm_fderiv_le d hlam Lam hR hR1
  refine ⟨C, hC, fun A hlow hup U h N hU hh hsub hN y hy w hw ↦ ?_⟩
  refine (?_ : Convex ℝ (cyl (0 : Phase d) (R / 4))).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq ↦ ((hh.contDiffAt hU (hsub ?_) 1).differentiableAt one_ne_zero))
    (h1 A hlow hup U h N hU hh hsub hN) hw hy
  · rw [cyl_zero_eq]
    exact (convex_Ioc _ _).prod ((convex_ball _ _).prod (convex_ball _ _))
  · exact (kinetic d).cyl_mono _ (by linarith) hq

/-- The norm of the points of a cylinder around the origin. -/
theorem norm_le_of_mem_cyl_zero {y : Phase d} {θ : ℝ} (hθ : θ ≤ 1) (hy : y ∈ cyl 0 θ) :
    ‖y‖ ≤ θ := by
  rw [cyl_zero_eq] at hy
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
  rw [mem_ball_zero_iff] at h3 h4
  have h0 : 0 ≤ θ := (norm_nonneg _).trans h4.le
  exact norm_phase_le_iff.2 ⟨abs_le.2 ⟨by nlinarith, by linarith⟩,
    h3.le.trans (pow_le_of_le_one h0 hθ three_ne_zero), h4.le⟩

/-- The second differential in the velocity in terms of Galilean derivatives. -/
private theorem vFDeriv_vFDeriv_eq_galileanDeriv (hU : IsOpen U) (hh : IsKolmogorov A h U)
    {y : Phase d} (hy : y ∈ U) (a b : EuclideanSpace ℝ (Fin d)) :
    vFDeriv (vFDeriv h) y a b =
      fderiv ℝ (fun w ↦ fderiv ℝ h w (0, (w.1 - 0) • b, b)) y (0, (y.1 - 0) • a, a) -
      y.1 * (fderiv ℝ (fun w ↦ fderiv ℝ h w (0, (w.1 - 0) • b, b)) y (0, a, 0) +
        fderiv ℝ (fun w ↦ fderiv ℝ h w (0, b, 0)) y (0, 0, a)) := by
  have h2 := hh.contDiffAt hU hy 2
  have e : ∀ c : EuclideanSpace ℝ (Fin d),
      ((0, y.1 • c, c) : Phase d) = y.1 • (0, c, 0) + (0, 0, c) := fun c ↦ by simp
  rw [vFDeriv_vFDeriv_apply h2, fderiv_fderiv_apply h2, sub_zero, e a, map_add, map_smul,
    fderiv_galileanDeriv h2 0 b (q := (0, 0, a)) rfl, sub_zero, e b, map_add, map_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The norm of the directions of the Galilean derivatives. -/
private theorem norm_galilean_le {τ : ℝ} (hτ : |τ| ≤ 1) (b : EuclideanSpace ℝ (Fin d)) :
    ‖((0, τ • b, b) : Phase d)‖ ≤ ‖b‖ :=
  norm_phase_le_iff.2 ⟨by simp, by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg b) hτ, le_rfl⟩

/-- **The oscillation of the second differential in the velocity.** -/
theorem exists_hessian_oscillation_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (N : ℝ), IsOpen U → IsKolmogorov A h U →
      cyl 0 1 ⊆ U → (∀ y ∈ cyl 0 1, |h y| ≤ N) → ∀ θ, 0 < θ → θ ≤ 1 / 4 / 4 / 4 → ∀ y ∈ cyl 0 θ,
        ‖vFDeriv (vFDeriv h) y - vFDeriv (vFDeriv h) 0‖ ≤ C * N * θ := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_fderiv_le d hlam Lam one_pos le_rfl
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_fderiv_le d hlam Lam h4 (by norm_num)
  obtain ⟨C₃, hC₃, h3⟩ := exists_abs_sub_le_norm_sub d hlam Lam (div_pos h4 four_pos) (by norm_num)
  refine ⟨C₃ * (C₂ * C₁) + 2 * (C₂ * C₁), by positivity,
    fun A hlow hup U h N hU hh hsub hN θ hθ hθ1 y hy ↦ ?_⟩
  have hm : ∀ {r s : ℝ}, r ≤ s → cyl (0 : Phase d) r ⊆ cyl 0 s := fun h ↦ (kinetic d).cyl_mono _ h
  have h0 : (0 : Phase d) ∈ cyl 0 θ := self_mem_cyl _ hθ
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 (self_mem_cyl _ one_pos))
  have h4 := h1 A hlow hup U h N hU hh hsub hN
  have hs4 : cyl (0 : Phase d) (1 / 4) ⊆ U := (hm (by norm_num)).trans hsub
  have hs16 : cyl (0 : Phase d) (1 / 4 / 4) ⊆ U := (hm (by norm_num)).trans hsub
  have ht : ∀ w ∈ cyl (0 : Phase d) (1 / 4), |w.1 - 0| ≤ 1 := fun w hw ↦ by
    rw [sub_zero]
    exact (norm_phase_le_iff.1 (norm_le_of_mem_cyl_zero (by norm_num) hw)).1.trans (by norm_num)
  refine norm_sub_le_of_forall_apply (by positivity) fun a b ↦ ?_
  -- the first derivatives and their differentials
  have hg := h2 A hlow hup U _ (C₁ * N * ‖b‖) hU (hh.galileanDeriv hU 0 b) hs4 fun w hw ↦
    (fderiv ℝ h w).le_of_opNorm_le_of_le (h4 w hw) (norm_galilean_le (ht w hw) b)
  have hk := h2 A hlow hup U _ (C₁ * N * ‖b‖) hU (hh.fderiv_apply hU (a := (0, b, 0)) rfl) hs4
    fun w hw ↦ (fderiv ℝ h w).le_of_opNorm_le_of_le (h4 w hw)
      (norm_phase_le_iff.2 ⟨by simp, le_rfl, by simp⟩)
  have hs := h3 A hlow hup U _ (C₂ * (C₁ * N * ‖b‖) * ‖a‖) hU
    ((hh.galileanDeriv hU 0 b).galileanDeriv hU 0 a) hs16 (fun w hw ↦
      (fderiv ℝ _ w).le_of_opNorm_le_of_le (hg w hw)
        (norm_galilean_le (ht w (hm (by norm_num) hw)) a)) y (hm hθ1 hy) 0 (hm hθ1 h0)
  have hy16 : y ∈ cyl 0 (1 / 4 / 4) := hm (by linarith) hy
  have hyθ := norm_le_of_mem_cyl_zero (by linarith) hy
  have e1 := (fderiv ℝ _ y).le_of_opNorm_le_of_le (hg y hy16)
    (norm_phase_le_iff.2 ⟨by simp, le_rfl, by simp⟩ : ‖((0, a, 0) : Phase d)‖ ≤ ‖a‖)
  have e2 := (fderiv ℝ _ y).le_of_opNorm_le_of_le (hk y hy16)
    (norm_phase_le_iff.2 ⟨by simp, by simp, le_rfl⟩ : ‖((0, 0, a) : Phase d)‖ ≤ ‖a‖)
  have e3 := (abs_mul _ _).trans_le (mul_le_mul ((norm_phase_le_iff.1 le_rfl).1.trans hyθ)
    ((abs_add_le _ _).trans (add_le_add e1 e2)) (abs_nonneg _) hθ.le)
  replace hs := hs.trans (mul_le_mul_of_nonneg_left
    (by rwa [sub_zero] : ‖y - 0‖ ≤ θ) (by positivity))
  rw [vFDeriv_vFDeriv_eq_galileanDeriv hU hh (hs16 hy16),
    vFDeriv_vFDeriv_eq_galileanDeriv hU hh (hsub (self_mem_cyl _ one_pos)),
    show ∀ c : ℝ, (0 : Phase d).1 * c = 0 from zero_mul]
  rw [abs_le] at hs e3 ⊢
  constructor <;> linarith [hs.1, hs.2, e3.1, e3.2]

/-- The points of a cylinder around the origin, projected to `x = 0`. -/
theorem mem_cyl_zero_of_mem_cylinder {θ : ℝ} {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ cylinder 0 θ) : (q.1, 0, q.2) ∈ cyl 0 θ := by
  have hθ : 0 < θ := pos_of_mem_ball hq.2
  rw [cyl_zero_eq]
  exact ⟨by simpa using hq.1, mem_ball_self (by positivity), hq.2⟩

/-- **Taylor's formula in `t` and `v`** on the cylinder `Q_θ(0)`, at the points with `x = 0`. -/
theorem abs_sub_parabPoly_le_of_contDiffOn (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {θ η η' a : ℝ}
    (hsub : cyl 0 θ ⊆ U)
    (h2 : ∀ w ∈ cyl 0 θ, ‖vFDeriv (vFDeriv h) w - vFDeriv (vFDeriv h) 0‖ ≤ η)
    (h3 : ∀ w ∈ cyl 0 θ, |fderiv ℝ h w (1, 0, 0) - a| ≤ η') {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ cylinder 0 θ) :
    |h (q.1, 0, q.2) - parabPoly 0 (h 0) (vFDeriv h 0) (vFDeriv (vFDeriv h) 0) a q| ≤
      (η + η') * θ ^ 2 := by
  have hj : ContDiff ℝ 2 fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((w.1, 0, w.2) : Phase d) := by
    fun_prop
  have hU' := hU.preimage hj.continuous
  have hu := (hh.comp hj.contDiffOn (mapsTo_preimage _ _)).isC21On hU'
  have e : ∀ w, spaceFDeriv (spaceFDeriv
      (h ∘ fun w : ℝ × EuclideanSpace ℝ (Fin d) ↦ (w.1, 0, w.2))) w =
      vFDeriv (vFDeriv h) (w.1, 0, w.2) := fun w ↦ rfl
  refine IsC21On.abs_sub_parabPoly_le hu hU' (z := 0)
    (fun w hw ↦ hsub (mem_cyl_zero_of_mem_cylinder hw))
    (fun w hw ↦ by
      rw [e, e]
      exact h2 _ (mem_cyl_zero_of_mem_cylinder hw)) (fun w hw ↦ ?_) hq
  have hw' := mem_cyl_zero_of_mem_cylinder hw
  have hd : DifferentiableAt ℝ h (w.1, 0, w.2) :=
    (hh.contDiffAt (hU.mem_nhds (hsub hw'))).differentiableAt two_ne_zero
  have h4 : HasDerivAt (fun s ↦ ((s, 0, w.2) : Phase d)) (1, 0, 0) w.1 :=
    (hasDerivAt_id w.1).prodMk (hasDerivAt_const _ _)
  have h5 := (hd.hasFDerivAt.comp_hasDerivAt w.1 h4).deriv
  exact (congrArg (|· - a|) h5).trans_le (h3 _ hw')

/-- **Approximation by polynomials of kinetic degree two.** If `|h| ≤ N` on `Q_1(0)`, then `h`
differs on `Q_θ(0)` from a polynomial `p` in `t` and `v` with `∂ₜp = tr(A D²_v p)` by at most `C N
θ³`. -/
theorem exists_parabPoly_approx_of_isKolmogorov (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (N : ℝ), IsOpen U → IsKolmogorov A h U →
      cyl 0 1 ⊆ U → (∀ y ∈ cyl 0 1, |h y| ≤ N) →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        (∀ a b, B a b = B b a) ∧ ∀ θ, 0 < θ → θ ≤ 1 / 4 / 4 / 4 → ∀ y ∈ cyl 0 θ,
        |h y - parabPoly 0 c l B (hessianTrace A B) (y.1, y.2.2)| ≤ C * N * θ ^ 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_fderiv_le d hlam Lam one_pos le_rfl
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_sub_le_norm_sub d hlam Lam (R := 1 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨C₃, hC₃, h3⟩ := exists_hessian_oscillation_le d hlam Lam
  obtain ⟨C₄, hC₄, h4⟩ := exists_abs_sub_le_norm_sub d hlam Lam one_pos le_rfl
  refine ⟨C₄ + (C₃ + C₂ * C₁), by positivity, fun A hlow hup U h N hU hh hsub hN ↦ ?_⟩
  have hm : ∀ {r s : ℝ}, r ≤ s → cyl (0 : Phase d) r ⊆ cyl 0 s := fun h ↦ (kinetic d).cyl_mono _ h
  have h0U := hsub (self_mem_cyl _ one_pos)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 (self_mem_cyl _ one_pos))
  have hd := hh.contDiffAt hU h0U 2
  refine ⟨h 0, vFDeriv h 0, vFDeriv (vFDeriv h) 0, fun a b ↦ ?_, fun θ hθ hθ1 y hy ↦ ?_⟩
  · rw [vFDeriv_vFDeriv_apply hd, vFDeriv_vFDeriv_apply hd]
    exact (hd.isSymmSndFDerivAt (by simp)) _ _
  have hθ2 : θ ≤ 1 / 4 / 4 := by linarith
  have hy' : (y.1, y.2.2) ∈ cylinder (0 : ℝ × EuclideanSpace ℝ (Fin d)) θ := by
    rw [cyl_zero_eq] at hy
    exact ⟨by simpa using hy.1, hy.2.2⟩
  have e0 : hessianTrace A (vFDeriv (vFDeriv h) 0) = fderiv ℝ h 0 (1, 0, 0) :=
    (sub_eq_zero.1 (hh.eq_zero 0 h0U)).symm.trans
      (flowDeriv_eq_fderiv (hd.differentiableAt two_ne_zero))
  -- the time derivative is a solution
  have ht : ∀ w ∈ cyl 0 θ, |fderiv ℝ h w (1, 0, 0) - hessianTrace A (vFDeriv (vFDeriv h) 0)| ≤
      C₂ * (C₁ * N) * θ := fun w hw ↦ by
    rw [e0]
    refine (h2 A hlow hup U _ (C₁ * N) hU (hh.fderiv_apply hU (a := (1, 0, 0)) rfl)
      ((hm (by norm_num)).trans hsub) (fun q hq ↦ ?_) w (hm hθ2 hw) 0
        (self_mem_cyl _ (by norm_num))).trans ?_
    · refine ((fderiv ℝ h q).le_of_opNorm_le_of_le (h1 A hlow hup U h N hU hh hsub hN q hq)
        (norm_phase_le_iff.2 ?_)).trans_eq (mul_one _)
      simp
    · gcongr
      rw [sub_zero]
      exact norm_le_of_mem_cyl_zero (by linarith) hw
  have hT := abs_sub_parabPoly_le_of_contDiffOn hU
    (hh.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) ((hm (by linarith)).trans hsub)
    (h3 A hlow hup U h N hU hh hsub hN θ hθ hθ1) ht hy'
  -- the variation in `x`
  have hx := h4 A hlow hup U h N hU hh hsub hN y (hm (by linarith) hy) (y.1, 0, y.2.2)
    (hm (by linarith) (mem_cyl_zero_of_mem_cylinder hy'))
  have hxθ : ‖y - (y.1, 0, y.2.2)‖ ≤ θ ^ 3 := by
    rw [cyl_zero_eq] at hy
    refine norm_phase_le_iff.2 ⟨?_, ?_, ?_⟩ <;> simp [hθ.le, (mem_ball_zero_iff.1 hy.2.1).le]
  refine (abs_sub_le _ _ _).trans ((add_le_add (hx.trans (mul_le_mul_of_nonneg_left hxθ
    (by positivity))) hT).trans_eq ?_)
  ring

end EllipticRegularity.Kinetic
