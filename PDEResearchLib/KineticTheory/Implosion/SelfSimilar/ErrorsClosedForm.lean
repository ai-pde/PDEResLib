import PDEResearchLib.KineticTheory.Implosion.SelfSimilar.SoundSpeed
import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments

/-!
# The profile errors in closed form (BCGJVY App. A.1)

Part of `KineticTheory/Implosion/SelfSimilar.lean`. Closed forms of `E_M`, `E_ρ` (A.3),
`E_C`, `E_U` (`errorC_formula`, `errorU_formula`, `errorM_eq_poly`) and `errorC_eq_zero`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion

namespace Background

variable (B : Background)

/-! ### The profile errors in closed form (BCGJVY App. A.1) -/

/-- `Θ̄_s > 0`. -/
theorem thetaS_pos (s : ℝ) (X : Vel 3) : 0 < B.thetaS s X := by
  have := B.Cs_pos s X; unfold thetaS; positivity

/-- `C̄_s` is jointly smooth in `(s, X)`. -/
theorem contDiff_Cs : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) := by
  have hR : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => B.Rs p.1) := by
    unfold Rs; fun_prop
  have hRne : ∀ p : ℝ × Vel 3, B.Rs p.1 ≠ 0 := fun p => (B.Rs_pos p.1).ne'
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => B.χ ((B.Rs p.1)⁻¹ • p.2)) :=
    B.contDiff_χ.comp ((hR.inv hRne).smul contDiff_snd)
  have hC : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => soundField B.P.C p.2) :=
    B.P.contDiff_sound.comp contDiff_snd
  exact (hC.mul hχ).add ((hR.rpow_const_of_ne hRne).mul (contDiff_const.sub hχ))

/-- `(s, X, V) ↦ C̄_s(X)` is smooth. -/
theorem contDiff_Cs3 : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Cs p.1 p.2.1) := by
  have h := B.contDiff_Cs.comp
    (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd (E := ℝ) (F := Vel 3 × Vel 3))))
  exact h

/-- `Ū` is smooth. -/
theorem contDiff_Ubar : ContDiff ℝ ∞ B.Ubar := B.P.contDiff_vel

/-- The normalizing constant of `µ`. -/
def muConst : ℝ := (2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2)

/-- `M = K e^{−(5/6) C̄_s^{−2}|V − Ū|²}`. -/
theorem M_eq_exp (s : ℝ) (X V : Vel 3) :
    B.M s X V = muConst * Real.exp (-(5 / 6) * ((B.Cs s X)⁻¹ ^ 2 * ‖V - B.Ubar X‖ ^ 2)) := by
  have hC := B.Cs_pos s X
  rw [M_eq_mu, mu, maxwellian, Vring, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hC), one_mul, muConst]
  congr 2
  ring

/-- `M` is jointly smooth. -/
theorem contDiff_M3 : ContDiff ℝ ∞ (unc3 B.M) := by
  have h : unc3 B.M = fun p => muConst * Real.exp (-(5 / 6) *
      ((B.Cs p.1 p.2.1)⁻¹ ^ 2 * ‖p.2.2 - B.Ubar p.2.1‖ ^ 2)) := by
    funext p; exact B.M_eq_exp _ _ _
  rw [h]
  have hC := B.contDiff_Cs3.inv fun p => (B.Cs_pos p.1 p.2.1).ne'
  have hU : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Ubar p.2.1) := by
    have h := B.contDiff_Ubar.comp (contDiff_fst.comp (contDiff_snd (E := ℝ) (F := Vel 3 × Vel 3)))
    exact h
  have hW : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => ‖p.2.2 - B.Ubar p.2.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp ((contDiff_snd.comp contDiff_snd).sub hU)
  exact contDiff_const.mul (contDiff_const.mul ((hC.pow 2).mul hW)).exp

/-- **The micro-error in closed form**: with `w = V − Ū`, `a = c̄_x X + V`,
`Ċ = (∂_s + a·∇)C̄_s`: `E_M = M · (5/3) C̄_s⁻³ (Ċ|w|² − C̄_s ⟪w, c̄_v V − ∇Ū a⟫)`. -/
theorem errorM_eq (s : ℝ) (X V : Vel 3) :
    B.errorM s X V = B.M s X V * (5 / 3 * (B.Cs s X)⁻¹ ^ 3 *
      (fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X + V) *
          ‖V - B.Ubar X‖ ^ 2 -
        B.Cs s X * ⟪V - B.Ubar X, B.cv • V - fderiv ℝ B.Ubar X (B.cx • X + V)⟫)) := by
  have hdiff : DifferentiableAt ℝ (unc3 B.M) (s, X, V) :=
    B.contDiff_M3.differentiable (by simp) _
  have h0 : B.errorM s X V = ssDeriv B.cx B.cv B.M s X V := rfl
  rw [h0, ssDeriv_eq_line hdiff]
  set a := B.cx • X + V
  set b := B.cv • V
  set LC := fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X)
  set A := fderiv ℝ B.Ubar X
  have hCd : HasFDerivAt (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) LC (s, X) :=
    (B.contDiff_Cs.differentiable (by simp) _).hasFDerivAt
  have hUd : HasFDerivAt B.Ubar A X := (B.contDiff_Ubar.differentiable (by simp) _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (s + t, X + t • a)) (1, a) 0 :=
    (hasDerivAt_shift s).prodMk (hasDerivAt_line X a)
  have hpt : ((s, X) : ℝ × Vel 3) = (s + 0, X + (0 : ℝ) • a) := by simp
  have hC' := hCd.comp_hasDerivAt_of_eq 0 hl hpt
  have hC : HasDerivAt (fun t : ℝ => B.Cs (s + t) (X + t • a)) (LC (1, a)) 0 := hC'
  have hU : HasDerivAt (fun t : ℝ => B.Ubar (X + t • a)) (A a) 0 :=
    hUd.comp_hasDerivAt_of_eq 0 (hasDerivAt_line X a) (by simp only [zero_smul, add_zero])
  have hW : HasDerivAt (fun t : ℝ => V + t • b - B.Ubar (X + t • a)) (b - A a) 0 :=
    (hasDerivAt_line V b).sub hU
  have hC0 : B.Cs (s + 0) (X + (0 : ℝ) • a) ≠ 0 := by simpa using (B.Cs_pos s X).ne'
  have hphi := ((hC.inv hC0).pow 2).mul hW.norm_sq
  have hM := ((hphi.const_mul (-(5 / 6) : ℝ)).exp).const_mul muConst
  have he : (fun t => B.M (s + t) (X + t • a) (V + t • b)) = fun t => muConst *
      Real.exp (-(5 / 6) * ((B.Cs (s + t) (X + t • a))⁻¹ ^ 2 *
        ‖V + t • b - B.Ubar (X + t • a)‖ ^ 2)) := by
    funext t; exact B.M_eq_exp _ _ _
  have hM' : HasDerivAt (fun t => muConst *
      Real.exp (-(5 / 6) * ((B.Cs (s + t) (X + t • a))⁻¹ ^ 2 *
        ‖V + t • b - B.Ubar (X + t • a)‖ ^ 2))) _ 0 := hM
  rw [he, hM'.deriv, B.M_eq_exp]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, add_zero, zero_smul]
  have hCp := (B.Cs_pos s X).ne'
  field_simp
  linear_combination (muConst * ‖V - B.Ubar X‖ ^ 2 * LC (1, a) * 6) * mul_inv_cancel₀ hCp

/-- `Ċ₀ = (∂_s + (c̄_x X + Ū)·∇) C̄_s`. -/
def cdot0 (s : ℝ) (X : Vel 3) : ℝ :=
  fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, B.cx • X + B.Ubar X)

/-- `e = c̄_v Ū − ∇Ū (c̄_x X + Ū)` (the residual of the momentum equation without pressure). -/
def eVec (X : Vel 3) : Vel 3 := B.cv • B.Ubar X - fderiv ℝ B.Ubar X (B.cx • X + B.Ubar X)

/-- The joint derivative of `C̄_s`. -/
theorem hasFDerivAt_Cs (s : ℝ) (X : Vel 3) :
    HasFDerivAt (fun p : ℝ × Vel 3 => B.Cs p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X)) (s, X) :=
  (B.contDiff_Cs.differentiable (by simp) _).hasFDerivAt

/-- The spatial partial derivative of `C̄_s`. -/
theorem fderiv_Cs_apply (s : ℝ) (X w : Vel 3) :
    fderiv ℝ (B.Cs s) X w = fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (0, w) := by
  have hin : HasFDerivAt (fun Y : Vel 3 => (s, Y))
      ((0 : Vel 3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vel 3))) X :=
    (hasFDerivAt_const s X).prodMk (hasFDerivAt_id X)
  have h := ((B.hasFDerivAt_Cs s X).comp X hin).fderiv
  have e : B.Cs s = (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) ∘ (fun Y => (s, Y)) := rfl
  rw [e, h]; rfl

/-- The time derivative of `C̄_s`. -/
theorem hasDerivAt_Cs_time (s : ℝ) (X : Vel 3) :
    HasDerivAt (fun τ => B.Cs τ X)
      (fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (1, 0)) s := by
  have h := (B.hasFDerivAt_Cs s X).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s X))
  exact h

/-- `⟪∇C̄_s, w⟫` as a partial derivative. -/
theorem inner_gradient_Cs (s : ℝ) (X w : Vel 3) :
    ⟪gradient (B.Cs s) X, w⟫ = fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X) (0, w) := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_Cs_apply]

/-- `⟪w, A w⟫ = Σⱼ ⟪eⱼ, w⟫⟪A eⱼ, w⟫`. -/
theorem inner_clm_self (A : Vel 3 →L[ℝ] Vel 3) (w : Vel 3) :
    ⟪w, A w⟫ = ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), w⟫ *
      ⟪A (EuclideanSpace.single j (1 : ℝ)), w⟫ := by
  have hw : w = ∑ j : Fin 3, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hw, map_sum]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, ← hw, EuclideanSpace.inner_single_left, real_inner_comm]
  simp

/-- `∇·Ū = Σⱼ ⟪eⱼ, ∇Ū eⱼ⟫`. -/
theorem div3_eq (X : Vel 3) :
    div3 B.Ubar X = ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ),
      fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ))⟫ := by
  unfold div3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_single_left]; simp

/-- `E_M` as a Maxwellian times a polynomial in `w = V − Ū`. -/
theorem errorM_eq_poly (s : ℝ) (X V : Vel 3) :
    B.errorM s X V = maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V *
      (5 / 3 * (B.Cs s X)⁻¹ ^ 3 * (B.cdot0 s X * ‖V - B.Ubar X‖ ^ 2 +
        ⟪gradient (B.Cs s) X, V - B.Ubar X⟫ * ‖V - B.Ubar X‖ ^ 2 -
        B.Cs s X * ⟪B.eVec X, V - B.Ubar X⟫ - B.Cs s X * B.cv * ‖V - B.Ubar X‖ ^ 2 +
        B.Cs s X * ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), V - B.Ubar X⟫ *
          ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), V - B.Ubar X⟫)) := by
  rw [errorM_eq, ← inner_clm_self, inner_gradient_Cs, cdot0, eVec]
  have hM : B.M s X V = maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V := rfl
  rw [hM]
  congr 2
  set w := V - B.Ubar X
  set LC := fderiv ℝ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) (s, X)
  set A := fderiv ℝ B.Ubar X
  have hV : V = B.Ubar X + w := by simp [w]
  have h1 : LC (1, B.cx • X + V) = LC (1, B.cx • X + B.Ubar X) + LC (0, w) := by
    rw [← map_add]; congr 1; ext <;> simp [hV]; abel
  have h2 : B.cv • V - A (B.cx • X + V) =
      (B.cv • B.Ubar X - A (B.cx • X + B.Ubar X)) + B.cv • w - A w := by
    conv_lhs => rw [hV]
    rw [show B.cx • X + (B.Ubar X + w) = (B.cx • X + B.Ubar X) + w by abel, map_add, smul_add]
    abel
  rw [h1, h2, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm w (B.cv • B.Ubar X - A (B.cx • X + B.Ubar X))]
  ring

/-- The moments of `E_M` against a polynomially bounded weight `φ`. -/
theorem integral_errorM_mul (s : ℝ) (X : Vel 3) {φ : Vel 3 → ℝ} (hφ : PolyGrowth φ) :
    ∫ V, B.errorM s X V * φ V =
      5 / 3 * (B.Cs s X)⁻¹ ^ 3 * B.cdot0 s X *
          (∫ V, maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V *
            (‖V - B.Ubar X‖ ^ 2 * φ V)) +
        5 / 3 * (B.Cs s X)⁻¹ ^ 3 * (∫ V, maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V *
            (⟪gradient (B.Cs s) X, V - B.Ubar X⟫ * ‖V - B.Ubar X‖ ^ 2 * φ V)) -
        5 / 3 * (B.Cs s X)⁻¹ ^ 3 * B.Cs s X *
          (∫ V, maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V *
            (⟪B.eVec X, V - B.Ubar X⟫ * φ V)) -
        5 / 3 * (B.Cs s X)⁻¹ ^ 3 * B.Cs s X * B.cv *
          (∫ V, maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V *
            (‖V - B.Ubar X‖ ^ 2 * φ V)) +
        5 / 3 * (B.Cs s X)⁻¹ ^ 3 * B.Cs s X * ∑ j : Fin 3,
          ∫ V, maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V *
            (⟪EuclideanSpace.single j (1 : ℝ), V - B.Ubar X⟫ *
              ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), V - B.Ubar X⟫ * φ V) := by
  have hθ : 0 < B.thetaS s X := by have := B.Cs_pos s X; unfold thetaS; positivity
  simp_rw [errorM_eq_poly]
  set ρ := B.rhoS s X
  set u := B.Ubar X
  set θ := B.thetaS s X
  set C := B.Cs s X
  set g := gradient (B.Cs s) X
  set e := B.eVec X
  set A := fderiv ℝ B.Ubar X
  set k := 5 / 3 * C⁻¹ ^ 3
  set c0 := B.cdot0 s X
  set P : Fin 3 → Vel 3 → ℝ := fun j V => ⟪EuclideanSpace.single j (1 : ℝ), V - u⟫ *
    ⟪A (EuclideanSpace.single j (1 : ℝ)), V - u⟫ with hP
  have hpt : ∀ V, maxwellian ρ u θ V * (k * (c0 * ‖V - u‖ ^ 2 +
      ⟪g, V - u⟫ * ‖V - u‖ ^ 2 - C * ⟪e, V - u⟫ - C * B.cv * ‖V - u‖ ^ 2 +
      C * ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), V - u⟫ *
        ⟪A (EuclideanSpace.single j (1 : ℝ)), V - u⟫)) * φ V =
      k * c0 * (maxwellian ρ u θ V * (‖V - u‖ ^ 2 * φ V)) +
      k * (maxwellian ρ u θ V * (⟪g, V - u⟫ * ‖V - u‖ ^ 2 * φ V)) -
      k * C * (maxwellian ρ u θ V * (⟪e, V - u⟫ * φ V)) -
      k * C * B.cv * (maxwellian ρ u θ V * (‖V - u‖ ^ 2 * φ V)) +
      k * C * ∑ j : Fin 3, maxwellian ρ u θ V * (P j V * φ V) := by
    intro V
    have : ∑ j : Fin 3, maxwellian ρ u θ V * (P j V * φ V) =
        maxwellian ρ u θ V * (∑ j : Fin 3, P j V) * φ V := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  simp_rw [hpt]
  have pN : PolyGrowth fun V : Vel 3 => ‖V - u‖ ^ 2 := by poly_growth
  have pG : PolyGrowth fun V : Vel 3 => ⟪g, V - u⟫ * ‖V - u‖ ^ 2 := by poly_growth
  have pE : PolyGrowth fun V : Vel 3 => ⟪e, V - u⟫ := by poly_growth
  have pP : ∀ j, PolyGrowth (P j) := fun j => by simp only [hP]; poly_growth
  have i1 := (pN.mul hφ).integrable_maxwellian_mul (ρ := ρ) (u := u) hθ
  have i2 := (pG.mul hφ).integrable_maxwellian_mul (ρ := ρ) (u := u) hθ
  have i3 := (pE.mul hφ).integrable_maxwellian_mul (ρ := ρ) (u := u) hθ
  have i5 : ∀ j, Integrable fun V => maxwellian ρ u θ V * (P j V * φ V) :=
    fun j => ((pP j).mul hφ).integrable_maxwellian_mul hθ
  refine (integral_five (i1.const_mul (k * c0)) (i2.const_mul k) (i3.const_mul (k * C))
    (i1.const_mul (k * C * B.cv)) ((integrable_finsetSum _ fun j _ => i5 j).const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun j _ => i5 j]

/-- `E_ρ = C̄_s⁻¹ (3Ċ₀ + C̄_s ∇·Ū − 3c̄_v C̄_s)`. -/
theorem errorRho_formula (s : ℝ) (X : Vel 3) :
    B.errorRho s X =
      (B.Cs s X)⁻¹ * (3 * B.cdot0 s X + B.Cs s X * div3 B.Ubar X - 3 * B.Cs s X * B.cv) := by
  have hθ := B.thetaS_pos s X
  have h := B.integral_errorM_mul s X (φ := fun _ => 1) (PolyGrowth.const 1)
  simp only [mul_one] at h
  rw [errorRho, h, integral_maxwellian_mul_norm_sub_sq hθ,
    integral_maxwellian_mul_inner_sub_mul_norm_sub_sq hθ, integral_maxwellian_mul_inner_sub hθ]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub hθ]
  rw [div3_eq, ← Finset.mul_sum]
  have hC : B.Cs s X ≠ 0 := (B.Cs_pos s X).ne'
  simp only [rhoS, thetaS]
  field_simp
  push_cast
  ring

/-- `E_P = C̄_s⁻¹ (3Ċ₀ + C̄_s ∇·Ū − 3c̄_v C̄_s)`. -/
theorem errorP_formula (s : ℝ) (X : Vel 3) :
    B.errorP s X =
      (B.Cs s X)⁻¹ * (3 * B.cdot0 s X + B.Cs s X * div3 B.Ubar X - 3 * B.Cs s X * B.cv) := by
  have hθ := B.thetaS_pos s X
  have hφ : PolyGrowth (fun V : Vel 3 => ‖V - B.Ubar X‖ ^ 2 / 3) := by
    have h : PolyGrowth (fun V : Vel 3 => ‖V - B.Ubar X‖ ^ 2 * 3⁻¹) := by poly_growth
    simpa only [div_eq_mul_inv] using h
  have h := B.integral_errorM_mul s X hφ
  beta_reduce at h
  set u := B.Ubar X
  set ρ := B.rhoS s X
  set θ := B.thetaS s X
  have m1 : ∫ V, maxwellian ρ u θ V * (‖V - u‖ ^ 2 * (‖V - u‖ ^ 2 / 3)) =
      1 / 3 * (ρ * (3 : ℕ) * ((3 : ℕ) + 2) * θ ^ 2) := by
    rw [← integral_maxwellian_mul_norm_sub_pow_four hθ, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by simp only; ring)
  have m2 : ∫ V, maxwellian ρ u θ V *
      (⟪gradient (B.Cs s) X, V - u⟫ * ‖V - u‖ ^ 2 * (‖V - u‖ ^ 2 / 3)) = 0 :=
    integral_maxwellian_mul_odd (fun w => ⟪gradient (B.Cs s) X, w⟫ * ‖w‖ ^ 2 * (‖w‖ ^ 2 / 3))
      (fun w => by simp only [inner_neg_right, norm_neg]; ring)
  have m3 : ∫ V, maxwellian ρ u θ V * (⟪B.eVec X, V - u⟫ * (‖V - u‖ ^ 2 / 3)) = 0 :=
    integral_maxwellian_mul_odd (fun w => ⟪B.eVec X, w⟫ * (‖w‖ ^ 2 / 3))
      (fun w => by simp only [inner_neg_right, norm_neg]; ring)
  have m4 : ∀ j : Fin 3, ∫ V, maxwellian ρ u θ V *
      (⟪EuclideanSpace.single j (1 : ℝ), V - u⟫ *
        ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), V - u⟫ * (‖V - u‖ ^ 2 / 3)) =
      1 / 3 * (ρ * θ ^ 2 * ((3 : ℕ) + 2) * ⟪EuclideanSpace.single j (1 : ℝ),
        fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ))⟫) := by
    intro j
    rw [← integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by simp only; ring)
  rw [errorP, h, m1, m2, m3]
  simp_rw [m4]
  rw [← Finset.mul_sum, ← Finset.mul_sum, div3_eq]
  have hC : B.Cs s X ≠ 0 := (B.Cs_pos s X).ne'
  simp only [ρ, θ, rhoS, thetaS]
  field_simp
  push_cast
  ring

/-- `C̄_s(s, ·)` is differentiable. -/
theorem differentiableAt_Cs_space (s : ℝ) (X : Vel 3) : DifferentiableAt ℝ (B.Cs s) X := by
  have hin : HasFDerivAt (fun Y : Vel 3 => (s, Y))
      ((0 : Vel 3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vel 3))) X :=
    (hasFDerivAt_const s X).prodMk (hasFDerivAt_id X)
  exact ((B.hasFDerivAt_Cs s X).comp X hin).differentiableAt

/-- `E_C = C̄_s⁻¹ Ċ₀ + ⅓ ∇·Ū − c̄_v`. -/
theorem errorC_formula (s : ℝ) (X : Vel 3) :
    B.errorC s X = (B.Cs s X)⁻¹ * B.cdot0 s X + 1 / 3 * div3 B.Ubar X - B.cv := by
  have hC := (B.Cs_pos s X).ne'
  have ht := (B.hasDerivAt_Cs_time s X).log hC
  have hx := (B.differentiableAt_Cs_space s X).hasFDerivAt.log hC
  rw [errorC, ht.deriv, hx.fderiv, smul_apply, fderiv_Cs_apply, cdot0,
    show ((1 : ℝ), B.cx • X + B.Ubar X) = (1, 0) + (0, B.cx • X + B.Ubar X) by simp, map_add,
    smul_eq_mul]
  field_simp

/-- `E_U = 3∇C̄_s − C̄_s⁻¹ e` with `e = c̄_v Ū − ∇Ū(c̄_x X + Ū)` (BCGJVY (A.1c)–(A.2b)). -/
theorem errorU_formula (s : ℝ) (X : Vel 3) :
    B.errorU s X = (3 : ℝ) • gradient (B.Cs s) X - (B.Cs s X)⁻¹ • B.eVec X := by
  have hθ := B.thetaS_pos s X
  have hC := (B.Cs_pos s X).ne'
  -- integrability of `E_M (V − Ū)`
  have hQ : PolyGrowth (fun V : Vel 3 => 5 / 3 * (B.Cs s X)⁻¹ ^ 3 *
      (B.cdot0 s X * ‖V - B.Ubar X‖ ^ 2 +
        ⟪gradient (B.Cs s) X, V - B.Ubar X⟫ * ‖V - B.Ubar X‖ ^ 2 -
        B.Cs s X * ⟪B.eVec X, V - B.Ubar X⟫ - B.Cs s X * B.cv * ‖V - B.Ubar X‖ ^ 2 +
        B.Cs s X * ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), V - B.Ubar X⟫ *
          ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), V - B.Ubar X⟫)) := by
    simp only [Fin.sum_univ_three]; poly_growth
  have hI : Integrable fun V => B.errorM s X V • (V - B.Ubar X) := by
    have h := (hQ.smul (by poly_growth : PolyGrowth fun V : Vel 3 => V - B.Ubar X)
      ).integrable_maxwellian_smul (ρ := B.rhoS s X) (u := B.Ubar X) hθ
    refine h.congr (Filter.Eventually.of_forall fun V => ?_)
    simp only
    rw [errorM_eq_poly, smul_smul]
  have key : ∫ V, B.errorM s X V • (V - B.Ubar X) =
      (3 * B.Cs s X ^ 4) • gradient (B.Cs s) X - B.Cs s X ^ 3 • B.eVec X := by
    refine ext_inner_left ℝ fun b => ?_
    rw [← integral_inner hI]
    simp_rw [inner_smul_right]
    have h := B.integral_errorM_mul s X (φ := fun V => ⟪b, V - B.Ubar X⟫) (by poly_growth)
    beta_reduce at h
    rw [h]
    set u := B.Ubar X
    set ρ := B.rhoS s X
    set θ := B.thetaS s X
    set g := gradient (B.Cs s) X
    set e := B.eVec X
    have m1 : ∫ V, maxwellian ρ u θ V * (‖V - u‖ ^ 2 * ⟪b, V - u⟫) = 0 :=
      integral_maxwellian_mul_odd (fun w => ‖w‖ ^ 2 * ⟪b, w⟫)
        (fun w => by simp only [inner_neg_right, norm_neg]; ring)
    have m2 : ∫ V, maxwellian ρ u θ V * (⟪g, V - u⟫ * ‖V - u‖ ^ 2 * ⟪b, V - u⟫) =
        ρ * θ ^ 2 * ((3 : ℕ) + 2) * ⟪g, b⟫ := by
      rw [← integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun V => by simp only; ring)
    have m3 : ∫ V, maxwellian ρ u θ V * (⟪e, V - u⟫ * ⟪b, V - u⟫) = ρ * θ * ⟪e, b⟫ :=
      integral_maxwellian_mul_inner_sub_mul_inner_sub hθ e b
    have m4 : ∀ j : Fin 3, ∫ V, maxwellian ρ u θ V *
        (⟪EuclideanSpace.single j (1 : ℝ), V - u⟫ *
          ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), V - u⟫ * ⟪b, V - u⟫) = 0 :=
      fun j => integral_maxwellian_mul_odd (fun w => ⟪EuclideanSpace.single j (1 : ℝ), w⟫ *
          ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), w⟫ * ⟪b, w⟫)
        (fun w => by simp only [inner_neg_right]; ring)
    rw [m1, m2, m3]
    simp_rw [m4]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm g,
      real_inner_comm e]
    simp only [ρ, θ, rhoS, thetaS, Finset.sum_const_zero]
    field_simp
    push_cast
    ring
  rw [errorU, key, smul_sub, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

/-- Inside `{|X| < R_s}` the modified sound speed is the profile one, near `(s, X)`. -/
theorem Cs_eventuallyEq {s : ℝ} {X : Vel 3} (hX : ‖X‖ < B.Rs s) :
    (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) =ᶠ[𝓝 (s, X)] fun p => soundField B.P.C p.2 := by
  have hc : Continuous (fun p : ℝ × Vel 3 => B.Rs p.1) := by unfold Rs; fun_prop
  have hU : IsOpen {p : ℝ × Vel 3 | ‖p.2‖ < B.Rs p.1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) hc
  filter_upwards [hU.mem_nhds hX] with p hp
  have hR := B.Rs_pos p.1
  have h1 : B.χ ((B.Rs p.1)⁻¹ • p.2) = 1 := by
    refine B.χ_eq_one _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
    exact hp.le
  simp only [Cs, h1, sub_self, mul_zero, add_zero, mul_one]

/-- `E_ρ = E_P = 3 E_C` (BCGJVY Lemma A.1, (A.3)). -/
theorem errorRho_eq (s : ℝ) (X : Vel 3) :
    B.errorRho s X = B.errorP s X ∧ B.errorP s X = 3 * B.errorC s X := by
  refine ⟨by rw [errorRho_formula, errorP_formula], ?_⟩
  have hC := (B.Cs_pos s X).ne'
  rw [errorP_formula, errorC_formula]
  field_simp

/-- The errors vanish where the profile is unmodified, `|X| < R_s` (BCGJVY §2.2). -/
theorem errorC_eq_zero {s : ℝ} {X : Vel 3} (hX : ‖X‖ < B.Rs s) :
    B.errorC s X = 0 ∧ B.errorU s X = 0 := by
  have hev := B.Cs_eventuallyEq hX
  have hCb : HasFDerivAt (soundField B.P.C) (fderiv ℝ (soundField B.P.C) X) X :=
    ((B.P.contDiff_sound.differentiable (by simp)) X).hasFDerivAt
  have hj : HasFDerivAt (fun p : ℝ × Vel 3 => soundField B.P.C p.2)
      ((fderiv ℝ (soundField B.P.C) X).comp (ContinuousLinearMap.snd ℝ ℝ (Vel 3))) (s, X) := by
    have h := hCb.comp (s, X) (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, X)))
    exact h
  have hc0 : B.cdot0 s X = fderiv ℝ (soundField B.P.C) X (B.cx • X + B.Ubar X) := by
    rw [cdot0, hev.fderiv_eq, hj.fderiv]; rfl
  have hsp : B.Cs s =ᶠ[𝓝 X] soundField B.P.C := by
    have ht : Filter.Tendsto (fun Y : Vel 3 => (s, Y)) (𝓝 X) (𝓝 (s, X)) :=
      (Continuous.prodMk continuous_const continuous_id).tendsto' X (s, X) rfl
    exact ht.eventually hev
  have hgr : gradient (B.Cs s) X = gradient (soundField B.P.C) X := by
    simp only [gradient, hsp.fderiv_eq]
  have hval : B.Cs s X = soundField B.P.C X := hsp.self_of_nhds
  have hpos := B.soundField_pos X
  have hUb : B.Ubar = velField B.P.U := rfl
  have hsound := B.P.euler_sound X
  have hvel := B.P.euler_vel X
  constructor
  · rw [errorC_formula, hc0, hval, hUb]
    simp only [cx, cv, r] at *
    field_simp
    linear_combination 3 * hsound
  · rw [errorU_formula, hgr, hval, eVec, hUb]
    simp only [cx, cv, r] at *
    rw [← hvel]
    simp only [add_sub_cancel_left, smul_smul]
    rw [show (soundField B.P.C X)⁻¹ * (3 * soundField B.P.C X) = 3 by field_simp, sub_self]

end Background

end KineticTheory.Implosion

end
