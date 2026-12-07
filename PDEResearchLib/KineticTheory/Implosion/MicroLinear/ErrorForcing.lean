import PDEResearchLib.KineticTheory.Implosion.MicroLinear.MacroForcing

/-!
# §6.6: the error forcing

Helpers for (6.8e); the closed form `errorForcing_eq_ml` of `P_m[M₁^{−1/2}E_M]`,
`gsym_errorForcing` (its symbol bound), `deriv_errorForcing_le`, `error_estimate` (Theorem 6.3,
(6.8e)).
-/

open MeasureTheory Real Set Finset
open PDEResLib (bracket bracket_pos continuous_bracket one_le_bracket)
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-! ### Helpers for (6.8e) -/

/-- A sibling of `B` is `B` with another `R₀`. -/
theorem Sibling.eq_withR0_ml {B' : Background} (h : B.Sibling B') :
    B' = B.withR0 B'.R0 B'.one_le_R0 := by
  obtain ⟨hP, hχ⟩ := h
  cases B; cases B'
  simp only [withR0] at hP hχ ⊢
  subst hP hχ
  rfl

/-- `C̄_s ≲ 1`, uniformly in `s ≥ 0` and `R₀` (from `Cs_comparable`). -/
theorem Cs_le_uniform : ∃ K : ℝ, 0 < K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
    B'.Cs s X ≤ K := by
  obtain ⟨c, C, hc, hCs⟩ := B.Cs_comparable
  refine ⟨2 * |C| + 1, by positivity, fun B' hB s hs X => ?_⟩
  have hr1 := B.P.one_lt_r
  rw [hB.eq_withR0_ml] at ⊢
  have hR1 : 1 ≤ (B.withR0 B'.R0 B'.one_le_R0).Rs s := by
    unfold Rs
    have := B'.one_le_R0
    have : 1 ≤ Real.exp (s / (B.withR0 B'.R0 B'.one_le_R0).r) :=
      Real.one_le_exp (div_nonneg hs (by simp only [withR0, Background.r]; positivity))
    simp only [withR0] at *
    nlinarith
  have h := (hCs B'.R0 B'.one_le_R0 s hs X).2
  have h1 : bracket X ^ (-B.r + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith)
  have h2 : (B.withR0 B'.R0 B'.one_le_R0).Rs s ^ (-B.r + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hj := Real.rpow_nonneg (bracket_pos X).le (-B.r + 1)
  have hj2 := Real.rpow_nonneg ((B.withR0 B'.R0 B'.one_le_R0).Rs_pos s).le (-B.r + 1)
  calc _ ≤ C * (bracket X ^ (-B.r + 1) + (B.withR0 B'.R0 B'.one_le_R0).Rs s ^ (-B.r + 1)) := h
    _ ≤ |C| * (bracket X ^ (-B.r + 1) + (B.withR0 B'.R0 B'.one_le_R0).Rs s ^ (-B.r + 1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * 2 := by gcongr; linarith
    _ ≤ 2 * |C| + 1 := by linarith

/-- `∫ ⟨X⟩^p dX < ∞` on `ℝ³` for `p < −3`. -/
theorem lintegral_bracket_rpow_lt_top {p : ℝ} (hp : p < -3) :
    ∫⁻ X : Vel 3, ENNReal.ofReal (bracket X ^ p) < ⊤ := by
  have h := finite_integral_one_add_norm (E := Vel 3) (μ := volume) (r := -p)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  rw [neg_neg] at h
  have hK : ∀ X : Vel 3, bracket X ^ p ≤ (√2) ^ (-p) * (1 + ‖X‖) ^ p := by
    intro X
    have hj := bracket_pos X
    have h1 : (1 + ‖X‖) / √2 ≤ bracket X := by
      rw [div_le_iff₀ (by positivity)]
      unfold bracket
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (1 - ‖X‖), norm_nonneg X]
    calc bracket X ^ p ≤ ((1 + ‖X‖) / √2) ^ p :=
          Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)
            (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 hj) h1
      _ = (√2) ^ (-p) * (1 + ‖X‖) ^ p := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
          ring
  calc ∫⁻ X : Vel 3, ENNReal.ofReal (bracket X ^ p)
      ≤ ∫⁻ X : Vel 3, ENNReal.ofReal ((√2) ^ (-p)) * ENNReal.ofReal ((1 + ‖X‖) ^ p) :=
        lintegral_mono fun X => by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hK X)
    _ = ENNReal.ofReal ((√2) ^ (-p)) * ∫⁻ X : Vel 3, ENNReal.ofReal ((1 + ‖X‖) ^ p) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-! ### §6.6: the error forcing in closed form -/

/-- `∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), w⟫ * ⟪A (EuclideanSpace.single j (1 : ℝ)), w⟫`
equals `⟪w, A w⟫`. -/
theorem inner_sum_single_ml (w : Vel 3) (A : Vel 3 →L[ℝ] Vel 3) :
    ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), w⟫ * ⟪A (EuclideanSpace.single j (1 : ℝ)), w⟫ =
      ⟪w, A w⟫ := by
  have h : A w = ∑ j : Fin 3, w j • A (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [vec_eq_sum w]
    simp only [map_sum, map_smul]
  rw [h, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, EuclideanSpace.inner_single_left, real_inner_comm]
  simp

/-- `M₁^{−1/2} E_M` in closed form:
`(5/3) C̄_s³ M₁^{1/2} [(E_C − ⅓∇·Ū)|V̊|² + ⟪∇C̄_s, V̊⟫(|V̊|² − 3) + ⟪E_U, V̊⟫ + ⟪V̊, ∇Ū V̊⟫]`. -/
theorem sqrtM1_inv_errorM_eq (s : ℝ) (X V : Vel 3) :
    (√(B.M1 s X V))⁻¹ * B.errorM s X V = 5 / 3 * B.Cs s X ^ 3 * √(B.M1 s X V) *
      ((B.errorC s X - 1 / 3 * div3 B.Ubar X) * ‖B.Vring s X V‖ ^ 2 +
        ⟪gradient (B.Cs s) X, B.Vring s X V⟫ * (‖B.Vring s X V‖ ^ 2 - 3) +
        ⟪B.errorU s X, B.Vring s X V⟫ +
        ⟪B.Vring s X V, fderiv ℝ B.Ubar X (B.Vring s X V)⟫) := by
  rw [errorM_eq_poly, inner_sum_single_ml]
  set C := B.Cs s X with hCdef
  have hC : C ≠ 0 := (B.Cs_pos s X).ne'
  have hM : maxwellian (B.rhoS s X) (B.Ubar X) (B.thetaS s X) V = C ^ 3 * B.M1 s X V := by
    simp only [rhoS, M1, maxwellian]; ring
  have hq : √(B.M1 s X V) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X V)).ne'
  have hq2 : B.M1 s X V = √(B.M1 s X V) ^ 2 := (Real.sq_sqrt (B.M1_pos s X V).le).symm
  set w := V - B.Ubar X with hw
  set g := gradient (B.Cs s) X
  set A := fderiv ℝ B.Ubar X
  set EC := B.errorC s X with hEC
  set EU := B.errorU s X with hEU
  set D := div3 B.Ubar X with hD
  have e1 : B.cdot0 s X = C * (EC - 1 / 3 * D + B.cv) := by
    have e := B.errorC_formula s X
    rw [← hEC, ← hCdef, ← hD] at e
    rw [e]; field_simp; ring
  have e2 : B.eVec X = C • ((3 : ℝ) • g - EU) := by
    have e := B.errorU_formula s X
    rw [← hEU, ← hCdef] at e
    rw [e, smul_sub, smul_sub, smul_smul C C⁻¹, mul_inv_cancel₀ hC, one_smul]; abel
  have f5 : B.Vring s X V = C⁻¹ • w := rfl
  rw [hM, e1, e2, f5, hq2]
  simp only [inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

/-- `E_M φ ∈ L¹` for polynomially bounded `φ`. -/
theorem integrable_errorM_mul_ml (s : ℝ) (X : Vel 3) {φ : Vel 3 → ℝ} (hφ : PolyGrowth φ) :
    Integrable fun V => B.errorM s X V * φ V := by
  have hθ := B.thetaS_pos s X
  have hQ : PolyGrowth (fun V : Vel 3 => 5 / 3 * (B.Cs s X)⁻¹ ^ 3 *
      (B.cdot0 s X * ‖V - B.Ubar X‖ ^ 2 +
        ⟪gradient (B.Cs s) X, V - B.Ubar X⟫ * ‖V - B.Ubar X‖ ^ 2 -
        B.Cs s X * ⟪B.eVec X, V - B.Ubar X⟫ - B.Cs s X * B.cv * ‖V - B.Ubar X‖ ^ 2 +
        B.Cs s X * ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), V - B.Ubar X⟫ *
          ⟪fderiv ℝ B.Ubar X (EuclideanSpace.single j (1 : ℝ)), V - B.Ubar X⟫)) := by
    simp only [Fin.sum_univ_three]; poly_growth
  refine ((hQ.mul hφ).integrable_maxwellian_mul (ρ := B.rhoS s X) (u := B.Ubar X) hθ).congr
    (Filter.Eventually.of_forall fun V => ?_)
  simp only
  rw [errorM_eq_poly]; ring

/-- `∫ E_M (V − Ū)ⱼ = C̄_s⁴ E_{U,j}`. -/
theorem integral_errorM_mul_coord_ml (s : ℝ) (X : Vel 3) (j : Fin 3) :
    ∫ V, B.errorM s X V * (V - B.Ubar X) j = B.Cs s X ^ 4 * B.errorU s X j := by
  have hθ := B.thetaS_pos s X
  have hC := (B.Cs_pos s X).ne'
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
  have h1 := integral_inner (𝕜 := ℝ) hI (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h1
  have h2 : ∫ V, B.errorM s X V • (V - B.Ubar X) = B.Cs s X ^ 4 • B.errorU s X := by
    rw [errorU, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 hC), one_smul]
  rw [h2] at h1
  simp only [PiLp.smul_apply, smul_eq_mul] at h1
  rw [← h1]

/-- The macro coordinates of `M₁^{−1/2} E_M`: `⟨M₁^{−1/2}E_M, Φᵢ⟩ = C̄_s³ (3E_C, κ^{1/2}E_U,
6E_C/√6)ᵢ`. -/
theorem pairV_errorM_basis_ml (s : ℝ) (X : Vel 3) (i : Fin 5) :
    pairV (fun W => (√(B.M1 s X W))⁻¹ * B.errorM s X W) (B.basis i s X) =
      B.Cs s X ^ 3 * ![3 * B.errorC s X, √kappa * B.errorU s X 0, √kappa * B.errorU s X 1,
        √kappa * B.errorU s X 2, 6 * B.errorC s X / √6] i := by
  have hC := (B.Cs_pos s X).ne'
  have e : ∀ W, (√(B.M1 s X W))⁻¹ * B.errorM s X W * B.basis i s X W =
      B.errorM s X W * refPoly i (B.Vring s X W) := by
    intro W
    have hq : √(B.M1 s X W) ≠ 0 := (Real.sqrt_pos.2 (B.M1_pos s X W)).ne'
    simp only [basis]; field_simp
  unfold pairV
  simp_rw [e]
  have hI0 := B.integrable_errorM_mul_ml s X (PolyGrowth.const (1 : ℝ))
  simp only [mul_one] at hI0
  have h0 : ∫ V, B.errorM s X V = B.Cs s X ^ 3 * (3 * B.errorC s X) := by
    have h := (B.errorRho_eq s X)
    rw [← h.2, ← h.1, errorRho, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hC),
      one_mul]
  fin_cases i
  · simp [refPoly, h0]
  all_goals try (
    simp only [refPoly, Vring, PiLp.smul_apply, smul_eq_mul]
    simp_rw [show ∀ (j : Fin 3) (V : Vel 3), B.errorM s X V *
      (√kappa * ((B.Cs s X)⁻¹ * (V - B.Ubar X) j)) =
        √kappa * (B.Cs s X)⁻¹ * (B.errorM s X V * (V - B.Ubar X) j) from fun j V => by ring]
    rw [integral_const_mul, integral_errorM_mul_coord_ml]
    simp
    field_simp)
  have hP := B.integrable_errorM_mul_ml s X (φ := fun V => ‖V - B.Ubar X‖ ^ 2 / 3)
    (by
      have h : PolyGrowth (fun V : Vel 3 => ‖V - B.Ubar X‖ ^ 2 * 3⁻¹) := by poly_growth
      simpa [div_eq_mul_inv] using h)
  have h4 : ∫ V, B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3) =
      B.Cs s X ^ 5 * (3 * B.errorC s X) := by
    have h := (B.errorRho_eq s X)
    rw [← h.2, errorP, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 5 hC), one_mul]
  have e4 : ∀ V, B.errorM s X V * refPoly 4 (B.Vring s X V) =
      3 * kappa * (B.Cs s X)⁻¹ ^ 2 / √6 * (B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3)) -
        3 / √6 * B.errorM s X V := by
    intro V
    simp only [refPoly, Vring, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
    ring
  show ∫ V, B.errorM s X V * refPoly 4 (B.Vring s X V) = _
  simp_rw [e4]
  rw [integral_sub (hP.const_mul _) (hI0.const_mul _), integral_const_mul, integral_const_mul,
    h4, h0]
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold kappa
  field_simp
  simp
  field_simp
  ring

/-- **The error forcing in closed form** (BCGJVY §6.6, Lemma C.9):
`P_m[M₁^{−1/2}E_M] = (5/3) C̄_s³ M₁^{1/2} [⟪∇C̄_s, V̊⟫(|V̊|² − 3) + ⟪V̊, ∇Ū V̊⟫ − ⅓(∇·Ū)|V̊|²]`. -/
theorem errorForcing_eq_ml (s : ℝ) (X V : Vel 3) :
    B.errorForcing s X V = 5 / 3 * B.Cs s X ^ 3 * √(B.M1 s X V) *
      (⟪gradient (B.Cs s) X, B.Vring s X V⟫ * (‖B.Vring s X V‖ ^ 2 - 3) +
        ⟪B.Vring s X V, fderiv ℝ B.Ubar X (B.Vring s X V)⟫ -
        1 / 3 * div3 B.Ubar X * ‖B.Vring s X V‖ ^ 2) := by
  set h : PhaseFn := fun Y W => (√(B.M1 s Y W))⁻¹ * B.errorM s Y W with hh
  have c : ∀ i, pairV (h X) (B.basis i s X) = _ := B.pairV_errorM_basis_ml s X
  have c0 : pairV (h X) (B.basis 0 s X) = B.Cs s X ^ 3 * (3 * B.errorC s X) := by
    rw [c]; rfl
  have c1 : pairV (h X) (B.basis 1 s X) = B.Cs s X ^ 3 * (√kappa * B.errorU s X 0) := by
    rw [c]; rfl
  have c2 : pairV (h X) (B.basis 2 s X) = B.Cs s X ^ 3 * (√kappa * B.errorU s X 1) := by
    rw [c]; rfl
  have c3 : pairV (h X) (B.basis 3 s X) = B.Cs s X ^ 3 * (√kappa * B.errorU s X 2) := by
    rw [c]; rfl
  have c4 : pairV (h X) (B.basis 4 s X) = B.Cs s X ^ 3 * (6 * B.errorC s X / √6) := by
    rw [c]; rfl
  show h X V - ∑ i, pairV (h X) (B.basis i s X) * B.basis i s X V = _
  rw [Fin.sum_univ_five, c0, c1, c2, c3, c4]
  simp only [hh, basis, refPoly]
  rw [B.sqrtM1_inv_errorM_eq s X V]
  have hi : ⟪B.errorU s X, B.Vring s X V⟫ = ∑ j : Fin 3, B.errorU s X j * B.Vring s X V j := by
    simp [PiLp.inner_apply, mul_comm]
  have hn : ‖B.Vring s X V‖ ^ 2 = ∑ j : Fin 3, B.Vring s X V j ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [hi, Fin.sum_univ_three]
  have hk : √kappa ^ 2 = 5 / 3 := by rw [Real.sq_sqrt (by unfold kappa; norm_num)]; rfl
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk' : kappa = 5 / 3 := rfl
  rw [hk']
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3), h6]
  ring

/-- `B.errorForcing s` is jointly smooth. -/
theorem sm_errorForcing_ml (s : ℝ) : PhaseCalc.Sm (B.errorForcing s) := by
  have e : PhaseCalc.jt (B.errorForcing s) = fun p : Vel 3 × Vel 3 =>
      5 / 3 * B.Cs s p.1 ^ 3 * √(B.M1 s p.1 p.2) *
      (⟪gradient (B.Cs s) p.1, B.Vring s p.1 p.2⟫ * (‖B.Vring s p.1 p.2‖ ^ 2 - 3) +
        ⟪B.Vring s p.1 p.2, fderiv ℝ B.Ubar p.1 (B.Vring s p.1 p.2)⟫ -
        1 / 3 * div3 B.Ubar p.1 * ‖B.Vring s p.1 p.2‖ ^ 2) :=
    funext fun p => B.errorForcing_eq_ml s p.1 p.2
  unfold PhaseCalc.Sm; rw [e]
  have hv : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B.Vring s p.1 p.2) := SpAux.contDiff_Vring B s
  have hD := SpAux.contDiff_div3 B
  have hg := contDiff_gradient (SpAux.contDiff_Cs B s)
  have hA : ContDiff ℝ ∞ (fun Y => fderiv ℝ B.Ubar Y) :=
    B.contDiff_Ubar.fderiv_right (m := ∞) le_rfl
  have hC := SpAux.contDiff_Cs B s
  have hS : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => √(B.M1 s p.1 p.2)) := FMAux.sm_sqrtM1 B s
  have hI : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ⟪q.1, q.2⟫) := contDiff_inner
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

open SymCalc in
/-- `P_m[M₁^{−1/2}E_M]` is a symbol of order `⟨X⟩^{−r} C̄_s³ ⟨V̊⟩³ M₁^{1/2}` at the Gaussian
scales (Lemma C.9 + the calculus). -/
theorem gsym_errorForcing : GaussSym B Wt
    (fun j X V => bracket X ^ (-B.r) * j.1.Cs j.2 X ^ 3 * jv j X V ^ 3 * √(j.1.M1 j.2 X V))
    (fun j => j.1.errorForcing j.2) := by
  have hR : ∀ X : Vel 3, 0 ≤ bracket X ^ (-B.r) := fun X =>
      (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have up : ∀ j (X : Vel 3) V, bracket X ^ (-B.r) * jv j X V ^ 2 ≤ 1 * (bracket X ^ (-B.r) *
      jv j X V ^ 3) :=
    fun j X V => by
      rw [one_mul, pow_succ _ 2, ← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (hR X) (pow_nonneg (jv_pos j X V).le 2))
        (one_le_jv j X V)
  have hq := (gsym_normSq B Wt).sub ((gsym_one_le B Wt 2).const_mul 3)
  have T1 := PhaseSpace.IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    (((gsym_gradCs B Wt (gX_adm Wt) l).mul (gsym_Vring B Wt l)).mul hq).mono
      (m' := fun j X V => bracket X ^ (-B.r) * jv j X V ^ 3) zero_le_one
      fun _ _ _ _ => le_of_eq (by ring)
  have T2 := PhaseSpace.IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    PhaseSpace.IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    (((gsym_Vring B Wt k).mul (gsym_dUbar B Wt (gX_adm Wt) k l)).mul (gsym_Vring B Wt l)).mono
      (m' := fun j X V => bracket X ^ (-B.r) * jv j X V ^ 3) zero_le_one
      fun j _ X V => (le_of_eq (by ring)).trans (up j X V)
  have T3 := ((gsym_div B Wt (gX_adm Wt)).mul (gsym_normSq B Wt)).mono
      (m' := fun j X V => bracket X ^ (-B.r) * jv j X V ^ 3) zero_le_one fun j _ X V => up j X V
  have H := ((((sym_Cs B Wt (b := gV) (gX_adm Wt)).pow' 3).mul (gsym_sqrtM1 B Wt)).mul
    ((T1.add T2).sub (T3.const_mul (1 / 3)))).const_mul (5 / 3)
  refine (H.congr fun j _ X V => ?_).congr_order fun j _ X V => by ring
  rw [errorForcing_eq_ml, inner_apply_sum]
  simp only [vr, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- **The weighted derivatives of the error forcing** (BCGJVY §6.6, first displays): by Lemma C.9,
`M₁^{−1/2}E_M = C̄_s³ M₁^{1/2} p₃(s, X, V̊)` with `p₃` a class `F^{−r}` polynomial of degree 3 in
`V̊`, and so is its micro part; with Corollary C.7, (C.21) and Lemma C.2 (4),
`|D_{α,β} P_m[M₁^{−1/2}E_M]| ≲ ⟨X⟩^{−r} C̄_s³ ⟨V̊⟩^N M₁^{1/2}`. -/
theorem deriv_errorForcing_le (α β : MI) : ∃ (N : ℕ) (C : ℝ), ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ X V, |B'.Dab Wt s α β (B'.errorForcing s) X V| ≤
      C * bracket X ^ (-B.r) * B'.Cs s X ^ 3 * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := by
  obtain ⟨C, -, h⟩ := (B.gsym_errorForcing Wt).Dab_le α β
  refine ⟨β.abs + 2 * α.abs + 3, C, fun B' hB' s hs X V => (h B' hB' s hs X V).trans ?_⟩
  simp only [SymCalc.jv, SymCalc.vr]; rw [pow_add]; ring_nf; rfl

/-- The `(α, β)` term of (6.8e): `∫⟨X⟩^η ∫ |D_{α,β}P_m[M₁^{−1/2}E_M]|²/Λ ≤ T` uniformly. -/
theorem errorForcing_lam_bound (hQ : TransportAdmissible Q B.r) (hr : B.r < 3 / 2) {η : ℝ}
    (hη : η ≤ etaBar B.r) (N : ℕ) (C : ℝ) : ∃ T : ℝ≥0∞, T < ⊤ ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal ((|C| * bracket X ^ (-B.r) *
        B'.Cs s X ^ 3 * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)) ^ 2 / B'.Lam Q s X V) ≤ T :=
            by
  obtain ⟨K, hK, hKs⟩ := B.Cs_le_uniform
  have hγ3 := hQ.γ_le_three
  have hg0 : 0 ≤ Q.gain := by linarith [hQ.three_lt_gain]
  have hp : η - 2 * B.r < -3 := by unfold etaBar at hη; linarith
  set A := C ^ 2 * K ^ (3 - Q.γ)
  refine ⟨ENNReal.ofReal A * (∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W)) *
    ∫⁻ X : Vel 3, ENNReal.ofReal (bracket X ^ (η - 2 * B.r)),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (FMAux.lintegral_bracket_pow_mu_lt_top N)) (lintegral_bracket_rpow_lt_top hp),
          fun B' hB s hs => ?_⟩
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (FMAux.lintegral_bracket_pow_mu_lt_top N).ne)]
  refine lintegral_mono fun X => ?_
  have hc := B'.Cs_pos s X
  set c := B'.Cs s X
  set U := B'.Ubar X
  have hj := bracket_pos X
  -- the velocity integral
  have hV : ∫⁻ V, ENNReal.ofReal ((|C| * bracket X ^ (-B.r) * c ^ 3 * bracket (B'.Vring s X V) ^ N *
      √(B'.M1 s X V)) ^ 2 / B'.Lam Q s X V) ≤ ENNReal.ofReal (A * bracket X ^ (-2 * B.r)) *
      ∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W) := by
    rw [FMAux.lintegral_affine hc U, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun W => ?_
    have hVr : B'.Vring s X (U + c • W) = W := by
      simp only [Vring, c, U, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hM : B'.M1 s X (U + c • W) = c⁻¹ ^ 3 * mu W := by rw [M1_eq_mu, hVr]
    have hmu : 0 ≤ mu W := by unfold mu maxwellian; positivity
    have hL : B'.Lam Q s X (U + c • W) = c ^ (Q.γ + 3) * bracket W ^ Q.gain := by
      rw [Lam, hVr]
    rw [hVr, hM, hL, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hjW := bracket_pos W
    have hgain : 1 ≤ bracket W ^ Q.gain := Real.one_le_rpow (one_le_bracket W) hg0
    have hKc : K ^ (Q.γ - 3) ≤ c ^ (Q.γ - 3) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) (Set.mem_Ioi.2 hc)
        (Set.mem_Ioi.2 hK) (hKs B' hB s hs X)
    have e6 : c ^ (Q.γ + 3) = c ^ 6 * c ^ (Q.γ - 3) := by
      rw [show Q.γ + 3 = ((6 : ℕ) : ℝ) + (Q.γ - 3) by push_cast; ring,
        Real.rpow_add hc ((6 : ℕ) : ℝ) (Q.γ - 3), Real.rpow_natCast]
    have hKK : K ^ (3 - Q.γ) * K ^ (Q.γ - 3) = 1 := by
      rw [← Real.rpow_add hK]; norm_num
    have hK0 : 0 < K ^ (Q.γ - 3) := Real.rpow_pos_of_pos hK _
    set num := (|C| * bracket X ^ (-B.r) * c ^ 3 * bracket W ^ N * √(c⁻¹ ^ 3 * mu W)) ^ 2
    have hnum : num = C ^ 2 * bracket X ^ (-2 * B.r) * c ^ 3 * bracket W ^ (2 * N) * mu W := by
      have hrpow : (bracket X ^ (-B.r)) ^ 2 = bracket X ^ (-2 * B.r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; congr 1; push_cast; ring
      simp only [num]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, hrpow]
      field_simp
      ring
    have hden : c ^ 6 * K ^ (Q.γ - 3) ≤ c ^ (Q.γ + 3) * bracket W ^ Q.gain := by
      rw [e6]
      calc c ^ 6 * K ^ (Q.γ - 3) ≤ c ^ 6 * c ^ (Q.γ - 3) := by gcongr
        _ = c ^ 6 * c ^ (Q.γ - 3) * 1 := (mul_one _).symm
        _ ≤ c ^ 6 * c ^ (Q.γ - 3) * bracket W ^ Q.gain := by gcongr
    calc c ^ 3 * (num / (c ^ (Q.γ + 3) * bracket W ^ Q.gain))
        ≤ c ^ 3 * (num / (c ^ 6 * K ^ (Q.γ - 3))) := by
          gcongr
      _ = A * bracket X ^ (-2 * B.r) * (bracket W ^ (2 * N) * mu W) := by
          rw [hnum]
          simp only [A]
          rw [eq_inv_of_mul_eq_one_left hKK]
          field_simp
  -- the spatial integral
  calc ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal ((|C| * bracket X ^ (-B.r) * c ^ 3 *
        bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)) ^ 2 / B'.Lam Q s X V)
      ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (A * bracket X ^ (-2 * B.r)) *
          ∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W)) := by gcongr
    _ = ENNReal.ofReal A * (∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W)) *
          ENNReal.ofReal (bracket X ^ (η - 2 * B.r)) := by
        have hA : 0 ≤ A := by positivity
        rw [ENNReal.ofReal_mul hA, show η - 2 * B.r = η + -2 * B.r by ring,
          Real.rpow_add hj, ENNReal.ofReal_mul (Real.rpow_nonneg hj.le _)]
        ring

/-- **BCGJVY Theorem 6.3, (6.8e)**: `|⟨P_m[M₁^{−1/2}E_M], F̃_m⟩_{Y^k_η}| ≲ ‖F̃_m‖_{Y^k_{Λ,η}}`
for `η ≤ η̄` (uses `r < 3/2`, `γ ≤ 3`). -/
theorem error_estimate (hQ : TransportAdmissible Q B.r) (hr : B.r < 3 / 2) (k : ℕ) {η : ℝ}
    (hη : η ≤ etaBar B.r) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      |B'.YkInner Wt s ν k η (B'.errorForcing s) g| ≤ C * B'.YkLamNorm Q Wt s ν k η g := by
  have _hν := hν1
  obtain ⟨Cσ, hCσ, hpair⟩ := abs_pairing_le_lam Q
  have hd := fun p : MI × MI => B.deriv_errorForcing_le Wt p.1 p.2
  choose N Cd hNC using hd
  have hT := fun p : MI × MI => B.errorForcing_lam_bound Q hQ hr hη (N p) (Cd p)
  choose T hTfin hT using hT
  set a : MI × MI → ℝ := fun p : MI × MI => √((T p).toReal * Cσ)
  set S := ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2
  refine ⟨(∑ p ∈ miPairs k, a p) * √S, fun B' hB s hs g hg => ?_⟩
  set l : MI × MI → ℝ := fun p : MI × MI => (B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g)).toReal
  have hlfin : ∀ p : MI × MI, B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g) < ⊤ := fun p =>
    B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs
  -- the `(α, β)` terms
  have hp : ∀ p : MI × MI, |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 (B'.errorForcing s) X V *
      B'.Dab Wt s p.1 p.2 g X V| ≤ a p * √(l p) := by
    intro p
    have hreg := B'.isPhaseRegular_Dab Wt hg hs p.1 p.2
    have hG : Continuous fun q : Vel 3 × Vel 3 => |Cd p| * bracket q.1 ^ (-B.r) *
        B'.Cs s q.1 ^ 3 * bracket (B'.Vring s q.1 q.2) ^ N p * √(B'.M1 s q.1 q.2) := by
      have hC := B'.continuous_Cs_ml s
      have hU := B'.continuous_Ubar_ml
      have hVr : Continuous fun q : Vel 3 × Vel 3 => B'.Vring s q.1 q.2 := by
        unfold Vring
        exact ((hC.comp continuous_fst).inv₀ fun q => (B'.Cs_pos s q.1).ne').smul
          (continuous_snd.sub (hU.comp continuous_fst))
      exact ((((continuous_const.mul ((continuous_bracket.rpow_const fun X =>
        Or.inl (bracket_pos X).ne').comp continuous_fst)).mul ((hC.comp continuous_fst).pow 3)).mul
        ((continuous_bracket.comp hVr).pow _)).mul (B'.continuous_M1_ml s).sqrt)
    have hfG : ∀ (X : Vel 3) V, |B'.Dab Wt s p.1 p.2 (B'.errorForcing s) X V| ≤ |Cd p| *
        bracket X ^ (-B.r) *
        B'.Cs s X ^ 3 * bracket (B'.Vring s X V) ^ N p * √(B'.M1 s X V) := by
      intro X V
      refine (hNC p B' hB s hs X V).trans ?_
      have h0 : 0 ≤ bracket X ^ (-B.r) * B'.Cs s X ^ 3 * bracket (B'.Vring s X V) ^ N p *
          √(B'.M1 s X V) := by
        have := (B'.Cs_pos s X).le
        have := (bracket_pos (B'.Vring s X V)).le
        have := Real.rpow_nonneg (bracket_pos X).le (-B.r)
        positivity
      have := mul_le_mul_of_nonneg_right (le_abs_self (Cd p)) h0
      simpa only [mul_assoc] using this
    have h1 := hpair B' s η _ _ _ hreg hG hfG
    have h2 := h1.trans (mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow (hT p B' hB s hs) (by norm_num)) zero_le)
    have hne : (T p) ^ (1 / 2 : ℝ) * (ENNReal.ofReal Cσ *
        B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hTfin p).ne)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlfin p).ne))
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hne).1 h2
    refine h3.trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCσ.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [a, l]
    rw [← Real.sqrt_mul (ENNReal.toReal_nonneg), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  -- summation over `(α, β)`
  have hc : ∀ p : MI × MI, 0 ≤ yCoeff ν k p.1 p.2 := fun p => yCoeff_nonneg_ml hν k p.1 p.2
  have ha : ∀ p : MI × MI, 0 ≤ a p := fun p => Real.sqrt_nonneg _
  have hl : ∀ p : MI × MI, 0 ≤ l p := fun p => ENNReal.toReal_nonneg
  have hsum : (B'.YkLamNormSq Q Wt s ν k η g).toReal =
      ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * l p := by
    unfold YkLamNormSq
    rw [ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlfin p).ne]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc p)]
  have hCS : ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * √(l p) ≤
      √S * √(∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * l p) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => hc p)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq (miPairs k) (fun p => √(yCoeff ν k p.1 p.2))
      (fun p => √(yCoeff ν k p.1 p.2) * √(l p))
    have e : ∀ p : MI × MI, √(yCoeff ν k p.1 p.2) * (√(yCoeff ν k p.1 p.2) * √(l p)) =
        yCoeff ν k p.1 p.2 * √(l p) := fun p => by rw [← mul_assoc, Real.mul_self_sqrt (hc p)]
    simp only [mul_pow, Real.sq_sqrt (hc _), Real.sq_sqrt (hl _), e] at this
    exact this
  have hA : ∀ p ∈ miPairs k, a p ≤ ∑ q ∈ miPairs k, a q := fun p hp =>
    Finset.single_le_sum (fun q _ => ha q) hp
  unfold YkInner
  calc |∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * ∫ X, bracket X ^ η * ∫ V,
        B'.Dab Wt s p.1 p.2 (B'.errorForcing s) X V * B'.Dab Wt s p.1 p.2 g X V|
      ≤ ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * (a p * √(l p)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_of_nonneg (hc p)]
        exact mul_le_mul_of_nonneg_left (hp p) (hc p)
    _ ≤ ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * ((∑ q ∈ miPairs k, a q) * √(l p)) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hA p hp) (Real.sqrt_nonneg _)) (hc p)
    _ = (∑ q ∈ miPairs k, a q) * ∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * √(l p) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring
    _ ≤ (∑ q ∈ miPairs k, a q) * (√S * √(∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * l p)) :=
        mul_le_mul_of_nonneg_left hCS (Finset.sum_nonneg fun q _ => ha q)
    _ = (∑ p ∈ miPairs k, a p) * √S * B'.YkLamNorm Q Wt s ν k η g := by
        rw [YkLamNorm, hsum]; ring

end Background

end KineticTheory.Implosion
