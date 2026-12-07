import PDEResearchLib.KineticTheory.Implosion.Spaces.Commutators

/-!
# `d_M` and `d̃_M`: Lemma C.10 (C.16)

The closed forms of `d_M`, `d̃_M` (`SpAux.dM_eq`, `SpAux.dMtilde_eq`), their symbols
(`sym_dM`, `sym_dMtilde`) and those of the coefficients `∇C̄_s`, `∂ₗŪₖ`, `∇·Ū`, `E_C`, `E_U`
(section `SymCalc`), and `deriv_dM_le` (C.16). BCGJVY Appendix C.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos bracket_rpow_sub_nat)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

/-! ### `d_M` and `d̃_M` in closed form (auxiliary) -/

namespace SpAux

open FluidEquations.CompressibleEuler.Implosion (div3)

/-- `muConst` is positive. -/
theorem muConst_pos : 0 < muConst := by unfold muConst; positivity

/-- `log M₁ = log K − 3 log C̄_s − (5/6) C̄_s⁻² |V − Ū|²`. -/
theorem log_M1_eq (B' : Background) (s : ℝ) (X V : Vel 3) :
    Real.log (B'.M1 s X V) = Real.log muConst - 3 * Real.log (B'.Cs s X) +
      -(5 / 6) * ((B'.Cs s X)⁻¹ ^ 2 * ‖V - B'.Ubar X‖ ^ 2) := by
  have hC := B'.Cs_pos s X
  have h : B'.M1 s X V = muConst * (B'.Cs s X)⁻¹ ^ 3 *
      Real.exp (-(5 / 6) * ((B'.Cs s X)⁻¹ ^ 2 * ‖V - B'.Ubar X‖ ^ 2)) := by
    have hM : B'.M s X V = B'.rhoS s X * B'.M1 s X V := by unfold M M1 maxwellian; ring
    rw [rhoS] at hM
    rw [show B'.M1 s X V = (B'.Cs s X ^ 3)⁻¹ * B'.M s X V by rw [hM]; field_simp, M_eq_exp,
      inv_pow]
    ring
  rw [h, Real.log_mul (by have := muConst_pos; positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul muConst_pos.ne' (by positivity), Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- The derivative of `log M₁` along a line `(s + tσ, X + tξ, V + tζ)`. -/
theorem hasDerivAt_logM1_line (B' : Background) (s σ : ℝ) (X V ξ ζ : Vel 3) :
    HasDerivAt (fun t : ℝ => Real.log (B'.M1 (s + t * σ) (X + t • ξ) (V + t • ζ)))
      (-3 * (B'.Cs s X)⁻¹ * fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, X) (σ, ξ) +
        5 / 3 * (B'.Cs s X)⁻¹ ^ 3 * fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, X) (σ, ξ) *
          ‖V - B'.Ubar X‖ ^ 2 -
        5 / 3 * (B'.Cs s X)⁻¹ ^ 2 * ⟪V - B'.Ubar X, ζ - fderiv ℝ B'.Ubar X ξ⟫) 0 := by
  set LC := fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, X) with hLC
  set A := fderiv ℝ B'.Ubar X with hA
  have hCd : HasFDerivAt (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) LC (s, X) := B'.hasFDerivAt_Cs s X
  have hUd : HasFDerivAt B'.Ubar A X :=
    (B'.contDiff_Ubar.differentiable (by simp) _).hasFDerivAt
  have hs : HasDerivAt (fun t : ℝ => s + t * σ) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add s
  have hl : HasDerivAt (fun t : ℝ => (s + t * σ, X + t • ξ)) (σ, ξ) 0 :=
    hs.prodMk (hasDerivAt_line X ξ)
  have hpt : ((s, X) : ℝ × Vel 3) = (s + 0 * σ, X + (0 : ℝ) • ξ) := by simp
  have hC : HasDerivAt (fun t : ℝ => B'.Cs (s + t * σ) (X + t • ξ)) (LC (σ, ξ)) 0 := by
    have h := hCd.comp_hasDerivAt_of_eq 0 hl hpt; exact h
  have hU : HasDerivAt (fun t : ℝ => B'.Ubar (X + t • ξ)) (A ξ) 0 := by
    have h := hUd.comp_hasDerivAt_of_eq 0 (hasDerivAt_line X ξ)
      (by simp only [zero_smul, add_zero])
    exact h
  have hW : HasDerivAt (fun t : ℝ => V + t • ζ - B'.Ubar (X + t • ξ)) (ζ - A ξ) 0 :=
    (hasDerivAt_line V ζ).sub hU
  have hC0 : B'.Cs (s + 0 * σ) (X + (0 : ℝ) • ξ) ≠ 0 := by simpa using (B'.Cs_pos s X).ne'
  have hall := ((((hC.log hC0).const_mul (3 : ℝ)).const_sub (Real.log muConst)).add
    ((((hC.inv hC0).pow 2).mul hW.norm_sq).const_mul (-(5 / 6) : ℝ)))
  have he : (fun t => Real.log (B'.M1 (s + t * σ) (X + t • ξ) (V + t • ζ))) = fun t =>
      Real.log muConst - 3 * Real.log (B'.Cs (s + t * σ) (X + t • ξ)) +
        -(5 / 6) * ((B'.Cs (s + t * σ) (X + t • ξ))⁻¹ ^ 2 *
          ‖V + t • ζ - B'.Ubar (X + t • ξ)‖ ^ 2) := by
    funext t; rw [log_M1_eq]
  rw [he]
  refine hall.congr_deriv ?_
  have hCp := (B'.Cs_pos s X).ne'
  simp only [zero_mul, add_zero, zero_smul, Pi.inv_apply, Pi.pow_apply]
  norm_num
  field_simp
  ring

/-- **`d_M` in closed form**: `2d_M = −3E_C + ∇·Ū + ⟪−8∇C̄_s + (5/3)E_U, V̊⟫
+ (5/3)(E_C − ⅓∇·Ū)|V̊|² + (5/3)|V̊|²⟪∇C̄_s, V̊⟫ + (5/3)⟪V̊, ∇Ū V̊⟫`. -/
theorem dM_eq (B' : Background) (s : ℝ) (X V : Vel 3) :
    B'.dM s X V = 1 / 2 * (-3 * B'.errorC s X + div3 B'.Ubar X +
      ⟪(-8 : ℝ) • gradient (B'.Cs s) X + (5 / 3 : ℝ) • B'.errorU s X, B'.Vring s X V⟫ +
      5 / 3 * (B'.errorC s X - 1 / 3 * div3 B'.Ubar X) * ‖B'.Vring s X V‖ ^ 2 +
      ‖B'.Vring s X V‖ ^ 2 * ⟪(5 / 3 : ℝ) • gradient (B'.Cs s) X, B'.Vring s X V⟫ +
      ⟪B'.Vring s X V, ((5 / 3 : ℝ) • fderiv ℝ B'.Ubar X) (B'.Vring s X V)⟫) := by
  have hdiff : DifferentiableAt ℝ (unc3 fun τ Y W => Real.log (B'.M1 τ Y W)) (s, X, V) := by
    have h : ContDiff ℝ ∞ (unc3 fun τ Y W => Real.log (B'.M1 τ Y W)) :=
      B'.contDiff_M1.log fun p => (B'.M1_pos p.1 p.2.1 p.2.2).ne'
    exact h.differentiable (by simp) _
  have h1 : B'.dM s X V = 1 / 2 * ssDeriv B'.cx B'.cv (fun τ Y W => Real.log (B'.M1 τ Y W))
      s X V + 3 / 2 * B'.cv := by
    simp only [dM, transport, ssDeriv, add_comm V]; ring
  have hl := hasDerivAt_logM1_line B' s 1 X V (B'.cx • X + V) (B'.cv • V)
  simp only [mul_one] at hl
  rw [h1, ssDeriv_eq_line hdiff, hl.deriv]
  set C := B'.Cs s X with hCdef
  have hC : C ≠ 0 := (B'.Cs_pos s X).ne'
  set w := V - B'.Ubar X with hw
  set LC := fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, X) with hLC
  set A := fderiv ℝ B'.Ubar X with hA
  set g := gradient (B'.Cs s) X with hg
  set EC := B'.errorC s X with hEC
  set EU := B'.errorU s X with hEU
  set D := div3 B'.Ubar X with hD
  have hV : V = B'.Ubar X + w := by simp [w]
  have f1 : LC (1, B'.cx • X + V) = C * (EC - 1 / 3 * D + B'.cv) + ⟪g, w⟫ := by
    have e := B'.errorC_formula s X
    rw [← hEC, ← hCdef, ← hD] at e
    have e2 : B'.cdot0 s X = C * (EC - 1 / 3 * D + B'.cv) := by rw [e]; field_simp; ring
    rw [hg, inner_gradient_Cs, ← hLC, ← e2, cdot0, ← hLC, ← map_add]
    congr 1; ext <;> simp [hV]; abel
  have f3 : B'.cv • V - A (B'.cx • X + V) = C • ((3 : ℝ) • g - EU) + B'.cv • w - A w := by
    have e := B'.errorU_formula s X
    rw [← hEU, ← hCdef, ← hg] at e
    have e2 : B'.eVec X = C • ((3 : ℝ) • g - EU) := by
      rw [e, smul_sub, smul_sub, smul_smul C C⁻¹, mul_inv_cancel₀ hC, one_smul]; abel
    rw [← e2, eVec, ← hA]
    conv_lhs => rw [hV]
    rw [show B'.cx • X + (B'.Ubar X + w) = (B'.cx • X + B'.Ubar X) + w by abel, map_add,
      smul_add]
    abel
  have f5 : B'.Vring s X V = C⁻¹ • w := rfl
  rw [f1, f3, f5]
  simp only [inner_add_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, map_smul, norm_smul,
    smul_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm w g, real_inner_comm w EU]
  field_simp
  ring

/-- **`d̃_M` in closed form**. -/
theorem dMtilde_eq (B' : Background) (s : ℝ) (X V : Vel 3) :
    B'.dMtilde s X V = -(1 / 2) * ((-3 + 5 / 3 * ‖B'.Vring s X V‖ ^ 2) *
      ((B'.Cs s X)⁻¹ * ⟪gradient (B'.Cs s) X, B'.Ubar X⟫ +
        ⟪gradient (B'.Cs s) X, B'.Vring s X V⟫) +
      5 / 3 * ((B'.Cs s X)⁻¹ * ⟪B'.Vring s X V, fderiv ℝ B'.Ubar X (B'.Ubar X)⟫) +
      5 / 3 * ⟪B'.Vring s X V, fderiv ℝ B'.Ubar X (B'.Vring s X V)⟫) := by
  have hc : ContDiff ℝ ∞ (unc3 fun τ Y W => Real.log (B'.M1 τ Y W)) :=
    B'.contDiff_M1.log fun p => (B'.M1_pos p.1 p.2.1 p.2.2).ne'
  have hd : DifferentiableAt ℝ (fun Y => Real.log (B'.M1 s Y V)) X := by
    have h : ContDiff ℝ ∞ ((unc3 fun τ Y W => Real.log (B'.M1 τ Y W)) ∘
        fun Y : Vel 3 => (s, Y, V)) :=
      hc.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have h2 := h.differentiable (by simp) X
    exact h2
  have h1 : freeTransport (fun Y W => Real.log (B'.M1 s Y W)) X V =
      deriv (fun t : ℝ => Real.log (B'.M1 s (X + t • V) V)) 0 := by
    unfold freeTransport
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line X V) (by simp)
    exact h.deriv.symm
  have hl := hasDerivAt_logM1_line B' s 0 X V V 0
  simp only [mul_zero, add_zero, smul_zero] at hl
  rw [dMtilde, h1, hl.deriv]
  set C := B'.Cs s X with hCdef
  have hC : C ≠ 0 := (B'.Cs_pos s X).ne'
  set w := V - B'.Ubar X with hw
  set A := fderiv ℝ B'.Ubar X with hA
  set g := gradient (B'.Cs s) X with hg
  have hV : V = B'.Ubar X + w := by simp [w]
  have f1 : fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, X) (0, V) =
      ⟪g, B'.Ubar X⟫ + ⟪g, w⟫ := by
    rw [hg, ← inner_add_right, ← hV, inner_gradient_Cs]
  have f2 : (0 : Vel 3) - A V = -(A (B'.Ubar X) + A w) := by
    rw [zero_sub, ← map_add, ← hV]
  have f5 : B'.Vring s X V = C⁻¹ • w := rfl
  rw [f1, f2, f5]
  simp only [inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- `E_C(s, ·)` is smooth. -/
theorem contDiff_errorC (B' : Background) (s : ℝ) : ContDiff ℝ ∞ (B'.errorC s) := by
  have e : B'.errorC s = fun Y => (B'.Cs s Y)⁻¹ *
      fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, Y) (1, B'.cx • Y + B'.Ubar Y) +
      1 / 3 * traceCLM (fderiv ℝ B'.Ubar Y) - B'.cv := by
    funext Y; rw [errorC_formula, cdot0, div3_eq_traceCLM]
  rw [e]
  have h1 : ContDiff ℝ ∞ (fun Y : Vel 3 =>
      fderiv ℝ (fun p : ℝ × Vel 3 => B'.Cs p.1 p.2) (s, Y)) :=
    (B'.contDiff_Cs.fderiv_right (m := ∞) le_rfl).comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun Y : Vel 3 => ((1 : ℝ), B'.cx • Y + B'.Ubar Y)) :=
    contDiff_const.prodMk ((contDiff_id.const_smul _).add B'.contDiff_Ubar)
  have h3 : ContDiff ℝ ∞ (fun Y => traceCLM (fderiv ℝ B'.Ubar Y)) :=
    traceCLM.contDiff.comp (B'.contDiff_Ubar.fderiv_right (m := ∞) le_rfl)
  exact ((((Background.SpAux.contDiff_Cs B' s).inv fun Y => (B'.Cs_pos s Y).ne').mul
    (h1.clm_apply h2)).add (contDiff_const.mul h3)).sub contDiff_const

/-- `E_U(s, ·)` is smooth. -/
theorem contDiff_errorU (B' : Background) (s : ℝ) : ContDiff ℝ ∞ (B'.errorU s) := by
  have e : B'.errorU s = fun Y => (3 : ℝ) • gradient (B'.Cs s) Y - (B'.Cs s Y)⁻¹ •
      (B'.cv • B'.Ubar Y - fderiv ℝ B'.Ubar Y (B'.cx • Y + B'.Ubar Y)) := by
    funext Y; rw [errorU_formula, eVec]
  rw [e]
  exact ((contDiff_gradient (Background.SpAux.contDiff_Cs B' s)).const_smul _).sub
    (((Background.SpAux.contDiff_Cs B' s).inv fun Y => (B'.Cs_pos s Y).ne').smul
      ((B'.contDiff_Ubar.const_smul _).sub ((B'.contDiff_Ubar.fderiv_right (m := ∞) le_rfl
        ).clm_apply ((contDiff_id.const_smul _).add B'.contDiff_Ubar))))

/-- `∇·Ū` is smooth. -/
theorem contDiff_div3 (B' : Background) : ContDiff ℝ ∞ (div3 B'.Ubar) := by
  have e : div3 B'.Ubar = fun Y => traceCLM (fderiv ℝ B'.Ubar Y) :=
    funext fun Y => div3_eq_traceCLM _ _
  rw [e]
  exact traceCLM.contDiff.comp (B'.contDiff_Ubar.fderiv_right (m := ∞) le_rfl)

/-- The coefficients of `d_M` are `O(⟨X⟩^{−r})` with all derivatives in the class. -/
theorem coef_bounds_r (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
    ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (B'.errorC s) X‖ ≤ K * bracket X ^ (-B.r) * (bracket X)⁻¹ ^ i ∧
      ‖iteratedFDeriv ℝ i (B'.errorU s) X‖ ≤ K * bracket X ^ (-B.r) * (bracket X)⁻¹ ^ i ∧
      ‖iteratedFDeriv ℝ i (fun Y => gradient (B'.Cs s) Y) X‖ ≤
        K * bracket X ^ (-B.r) * (bracket X)⁻¹ ^ i ∧
      ‖iteratedFDeriv ℝ i (fun Y => fderiv ℝ B'.Ubar Y) X‖ ≤
        K * bracket X ^ (-B.r) * (bracket X)⁻¹ ^ i ∧
      ‖iteratedFDeriv ℝ i (div3 B'.Ubar) X‖ ≤ K * bracket X ^ (-B.r) * (bracket X)⁻¹ ^ i := by
  choose Ke hKe using B.errorC_errorU_deriv_le
  obtain ⟨Cd, hCd0, hCd⟩ := B.Cs_deriv_le_uniform (n + 1)
  choose Kv hKv using B.P.vel_decay
  set L := ‖traceCLM‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg (traceCLM : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] ℝ)
  set SE := ∑ i ∈ Finset.range (n + 1), |Ke i| with hSE
  set SV := ∑ i ∈ Finset.range (n + 2), |Kv i| with hSV
  have hSE' : ∀ i ≤ n, |Ke i| ≤ SE := fun i hi => Finset.single_le_sum
    (f := fun i => |Ke i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hSV' : ∀ i ≤ n + 1, |Kv i| ≤ SV := fun i hi => Finset.single_le_sum
    (f := fun i => |Kv i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hSE0 : 0 ≤ SE := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨SE + Cd + (1 + L) * SV, by positivity, fun B' hB' s hs X i hi => ?_⟩
  have hJ := bracket_pos X
  set w := bracket X ^ (-B.r) * (bracket X)⁻¹ ^ i with hw
  have hw0 : 0 ≤ w := by positivity
  have hwr : ∀ a : ℝ, bracket X ^ (a - i) = bracket X ^ a * (bracket X)⁻¹ ^ i := fun a =>
    bracket_rpow_sub_nat X a i
  have hUb : B'.Ubar = velField B.P.U := by
    funext Y; simp [Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel, hB'.1]
  have hK1 : SE ≤ SE + Cd + (1 + L) * SV := by nlinarith
  have hK2 : Cd ≤ SE + Cd + (1 + L) * SV := by nlinarith
  have hK3 : SV ≤ SE + Cd + (1 + L) * SV := by nlinarith
  have hK4 : L * SV ≤ SE + Cd + (1 + L) * SV := by nlinarith
  -- the errors
  have hE := hKe i B'.R0 B'.one_le_R0 s hs X
  rw [← sibling_eq B hB'] at hE
  have hind : Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X ≤ 1 := by
    by_cases hX : X ∈ {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} <;> simp [hX]
  have hind0 : 0 ≤ Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) X
  have hE' : ‖iteratedFDeriv ℝ i (B'.errorC s) X‖ + ‖iteratedFDeriv ℝ i (B'.errorU s) X‖ ≤
      SE * w := by
    refine hE.trans ?_
    rw [show -B.r - (i : ℝ) = -B.r - i from rfl, hwr]
    calc Ke i * w * Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} 1 X ≤ |Ke i| * w * 1 := by
          have := le_abs_self (Ke i)
          have h1 : Ke i * w ≤ |Ke i| * w := mul_le_mul_of_nonneg_right this hw0
          nlinarith [mul_nonneg (abs_nonneg (Ke i)) hw0]
      _ ≤ SE * w := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hSE' i hi) hw0
  -- the velocity
  have hV : ‖iteratedFDeriv ℝ i (fun Y => fderiv ℝ B'.Ubar Y) X‖ ≤ SV * w := by
    rw [norm_iteratedFDeriv_fderiv, hUb]
    refine (hKv (i + 1) X).trans ?_
    rw [show -B.P.r + 1 - ((i + 1 : ℕ) : ℝ) = -B.r - i by push_cast; ring, hwr]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hSV' (i + 1) (by omega))) hw0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [norm_nonneg (iteratedFDeriv ℝ i (B'.errorU s) X)]
  · nlinarith [norm_nonneg (iteratedFDeriv ℝ i (B'.errorC s) X)]
  · rw [norm_iteratedFDeriv_gradient]
    have h := hCd (i + 1) (by omega) (by omega) B'.R0 B'.one_le_R0 s hs X
    rw [← sibling_eq B hB',
      show -B.r + 1 - ((i + 1 : ℕ) : ℝ) = -B.r - i by push_cast; ring, hwr] at h
    exact h.trans (by nlinarith)
  · nlinarith
  · have e : div3 B'.Ubar = traceCLM ∘ fun Y => fderiv ℝ B'.Ubar Y :=
      funext fun Y => div3_eq_traceCLM _ _
    rw [e]
    refine (traceCLM.norm_iteratedFDeriv_comp_left
      ((B'.contDiff_Ubar.fderiv_right (m := ∞) le_rfl).contDiffAt)
      (by exact_mod_cast le_top)).trans ?_
    calc L * ‖iteratedFDeriv ℝ i (fun Y => fderiv ℝ B'.Ubar Y) X‖ ≤ L * (SV * w) := by gcongr
      _ = (L * SV) * w := by ring
      _ ≤ _ := by nlinarith

/-- `B'.dM s` is jointly smooth. -/
theorem sm_dM (B' : Background) (s : ℝ) : PhaseCalc.Sm (B'.dM s) := by
  have e : PhaseCalc.jt (B'.dM s) = fun p : Vel 3 × Vel 3 => 1 / 2 * (-3 * B'.errorC s p.1 +
      div3 B'.Ubar p.1 +
      ⟪(-8 : ℝ) • gradient (B'.Cs s) p.1 + (5 / 3 : ℝ) • B'.errorU s p.1, B'.Vring s p.1 p.2⟫ +
      5 / 3 * (B'.errorC s p.1 - 1 / 3 * div3 B'.Ubar p.1) * ‖B'.Vring s p.1 p.2‖ ^ 2 +
      ‖B'.Vring s p.1 p.2‖ ^ 2 * ⟪(5 / 3 : ℝ) • gradient (B'.Cs s) p.1, B'.Vring s p.1 p.2⟫ +
      ⟪B'.Vring s p.1 p.2, ((5 / 3 : ℝ) • fderiv ℝ B'.Ubar p.1) (B'.Vring s p.1 p.2)⟫) :=
    funext fun p => dM_eq B' s p.1 p.2
  unfold PhaseCalc.Sm; rw [e]
  have hv : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.Vring s p.1 p.2) := contDiff_Vring B' s
  have hEC := contDiff_errorC B' s
  have hEU := contDiff_errorU B' s
  have hD := contDiff_div3 B'
  have hg := contDiff_gradient (Background.SpAux.contDiff_Cs B' s)
  have hA : ContDiff ℝ ∞ (fun Y => fderiv ℝ B'.Ubar Y) :=
    B'.contDiff_Ubar.fderiv_right (m := ∞) le_rfl
  have hI : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ⟪q.1, q.2⟫) := contDiff_inner
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

/-- `B'.dMtilde s` is jointly smooth. -/
theorem sm_dMtilde (B' : Background) (s : ℝ) : PhaseCalc.Sm (B'.dMtilde s) := by
  have e : PhaseCalc.jt (B'.dMtilde s) = fun p : Vel 3 × Vel 3 =>
      -(1 / 2) * ((-3 + 5 / 3 * ‖B'.Vring s p.1 p.2‖ ^ 2) *
      ((B'.Cs s p.1)⁻¹ * ⟪gradient (B'.Cs s) p.1, B'.Ubar p.1⟫ +
        ⟪gradient (B'.Cs s) p.1, B'.Vring s p.1 p.2⟫) +
      5 / 3 * ((B'.Cs s p.1)⁻¹ * ⟪B'.Vring s p.1 p.2, fderiv ℝ B'.Ubar p.1 (B'.Ubar p.1)⟫) +
      5 / 3 * ⟪B'.Vring s p.1 p.2, fderiv ℝ B'.Ubar p.1 (B'.Vring s p.1 p.2)⟫) :=
    funext fun p => dMtilde_eq B' s p.1 p.2
  unfold PhaseCalc.Sm; rw [e]
  have hv : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.Vring s p.1 p.2) := contDiff_Vring B' s
  have hg := contDiff_gradient (Background.SpAux.contDiff_Cs B' s)
  have hA : ContDiff ℝ ∞ (fun Y => fderiv ℝ B'.Ubar Y) :=
    B'.contDiff_Ubar.fderiv_right (m := ∞) le_rfl
  have hU := B'.contDiff_Ubar
  have hCi : ContDiff ℝ ∞ (fun Y => (B'.Cs s Y)⁻¹) :=
    (Background.SpAux.contDiff_Cs B' s).inv fun Y => (B'.Cs_pos s Y).ne'
  have hC := Background.SpAux.contDiff_Cs B' s
  have hI : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ⟪q.1, q.2⟫) := contDiff_inner
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop (disch := intro; exact (B'.Cs_pos _ _).ne')

end SpAux

end Background

/-! ### The coefficients of `d_M`, `d̃_M` as symbols (any scales `a ≤ φ₁`) -/

namespace SymCalc

open FluidEquations.CompressibleEuler.Implosion (div3)
open PhaseSpace (IsSymbol)

variable (B : Background) (Wt : SpatialWeight)

/-- `⟨X⟩^{−r} ≲ C̄_s⟨X⟩⁻¹` (`C̄_s ≳ ⟨X⟩^{1−r}`). -/
theorem rpow_le_Cs : ∃ c : ℝ, 0 < c ∧ ∀ j, Background.SpAux.Adm B j → ∀ X,
    bracket X ^ (-B.r) ≤ c⁻¹ * (j.1.Cs j.2 X * (bracket X)⁻¹) := by
  obtain ⟨c, _, hc, -, hCb⟩ := Background.SpAux.Cs_bounds B
  refine ⟨c, hc, fun j hj X => ?_⟩
  have hJ := bracket_pos X
  rw [show bracket X ^ (-B.r) = bracket X ^ (-B.r + 1) * (bracket X)⁻¹ by
    rw [Real.rpow_add hJ, Real.rpow_one]; field_simp, ← mul_assoc]
  gcongr; rw [le_inv_mul_iff₀ hc]; exact (hCb j.1 hj.1 j.2 X).1

/-- If `d ≤ 3`, then `bracket X ^ (-B.r) * jv j X V ^ d` is bounded above by `1 * (bracket X ^
(-B.r) * jv j X V ^ 3)`. -/
theorem jv_up (j : Idx) (X V : Vel 3) (d : ℕ) (hd : d ≤ 3) :
    bracket X ^ (-B.r) * jv j X V ^ d ≤ 1 * (bracket X ^ (-B.r) * jv j X V ^ 3) := by
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_jv j X V) hd)
    (Real.rpow_pos_of_pos (bracket_pos X) _).le

variable {a b : Idx → PhaseFn} (ha : ∀ j X V, 0 ≤ a j X V ∧ a j X V ≤ Wt.φ X)
include ha

/-- `C̄_s⁻¹Ūₗ` is a symbol of order `1`. -/
theorem sym_CsInvUbar (l : Fin 3) : IsSymbol (Background.SpAux.Adm B) a b (fun _ _ _ => 1)
    (fun j X _ => (j.1.Cs j.2 X)⁻¹ * j.1.Ubar X l) :=
  (((sym_Cs B Wt ha).inv fun j _ X _ => Cs_pos' j X).mul (sym_Ubar B Wt ha l)).mono zero_le_one
    fun j _ X _ => by rw [inv_mul_cancel₀ (Cs_pos' j X).ne', one_mul]

/-- `L(∇C̄_s)` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_gradCs_clm (L : Vel 3 →L[ℝ] ℝ) : IsSymbol (Background.SpAux.Adm B) a b
    (fun _ X _ => bracket X ^ (-B.r)) (fun j X _ => L (gradient (j.1.Cs j.2) X)) :=
  symX_clm B Wt ha (h := fun j Y => gradient (j.1.Cs j.2) Y)
    (fun j _ => contDiff_gradient (Background.SpAux.contDiff_Cs j.1 j.2))
    (fun _ _ X => (Real.rpow_pos_of_pos (bracket_pos X) _).le)
    (fun k => let ⟨K, _, hK⟩ := Background.SpAux.coef_bounds_r B k
      ⟨K, fun j hj X => (hK j.1 hj.1 j.2 hj.2 X k le_rfl).2.2.1⟩) L

/-- `(∇C̄_s)ₗ` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_gradCs (l : Fin 3) : IsSymbol (Background.SpAux.Adm B) a b
    (fun _ X _ => bracket X ^ (-B.r)) (fun j X _ => gradient (j.1.Cs j.2) X l) :=
  gsym_gradCs_clm B Wt ha (EuclideanSpace.proj l)

/-- `L(∇Ū)` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_dUbar_clm (L : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] ℝ) : IsSymbol (Background.SpAux.Adm B) a b
    (fun _ X _ => bracket X ^ (-B.r)) (fun j X _ => L (fderiv ℝ j.1.Ubar X)) :=
  symX_clm B Wt ha (h := fun j Y => fderiv ℝ j.1.Ubar Y)
    (fun j _ => j.1.contDiff_Ubar.fderiv_right (m := ∞) le_rfl)
    (fun _ _ X => (Real.rpow_pos_of_pos (bracket_pos X) _).le)
    (fun n => let ⟨K, _, hK⟩ := Background.SpAux.coef_bounds_r B n
      ⟨K, fun j hj X => (hK j.1 hj.1 j.2 hj.2 X n le_rfl).2.2.2.1⟩) L

/-- `(∇Ū)ₖₗ = ∂ₗŪₖ` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_dUbar (k l : Fin 3) : IsSymbol (Background.SpAux.Adm B) a b
    (fun _ X _ => bracket X ^ (-B.r))
    (fun j X _ => fderiv ℝ j.1.Ubar X (EuclideanSpace.single l 1) k) :=
  gsym_dUbar_clm B Wt ha ((EuclideanSpace.proj k : Vel 3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Vel 3) (EuclideanSpace.single l (1 : ℝ))))

/-- `∇·Ū` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_div : IsSymbol (Background.SpAux.Adm B) a b (fun _ X _ => bracket X ^ (-B.r))
    (fun j X _ => div3 j.1.Ubar X) :=
  symX B Wt ha (w := fun j => div3 j.1.Ubar) (fun j _ => Background.SpAux.contDiff_div3 j.1)
    (fun _ _ X => (Real.rpow_pos_of_pos (bracket_pos X) _).le)
    (fun n => let ⟨K, _, hK⟩ := Background.SpAux.coef_bounds_r B n
      ⟨K, fun j hj X => (hK j.1 hj.1 j.2 hj.2 X n le_rfl).2.2.2.2⟩)

/-- `E_C` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_errorC : IsSymbol (Background.SpAux.Adm B) a b (fun _ X _ => bracket X ^ (-B.r))
    (fun j X _ => j.1.errorC j.2 X) :=
  symX B Wt ha (w := fun j => j.1.errorC j.2)
    (fun j _ => Background.SpAux.contDiff_errorC j.1 j.2)
    (fun _ _ X => (Real.rpow_pos_of_pos (bracket_pos X) _).le)
    (fun n => let ⟨K, _, hK⟩ := Background.SpAux.coef_bounds_r B n
      ⟨K, fun j hj X => (hK j.1 hj.1 j.2 hj.2 X n le_rfl).1⟩)

/-- `L(E_U)` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_errorU_clm (L : Vel 3 →L[ℝ] ℝ) : IsSymbol (Background.SpAux.Adm B) a b
    (fun _ X _ => bracket X ^ (-B.r)) (fun j X _ => L (j.1.errorU j.2 X)) :=
  symX_clm B Wt ha (h := fun j => j.1.errorU j.2)
    (fun j _ => Background.SpAux.contDiff_errorU j.1 j.2)
    (fun _ _ X => (Real.rpow_pos_of_pos (bracket_pos X) _).le)
    (fun n => let ⟨K, _, hK⟩ := Background.SpAux.coef_bounds_r B n
      ⟨K, fun j hj X => (hK j.1 hj.1 j.2 hj.2 X n le_rfl).2.1⟩) L

/-- `(E_U)ₗ` is a symbol of order `⟨X⟩^{−r}`. -/
theorem gsym_errorU (l : Fin 3) : IsSymbol (Background.SpAux.Adm B) a b
    (fun _ X _ => bracket X ^ (-B.r)) (fun j X _ => j.1.errorU j.2 X l) :=
  gsym_errorU_clm B Wt ha (EuclideanSpace.proj l)

end SymCalc

namespace Background

variable (B : Background) (Wt : SpatialWeight)

open SymCalc PhaseSpace in
/-- `d_M` is a symbol of order `⟨X⟩^{−r}⟨V̊⟩³` at the basic scales (C.16). -/
theorem sym_dM : ImpSym B Wt (fun j X V => bracket X ^ (-B.r) * bracket (j.1.Vring j.2 X V) ^ 3)
    (fun j => j.1.dM j.2) := by
  have ha : ∀ j X V, 0 ≤ scX Wt j X V ∧ scX Wt j X V ≤ Wt.φ X :=
    fun _ X _ => ⟨(phi_pos Wt X).le, le_rfl⟩
  have up := jv_up B
  have hN := sym_normSq_of B (sym_Vring B Wt)
  have T0 := ((gsym_errorC B Wt (b := scV) ha).const_mul (-3)).add (gsym_div B Wt (b := scV) ha)
  have T1 := IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    (((gsym_gradCs B Wt (b := scV) ha l).const_mul (-8)).add
      ((gsym_errorU B Wt (b := scV) ha l).const_mul (5 / 3))).mul (sym_Vring B Wt l)
  have T2 := (((gsym_errorC B Wt (b := scV) ha).sub
    ((gsym_div B Wt (b := scV) ha).const_mul (1 / 3))).const_mul
    (5 / 3)).mul hN
  have T3 := hN.mul (IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    ((gsym_gradCs B Wt (b := scV) ha l).const_mul (5 / 3)).mul (sym_Vring B Wt l))
  have T4 := IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    ((sym_Vring B Wt k).mul ((gsym_dUbar B Wt ha k l).const_mul (5 / 3))).mul (sym_Vring B Wt l)
  refine (((((((T0.mono zero_le_one fun j _ X V => (up j X V 0 (by norm_num)).trans_eq'
    (by ring)).add (T1.mono zero_le_one fun j _ X V => (up j X V 1 (by norm_num)).trans_eq'
    (by ring))).add (T2.mono zero_le_one fun j _ X V => up j X V 2 (by norm_num))).add
    (T3.mono zero_le_one fun j _ X V => (up j X V 3 le_rfl).trans_eq' (by ring))).add
    (T4.mono zero_le_one fun j _ X V => (up j X V 2 (by norm_num)).trans_eq'
    (by ring))).const_mul (1 / 2)).congr fun j _ X V => ?_).congr_order fun _ _ _ _ => rfl
  rw [SpAux.dM_eq, inner_apply_sum]
  simp only [vr, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    smul_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

open SymCalc PhaseSpace in
/-- `d̃_M` is a symbol of order `C̄_s⟨X⟩⁻¹⟨V̊⟩³` at the basic scales (C.16). -/
theorem sym_dMtilde : ImpSym B Wt
    (fun j X V => j.1.Cs j.2 X * (bracket X)⁻¹ * bracket (j.1.Vring j.2 X V) ^ 3)
    (fun j => j.1.dMtilde j.2) := by
  have ha : ∀ j X V, 0 ≤ scX Wt j X V ∧ scX Wt j X V ≤ Wt.φ X :=
    fun _ X _ => ⟨(phi_pos Wt X).le, le_rfl⟩
  have up := jv_up B
  obtain ⟨c, hc, hr⟩ := rpow_le_Cs B
  have hN := sym_normSq_of B (sym_Vring B Wt)
  have P := ((isSymbol_const (-3)).mono zero_le_one fun j _ X V => by
    rw [one_mul]; exact one_le_pow₀ (one_le_jv j X V)).add (hN.const_mul (5 / 3))
  have Q := ((IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    (gsym_gradCs B Wt (b := scV) ha l).mul (sym_CsInvUbar B Wt (b := scV) ha l)).mono
      (m' := fun j X V => bracket X ^ (-B.r) * jv j X V) zero_le_one fun j _ X V => by
        rw [one_mul, mul_one]
        exact le_mul_of_one_le_right (Real.rpow_pos_of_pos (bracket_pos X) _).le
          (one_le_jv j X V)).add
      (IsSymbol.sum Finset.univ
      fun l (_ : l ∈ Finset.univ) => (gsym_gradCs B Wt (b := scV) ha l).mul (sym_Vring B Wt l))
  have H2 := IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    ((sym_Vring B Wt k).mul (gsym_dUbar B Wt ha k l)).mul (sym_CsInvUbar B Wt (b := scV) ha l)
  have H3 := IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    ((sym_Vring B Wt k).mul (gsym_dUbar B Wt (b := scV) ha k l)).mul (sym_Vring B Wt l)
  refine ((((((P.mul Q).mono zero_le_one fun j _ X V => (up j X V 3 le_rfl).trans_eq'
    (by ring)).add ((H2.mono zero_le_one fun j _ X V => (up j X V 1 (by norm_num)).trans_eq'
    (by ring)).const_mul (5 / 3))).add ((H3.mono zero_le_one fun j _ X V =>
    (up j X V 2 (by norm_num)).trans_eq' (by ring)).const_mul (5 / 3))).const_mul
    (-(1 / 2))).mono (inv_nonneg.2 hc.le) fun j hj X V => ?_).congr fun j _ X V => ?_
  · exact (mul_le_mul_of_nonneg_right (hr j hj X) (pow_nonneg
      (jv_pos j X V).le 3)).trans_eq (by simp only [jv, vr]; ring)
  rw [SpAux.dMtilde_eq, inner_apply_sum, inner_apply_sum]
  simp only [vr, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- **Lemma C.10 (4), (C.16)**: `|D_{α,β} d_M| ≲ ⟨X⟩^{−r}⟨V̊⟩³`, `|D_{α,β} d̃_M| ≲
⟨X⟩⁻¹ C̄_s ⟨V̊⟩³`. -/
theorem deriv_dM_le (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
    |B'.Dab Wt s α β (B'.dM s) X V| ≤ C * bracket X ^ (-B.r) * bracket (B'.Vring s X V) ^ 3 ∧
    |B'.Dab Wt s α β (B'.dMtilde s) X V| ≤
      C * bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3 := by
  obtain ⟨C₁, -, g₁⟩ := (sym_dM B Wt).Dab_le α β
  obtain ⟨C₂, -, g₂⟩ := (sym_dMtilde B Wt).Dab_le α β
  refine ⟨max C₁ C₂, fun B' hB' s hs X V => ⟨(g₁ B' hB' s hs X V).trans ?_,
    (g₂ B' hB' s hs X V).trans ?_⟩⟩
  · have := pow_pos (bracket_pos (B'.Vring s X V)) 3
    have := Real.rpow_pos_of_pos (bracket_pos X) (-B.r)
    rw [mul_assoc (max C₁ C₂)]; gcongr; exact le_max_left _ _
  · have := pow_pos (bracket_pos (B'.Vring s X V)) 3; have := B'.Cs_pos s X; have := bracket_pos X
    rw [Real.rpow_neg_one, show max C₁ C₂ * (bracket X)⁻¹ * B'.Cs s X *
        bracket (B'.Vring s X V) ^ 3 =
      max C₁ C₂ * (B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) ^ 3) by ring]
    gcongr; exact le_max_right _ _

end Background

end KineticTheory.Implosion
