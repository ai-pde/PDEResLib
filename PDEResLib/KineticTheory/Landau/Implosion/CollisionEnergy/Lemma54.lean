import PDEResLib.KineticTheory.Landau.Implosion.CollisionEnergy.Decomposition

/-!
# Lemma 5.4 (BCGJVY §5)

`Nloc_core`, `Nloc_le`, `Nloc_le_Lam`: Lemma 5.4 at a general local Maxwellian `(c, u)`;
`nonlinLoc_eq_sum`: `N = Σᵢ Nᵢ`; `integrable_Nloc_mul`, `wL2_zero`. Upstream of `Instance.lean`
(used there for `exists_trilinear_schwartz`, at `c = 1`, `u = 0`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_rpow_pos continuous_bracket
  norm_le_bracket one_le_bracket)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### Lemma 5.4: integration by parts -/

/-- If `∀ V ξ, B V ξ = ∑ k, ⟪𝔟 k, ξ⟫ • B V (𝔟 k)` and `∀ k, ‖B V (𝔟 k)‖ ≤ Ka`, then the norm of `B
V ξ` is bounded above by `3 * (‖ξ‖ * Ka)`. -/
theorem norm_field_le {B : Vel 3 → Vel 3 → Vel 3}
    (hlin : ∀ V ξ, B V ξ = ∑ k, ⟪𝔟 k, ξ⟫ • B V (𝔟 k)) {V : Vel 3} {Ka : ℝ}
    (hKa : ∀ k, ‖B V (𝔟 k)‖ ≤ Ka) (ξ : Vel 3) : ‖B V ξ‖ ≤ 3 * (‖ξ‖ * Ka) := by
  rw [hlin]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖⟪𝔟 k, ξ⟫ • B V (𝔟 k)‖ ≤ ∑ _k : Fin 3, ‖ξ‖ * Ka := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_inner_basis_le k ξ) (hKa k) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

/-- If `φ` is differentiable at `V` and `Y` is differentiable at `V`, then the norm of `fderiv ℝ
(fun x ↦ φ x • Y x) V` is bounded above by `|φ V| * ‖fderiv ℝ Y V‖ + ‖fderiv ℝ φ V‖ * ‖Y V‖`. -/
theorem norm_fderiv_smul_le {φ : Vel 3 → ℝ} {Y : Vel 3 → Vel 3} {V : Vel 3}
    (hφ : DifferentiableAt ℝ φ V) (hY : DifferentiableAt ℝ Y V) :
    ‖fderiv ℝ (fun x ↦ φ x • Y x) V‖ ≤ |φ V| * ‖fderiv ℝ Y V‖ + ‖fderiv ℝ φ V‖ * ‖Y V‖ := by
  have h : fderiv ℝ (fun x ↦ φ x • Y x) V =
      φ V • fderiv ℝ Y V + (fderiv ℝ φ V).smulRight (Y V) :=
    (hφ.hasFDerivAt.smul hY.hasFDerivAt).fderiv
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]

/-- If `0 ≤ p`, then the map `fun V ↦ (1 + ‖V‖) ^ p` has at most polynomial growth in velocity.
-/
theorem polyBd_weight {p : ℝ} (hp : 0 ≤ p) : PolyBd fun V ↦ (1 + ‖V‖) ^ p :=
  ⟨1, p, hp, fun V ↦ by rw [abs_of_pos (by positivity), one_mul]⟩

/-- The map `fun V ↦ ‖ringV c u V‖` has at most polynomial growth in velocity. -/
theorem polyBd_ringV (c : ℝ) (u : Vel 3) : PolyBd fun V ↦ ‖ringV c u V‖ := by
  refine ⟨|c⁻¹| * (1 + ‖u‖), 1, zero_le_one, fun V ↦ ?_⟩
  rw [abs_norm, ringV, norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖V - u‖ ≤ ‖V‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ (1 + ‖u‖) * (1 + ‖V‖) := by nlinarith [norm_nonneg V, norm_nonneg u]

/-- If `g` is a Schwartz function, then the gradient of `g` is continuously differentiable. -/
theorem contDiff_gradient_schwartz {g : Vel 3 → ℝ} (hg : IsSchwartzFn g) :
    ContDiff ℝ 1 (gradient g) := by
  have e : gradient g = fun x ↦ (InnerProductSpace.toDual ℝ (Vel 3)).symm (fderiv ℝ g x) := rfl
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Vel 3)).symm.toContinuousLinearEquiv.contDiff.comp
    ((schwartzFn_contDiff hg (n := 2)).fderiv_right (by norm_num))

/-- If `Φ` has at most polynomial growth in velocity and `∀ V, |Ψ V| ≤ Φ V`, then `Ψ` has at most
polynomial growth in velocity. -/
theorem PolyBd.of_le' {Φ Ψ : Vel 3 → ℝ} (hΦ : PolyBd Φ) (h : ∀ V, |Ψ V| ≤ Φ V) : PolyBd Ψ :=
  hΦ.of_le fun V ↦ (h V).trans (le_abs_self _)

/-- Regularity of the fields `A∇φ`, `φ b`, `φ A V̊` entering the integrations by parts. -/
theorem fields_regular (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (u : Vel 3) {f φ : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) (hφ : IsSchwartzFn φ) :
    (ContDiff ℝ 1 (fun V ↦ Aloc γ c u f V (gradient φ V)) ∧
      PolyBd (fun V ↦ ‖Aloc γ c u f V (gradient φ V)‖) ∧
      PolyBd (fun V ↦ ‖fderiv ℝ (fun V ↦ Aloc γ c u f V (gradient φ V)) V‖)) ∧
    (ContDiff ℝ 1 (fun V ↦ φ V • bloc γ c u f V) ∧
      PolyBd (fun V ↦ ‖φ V • bloc γ c u f V‖) ∧
      PolyBd (fun V ↦ ‖fderiv ℝ (fun V ↦ φ V • bloc γ c u f V) V‖)) ∧
    (ContDiff ℝ 1 (fun V ↦ φ V • Aloc γ c u f V (ringV c u V)) ∧
      PolyBd (fun V ↦ ‖φ V • Aloc γ c u f V (ringV c u V)‖) ∧
      PolyBd (fun V ↦ ‖fderiv ℝ (fun V ↦ φ V • Aloc γ c u f V (ringV c u V)) V‖)) := by
  have hγ' : -1 < γ := by linarith
  have hF := isSchwartzFn_sqrtM1loc_mul hc u hf
  obtain ⟨hFm, hFi, -⟩ := sqrtM1_regular (γ := γ) hc u hf
  obtain ⟨hFi', hFg⟩ := schwartzFn_integrable_weight hF (γ + 2)
  have hFC : ContDiff ℝ 1 (fun W ↦ √(M1loc c u W) * f W) := schwartzFn_contDiff hF
  obtain ⟨K, hK0, hK⟩ := coeff_poly hγ hF
  have hφC : ContDiff ℝ 1 φ := schwartzFn_contDiff hφ
  have hφd := hφC.differentiable one_ne_zero
  obtain ⟨B0, hB0⟩ := (rapidDecay_of_schwartz hφ).bdd
  obtain ⟨B1, hB1⟩ := (rapidDecay_gradient hφ).bdd
  obtain ⟨B2, hB2⟩ := (rapidDecay_fderiv_gradient hφ).bdd
  have hB1' : ∀ V, ‖gradient φ V‖ ≤ B1 := fun V ↦ by simpa using hB1 V
  have hB2' : ∀ V, ‖fderiv ℝ (gradient φ) V‖ ≤ B2 := fun V ↦ by simpa using hB2 V
  have hDφ : ∀ V, ‖fderiv ℝ φ V‖ ≤ B1 := fun V ↦ by rw [← norm_gradient_eq]; exact hB1' V
  have hlin : ∀ V ξ, Aloc γ c u f V ξ = ∑ k, ⟪𝔟 k, ξ⟫ • Aloc γ c u f V (𝔟 k) :=
    fun V ξ ↦ diffMatrix_eq_sum_basis hγ' hFm hFi V ξ
  have hAd : ∀ k, ContDiff ℝ 1 fun V ↦ Aloc γ c u f V (𝔟 k) := fun k ↦
    contDiff_diffMatrix hγ' hFm hFi _
  set P : Vel 3 → ℝ := fun V ↦ (1 + ‖V‖) ^ (γ + 2)
  have hP : PolyBd P := polyBd_weight (by linarith)
  have hP0 : ∀ V, 0 ≤ P V := fun V ↦ by positivity
  have hKA : ∀ V k, ‖Aloc γ c u f V (𝔟 k)‖ ≤ K * P V := fun V k ↦ (hK V).1 k
  have hKD : ∀ V k, ‖fderiv ℝ (fun V' ↦ Aloc γ c u f V' (𝔟 k)) V‖ ≤ K * P V :=
    fun V k ↦ (hK V).2.1 k
  have hKb : ∀ V, ‖bloc γ c u f V‖ ≤ K * P V := fun V ↦ (hK V).2.2.1
  have hKDb : ∀ V, ‖fderiv ℝ (bloc γ c u f) V‖ ≤ K * P V := fun V ↦ (hK V).2.2.2
  have hbC : ContDiff ℝ 1 (bloc γ c u f) :=
    contDiff_drift hγ' (hFC.differentiable one_ne_zero) hFi' hFg
  have hR := polyBd_ringV c u
  have hrC := contDiff_ringV c u
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans (hB1' 0)
  have hB2n : 0 ≤ B2 := (norm_nonneg _).trans (hB2' 0)
  have hB0n : 0 ≤ B0 := (abs_nonneg _).trans (hB0 0)
  -- the field `A ∇φ`
  have hC0 : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V (gradient φ V) :=
    contDiff_diffMatrix_field hγ' hFm hFi (contDiff_gradient_schwartz hφ)
  -- the field `A V̊`
  have hCr : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V (ringV c u V) :=
    contDiff_diffMatrix_field hγ' hFm hFi hrC
  have hAr : ∀ V, ‖Aloc γ c u f V (ringV c u V)‖ ≤ 3 * (‖ringV c u V‖ * (K * P V)) :=
    fun V ↦ norm_field_le hlin (hKA V) _
  have hDAr : ∀ V, ‖fderiv ℝ (fun V ↦ Aloc γ c u f V (ringV c u V)) V‖ ≤
      3 * (c⁻¹ * (K * P V) + ‖ringV c u V‖ * (K * P V)) := by
    intro V
    have h := (norm_fderiv_field_le hlin (hrC.differentiable one_ne_zero V)
      (fun k ↦ (hAd k).differentiable one_ne_zero V) (hKA V) (hKD V)).2
    refine h.trans ?_
    have := norm_fderiv_ringV_le hc u V
    have := hP0 V
    gcongr
  refine ⟨⟨hC0, ?_, ?_⟩, ⟨hφC.smul hbC, ?_, ?_⟩, ⟨hφC.smul hCr, ?_, ?_⟩⟩
  · refine (((PolyBd.const (3 * B1 * K)).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm]
    refine (norm_field_le hlin (hKA V) _).trans ?_
    have := hP0 V
    calc 3 * (‖gradient φ V‖ * (K * P V)) ≤ 3 * (B1 * (K * P V)) := by gcongr; exact hB1' V
      _ = _ := by ring
  · refine (((PolyBd.const (3 * (B2 + B1) * K)).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm]
    have h := (norm_fderiv_field_le hlin ((contDiff_gradient_schwartz hφ).differentiable
      one_ne_zero V) (fun k ↦ (hAd k).differentiable one_ne_zero V) (hKA V) (hKD V)).2
    refine h.trans ?_
    have := hP0 V
    have h1 := hB1' V
    have h2 := hB2' V
    calc 3 * (‖fderiv ℝ (gradient φ) V‖ * (K * P V) + ‖gradient φ V‖ * (K * P V))
        ≤ 3 * (B2 * (K * P V) + B1 * (K * P V)) := by gcongr
      _ = _ := by ring
  · refine (((PolyBd.const (B0 * K)).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm, norm_smul, Real.norm_eq_abs]
    calc |φ V| * ‖bloc γ c u f V‖ ≤ B0 * (K * P V) :=
          mul_le_mul (hB0 V) (hKb V) (norm_nonneg _) hB0n
      _ = _ := by ring
  · refine (((PolyBd.const ((B0 + B1) * K)).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm]
    refine (norm_fderiv_smul_le (hφd V) (hbC.differentiable one_ne_zero V)).trans ?_
    have := hP0 V
    calc |φ V| * ‖fderiv ℝ (bloc γ c u f) V‖ + ‖fderiv ℝ φ V‖ * ‖bloc γ c u f V‖
        ≤ B0 * (K * P V) + B1 * (K * P V) :=
          add_le_add (mul_le_mul (hB0 V) (hKDb V) (norm_nonneg _) hB0n)
            (mul_le_mul (hDφ V) (hKb V) (norm_nonneg _) hB1n)
      _ = _ := by ring
  · refine ((((PolyBd.const (3 * B0 * K)).mul hR).mul hP)).of_le' fun V ↦ ?_
    rw [abs_norm, norm_smul, Real.norm_eq_abs]
    have := hP0 V
    calc |φ V| * ‖Aloc γ c u f V (ringV c u V)‖
        ≤ B0 * (3 * (‖ringV c u V‖ * (K * P V))) :=
          mul_le_mul (hB0 V) (hAr V) (norm_nonneg _) hB0n
      _ = 3 * B0 * K * ‖ringV c u V‖ * P V := by ring
  · refine ((((PolyBd.const (3 * (B0 * c⁻¹ * K + B1 * 3 * K))).mul hP).add
      (((PolyBd.const (3 * (B0 + B1) * K)).mul hR).mul hP))).of_le' fun V ↦ ?_
    rw [abs_norm]
    refine (norm_fderiv_smul_le (hφd V) (hCr.differentiable one_ne_zero V)).trans ?_
    have := hP0 V
    have hr0 := norm_nonneg (ringV c u V)
    have hci : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
    have e1 := mul_le_mul (hB0 V) (hDAr V) (norm_nonneg _) hB0n
    have e2 := mul_le_mul (hDφ V) (hAr V) (norm_nonneg _) hB1n
    beta_reduce
    nlinarith [mul_nonneg (mul_nonneg hB1n hK0) (hP0 V)]

/-- Cauchy–Schwarz for a pointwise bound `|I| ≤ K √P √Q`. -/
theorem abs_integral_le_sqrt {I P Q : Vel 3 → ℝ} (hIm : AEStronglyMeasurable I)
    (hP : Integrable P) (hQ : Integrable Q) (hP0 : ∀ V, 0 ≤ P V) (hQ0 : ∀ V, 0 ≤ Q V)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ V, |I V| ≤ K * √(P V) * √(Q V)) :
    |∫ V, I V| ≤ K * √(∫ V, P V) * √(∫ V, Q V) := by
  have hpt : ∀ t > 0, ∀ V, |I V| ≤ t * (K / 2) * P V + K / 2 / t * Q V := by
    intro t ht V
    refine (h V).trans ?_
    have hp := Real.sq_sqrt (hP0 V)
    have hq := Real.sq_sqrt (hQ0 V)
    set a := √(P V)
    set b := √(Q V)
    rw [← hp, ← hq, ← sub_nonneg]
    have e : t * (K / 2) * a ^ 2 + K / 2 / t * b ^ 2 - K * a * b =
        K / 2 * (t * a - b) ^ 2 / t := by field_simp; ring
    rw [e]; positivity
  have hI : Integrable I := by
    refine ((hP.add hQ).const_mul K).mono' hIm (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs]
    have := hpt 1 one_pos V
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hK (hP0 V), mul_nonneg hK (hQ0 V)]
  have key : ∀ t > 0, |∫ V, I V| ≤ t * (K / 2 * ∫ V, P V) + K / 2 * (∫ V, Q V) / t := by
    intro t ht
    have hR : Integrable fun V ↦ t * (K / 2) * P V + K / 2 / t * Q V :=
      (hP.const_mul _).add (hQ.const_mul _)
    have := integral_mono hI.abs hR fun V ↦ hpt t ht V
    rw [integral_add (hP.const_mul _) (hQ.const_mul _), integral_const_mul,
      integral_const_mul] at this
    calc |∫ V, I V| ≤ ∫ V, |I V| := abs_integral_le_integral_abs
      _ ≤ _ := this
      _ = _ := by ring
  have hIP : 0 ≤ ∫ V, P V := integral_nonneg hP0
  have hIQ : 0 ≤ ∫ V, Q V := integral_nonneg hQ0
  have h2 := le_two_sqrt_mul_sqrt (by positivity) (by positivity) key
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at h2
  calc |∫ V, I V| ≤ 2 * (√(K / 2) * √(∫ V, P V)) * (√(K / 2) * √(∫ V, Q V)) := h2
    _ = 2 * (√(K / 2) * √(K / 2)) * √(∫ V, P V) * √(∫ V, Q V) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]; ring

/-! ### Lemma 5.4: the local integrands -/

/-- If `0 ≤ c`, then `LamLoc γ c u V` is nonnegative. -/
theorem LamLoc_nonneg (c : ℝ) (hc : 0 ≤ c) (u V : Vel 3) : 0 ≤ LamLoc γ c u V := by
  unfold LamLoc; have := bracket_rpow_pos (ringV c u V) (γ + 2); positivity

/-- If `0 < c`, then `sigmaForm γ c u V ξ` is bounded above by `c ^ (γ + 5) * (bracket (ringV c u
V) ^ (γ + 2) * ‖ξ‖ ^ 2)`. -/
theorem sigmaForm_le_loc {c : ℝ} (hc : 0 < c) (u V ξ : Vel 3) :
    sigmaForm γ c u V ξ ≤ c ^ (γ + 5) * (bracket (ringV c u V) ^ (γ + 2) * ‖ξ‖ ^ 2) := by
  rw [sigmaForm_eq_ref, sigmaForm_one_zero]
  have h := norm_sq_eq_inner_unitDir_sq_add 0 (ringV c u V) ξ
  have h1 : bracket (ringV c u V) ^ γ ≤ bracket (ringV c u V) ^ (γ + 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hc _).le
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ⟪ξ, unitDir 0 (ringV c u V)⟫),
    bracket_rpow_pos (ringV c u V) (γ + 2)]

/-- If `0 < c` and `0 ≤ p`, then the map `fun V ↦ bracket (ringV c u V) ^ p` has at most
polynomial growth in velocity. -/
theorem polyBd_bracket_ringV {c : ℝ} (hc : 0 < c) (u : Vel 3) {p : ℝ} (hp : 0 ≤ p) :
    PolyBd fun V ↦ bracket (ringV c u V) ^ p := by
  set L : ℝ := 1 + c⁻¹ * (1 + ‖u‖)
  refine ⟨L ^ p, p, hp, fun V ↦ ?_⟩
  rw [abs_of_pos (bracket_rpow_pos _ _), ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (bracket_pos _).le ?_ hp
  refine (bracket_le_one_add _).trans ?_
  rw [ringV, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
  have h1 : ‖V - u‖ ≤ ‖V‖ + ‖u‖ := norm_sub_le _ _
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  nlinarith [norm_nonneg V, norm_nonneg u, mul_le_mul_of_nonneg_left h1 hci.le,
    mul_nonneg hci.le (mul_nonneg (norm_nonneg u) (norm_nonneg V)),
    mul_nonneg hci.le (norm_nonneg V)]

/-- If `X` is measurable, then the map `fun V ↦ sigmaForm γ c u V (X V)` is measurable. -/
theorem measurable_sigmaForm_loc (c : ℝ) (u : Vel 3) {X : Vel 3 → Vel 3} (hX : Measurable X) :
    Measurable fun V ↦ sigmaForm γ c u V (X V) := by
  have : Measurable fun W : Vel 3 ↦ bracket W := continuous_bracket.measurable
  simp only [sigmaForm, perpProj, ringV]
  fun_prop

/-- The map `fun V ↦ bracket (ringV c u V) ^ p` is continuous. -/
theorem continuous_bracket_ringV (c : ℝ) (u : Vel 3) (p : ℝ) :
    Continuous fun V ↦ bracket (ringV c u V) ^ p := by
  have : Continuous fun V ↦ ringV c u V := by unfold ringV; fun_prop
  exact (continuous_bracket.comp this).rpow_const fun V ↦ Or.inl (bracket_pos _).ne'

/-- The map `fun V ↦ LamLoc γ c u V` is continuous. -/
theorem continuous_LamLoc (c : ℝ) (u : Vel 3) : Continuous fun V ↦ LamLoc γ c u V :=
  continuous_const.mul (continuous_bracket_ringV c u _)

/-- Integrability of `Λ g²` and `⟨∇g, Σ∇g⟩` for Schwartz `g`. -/
theorem integrable_local (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (u : Vel 3) {g : Vel 3 → ℝ}
    (hg : IsSchwartzFn g) :
    Integrable (fun V ↦ LamLoc γ c u V * g V ^ 2) ∧
      Integrable (fun V ↦ sigmaForm γ c u V (gradient g V)) := by
  have hJ := polyBd_bracket_ringV hc u (p := γ + 2) (by linarith)
  have hgr := rapidDecay_of_schwartz hg
  have hGr := rapidDecay_gradient hg
  have hgc := (schwartzFn_contDiff hg (n := 0)).continuous
  constructor
  · refine (((hgr.mul hgr).poly_mul ((PolyBd.const (c ^ (γ + 3))).mul hJ))).integrable
      ((continuous_const.mul (continuous_bracket_ringV c u _)).mul (hgc.mul hgc)
        ).aestronglyMeasurable |>.congr ?_
    exact Filter.Eventually.of_forall fun V ↦ by simp only [LamLoc, sq]
  · refine (((hGr.mul hGr).poly_mul ((PolyBd.const (c ^ (γ + 5))).mul hJ))).integrable
      ((continuous_const.mul (continuous_bracket_ringV c u _)).mul
        ((schwartzFn_continuous_gradient hg).norm.mul
          (schwartzFn_continuous_gradient hg).norm)).aestronglyMeasurable |>.mono'
      (measurable_sigmaForm_loc c u (schwartzFn_continuous_gradient hg).measurable
        ).aestronglyMeasurable (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sigmaForm_nonneg_loc c hc.le u V _)]
    refine (sigmaForm_le_loc hc u V _).trans (le_of_eq ?_)
    ring

/-- If `0 ≤ c` and `g` is continuous, then `lamL2 γ c u g` equals `√(∫ V, LamLoc γ c u V * g V ^
2)`. -/
theorem lamL2_eq (c : ℝ) (hc : 0 ≤ c) (u : Vel 3) {g : Vel 3 → ℝ} (hg : Continuous g) :
    lamL2 γ c u g = √(∫ V, LamLoc γ c u V * g V ^ 2) := by
  rw [lamL2, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun V ↦ mul_nonneg (LamLoc_nonneg c hc u V) (sq_nonneg _)
  · exact ((continuous_LamLoc c u).mul (hg.pow 2)).aestronglyMeasurable

/-! ### Lemma 5.4: pointwise algebra -/

/-- If `0 < c`, then `c ^ a` equals `c⁻¹ ^ 3 * c ^ (a + 3)`. -/
theorem cpow_shift {c : ℝ} (hc : 0 < c) (a : ℝ) : c ^ a = c⁻¹ ^ 3 * c ^ (a + 3) := by
  rw [inv_pow, mul_comm, rpow_add_five_mul_inv hc]

/-- If `0 ≤ c`, then `√(LamLoc γ c u V * x ^ 2)` equals `√(LamLoc γ c u V) * |x|`. -/
theorem sqrt_lam_sq (c : ℝ) (hc : 0 ≤ c) (u V : Vel 3) (x : ℝ) :
    √(LamLoc γ c u V * x ^ 2) = √(LamLoc γ c u V) * |x| := by
  rw [Real.sqrt_mul (LamLoc_nonneg c hc u V), Real.sqrt_sq_eq_abs]

/-- `c^{γ+4} ⟨V̊⟩^{γ+1} |x| |ξ| ≤ √(Λ x²) √(Σ ξ)`. -/
theorem weight_le_sqrt_lam_sigma {c : ℝ} (hc : 0 < c) (u V : Vel 3) (x : ℝ) (ξ : Vel 3) :
    c ^ (γ + 4) * bracket (ringV c u V) ^ (γ + 1) * (|x| * ‖ξ‖) ≤
      √(LamLoc γ c u V * x ^ 2) * √(sigmaForm γ c u V ξ) := by
  set J := bracket (ringV c u V)
  have hJ := bracket_pos (ringV c u V)
  have hlow := le_sigmaForm_loc (γ := γ) c u V ξ hc
  have e : LamLoc γ c u V * x ^ 2 * (c ^ (γ + 5) * (J ^ γ * ‖ξ‖ ^ 2)) =
      (c ^ (γ + 4) * J ^ (γ + 1) * (|x| * ‖ξ‖)) ^ 2 := by
    have e1 : c ^ (γ + 3) * c ^ (γ + 5) = (c ^ (γ + 4)) ^ 2 := by
      rw [← Real.rpow_add hc, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; ring_nf
    have e2 : J ^ (γ + 2) * J ^ γ = (J ^ (γ + 1)) ^ 2 := by
      rw [← Real.rpow_add hJ, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le]; ring_nf
    simp only [LamLoc]
    rw [mul_pow, mul_pow, mul_pow, sq_abs]
    calc c ^ (γ + 3) * J ^ (γ + 2) * x ^ 2 * (c ^ (γ + 5) * (J ^ γ * ‖ξ‖ ^ 2))
        = (c ^ (γ + 3) * c ^ (γ + 5)) * (J ^ (γ + 2) * J ^ γ) * (x ^ 2 * ‖ξ‖ ^ 2) := by ring
      _ = _ := by rw [e1, e2]
  calc c ^ (γ + 4) * J ^ (γ + 1) * (|x| * ‖ξ‖)
      = √(LamLoc γ c u V * x ^ 2 * (c ^ (γ + 5) * (J ^ γ * ‖ξ‖ ^ 2))) := by
        rw [e, Real.sqrt_sq (by positivity)]
    _ = √(LamLoc γ c u V * x ^ 2) * √(c ^ (γ + 5) * (J ^ γ * ‖ξ‖ ^ 2)) :=
        Real.sqrt_mul (mul_nonneg (LamLoc_nonneg c hc.le u V) (sq_nonneg _)) _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlow) (Real.sqrt_nonneg _)

/-- If `0 < c`, then `√(sigmaForm γ c u V (ringV c u V))` is bounded above by `c * √(LamLoc γ c u
V)`. -/
theorem sqrt_sigma_ringV_le {c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    √(sigmaForm γ c u V (ringV c u V)) ≤ c * √(LamLoc γ c u V) := by
  calc √(sigmaForm γ c u V (ringV c u V)) ≤ √(c ^ 2 * LamLoc γ c u V) :=
        Real.sqrt_le_sqrt (sigmaForm_ringV_le hc u V)
    _ = c * √(LamLoc γ c u V) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

/-- If `0 ≤ c`, then `LamLoc γ c u V * (|x| * |y|)` equals `√(LamLoc γ c u V * x ^ 2) * √(LamLoc γ
c u V * y ^ 2)`. -/
theorem lam_abs_mul_abs (c : ℝ) (hc : 0 ≤ c) (u V : Vel 3) (x y : ℝ) :
    LamLoc γ c u V * (|x| * |y|) = √(LamLoc γ c u V * x ^ 2) * √(LamLoc γ c u V * y ^ 2) := by
  rw [sqrt_lam_sq c hc, sqrt_lam_sq c hc]
  have := Real.mul_self_sqrt (LamLoc_nonneg (γ := γ) c hc u V)
  calc LamLoc γ c u V * (|x| * |y|) = (√(LamLoc γ c u V) * √(LamLoc γ c u V)) * (|x| * |y|) := by
        rw [this]
    _ = _ := by ring

/-- If `0 < c`, then `c ^ γ * bracket (ringV c u V) ^ (γ + 2)` equals `c⁻¹ ^ 3 * LamLoc γ c u V`.
-/
theorem bracket_mul_lam {c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    c ^ γ * bracket (ringV c u V) ^ (γ + 2) = c⁻¹ ^ 3 * LamLoc γ c u V := by
  rw [cpow_shift hc γ, LamLoc]; ring

/-- `kappa2` is positive. -/
theorem kappa2_pos : 0 < kappa2 := by norm_num [kappa2]

/-- Bound of the pairing of the third part of `Nloc` with `h` (step in the proof of `Nloc_core`). -/
private theorem Nloc_core_c3 {γ N K₁ : ℝ} (hK₁0 : 0 ≤ K₁)
    (hK₁ : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ (V x y : Vel 3),
    |⟪Aloc γ c u f V x, y⟫| ≤ K₁ * c⁻¹ ^ 3 * wL2 N c u f * √(sigmaForm γ c u V x) * √(sigmaForm γ c
    u V y)) (Kb : ℝ) {K₅ : ℝ} (hK₅0 : 0 ≤ K₅)
    (hK₅ : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ (V : Vel 3),
    DifferentiableAt ℝ (fun V' ↦ Aloc γ c u f V' (ringV c u V')) V ∧ |divergence (fun V' ↦ Aloc γ c
    u f V' (ringV c u V')) V| ≤ K₅ * wL2 N c u f * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 2))
    (hk : 0 < kappa2) {K : ℝ} (hK_def : K = (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅)) {c : ℝ}
    (hc : 0 < c) {u : Vel 3} {f g h : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) {W : ℝ}
    (hW_def : W = wL2 N c u f) (hW0 : 0 ≤ W)
    (hsym : ∀ V x y, ⟪Aloc γ c u f V x, y⟫ = ⟪x, Aloc γ c u f V y⟫)
    (C2h : ContDiff ℝ 1 fun V ↦ h V • Aloc γ c u f V (ringV c u V))
    (P2h : PolyBd fun V ↦ ‖h V • Aloc γ c u f V (ringV c u V)‖)
    (D2h : PolyBd fun V ↦ ‖fderiv ℝ (fun V ↦ h V • Aloc γ c u f V (ringV c u V)) V‖)
    (hhC : Differentiable ℝ h) (hgc : Continuous g) {Qh : Vel 3 → ℝ}
    (hQh_def : Qh = fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))
    {Pg : Vel 3 → ℝ} (hPg_def : Pg = fun V ↦ LamLoc γ c u V * g V ^ 2) (iLg : Integrable Pg volume)
    (hQh0 : ∀ V, 0 ≤ Qh V) (hPg0 : ∀ V, 0 ≤ Pg V) (iQh : Integrable Qh)
    (sQh1 : ∀ V, √(sigmaForm γ c u V (gradient h V)) ≤ √(Qh V))
    (sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V))
    (mono : ∀ K' : ℝ, K' ≤ K → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → K' * c⁻¹ ^ 3 * W * X * Y ≤ K * c⁻¹ ^ 3 * W
    * X * Y) (hKk : kappa2 * (K₅ + K₁) ≤ K) (hcγ : c⁻¹ * c ^ (γ + 1) = c ^ γ) :
    |∫ V, Nloc γ c u 3 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) := by
  subst hPg_def hQh_def hW_def hK_def
  set K : ℝ := (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅) with hK_def
  set W : ℝ := wL2 N c u f with hW_def
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V) with
      hQh_def
  set Pg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 with hPg_def
  have e : ∫ V, Nloc γ c u 3 f g V * h V = ∫ V, kappa2 * c⁻¹ *
      (divergence (fun V ↦ h V • Aloc γ c u f V (ringV c u V)) V * g V) := by
    have ep : ∀ V, Nloc γ c u 3 f g V * h V =
        -(kappa2 * c⁻¹) * ⟪h V • Aloc γ c u f V (ringV c u V), gradient g V⟫ := by
      intro V
      simp only [Nloc]
      rw [real_inner_smul_left, real_inner_comm (Aloc γ c u f V (gradient g V)) (ringV c u V),
        hsym, real_inner_comm (Aloc γ c u f V (ringV c u V)) (gradient g V)]
      ring
    simp only [ep, integral_const_mul]
    rw [integral_divergence_mul_schwartz C2h hg P2h D2h]
    ring
  rw [e]
  refine (abs_integral_le_sqrt (I := fun V ↦ kappa2 * c⁻¹ *
    (divergence (fun V ↦ h V • Aloc γ c u f V (ringV c u V)) V * g V))
    ((continuous_const.mul ((continuous_divergence C2h).mul
    hgc)).aestronglyMeasurable) iLg iQh hPg0 hQh0 (by positivity) fun V ↦ ?_).trans
      (mono _ hKk _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hhd := hhC V
  obtain ⟨hArd, hdiv⟩ := hK₅ c hc u f hf V
  rw [divergence_smul_eq hhd hArd]
  have hA := hK₁ c hc u f hf V (ringV c u V) (gradient h V)
  rw [real_inner_comm] at hA
  have hr := sqrt_sigma_ringV_le (γ := γ) hc u V
  have hl := sqrt_lam_sq (γ := γ) c hc.le u V (g V)
  have hlh := lam_abs_mul_abs (γ := γ) c hc.le u V (g V) (h V)
  have hjl := bracket_mul_lam (γ := γ) hc u V
  have hsS := Real.sqrt_nonneg (sigmaForm γ c u V (gradient h V))
  have hsL := Real.sqrt_nonneg (LamLoc γ c u V)
  have hJ := (bracket_rpow_pos (ringV c u V) (γ + 2)).le
  have t1 : |h V * divergence (fun V ↦ Aloc γ c u f V (ringV c u V)) V| ≤
      |h V| * (K₅ * W * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 2)) := by
    rw [abs_mul]; gcongr
  have t2 : |⟪gradient h V, Aloc γ c u f V (ringV c u V)⟫| ≤
      K₁ * c⁻¹ ^ 3 * W * (c * √(LamLoc γ c u V)) * √(sigmaForm γ c u V (gradient h V)) := by
    refine hA.trans ?_; gcongr
  calc |kappa2 * c⁻¹ * ((h V * divergence (fun V ↦ Aloc γ c u f V (ringV c u V)) V +
        ⟪gradient h V, Aloc γ c u f V (ringV c u V)⟫) * g V)|
      ≤ kappa2 * c⁻¹ * ((|h V| * (K₅ * W * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 2)) +
        K₁ * c⁻¹ ^ 3 * W * (c * √(LamLoc γ c u V)) *
          √(sigmaForm γ c u V (gradient h V))) * |g V|) := by
        rw [abs_mul (kappa2 * c⁻¹), abs_of_pos (by positivity : 0 < kappa2 * c⁻¹), abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (add_le_add t1 t2)
    _ = kappa2 * K₅ * W * ((c⁻¹ * c ^ (γ + 1)) * bracket (ringV c u V) ^ (γ + 2)) *
          (|g V| * |h V|) + kappa2 * K₁ * c⁻¹ ^ 3 * W * (c⁻¹ * c) *
          (√(LamLoc γ c u V) * |g V|) * √(sigmaForm γ c u V (gradient h V)) := by ring
    _ = kappa2 * K₅ * c⁻¹ ^ 3 * W * (LamLoc γ c u V * (|g V| * |h V|)) +
          kappa2 * K₁ * c⁻¹ ^ 3 * W * √(Pg V) * √(sigmaForm γ c u V (gradient h V)) := by
        rw [hcγ, hjl, inv_mul_cancel₀ hc.ne', ← hl]; ring
    _ = kappa2 * K₅ * c⁻¹ ^ 3 * W * √(Pg V) * √(LamLoc γ c u V * h V ^ 2) +
          kappa2 * K₁ * c⁻¹ ^ 3 * W * √(Pg V) * √(sigmaForm γ c u V (gradient h V)) := by
        rw [hlh]; ring
    _ ≤ kappa2 * K₅ * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) +
          kappa2 * K₁ * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) := by
        have := Real.sqrt_nonneg (Pg V)
        exact add_le_add (mul_le_mul_of_nonneg_left (sQh2 V) (by positivity))
          (mul_le_mul_of_nonneg_left (sQh1 V) (by positivity))
    _ = kappa2 * (K₅ + K₁) * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) := by ring

/-- Bound of the pairing of the fourth part of `Nloc` with `h` (step in the proof of `Nloc_core`).
-/
private theorem Nloc_core_c4 {γ N K₁ : ℝ} (hK₁0 : 0 ≤ K₁)
    (hK₁ : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ (V x y : Vel 3),
    |⟪Aloc γ c u f V x, y⟫| ≤ K₁ * c⁻¹ ^ 3 * wL2 N c u f * √(sigmaForm γ c u V x) * √(sigmaForm γ c
    u V y)) (Kb K₅ : ℝ) (hk : 0 < kappa2) {K : ℝ}
    (hK_def : K = (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅)) {c : ℝ} (hc : 0 < c) {u : Vel 3}
    {f g h : Vel 3 → ℝ} (hf : IsSchwartzFn f) {W : ℝ} (hW_def : W = wL2 N c u f) (hW0 : 0 ≤ W)
    (hci : 0 ≤ c⁻¹ ^ 3) (hgc : Continuous g) (hhc : Continuous h)
    (hArC : Continuous fun V ↦ Aloc γ c u f V (ringV c u V)) (hrc : Continuous (ringV c u))
    {Qh : Vel 3 → ℝ}
    (hQh_def : Qh = fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))
    {Pg : Vel 3 → ℝ} (hPg_def : Pg = fun V ↦ LamLoc γ c u V * g V ^ 2) (iLg : Integrable Pg volume)
    (hLam0 : ∀ V, 0 ≤ LamLoc γ c u V) (hQh0 : ∀ V, 0 ≤ Qh V) (hPg0 : ∀ V, 0 ≤ Pg V)
    (iQh : Integrable Qh) (sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V))
    (mono : ∀ K' : ℝ, K' ≤ K → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → K' * c⁻¹ ^ 3 * W * X * Y ≤ K * c⁻¹ ^ 3 * W
    * X * Y) (hKk2 : kappa2 ^ 2 * K₁ ≤ K) :
    |∫ V, Nloc γ c u 4 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) := by
  subst hPg_def hQh_def hW_def hK_def
  set K : ℝ := (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅) with hK_def
  set W : ℝ := wL2 N c u f with hW_def
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V) with
      hQh_def
  set Pg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 with hPg_def
  simp only [Nloc]
  refine (abs_integral_le_sqrt (I := fun V ↦ kappa2 ^ 2 * c⁻¹ ^ 2 * g V *
    ⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫ * h V)
    ((((continuous_const.mul hgc).mul (hrc.inner hArC)).mul
      hhc).aestronglyMeasurable) iLg iQh hPg0 hQh0 (by positivity) fun V ↦ ?_).trans
      (mono _ hKk2 _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hA := hK₁ c hc u f hf V (ringV c u V) (ringV c u V)
  rw [real_inner_comm] at hA
  have hr := sqrt_sigma_ringV_le (γ := γ) hc u V
  have hlh := lam_abs_mul_abs (γ := γ) c hc.le u V (g V) (h V)
  have hsL := Real.sqrt_nonneg (LamLoc γ c u V)
  have hsr := Real.sqrt_nonneg (sigmaForm γ c u V (ringV c u V))
  have hrr : √(sigmaForm γ c u V (ringV c u V)) * √(sigmaForm γ c u V (ringV c u V)) ≤
      c ^ 2 * LamLoc γ c u V := by
    calc _ ≤ (c * √(LamLoc γ c u V)) * (c * √(LamLoc γ c u V)) :=
          mul_le_mul hr hr hsr (by positivity)
      _ = c ^ 2 * (√(LamLoc γ c u V) * √(LamLoc γ c u V)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hLam0 V)]
  calc |kappa2 ^ 2 * c⁻¹ ^ 2 * g V * ⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫ * h V|
      = kappa2 ^ 2 * c⁻¹ ^ 2 * (|g V| * |h V|) *
          |⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫| := by
        simp only [abs_mul, abs_pow, abs_of_pos hk, abs_of_pos (inv_pos.2 hc)]; ring
    _ ≤ kappa2 ^ 2 * c⁻¹ ^ 2 * (|g V| * |h V|) * (K₁ * c⁻¹ ^ 3 * W *
          (√(sigmaForm γ c u V (ringV c u V)) * √(sigmaForm γ c u V (ringV c u V)))) := by
        gcongr; refine hA.trans (le_of_eq ?_); ring
    _ ≤ kappa2 ^ 2 * c⁻¹ ^ 2 * (|g V| * |h V|) * (K₁ * c⁻¹ ^ 3 * W *
          (c ^ 2 * LamLoc γ c u V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr
          (mul_nonneg (mul_nonneg hK₁0 hci) hW0))
          (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = kappa2 ^ 2 * K₁ * c⁻¹ ^ 3 * W * (c⁻¹ ^ 2 * c ^ 2) *
          (LamLoc γ c u V * (|g V| * |h V|)) := by ring
    _ = kappa2 ^ 2 * K₁ * c⁻¹ ^ 3 * W * (LamLoc γ c u V * (|g V| * |h V|)) := by
        rw [show c⁻¹ ^ 2 * c ^ 2 = 1 by field_simp]; ring
    _ ≤ kappa2 ^ 2 * K₁ * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) := by
        rw [hlh, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (sQh2 V) (by positivity)

/-- Bound of the pairing of the fifth part of `Nloc` with `h` (step in the proof of `Nloc_core`). -/
private theorem Nloc_core_c5 {γ N : ℝ} (K₁ : ℝ) {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ (V : Vel 3), ‖bloc γ
    c u f V‖ ≤ Kb * wL2 N c u f * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) (K₅ : ℝ)
    (hk : 0 < kappa2) {K : ℝ} (hK_def : K = (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅)) {c : ℝ}
    (hc : 0 < c) {u : Vel 3} {f g h : Vel 3 → ℝ} (hf : IsSchwartzFn f) {W : ℝ}
    (hW_def : W = wL2 N c u f) (hW0 : 0 ≤ W) (hgc : Continuous g) (hhc : Continuous h)
    (hbC : Continuous (bloc γ c u f)) (hrc : Continuous (ringV c u)) {Qh : Vel 3 → ℝ}
    (hQh_def : Qh = fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))
    {Pg : Vel 3 → ℝ} (hPg_def : Pg = fun V ↦ LamLoc γ c u V * g V ^ 2) (iLg : Integrable Pg volume)
    (hQh0 : ∀ V, 0 ≤ Qh V) (hPg0 : ∀ V, 0 ≤ Pg V) (iQh : Integrable Qh)
    (sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V))
    (mono : ∀ K' : ℝ, K' ≤ K → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → K' * c⁻¹ ^ 3 * W * X * Y ≤ K * c⁻¹ ^ 3 * W
    * X * Y) (hKkb : kappa2 * Kb ≤ K) (hcγ : c⁻¹ * c ^ (γ + 1) = c ^ γ) :
    |∫ V, Nloc γ c u 5 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) := by
  subst hPg_def hQh_def hW_def hK_def
  set K : ℝ := (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅) with hK_def
  set W : ℝ := wL2 N c u f with hW_def
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V) with
      hQh_def
  set Pg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 with hPg_def
  simp only [Nloc]
  refine (abs_integral_le_sqrt (I := fun V ↦ kappa2 * c⁻¹ * g V *
    ⟪bloc γ c u f V, ringV c u V⟫ * h V)
    ((((continuous_const.mul hgc).mul (hbC.inner hrc)).mul
      hhc).aestronglyMeasurable) iLg iQh hPg0 hQh0 (by positivity) fun V ↦ ?_).trans
      (mono _ hKkb _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hb := hKb c hc u f hf V
  have hlh := lam_abs_mul_abs (γ := γ) c hc.le u V (g V) (h V)
  have hjl := bracket_mul_lam (γ := γ) hc u V
  have hx := norm_le_bracket (ringV c u V)
  have hJ1 := (bracket_rpow_pos (ringV c u V) (γ + 1)).le
  have eJ : bracket (ringV c u V) ^ (γ + 1) * bracket (ringV c u V) = bracket (ringV c u V) ^ (γ +
      2) := by
    rw [show γ + 2 = (γ + 1) + 1 by ring, Real.rpow_add_one (bracket_pos _).ne' (γ + 1)]
  calc |kappa2 * c⁻¹ * g V * ⟪bloc γ c u f V, ringV c u V⟫ * h V|
      ≤ kappa2 * c⁻¹ * (|g V| * |h V|) * (‖bloc γ c u f V‖ * ‖ringV c u V‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < kappa2 * c⁻¹)]
        have := abs_real_inner_le_norm (bloc γ c u f V) (ringV c u V)
        have := mul_nonneg (abs_nonneg (g V)) (abs_nonneg (h V))
        calc kappa2 * c⁻¹ * |g V| * |⟪bloc γ c u f V, ringV c u V⟫| * |h V|
            = kappa2 * c⁻¹ * (|g V| * |h V|) * |⟪bloc γ c u f V, ringV c u V⟫| := by ring
          _ ≤ _ := by gcongr
    _ ≤ kappa2 * c⁻¹ * (|g V| * |h V|) *
          ((Kb * W * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) * bracket (ringV c u V)) := by
        gcongr
    _ = kappa2 * Kb * W * ((c⁻¹ * c ^ (γ + 1)) *
          (bracket (ringV c u V) ^ (γ + 1) * bracket (ringV c u V))) * (|g V| * |h V|) := by ring
    _ = kappa2 * Kb * c⁻¹ ^ 3 * W * (LamLoc γ c u V * (|g V| * |h V|)) := by
        rw [hcγ, eJ, hjl]; ring
    _ ≤ kappa2 * Kb * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) := by
        rw [hlh, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (sQh2 V) (by positivity)

/-- **Core of Lemma 5.4**: integrations by parts and pointwise bounds for `N₁, …, N₆`. -/
theorem Nloc_core (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c →
    ∀ (u : Vel 3) (f g h : Vel 3 → ℝ), IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h →
      (|∫ V, Nloc γ c u 0 f g V * h V| ≤ K * c⁻¹ ^ 3 * wL2 N c u f *
        √(∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))) *
        √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)))) ∧
      ∀ i : Fin 6, i ≠ 0 → |∫ V, Nloc γ c u i f g V * h V| ≤ K * c⁻¹ ^ 3 * wL2 N c u f *
        √(∫ V, LamLoc γ c u V * g V ^ 2) *
        √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V))) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := abs_inner_Aloc_le hγ N hN
  obtain ⟨Kb, hKb0, hKb⟩ := norm_bloc_le hγ N hN
  obtain ⟨K₅, hK₅0, hK₅⟩ := abs_divergence_Aloc_ringV_le hγ N hN
  have hk := kappa2_pos
  have hk1 : kappa2 ≤ 1 := by norm_num [kappa2]
  set K := (1 + kappa2 + kappa2 ^ 2) * (K₁ + Kb + K₅) with hKdef
  refine ⟨K, by positivity, fun c hc u f g h hf hg hh ↦ ?_⟩
  have hγ' : -1 < γ := by linarith
  set W := wL2 N c u f
  have hW0 : 0 ≤ W := wL2_nonneg N c u f
  have hci : 0 < c⁻¹ ^ 3 := by positivity
  obtain ⟨hFm, hFi, hFi0⟩ := sqrtM1_regular (γ := γ) hc u hf
  have hF := isSchwartzFn_sqrtM1loc_mul hc u hf
  obtain ⟨hFi', hFg⟩ := schwartzFn_integrable_weight hF (γ + 2)
  have hsym : ∀ V x y, ⟪Aloc γ c u f V x, y⟫ = ⟪x, Aloc γ c u f V y⟫ := fun V x y ↦
    inner_diffMatrix_comm (by linarith) hFm hFi0 V x y
  obtain ⟨⟨C0g, P0g, D0g⟩, ⟨C1g, P1g, D1g⟩, ⟨C2g, P2g, D2g⟩⟩ := fields_regular hγ hc u hf hg
  obtain ⟨-, -, ⟨C2h, P2h, D2h⟩⟩ := fields_regular hγ hc u hf hh
  have hgC : ContDiff ℝ 1 g := schwartzFn_contDiff hg
  have hhC : ContDiff ℝ 1 h := schwartzFn_contDiff hh
  have hgc := hgC.continuous
  have hhc := hhC.continuous
  have hgrc := schwartzFn_continuous_gradient hg
  have hhrc := schwartzFn_continuous_gradient hh
  have hArC : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V (ringV c u V) :=
    contDiff_diffMatrix_field hγ' hFm hFi (contDiff_ringV c u)
  have hbC : ContDiff ℝ 1 (bloc γ c u f) := contDiff_drift hγ'
    ((schwartzFn_contDiff hF (n := 1)).differentiable one_ne_zero) hFi' hFg
  have hrc : Continuous (ringV c u) := (contDiff_ringV c u).continuous
  obtain ⟨iLg, iSg⟩ := integrable_local hγ hc u hg
  obtain ⟨iLh, iSh⟩ := integrable_local hγ hc u hh
  set Qg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V)
  set Qh : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)
  set Pg : Vel 3 → ℝ := fun V ↦ LamLoc γ c u V * g V ^ 2
  have hLam0 : ∀ V, 0 ≤ LamLoc γ c u V := fun V ↦ LamLoc_nonneg c hc.le u V
  have hS0 : ∀ V ξ, 0 ≤ sigmaForm γ c u V ξ := fun V ξ ↦ sigmaForm_nonneg_loc c hc.le u V ξ
  have hQg0 : ∀ V, 0 ≤ Qg V := fun V ↦ add_nonneg (mul_nonneg (hLam0 V) (sq_nonneg _)) (hS0 V _)
  have hQh0 : ∀ V, 0 ≤ Qh V := fun V ↦ add_nonneg (mul_nonneg (hLam0 V) (sq_nonneg _)) (hS0 V _)
  have hPg0 : ∀ V, 0 ≤ Pg V := fun V ↦ mul_nonneg (hLam0 V) (sq_nonneg _)
  have iQg : Integrable Qg := iLg.add iSg
  have iQh : Integrable Qh := iLh.add iSh
  have sQh1 : ∀ V, √(sigmaForm γ c u V (gradient h V)) ≤ √(Qh V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (hLam0 V) (sq_nonneg _)))
  have sQh2 : ∀ V, √(LamLoc γ c u V * h V ^ 2) ≤ √(Qh V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (hS0 V _))
  have sQg1 : ∀ V, √(sigmaForm γ c u V (gradient g V)) ≤ √(Qg V) := fun V ↦
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (hLam0 V) (sq_nonneg _)))
  -- final monotonicity in the constant
  have mono : ∀ K' : ℝ, K' ≤ K → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      K' * c⁻¹ ^ 3 * W * X * Y ≤ K * c⁻¹ ^ 3 * W * X * Y := fun K' hK' X Y hX hY ↦ by
    have := mul_nonneg (mul_nonneg (mul_nonneg hci.le hW0) hX) hY
    nlinarith
  have hK1 : K₁ ≤ K := by
    rw [hKdef]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ kappa2 + kappa2 ^ 2)
      (by positivity : (0 : ℝ) ≤ K₁ + Kb + K₅)]
  have hKb' : Kb ≤ K := by
    rw [hKdef]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ kappa2 + kappa2 ^ 2)
      (by positivity : (0 : ℝ) ≤ K₁ + Kb + K₅)]
  have hKk : kappa2 * (K₅ + K₁) ≤ K := by
    rw [hKdef]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + kappa2 ^ 2)
      (by positivity : (0 : ℝ) ≤ K₁ + Kb + K₅), mul_nonneg hk.le hKb0]
  have hKk1 : kappa2 * K₁ ≤ K := le_trans (by nlinarith) hKk
  have hKkb : kappa2 * Kb ≤ K := by
    rw [hKdef]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + kappa2 ^ 2)
      (by positivity : (0 : ℝ) ≤ K₁ + Kb + K₅), mul_nonneg hk.le hK₁0, mul_nonneg hk.le hK₅0]
  have hKk2 : kappa2 ^ 2 * K₁ ≤ K := by
    rw [hKdef]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + kappa2)
      (by positivity : (0 : ℝ) ≤ K₁ + Kb + K₅), mul_nonneg (sq_nonneg kappa2) hKb0,
      mul_nonneg (sq_nonneg kappa2) hK₅0]
  have hIP : 0 ≤ ∫ V, Pg V := integral_nonneg fun V ↦ hPg0 V
  have hIQg : 0 ≤ ∫ V, Qg V := integral_nonneg fun V ↦ hQg0 V
  have hIQh : 0 ≤ ∫ V, Qh V := integral_nonneg fun V ↦ hQh0 V
  constructor
  · -- `N₁`
    have e0 : ∫ V, Nloc γ c u 0 f g V * h V =
        -∫ V, ⟪Aloc γ c u f V (gradient g V), gradient h V⟫ :=
      integral_divergence_mul_schwartz C0g hh P0g D0g
    rw [e0, abs_neg]
    refine (abs_integral_le_sqrt ((C0g.continuous.inner hhrc).aestronglyMeasurable) iQg iQh hQg0
      hQh0 (by positivity) fun V ↦ ?_).trans (mono _ hK1 _ _ (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    refine (hK₁ c hc u f hf V _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sQg1 V) (by positivity)) (sQh1 V)
      (Real.sqrt_nonneg _) (by positivity)
  -- `N₂`
  have c1 : |∫ V, Nloc γ c u 1 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) := by
    have e : ∫ V, Nloc γ c u 1 f g V * h V = ∫ V, ⟪g V • bloc γ c u f V, gradient h V⟫ := by
      simp only [Nloc, neg_mul, integral_neg]
      rw [integral_divergence_mul_schwartz C1g hh P1g D1g, neg_neg]
    rw [e]
    refine (abs_integral_le_sqrt (((hgc.smul hbC.continuous).inner hhrc).aestronglyMeasurable)
      iLg iQh hPg0 hQh0 (by positivity) fun V ↦ ?_).trans (mono _ hKb' _ _
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hb := hKb c hc u f hf V
    have hw := weight_le_sqrt_lam_sigma (γ := γ) hc u V (g V) (gradient h V)
    have hcs := cpow_shift hc (γ + 1)
    rw [show γ + 1 + 3 = γ + 4 by ring] at hcs
    calc |⟪g V • bloc γ c u f V, gradient h V⟫|
        ≤ |g V| * ‖bloc γ c u f V‖ * ‖gradient h V‖ := by
          rw [real_inner_smul_left, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |g V| * (Kb * W * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) * ‖gradient h V‖ := by
          gcongr
      _ = Kb * c⁻¹ ^ 3 * W * (c ^ (γ + 4) * bracket (ringV c u V) ^ (γ + 1) *
            (|g V| * ‖gradient h V‖)) := by rw [hcs]; ring
      _ ≤ Kb * c⁻¹ ^ 3 * W * (√(LamLoc γ c u V * g V ^ 2) *
            √(sigmaForm γ c u V (gradient h V))) := by gcongr
      _ ≤ Kb * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (sQh1 V) (by positivity)
  have hkc : kappa2 * c⁻¹ * c = kappa2 := by field_simp
  -- `N₃`
  have c2 : |∫ V, Nloc γ c u 2 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) := by
    have e : ∫ V, Nloc γ c u 2 f g V * h V =
        ∫ V, kappa2 * c⁻¹ * ⟪g V • Aloc γ c u f V (ringV c u V), gradient h V⟫ := by
      simp only [Nloc, mul_assoc, integral_const_mul]
      rw [integral_divergence_mul_schwartz C2g hh P2g D2g]
      ring
    rw [e]
    refine (abs_integral_le_sqrt ((continuous_const.mul ((hgc.smul hArC.continuous).inner
      hhrc)).aestronglyMeasurable) iLg iQh hPg0 hQh0 (by positivity) fun V ↦ ?_).trans
        (mono _ hKk1 _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hA := hK₁ c hc u f hf V (ringV c u V) (gradient h V)
    have hr := sqrt_sigma_ringV_le (γ := γ) hc u V
    have hl := sqrt_lam_sq (γ := γ) c hc.le u V (g V)
    have hsS := Real.sqrt_nonneg (sigmaForm γ c u V (gradient h V))
    calc |kappa2 * c⁻¹ * ⟪g V • Aloc γ c u f V (ringV c u V), gradient h V⟫|
        = kappa2 * c⁻¹ * (|g V| * |⟪Aloc γ c u f V (ringV c u V), gradient h V⟫|) := by
          simp only [real_inner_smul_left, abs_mul, abs_of_pos hk, abs_of_pos (inv_pos.2 hc)]
      _ ≤ kappa2 * c⁻¹ * (|g V| * (K₁ * c⁻¹ ^ 3 * W * (c * √(LamLoc γ c u V)) *
            √(sigmaForm γ c u V (gradient h V)))) := by
          gcongr
          refine hA.trans ?_
          gcongr
      _ = kappa2 * K₁ * c⁻¹ ^ 3 * W * (√(LamLoc γ c u V) * |g V|) *
            √(sigmaForm γ c u V (gradient h V)) := by field_simp
      _ ≤ kappa2 * K₁ * c⁻¹ ^ 3 * W * √(Pg V) * √(Qh V) := by
          rw [← hl]
          exact mul_le_mul_of_nonneg_left (sQh1 V) (by positivity)
  have hcγ : c⁻¹ * c ^ (γ + 1) = c ^ γ := by
    rw [Real.rpow_add_one hc.ne' γ]; field_simp
  -- `N₄`
  have c3 : |∫ V, Nloc γ c u 3 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) :=
      Nloc_core_c3 hK₁0 hK₁ Kb hK₅0 hK₅ hk rfl hc hf hg rfl hW0 hsym C2h P2h D2h
        (hhC.differentiable one_ne_zero) hgc rfl rfl iLg
      hQh0 hPg0 iQh sQh1 sQh2 mono hKk hcγ
  -- `N₅`
  have c4 : |∫ V, Nloc γ c u 4 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) :=
      Nloc_core_c4 hK₁0 hK₁ Kb K₅ hk rfl hc hf rfl hW0 hci.le hgc hhc hArC.continuous hrc rfl rfl
        iLg hLam0 hQh0
      hPg0 iQh sQh2 mono hKk2
  -- `N₆`
  have c5 : |∫ V, Nloc γ c u 5 f g V * h V| ≤ K * c⁻¹ ^ 3 * W * √(∫ V, Pg V) * √(∫ V, Qh V) :=
      Nloc_core_c5 K₁ hKb0 hKb K₅ hk rfl hc hf rfl hW0 hgc hhc hbC.continuous hrc rfl rfl iLg
        hQh0 hPg0 iQh
      sQh2 mono hKkb hcγ
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5

/-- The square root of the local weighted collision energy integral is controlled by the local
sigma norm. -/
theorem sqrt_integral_local_le {Cs : ℝ}
    (hCs : ∀ c, 0 < c → ∀ (u : Vel 3) (g : Vel 3 → ℝ), IsSchwartzFn g →
      ∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V)) ≤
        Cs * (sigmaLocSq γ c u g).toReal) (hCs0 : 0 ≤ Cs) {c : ℝ} (hc : 0 < c) (u : Vel 3)
    {g : Vel 3 → ℝ} (hg : IsSchwartzFn g) :
    √(∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))) ≤
      √Cs * sigmaLoc γ c u g := by
  rw [sigmaLoc, ← Real.sqrt_mul hCs0]
  exact Real.sqrt_le_sqrt (hCs c hc u g hg)


/-- **(5.10)**: `N(f, g) = Σᵢ Nᵢ(f, g)` (from `∇ log M₁^{1/2} = −κ₂ c⁻¹ V̊`). -/
theorem nonlinLoc_eq_sum (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (u : Vel 3) {f g : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) (V : Vel 3) :
    nonlinLoc γ c u f g V = ∑ i, Nloc γ c u i f g V := by
  have hθ : 0 < 3 / 5 * c ^ 2 := by positivity
  set s : Vel 3 → ℝ := sqrtMaxwellian u (3 / 5 * c ^ 2) with hsdef
  have hsM : ∀ W, √(M1loc c u W) = s W := fun W ↦ rfl
  set F : Vel 3 → ℝ := fun W ↦ √(M1loc c u W) * f W with hFdef
  have hF : IsSchwartzFn F := isSchwartzFn_sqrtM1loc_mul hc u hf
  obtain ⟨hFi, hFg⟩ := schwartzFn_integrable_weight hF (γ + 2)
  have hFC : ContDiff ℝ 1 F := schwartzFn_contDiff hF
  have hFm : AEStronglyMeasurable F := hFC.continuous.aestronglyMeasurable
  have hγ' : -1 < γ := by linarith
  have hgC2 : ContDiff ℝ 2 g := schwartzFn_contDiff hg
  have hgC : ContDiff ℝ 1 g := schwartzFn_contDiff hg
  have hgd : Differentiable ℝ g := hgC.differentiable one_ne_zero
  have hsd : Differentiable ℝ s := (contDiff_sqrtMaxwellian (n := 1) hθ).differentiable one_ne_zero
  set κ : ℝ := kappa2 * c⁻¹ with hκ
  set r : Vel 3 → Vel 3 := ringV c u with hr
  set A : Vel 3 → Vel 3 → Vel 3 := fun V e ↦ diffMatrix γ F V e with hA
  set b : Vel 3 → Vel 3 := drift γ F with hb
  have hAadd : ∀ V e e', A V (e + e') = A V e + A V e' := diffMatrix_add_right hγ' hFm hFi
  have hAsmul : ∀ V (t : ℝ) e, A V (t • e) = t • A V e := fun V t e ↦
    diffMatrix_smul_right γ F V t e
  have hgs : ∀ V, gradient s V = -(s V) • (κ • r V) := fun V ↦ by
    rw [hsdef, gradient_sqrtMaxwellian hθ, two_theta_inv_smul hc.ne']
  have hGg : ∀ V, gradient (fun W ↦ s W * g W) V = s V • (gradient g V - g V • (κ • r V)) := by
    intro V
    rw [gradient_mul_eq (hsd V) (hgd V), hgs]
    module
  set Ψ : Vel 3 → Vel 3 := fun V ↦ A V (gradient g V) - (κ * g V) • A V (r V) - g V • b V
    with hΨ
  have hflux : (fun V ↦ diffMatrix γ F V (gradient (fun W ↦ √(M1loc c u W) * g W) V) -
      (√(M1loc c u V) * g V) • drift γ F V) = fun V ↦ s V • Ψ V := by
    funext V
    simp only [hsM]
    rw [hGg]
    change A V _ - _ = _
    rw [hAsmul, sub_eq_add_neg (gradient g V), ← neg_one_smul ℝ (g V • κ • r V), hAadd, ← hb]
    simp only [hAsmul, hΨ]
    module
  -- differentiability
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hgC2.fderiv_right (by norm_num)
  have D1 : ContDiff ℝ 1 fun V ↦ A V (gradient g V) := by
    simp_rw [hA, diffMatrix_gradient_eq_sum hγ' hFm hFi g]
    exact ContDiff.sum fun j _ ↦ (hdg.clm_apply contDiff_const).smul
      (contDiff_diffMatrix hγ' hFm hFi _)
  have D2 : ContDiff ℝ 1 fun V ↦ A V (r V) := contDiff_diffMatrix_field hγ' hFm hFi
    (contDiff_ringV c u)
  have D3 : ContDiff ℝ 1 b := contDiff_drift hγ' (hFC.differentiable one_ne_zero) hFi hFg
  have d1 : DifferentiableAt ℝ (fun V ↦ A V (gradient g V)) V :=
    D1.differentiable one_ne_zero V
  have d2 : DifferentiableAt ℝ (fun V ↦ g V • A V (r V)) V :=
    (hgd V).smul (D2.differentiable one_ne_zero V)
  have d3 : DifferentiableAt ℝ (fun V ↦ g V • b V) V :=
    (hgd V).smul (D3.differentiable one_ne_zero V)
  have eΨ : Ψ = fun V ↦ (A V (gradient g V) - κ • (g V • A V (r V))) - g V • b V := by
    funext V; simp only [hΨ, smul_smul]
  have hΨd : DifferentiableAt ℝ Ψ V := by
    rw [eΨ]; exact (d1.sub (d2.const_smul κ)).sub d3
  have hdivΨ : divergence Ψ V = divergence (fun V ↦ A V (gradient g V)) V -
      κ * divergence (fun V ↦ g V • A V (r V)) V - divergence (fun V ↦ g V • b V) V := by
    have d2' : DifferentiableAt ℝ (fun V ↦ κ • (g V • A V (r V))) V := d2.const_smul κ
    have d12 : DifferentiableAt ℝ (fun V ↦ A V (gradient g V) - κ • (g V • A V (r V))) V :=
      d1.sub d2'
    rw [eΨ, divergence_sub d12 d3, divergence_sub d1 d2', divergence_const_smul]
  have key : nonlinLoc γ c u f g V =
      divergence (fun V' ↦ Aloc γ c u f V' (gradient g V')) V -
      (kappa2 * c⁻¹) * divergence (fun V' ↦ g V' • Aloc γ c u f V' (ringV c u V')) V -
      divergence (fun V' ↦ g V' • bloc γ c u f V') V -
      (kappa2 * c⁻¹) * (⟪ringV c u V, Aloc γ c u f V (gradient g V)⟫ -
        (kappa2 * c⁻¹) * g V * ⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫ -
        g V * ⟪ringV c u V, bloc γ c u f V⟫) := by
    change (√(M1loc c u V))⁻¹ * collision γ F (fun W ↦ √(M1loc c u W) * g W) V =
      divergence (fun V ↦ A V (gradient g V)) V -
      κ * divergence (fun V ↦ g V • A V (r V)) V - divergence (fun V ↦ g V • b V) V -
      κ * (⟪r V, A V (gradient g V)⟫ - κ * g V * ⟪r V, A V (r V)⟫ - g V * ⟪r V, b V⟫)
    rw [collision, hflux, divergence_smul_eq (hsd V) hΨd, hgs, hdivΨ, hsM]
    have hs0 : s V ≠ 0 := (sqrtMaxwellian_pos hθ V).ne'
    simp only [hΨ, real_inner_smul_left, inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  rw [key]
  simp only [Fin.sum_univ_six, Nloc]
  rw [real_inner_comm (bloc γ c u f V)]
  ring

/-- **BCGJVY Lemma 5.4** (first estimate): `|⟨Nᵢ(f, g), h⟩_V| ≲_N c^{−3} ‖⟨V̊⟩^{−N}f‖_{L²}
‖g‖_σ ‖h‖_σ`. -/
theorem Nloc_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ C : ℝ, ∀ (i : Fin 6) (c : ℝ), 0 < c →
    ∀ (u : Vel 3) (f g h : Vel 3 → ℝ), IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h →
      |∫ V, Nloc γ c u i f g V * h V| ≤
        C * c⁻¹ ^ 3 * wL2 N c u f * sigmaLoc γ c u g * sigmaLoc γ c u h := by
  obtain ⟨K, hK0, hK⟩ := Nloc_core hγ N hN
  obtain ⟨Cs, hCs1, hCs⟩ := sigmaLocSq_comparable hγ
  refine ⟨K * Cs, fun i c hc u f g h hf hg hh ↦ ?_⟩
  have hs : ∀ {φ : Vel 3 → ℝ}, IsSchwartzFn φ →
      √(∫ V, (LamLoc γ c u V * φ V ^ 2 + sigmaForm γ c u V (gradient φ V))) ≤
        √Cs * sigmaLoc γ c u φ := fun hφ ↦
    sqrt_integral_local_le (fun c hc u g hg ↦ (hCs c hc u g hg).2) (by linarith) hc u hφ
  have hW := wL2_nonneg N c u f
  have hci : 0 < c⁻¹ ^ 3 := by positivity
  have hsC := Real.sqrt_nonneg Cs
  have hCC : √Cs * √Cs = Cs := Real.mul_self_sqrt (by linarith)
  have hσg : 0 ≤ sigmaLoc γ c u g := Real.sqrt_nonneg _
  have hσh : 0 ≤ sigmaLoc γ c u h := Real.sqrt_nonneg _
  have hKcW : 0 ≤ K * c⁻¹ ^ 3 * wL2 N c u f := by positivity
  by_cases hi : i = 0
  · subst hi
    refine (hK c hc u f g h hf hg hh).1.trans ?_
    calc K * c⁻¹ ^ 3 * wL2 N c u f *
          √(∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))) *
          √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)))
        ≤ K * c⁻¹ ^ 3 * wL2 N c u f * (√Cs * sigmaLoc γ c u g) *
          (√Cs * sigmaLoc γ c u h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hs hg) hKcW) (hs hh) (Real.sqrt_nonneg _)
            (by positivity)
      _ = K * (√Cs * √Cs) * c⁻¹ ^ 3 * wL2 N c u f * sigmaLoc γ c u g * sigmaLoc γ c u h := by
          ring
      _ = _ := by rw [hCC]
  · refine ((hK c hc u f g h hf hg hh).2 i hi).trans ?_
    obtain ⟨iLg, iSg⟩ := integrable_local hγ hc u hg
    have hL : √(∫ V, LamLoc γ c u V * g V ^ 2) ≤
        √(∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V))) :=
      Real.sqrt_le_sqrt (integral_mono iLg (iLg.add iSg) fun V ↦
        le_add_of_nonneg_right (sigmaForm_nonneg_loc c hc.le u V _))
    calc K * c⁻¹ ^ 3 * wL2 N c u f * √(∫ V, LamLoc γ c u V * g V ^ 2) *
          √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)))
        ≤ K * c⁻¹ ^ 3 * wL2 N c u f * (√Cs * sigmaLoc γ c u g) *
          (√Cs * sigmaLoc γ c u h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hL.trans (hs hg)) hKcW) (hs hh)
            (Real.sqrt_nonneg _) (by positivity)
      _ = K * (√Cs * √Cs) * c⁻¹ ^ 3 * wL2 N c u f * sigmaLoc γ c u g * sigmaLoc γ c u h := by
          ring
      _ = _ := by rw [hCC]

/-- **BCGJVY Lemma 5.4** (improved estimate for `N₂, …, N₆`): `‖g‖_σ` replaced by `‖Λ^{1/2}g‖`. -/
theorem Nloc_le_Lam (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ C : ℝ, ∀ (i : Fin 6), i ≠ 0 →
    ∀ (c : ℝ), 0 < c → ∀ (u : Vel 3) (f g h : Vel 3 → ℝ), IsSchwartzFn f → IsSchwartzFn g →
      IsSchwartzFn h →
      |∫ V, Nloc γ c u i f g V * h V| ≤
        C * c⁻¹ ^ 3 * wL2 N c u f * lamL2 γ c u g * sigmaLoc γ c u h := by
  obtain ⟨K, hK0, hK⟩ := Nloc_core hγ N hN
  obtain ⟨Cs, hCs1, hCs⟩ := sigmaLocSq_comparable hγ
  refine ⟨K * √Cs, fun i hi c hc u f g h hf hg hh ↦ ?_⟩
  refine ((hK c hc u f g h hf hg hh).2 i hi).trans ?_
  rw [lamL2_eq c hc.le u (schwartzFn_contDiff hg (n := 0)).continuous]
  have h1 := sqrt_integral_local_le (fun c hc u g hg ↦ (hCs c hc u g hg).2)
    (by linarith) hc u hh
  have hW := wL2_nonneg N c u f
  have := Real.sqrt_nonneg (∫ V, LamLoc γ c u V * g V ^ 2)
  calc K * c⁻¹ ^ 3 * wL2 N c u f * √(∫ V, LamLoc γ c u V * g V ^ 2) *
        √(∫ V, (LamLoc γ c u V * h V ^ 2 + sigmaForm γ c u V (gradient h V)))
      ≤ K * c⁻¹ ^ 3 * wL2 N c u f * √(∫ V, LamLoc γ c u V * g V ^ 2) *
        (√Cs * sigmaLoc γ c u h) := by gcongr
    _ = _ := by ring

/-! ### Lemma 5.4 in the framework variables -/

/-- Assume `Φ` is continuous, `P` has at most polynomial growth in velocity, `h` is a Schwartz
function, and `∀ V, |Φ V| ≤ |P V| * |h V|`. Then `Φ` is integrable. -/
theorem integrable_of_polyBd_mul {Φ P h : Vel 3 → ℝ} (hΦ : Continuous Φ) (hP : PolyBd P)
    (hh : IsSchwartzFn h) (hle : ∀ V, |Φ V| ≤ |P V| * |h V|) : Integrable Φ := by
  obtain ⟨K, p, -, hK⟩ := hP
  exact ((rapidDecay_of_schwartz hh).of_le (K := K) (p := p) fun V ↦
    (hle V).trans (mul_le_mul_of_nonneg_right (hK V) (abs_nonneg _))).integrable
    hΦ.aestronglyMeasurable

/-- Each piece `Nᵢ(f, g) h` of (5.10) is integrable. -/
theorem integrable_Nloc_mul (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (u : Vel 3) {f g h : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) (hh : IsSchwartzFn h) (i : Fin 6) :
    Integrable fun V ↦ Nloc γ c u i f g V * h V := by
  have hγ' : -1 < γ := by linarith
  obtain ⟨⟨C0, P0, D0⟩, ⟨C1, P1, D1⟩, ⟨C2, P2, D2⟩⟩ := fields_regular hγ hc u hf hg
  obtain ⟨hFm, hFi, -⟩ := sqrtM1_regular (γ := γ) hc u hf
  have hF := isSchwartzFn_sqrtM1loc_mul hc u hf
  obtain ⟨hFi', hFg⟩ := schwartzFn_integrable_weight hF (γ + 2)
  have hbC : ContDiff ℝ 1 (bloc γ c u f) := contDiff_drift hγ'
    ((schwartzFn_contDiff hF (n := 1)).differentiable one_ne_zero) hFi' hFg
  have hArC : ContDiff ℝ 1 fun V ↦ Aloc γ c u f V (ringV c u V) :=
    contDiff_diffMatrix_field hγ' hFm hFi (contDiff_ringV c u)
  have hgc := (schwartzFn_contDiff hg (n := 0)).continuous
  have hhc := (schwartzFn_contDiff hh (n := 0)).continuous
  have hrc : Continuous (ringV c u) := (contDiff_ringV c u).continuous
  have hR := polyBd_ringV c u
  have hdiv : ∀ {F : Vel 3 → Vel 3}, ContDiff ℝ 1 F →
      PolyBd (fun V ↦ ‖fderiv ℝ F V‖) → ∀ (a : ℝ),
      Integrable fun V ↦ a * divergence F V * h V := by
    intro F hFC hFD a
    refine integrable_of_polyBd_mul ((continuous_const.mul (continuous_divergence hFC)).mul hhc)
      ((PolyBd.const (|a| * 3)).mul hFD) hh fun V ↦ ?_
    have h3 := abs_divergence_le ((hFC.differentiable one_ne_zero) V)
    beta_reduce
    calc |a * divergence F V * h V| = |a| * |divergence F V| * |h V| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a| * (3 * ‖fderiv ℝ F V‖) * |h V| := by gcongr
      _ = |(|a| * 3) * ‖fderiv ℝ F V‖| * |h V| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |a| * 3), abs_norm]; ring
  fin_cases i
  · simpa [Nloc] using hdiv C0 D0 1
  · simpa [Nloc] using hdiv C1 D1 (-1)
  · simpa [Nloc] using hdiv C2 D2 (-(kappa2 * c⁻¹))
  · refine integrable_of_polyBd_mul (by
      simp only [Nloc]
      exact (continuous_const.mul (hrc.inner C0.continuous)).mul hhc)
      ((PolyBd.const (kappa2 * c⁻¹)).mul (hR.mul P0)) hh fun V ↦ ?_
    beta_reduce
    simp only [Nloc]
    have hk : 0 < kappa2 * c⁻¹ := by have := kappa2_pos; positivity
    calc |-(kappa2 * c⁻¹) * ⟪ringV c u V, Aloc γ c u f V (gradient g V)⟫ * h V|
        = (kappa2 * c⁻¹) * |⟪ringV c u V, Aloc γ c u f V (gradient g V)⟫| * |h V| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hk]
      _ ≤ (kappa2 * c⁻¹) * (‖ringV c u V‖ * ‖Aloc γ c u f V (gradient g V)‖) * |h V| := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = _ := by
          rw [abs_mul (kappa2 * c⁻¹), abs_of_pos hk, abs_mul, abs_norm, abs_norm]
  · have hk : 0 < kappa2 ^ 2 * c⁻¹ ^ 2 := by have := kappa2_pos; positivity
    refine integrable_of_polyBd_mul (by
      simp only [Nloc]
      exact (((continuous_const.mul hgc).mul (hrc.inner hArC.continuous))).mul hhc)
      ((PolyBd.const (kappa2 ^ 2 * c⁻¹ ^ 2)).mul (hR.mul P2)) hh fun V ↦ ?_
    beta_reduce
    simp only [Nloc]
    calc |kappa2 ^ 2 * c⁻¹ ^ 2 * g V * ⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫ * h V|
        = (kappa2 ^ 2 * c⁻¹ ^ 2) * (|g V| * |⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫|) *
          |h V| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk]; ring
      _ ≤ (kappa2 ^ 2 * c⁻¹ ^ 2) * (|g V| * (‖ringV c u V‖ *
          ‖Aloc γ c u f V (ringV c u V)‖)) * |h V| := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = _ := by
          rw [abs_mul (kappa2 ^ 2 * c⁻¹ ^ 2), abs_of_pos hk, abs_mul, abs_norm, abs_norm,
            norm_smul, Real.norm_eq_abs]; ring
  · have hk : 0 < kappa2 * c⁻¹ := by have := kappa2_pos; positivity
    refine integrable_of_polyBd_mul (by
      simp only [Nloc]
      exact (((continuous_const.mul hgc).mul (hbC.continuous.inner hrc))).mul hhc)
      ((PolyBd.const (kappa2 * c⁻¹)).mul (hR.mul P1)) hh fun V ↦ ?_
    beta_reduce
    simp only [Nloc]
    calc |kappa2 * c⁻¹ * g V * ⟪bloc γ c u f V, ringV c u V⟫ * h V|
        = (kappa2 * c⁻¹) * (|g V| * |⟪bloc γ c u f V, ringV c u V⟫|) * |h V| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk]; ring
      _ ≤ (kappa2 * c⁻¹) * (|g V| * (‖bloc γ c u f V‖ * ‖ringV c u V‖)) * |h V| := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = _ := by
          rw [abs_mul (kappa2 * c⁻¹), abs_of_pos hk, abs_mul, abs_norm, abs_norm,
            norm_smul, Real.norm_eq_abs]; ring

/-- `wL2 0 c u f` equals `l2Norm f`. -/
theorem wL2_zero (c : ℝ) (u : Vel 3) (f : Vel 3 → ℝ) : wL2 0 c u f = l2Norm f := by
  simp [wL2, l2Norm, l2NormSq]

end KineticTheory.Landau.Implosion
