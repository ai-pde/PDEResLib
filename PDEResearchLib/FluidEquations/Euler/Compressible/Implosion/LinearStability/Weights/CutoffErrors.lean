import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Weights.Profile

/-!
# Weights: the cut-off errors (BCGJVY Lemma A.1)

Part of `LinearStability/Weights.lean`. Symbol bounds for `1/C̄_s`, `∇C̄_s`, `∇·Ū` and Lemma A.1
((A.4), (A.5): `EC_eq_zero_of_lt`, `EU_eq_zero_of_lt`, `EC_iteratedFDeriv_le`,
`EU_iteratedFDeriv_le`).
-/

open Real Set
open PDEResLib (bracket bracket_pos bracket_rpow_mul_inv bracket_rpow_sub_nat norm_le_bracket)
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open Symb
variable (P : ImplodingProfile)

/-! ### Lemma A.1: the cut-off errors -/

/-- **Lemma A.1** (support): `E_C = 0` on `{|X| < R_s}`. -/
theorem EC_eq_zero_of_lt {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ)
    {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) : (P.modBg χ R0).EC s X = 0 :=
  P.modBg_EC_eq_zero (fun Y hY => hχ.eq_one Y hY.le) hR0 hX

/-- **Lemma A.1** (support): `E_U = 0` on `{|X| < R_s}`. -/
theorem EU_eq_zero_of_lt {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ)
    {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) : (P.modBg χ R0).EU s X = 0 :=
  P.modBg_EU_eq_zero (fun Y hY => hχ.eq_one Y hY.le) hR0 hX

/-! #### Symbol bounds for `1/C̄_s`, `∇C̄_s`, `∇·Ū` -/

/-- Assume the Fréchet derivative of `f` satisfies the pointwise symbol bounds at `X` with
amplitude `A` and constants `K`. Then the gradient of `f` satisfies the pointwise symbol bounds at
`X` with amplitude `A` and constants `K`. -/
theorem SymbAt.gradient {f : R3 → ℝ} {K : ℕ → ℝ} {A : ℝ} {X : R3}
    (h : SymbAt (fderiv ℝ f) K A X) : SymbAt (gradient f) K A X := fun i => by
  have := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left
    (𝕜 := ℝ) (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ f) X i
  change ‖iteratedFDeriv ℝ i ((InnerProductSpace.toDual ℝ R3).symm ∘ fderiv ℝ f) X‖ ≤ _
  rw [this]; exact h i

/-- The divergence as a continuous linear functional of the derivative. -/
def divL : (R3 →L[ℝ] R3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ R3 (EuclideanSpace.single i 1))

/-- `div3 F` is given pointwise by `fun X => divL (fderiv ℝ F X)`. -/
theorem div3_eq (F : R3 → R3) : div3 F = fun X => divL (fderiv ℝ F X) := by
  funext X; simp [div3, divL]

/-- If `f` is smooth, then the Fréchet derivative of `f` is smooth. -/
theorem contDiff_fderiv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := ∞) le_rfl

/-- `bracket X ≥ R` on `{|X| ≥ R}`, hence `R^{r−1}⟨X⟩^{−r+1} ≤ 1` there. -/
theorem Rinv_mul_le_one {R : ℝ} (hR : 1 ≤ R) {X : R3} (hX : R ≤ ‖X‖) :
    (R ^ (-P.r + 1))⁻¹ * bracket X ^ (-P.r + 1) ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have hb : 0 < R ^ (-P.r + 1) := Real.rpow_pos_of_pos hR0 _
  rw [inv_mul_le_iff₀ hb, mul_one]
  exact rpow_le_of_nonpos hR0 (hX.trans (norm_le_bracket X)) (by linarith [P.one_lt_r])

/-- The normalized sound speed `h = R_s^{r−1}C̄_s ≥ c` and `1/h` is a symbol of order `0` on
`{|X| ≥ R_s}`. -/
theorem exists_symb_inv_h {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      Rs R0 P.cx s ≤ ‖X‖ →
        SymbAt (fun Y => ((Rs R0 P.cx s ^ (-P.r + 1))⁻¹ * modSound P χ R0 s Y)⁻¹) K 1 X := by
  obtain ⟨c, KC, hc, hcomp⟩ := modSound_comparable P hχ
  obtain ⟨KCs, hKCs0, hKCs⟩ := exists_modSound_symb P hχ
  refine ⟨invK c KCs, fun n => ?_, fun R0 s hR0 hs X hX => ?_⟩
  · unfold invK
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), |KCs i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 < 1 + c⁻¹ := by positivity
    positivity
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s
  set b := R ^ (-P.r + 1)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hCs : ContDiff ℝ ∞ (modSound P χ R0 s) := contDiff_modSound P hχ R0 s
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s
  refine SymbAt.inv (contDiff_const.mul hCs) (fun Y => mul_pos (inv_pos.2 hb) (hpos Y)) hc ?_
    fun i hi => ?_
  · have h1 := (hcomp R0 s hR0 hs X).1
    have hg : 0 ≤ bracket X ^ (-P.r + 1) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
    rw [le_inv_mul_iff₀ hb]
    nlinarith
  · have e : iteratedFDeriv ℝ i (fun Y => b⁻¹ * modSound P χ R0 s Y) X =
        b⁻¹ • iteratedFDeriv ℝ i (modSound P χ R0 s) X := by
      have := iteratedFDeriv_const_smul_apply' (a := b⁻¹) (i := i) (x := X)
        (hCs.contDiffAt.of_le (by exact_mod_cast le_top))
      simpa only [smul_eq_mul] using this
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb)]
    have h1 := hKCs R0 s hR0 hs X i hi
    have h2 := Rinv_mul_le_one P hR hX
    have hρ := rho_nonneg X i
    calc b⁻¹ * ‖iteratedFDeriv ℝ i (modSound P χ R0 s) X‖
        ≤ b⁻¹ * (KCs i * bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ i) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hb).le
      _ = KCs i * (b⁻¹ * bracket X ^ (-P.r + 1)) * (bracket X)⁻¹ ^ i := by ring
      _ ≤ KCs i * 1 * (bracket X)⁻¹ ^ i := by
          gcongr
          · exact hKCs0 i
      _ = KCs i * (bracket X)⁻¹ ^ i := by ring

/-- If `f` satisfies the pointwise symbol bounds at `X` with amplitude `A` and constants `K` and
`A = B`, then `f` satisfies the pointwise symbol bounds at `X` with amplitude `B` and constants
`K`. -/
theorem SymbAt.congr_A {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    {K : ℕ → ℝ} {A B : ℝ} {X : R3} (h : SymbAt f K A X) (e : A = B) : SymbAt f K B X :=
  e ▸ h

/-- If `f` is smooth, then the gradient of `f` is smooth. -/
theorem contDiff_gradient' {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  change ContDiff ℝ ∞ fun x => (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ f x)
  exact (InnerProductSpace.toDual ℝ R3).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (m := ∞) le_rfl)

/-- Iterated derivatives vanish where a function vanishes on a neighbourhood. -/
theorem iteratedFDeriv_eq_zero_of_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : R3 → F} {X : R3} (h : f =ᶠ[nhds X] fun _ => 0) (k : ℕ) :
    iteratedFDeriv ℝ k f X = 0 := by
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
  rcases k with _ | k
  · ext; simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl

/-- **Lemma A.1, (A.4)**: `|∇ᵏE_C| ≲ₖ ⟨X⟩^{−r−k}`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem EC_iteratedFDeriv_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (k : ℕ) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      ‖iteratedFDeriv ℝ k ((P.modBg χ R0).EC s) X‖ ≤ K * bracket X ^ (-P.r - k) := by
  obtain ⟨Kh, hKh0, hKh⟩ := exists_symb_inv_h P hχ
  obtain ⟨Kc, hKc0, hKc⟩ := exists_symb_sound P
  obtain ⟨Kv, hKv0, hKv⟩ := exists_symb_vel P
  obtain ⟨Kχ, hKχ0, hKχ⟩ := exists_symb_cutoffR hχ
  set Kd : ℕ → ℝ := fun i => ‖divL‖ * Kv (i + 1)
  have hKd0 : ∀ i, 0 ≤ Kd i := fun i => mul_nonneg divL.opNorm_nonneg (hKv0 _)
  set K3 : ℕ → ℝ := leib (fun i => Kχ (i + 1)) Kv
  have hK30 : ∀ i, 0 ≤ K3 i := leib_nonneg (fun i => hKχ0 _) hKv0
  set KN : ℕ → ℝ := fun i => (1 / 3 * Kd i + 1 / 3 * leib Kχ Kd i + K3 i) + leib Kc K3 i
  have hKN0 : ∀ i, 0 ≤ KN i := fun i => by
    have := leib_nonneg hKχ0 hKd0 i
    have := leib_nonneg hKc0 hK30 i
    have := hKd0 i; have := hK30 i
    simp only [KN]; positivity
  refine ⟨leib Kh KN k, fun R0 s hR0 hs X => ?_⟩
  have hK : 0 ≤ leib Kh KN k := leib_nonneg hKh0 hKN0 k
  have hρ := rho_nonneg X k
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r)).le
  rw [bracket_rpow_sub_nat]
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s with hRdef
  by_cases hX : ‖X‖ < R
  · have hz : (P.modBg χ R0).EC s =ᶠ[nhds X] fun _ => 0 := by
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hX] with Y hY
      exact EC_eq_zero_of_lt P hχ hR0' s hY
    rw [iteratedFDeriv_eq_zero_of_eventually hz, norm_zero]
    positivity
  push Not at hX
  set b := R ^ (-P.r + 1) with hbdef
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hCs : ContDiff ℝ ∞ (modSound P χ R0 s) := contDiff_modSound P hχ R0 s
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s
  set t := cutoffR χ R
  have hct : ContDiff ℝ ∞ t := contDiff_cutoffR hχ R
  have hcdt : ContDiff ℝ ∞ (fderiv ℝ t) := contDiff_fderiv' hct
  have hcv : ContDiff ℝ ∞ (velField P.U) := P.contDiff_vel
  have hcdiv : ContDiff ℝ ∞ (div3 (velField P.U)) := by
    rw [div3_eq]; exact divL.contDiff.comp (contDiff_fderiv' hcv)
  have hc3 : ContDiff ℝ ∞ fun Y => fderiv ℝ t Y (velField P.U Y) := hcdt.clm_apply hcv
  have hcbC : ContDiff ℝ ∞ fun Y => b⁻¹ * soundField P.C Y := contDiff_const.mul P.contDiff_sound
  have hcinv : ContDiff ℝ ∞ fun Y => (b⁻¹ * modSound P χ R0 s Y)⁻¹ :=
    (contDiff_const.mul hCs).inv fun Y => (mul_pos (inv_pos.2 hb) (hpos Y)).ne'
  have heq : (P.modBg χ R0).EC s = fun Y => (b⁻¹ * modSound P χ R0 s Y)⁻¹ *
      (((1 / 3 : ℝ) • div3 (velField P.U) Y + -((1 / 3 : ℝ) • (t Y * div3 (velField P.U) Y)))
        + -(fderiv ℝ t Y (velField P.U Y)) +
        (b⁻¹ * soundField P.C Y) * fderiv ℝ t Y (velField P.U Y)) := by
    funext Y
    have h := P.modBg_Cs_mul_EC hR0' (hχ.contDiff.differentiable (by simp) _) (hpos Y).ne'
    change modSound P χ R0 s Y * (P.modBg χ R0).EC s Y = _ at h
    have hY := (hpos Y).ne'
    have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb.ne'
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (inv_ne_zero hb.ne') hY)]
    simp only [smul_eq_mul]
    linear_combination (-b⁻¹) * h - (1 / 3 * div3 (velField P.U) Y * (1 - t Y) -
      fderiv ℝ t Y (velField P.U Y)) * hbb
  rw [heq]
  -- the pieces
  have hdiv : SymbAt (div3 (velField P.U)) Kd (bracket X ^ (-P.r)) X := by
    rw [div3_eq]
    refine SymbAt.scale (SymbAt.congr_A (SymbAt.clm_comp (contDiff_fderiv' hcv) divL
      (hKv X).fderiv) ?_)
    rw [bracket_rpow_mul_inv]; ring_nf
  obtain ⟨hχX, -⟩ := hKχ R hR X
  have h1 := (SymbAt.const_smul hcdiv hdiv (1 / 3 : ℝ)).scale
  have h2 := (SymbAt.const_smul (hct.mul hcdiv)
    (SymbAt.congr_A (SymbAt.mul hct hcdiv hχX hdiv) (one_mul _)) (1 / 3 : ℝ)).scale
  have h3 : SymbAt (fun Y => fderiv ℝ t Y (velField P.U Y)) K3 (bracket X ^ (-P.r)) X :=
    SymbAt.congr_A (SymbAt.clm_apply hcdt hcv hχX.fderiv (hKv X)) (by
      rw [one_mul, mul_comm, bracket_rpow_mul_inv]; ring_nf)
  have hbC : SymbAt (fun Y => b⁻¹ * soundField P.C Y) Kc 1 X :=
    (SymbAt.const_smul P.contDiff_sound (hKc X) b⁻¹).mono hKc0
      (B := 1) (by rw [abs_of_pos (inv_pos.2 hb)]; exact Rinv_mul_le_one P hR hX)
  have h4 := SymbAt.congr_A (SymbAt.mul hcbC hc3 hbC h3) (one_mul _)
  have hc1 : ContDiff ℝ ∞ fun Y => (1 / 3 : ℝ) • div3 (velField P.U) Y := hcdiv.const_smul _
  have hc2 : ContDiff ℝ ∞ fun Y => -((1 / 3 : ℝ) • (t Y * div3 (velField P.U) Y)) :=
    ((hct.mul hcdiv).const_smul _).neg
  have hN := SymbAt.add ((hc1.add hc2).add hc3.neg) (hcbC.mul hc3)
    (SymbAt.add (hc1.add hc2) hc3.neg (SymbAt.add hc1 hc2 h1 h2.neg) h3.neg) h4
  have hcN : ContDiff ℝ ∞ fun Y => ((1 / 3 : ℝ) • div3 (velField P.U) Y +
      -((1 / 3 : ℝ) • (t Y * div3 (velField P.U) Y))) + -(fderiv ℝ t Y (velField P.U Y)) +
      (b⁻¹ * soundField P.C Y) * fderiv ℝ t Y (velField P.U Y) :=
    ((hc1.add hc2).add hc3.neg).add (hcbC.mul hc3)
  have hall := SymbAt.mul hcinv hcN (hKh R0 s hR0 hs X hX) hN
  refine (hall k).trans (le_of_eq ?_)
  have e : leib Kh (fun i => ((|1 / 3| * Kd i + |1 / 3| * leib Kχ Kd i) + K3 i) +
      leib Kc K3 i) k = leib Kh KN k := by
    simp only [KN, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  rw [e]; ring

/-- **Lemma A.1, (A.5)**: `|∇ᵏE_U| ≲ₖ ⟨X⟩^{−r−k}`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem EU_iteratedFDeriv_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (k : ℕ) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      ‖iteratedFDeriv ℝ k ((P.modBg χ R0).EU s) X‖ ≤ K * bracket X ^ (-P.r - k) := by
  obtain ⟨Kh, hKh0, hKh⟩ := exists_symb_inv_h P hχ
  obtain ⟨KCs, hKCs0, hKCs⟩ := exists_modSound_symb P hχ
  obtain ⟨Kc, hKc0, hKc⟩ := exists_symb_sound P
  set K1 : ℕ → ℝ := fun i => 3 * KCs (i + 1)
  set K2 : ℕ → ℝ := fun i => 3 * leib (leib Kh Kc) (fun j => Kc (j + 1)) i
  refine ⟨K1 k + K2 k, fun R0 s hR0 hs X => ?_⟩
  have hK1 : 0 ≤ K1 k := by have := hKCs0 (k + 1); simp only [K1]; positivity
  have hK2 : 0 ≤ K2 k := by
    have := leib_nonneg (leib_nonneg hKh0 hKc0) (fun j => hKc0 (j + 1)) k
    simp only [K2]; positivity
  have hρ := rho_nonneg X k
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r)).le
  rw [bracket_rpow_sub_nat]
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s with hRdef
  by_cases hX : ‖X‖ < R
  · have hz : (P.modBg χ R0).EU s =ᶠ[nhds X] fun _ => 0 := by
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hX] with Y hY
      exact EU_eq_zero_of_lt P hχ hR0' s hY
    rw [iteratedFDeriv_eq_zero_of_eventually hz, norm_zero]
    positivity
  push Not at hX
  set b := R ^ (-P.r + 1) with hbdef
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hCs : ContDiff ℝ ∞ (modSound P χ R0 s) := contDiff_modSound P hχ R0 s
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s
  have heq : (P.modBg χ R0).EU s = fun Y => (3 : ℝ) • gradient (modSound P χ R0 s) Y +
      (-3 * ((b⁻¹ * modSound P χ R0 s Y)⁻¹ * (b⁻¹ * soundField P.C Y))) •
        gradient (soundField P.C) Y := by
    funext Y
    rw [Background.EU_eq_of_vel _ ((hCs.differentiable (by simp)) Y) (hpos Y).ne'
      (P.modBg_vel χ R0 Y)]
    change (modSound P χ R0 s Y)⁻¹ • ((3 * modSound P χ R0 s Y) • gradient (modSound P χ R0 s) Y -
      (3 * soundField P.C Y) • gradient (soundField P.C) Y) = _
    have h1 := (hpos Y).ne'
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    · field_simp
    · field_simp
  rw [heq]
  -- the pieces
  have hgCs : SymbAt (gradient (modSound P χ R0 s)) (fun i => KCs (i + 1)) (bracket X ^ (-P.r)) X :=
    SymbAt.gradient fun i => by
      rw [norm_iteratedFDeriv_fderiv]
      refine (hKCs R0 s hR0 hs X (i + 1) (by omega)).trans (le_of_eq ?_)
      rw [show -P.r = -P.r + 1 - 1 by ring, ← bracket_rpow_mul_inv]; ring_nf
  have hgC : SymbAt (gradient (soundField P.C)) (fun i => Kc (i + 1)) (bracket X ^ (-P.r)) X :=
    SymbAt.gradient (SymbAt.congr_A (hKc X).fderiv (by
      rw [bracket_rpow_mul_inv]; ring_nf))
  have hinv := hKh R0 s hR0 hs X hX
  have hbC : SymbAt (fun Y => b⁻¹ * soundField P.C Y) Kc 1 X := by
    have := (SymbAt.const_smul P.contDiff_sound (hKc X) b⁻¹).mono hKc0
      (B := 1) (by rw [abs_of_pos (inv_pos.2 hb)]; exact Rinv_mul_le_one P hR hX)
    exact this
  have hcinv : ContDiff ℝ ∞ fun Y => (b⁻¹ * modSound P χ R0 s Y)⁻¹ :=
    (contDiff_const.mul hCs).inv fun Y => (mul_pos (inv_pos.2 hb) (hpos Y)).ne'
  have hcbC : ContDiff ℝ ∞ fun Y => b⁻¹ * soundField P.C Y := contDiff_const.mul P.contDiff_sound
  have hrat := SymbAt.mul hcinv hcbC hinv hbC
  have hcrat : ContDiff ℝ ∞ fun Y => (b⁻¹ * modSound P χ R0 s Y)⁻¹ * (b⁻¹ * soundField P.C Y) :=
    hcinv.mul hcbC
  have hT2 := SymbAt.smul (hcrat.const_smul (-3 : ℝ)) (contDiff_gradient' P.contDiff_sound)
    (SymbAt.const_smul hcrat hrat (-3)) hgC
  have hT1 := (SymbAt.const_smul (contDiff_gradient' hCs) hgCs 3).scale
  have hT2' := (SymbAt.congr_A hT2 (show |(-3 : ℝ)| * (1 * 1) * bracket X ^ (-P.r) =
    3 * bracket X ^ (-P.r) by norm_num)).scale
  have hsum := SymbAt.add ((contDiff_gradient' hCs).const_smul (3 : ℝ))
    ((hcrat.const_smul (-3 : ℝ)).smul (contDiff_gradient' P.contDiff_sound)) hT1 hT2'
  have := hsum k
  refine this.trans (le_of_eq ?_)
  simp only [K1, K2, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  ring

/-- `E_C` and `E_U` are smooth in `X`. -/
theorem contDiff_EC_EU {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ) :
    ContDiff ℝ ∞ ((P.modBg χ R0).EC s) ∧ ContDiff ℝ ∞ ((P.modBg χ R0).EU s) := by
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0 s
  have hCs := contDiff_modSound P hχ R0 s
  set R := Rs R0 P.cx s
  have hcut : ContDiff ℝ ∞ (cutoffR χ R) := hχ.contDiff.comp (contDiff_const_smul _)
  have hdiv : ContDiff ℝ ∞ fun X => div3 (velField P.U) X := by
    unfold div3
    exact ContDiff.sum fun a _ => (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp
      ((P.contDiff_vel.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
  have hgrad : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (gradient f) := fun hf => by
    change ContDiff ℝ ∞ fun x => (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ _ x)
    exact (InnerProductSpace.toDual ℝ R3).symm.toContinuousLinearEquiv.contDiff.comp
      (hf.fderiv_right (m := ∞) le_rfl)
  constructor
  · have heq : (P.modBg χ R0).EC s = fun X => (modSound P χ R0 s X)⁻¹ *
        (1 / 3 * (1 - cutoffR χ R X) * div3 (velField P.U) X * R ^ (-P.r + 1) -
          (R ^ (-P.r + 1) - soundField P.C X) * fderiv ℝ (cutoffR χ R) X (velField P.U X)) := by
      funext X
      have h := P.modBg_Cs_mul_EC hR0 (hχ.contDiff.differentiable (by simp) _) (hpos X).ne'
      rw [← h]
      change _ = (modSound P χ R0 s X)⁻¹ * (modSound P χ R0 s X * _)
      rw [← mul_assoc, inv_mul_cancel₀ (hpos X).ne', one_mul]
    rw [heq]
    refine (hCs.inv fun X => (hpos X).ne').mul ?_
    exact ((((contDiff_const.mul (contDiff_const.sub hcut)).mul hdiv).mul contDiff_const).sub
      ((contDiff_const.sub P.contDiff_sound).mul
        ((hcut.fderiv_right (m := ∞) le_rfl).clm_apply P.contDiff_vel)))
  · have heq : (P.modBg χ R0).EU s = fun X => (modSound P χ R0 s X)⁻¹ •
        ((3 * modSound P χ R0 s X) • gradient (modSound P χ R0 s) X -
          (3 * soundField P.C X) • gradient (soundField P.C) X) := by
      funext X
      exact Background.EU_eq_of_vel _ ((hCs.differentiable (by simp)) X) (hpos X).ne'
        (P.modBg_vel χ R0 X)
    rw [heq]
    exact (hCs.inv fun X => (hpos X).ne').smul (((contDiff_const.mul hCs).smul (hgrad hCs)).sub
      ((contDiff_const.mul P.contDiff_sound).smul (hgrad P.contDiff_sound)))

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
