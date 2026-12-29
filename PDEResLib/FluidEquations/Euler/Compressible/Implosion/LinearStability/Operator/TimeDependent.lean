import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity.Main

/-!
# The error `L_{E,s} − L_E` (BCGJVY §4.4, Proposition 4.10)

**Proposition 4.10.** For `η̲ ≤ η ≤ η̄` and `k ≥ 0`,

  `‖(L_{E,s} − L_E)W‖_{X^{2k}_{η̲}} ≲ₖ R_s^{−r + (η̲−η)/2} ‖W‖_{X^{2k+1}_η}`.

(`η̲` is the parameter of (2.42); the estimate holds for any `η̲ ≤ η`.) The extracted text of the
paper garbles the underlined `η̲`; the proof (`φ_{2l}²⟨X⟩^{η̲−2} ≲ ⟨X⟩^{4l+η}R_s^{η̲−η−2}` on
`{|X| ≥ R_s}`) fixes the reading: the output is measured with the weaker weight `η̲`, the input with
`η`, and the gain `R_s^{(η̲−η)/2}` comes from `supp (L_{E,s} − L_E)W ⊂ {|X| ≥ R_s}`.

We state the squared form. The constant depends on `k, η, η̲`, the weight `φ₁` and the `ϖ`'s, and
is uniform in `s ≥ 0` and `R₀ ≥ 1`.

**Proof** (no `sorry`): `(L_{E,s} − L_E)W = −Σ_j (C̄_s − C̄) S_j ∂_jW + (Z_s − Z)W` vanishes near
`{|X| < R_s}` (`LEs_sub_LE_eventually_zero`); on `{|X| ≥ R_s}` the coefficient bounds (4.37)
(`exists_dCs_le`, `exists_dZ_le`) and the Leibniz rule of `LaplacianLeibniz.lean` give
`J_{2l}` (`norm_lapIter_LEs_sub_LE_le`); the weight trade `⟨X⟩^{η̲−2} ≤ R_s^{η̲−η−2}⟨X⟩^η` gives
`ladN_LEs_sub_LE_le`; the weighted elliptic regularity (B.2), (B.2b) (`Iw_le_ladder_all`, from
`interp_B2`, `interp_B3` applied to `∂_aW`) and `φ₁ ≍ ⟨X⟩` close the estimate. The hypotheses
`η ≤ η̄` and `ϖ₁ > 0` are not needed.
-/

open Real Set MeasureTheory
open PDEResLib (bracket bracket_pos bracket_rpow_le_rpow_of_le_norm bracket_rpow_mul_inv
  bracket_rpow_sub_nat)
open scoped ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

section Proof

open HyperbolicEquations (pd)
open Symb

/-! ### The coefficients of `L_{E,s} − L_E` -/

/-- `(LEs P χ R0 s W - LE P W) Y` equals `-(∑ j : Fin 3, (modSound P χ R0 s Y - soundField P.C Y)
• Sm j (pd j W Y)) + (Zcoef (P.modBg χ R0) s Y - Zcoef (limBg P) 0 Y) (W Y)`. -/
theorem LEs_sub_LE_eq (R0 s : ℝ) (W : R3 → St5) (Y : R3) :
    (LEs P χ R0 s W - LE P W) Y =
      -(∑ j : Fin 3, (modSound P χ R0 s Y - soundField P.C Y) • Sm j (pd j W Y)) +
        (Zcoef (P.modBg χ R0) s Y - Zcoef (limBg P) 0 Y) (W Y) := by
  simp only [Pi.sub_apply, LEs, LE, opE, Acoef_eq]
  simp only [add_apply, smul_apply, sub_apply, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [aFun, ImplodingProfile.modBg, limBg]
  abel

/-- `zMat gU divU EC dCs dC ratio EU cv i j - zMat gU divU 0 dC dC 1 0 cv i j` equals `zMat 0 0 EC
(dCs - dC) dC (ratio - 1) EU 0 i j`. -/
theorem zMat_sub (gU : Fin 3 → Fin 3 → ℝ) (divU EC : ℝ) (dCs dC : Fin 3 → ℝ) (ratio : ℝ)
    (EU : Fin 3 → ℝ) (cv : ℝ) (i j : Fin 5) :
    zMat gU divU EC dCs dC ratio EU cv i j - zMat gU divU 0 dC dC 1 0 cv i j =
      zMat 0 0 EC (dCs - dC) dC (ratio - 1) EU 0 i j := by
  unfold zMat
  by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3 <;>
    simp only [hi, hj, dite_true, dite_false]
  · by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, Pi.zero_apply] <;> ring
  · by_cases hj3 : j = 3 <;> simp only [hj3, ite_true, ite_false, Pi.sub_apply] <;> ring
  · by_cases hi3 : i = 3 <;> simp only [hi3, ite_true, ite_false, Pi.sub_apply, Pi.zero_apply] <;>
      ring
  · by_cases hi3 : i = 3 <;> by_cases hj3 : j = 3 <;> simp only [hi3, hj3, ite_true, ite_false] <;>
      ring

/-- **(4.37)**, first part: `|∇ⁱ(C̄_s − C̄)| ≲ᵢ R_s^{−r+1}⟨X⟩^{−i}` on `{|X| ≥ R_s}`. -/
theorem exists_dCs_le (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      Rs R0 P.cx s ≤ ‖X‖ → ∀ i, ‖iteratedFDeriv ℝ i
        (fun Y ↦ modSound P χ R0 s Y - soundField P.C Y) X‖ ≤
          K i * Rs R0 P.cx s ^ (-P.r + 1) * (bracket X)⁻¹ ^ i := by
  obtain ⟨c, Kc, hc, hcomp⟩ := modSound_comparable P hχ
  obtain ⟨c', K', hc', hcomp'⟩ := P.sound_comparable
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  choose KS hKS using P.sound_decay
  refine ⟨fun i ↦ 2 * |Kc| + |K'| + KC i + |KS i|, fun i ↦ by
    have := hKC0 i; positivity, fun R0 s hR0 hs X hX i ↦ ?_⟩
  have hR := one_le_Rs P hR0 hs
  set R := Rs R0 P.cx s
  have hb : 0 < R ^ (-P.r + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hr := P.one_lt_r
  have hjR := bracket_rpow_le_rpow_of_le_norm (by linarith : (0 : ℝ) < R) (by linarith : -P.r + 1 ≤
      0) hX
  have hj := (Real.rpow_pos_of_pos (bracket_pos X) (-P.r + 1)).le
  have hρ := rho_nonneg X i
  have hKCi := hKC0 i
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
    obtain ⟨h1, h2⟩ := hcomp R0 s hR0 hs X
    obtain ⟨h1', h2'⟩ := hcomp' X
    have hCs0 := P.modSound_pos (R0 := R0) (fun Y ↦ ⟨hχ.nonneg Y, hχ.le_one Y⟩)
      (by linarith) s X
    have hC0 := P.soundField_pos X
    have e1 : modSound P χ R0 s X ≤ |Kc| * (2 * R ^ (-P.r + 1)) := by
      refine h2.trans ?_
      have : bracket X ^ (-P.r + 1) + R ^ (-P.r + 1) ≤ 2 * R ^ (-P.r + 1) := by linarith
      exact mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
    have e2 : soundField P.C X ≤ |K'| * R ^ (-P.r + 1) :=
      h2'.trans (mul_le_mul (le_abs_self _) hjR hj (abs_nonneg _))
    have h3 : 0 ≤ (KC 0 + |KS 0|) * R ^ (-P.r + 1) := by positivity
    have h4 : 0 ≤ |Kc| * R ^ (-P.r + 1) := by positivity
    have h5 : 0 ≤ |K'| * R ^ (-P.r + 1) := by positivity
    have e3 : (2 * |Kc| + |K'| + KC 0 + |KS 0|) * R ^ (-P.r + 1) =
        2 * (|Kc| * R ^ (-P.r + 1)) + |K'| * R ^ (-P.r + 1) +
          (KC 0 + |KS 0|) * R ^ (-P.r + 1) := by ring
    have e4 : |Kc| * (2 * R ^ (-P.r + 1)) = 2 * (|Kc| * R ^ (-P.r + 1)) := by ring
    rw [e3, abs_le]; constructor <;> linarith
  · rw [fun_iteratedFDeriv_sub_apply ((contDiff_modSound P hχ R0 s).contDiffAt.of_le
      (infty_ge _)) (P.contDiff_sound.contDiffAt.of_le (infty_ge _))]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hKC R0 s hR0 hs X (i + 1) (by omega)
    have h2 := hKS (i + 1) X
    rw [bracket_rpow_sub_nat] at h2
    have h2' : ‖iteratedFDeriv ℝ (i + 1) (soundField P.C) X‖ ≤
        |KS (i + 1)| * bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ (i + 1) := by
      refine h2.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hj) hρ
    have hsum := add_le_add h1 h2'
    refine hsum.trans ?_
    have hk : (KC (i + 1) + |KS (i + 1)|) * bracket X ^ (-P.r + 1) ≤
        (KC (i + 1) + |KS (i + 1)|) * R ^ (-P.r + 1) :=
      mul_le_mul_of_nonneg_left hjR (by positivity)
    have : 0 ≤ (2 * |Kc| + |K'|) * R ^ (-P.r + 1) * (bracket X)⁻¹ ^ (i + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hk hρ]

/-- If `0 < R` and `R ≤ ‖X‖`, then `bracket X ^ (-P.r)` is bounded above by `R ^ (-P.r + 1) *
(bracket X)⁻¹`. -/
theorem bracket_mul_inv_le_Rs {R : ℝ} (hR : 0 < R) {X : R3} (hX : R ≤ ‖X‖) :
    bracket X ^ (-P.r) ≤ R ^ (-P.r + 1) * (bracket X)⁻¹ := by
  have h := bracket_rpow_le_rpow_of_le_norm hR (by linarith [P.one_lt_r] : -P.r + 1 ≤ 0) hX
  have e : bracket X ^ (-P.r) = bracket X ^ (-P.r + 1) * (bracket X)⁻¹ := by
    rw [bracket_rpow_mul_inv]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (inv_pos.2 (bracket_pos X)).le

/-- `zEnt (limBg P) 0 Y` equals `zMat (fun i j ↦ fderiv ℝ (velField P.U) Y (e3 j) i) (div3
(velField P.U) Y) 0 (fun i ↦ fderiv ℝ (soundField P.C) Y (e3 i)) (fun i ↦ fderiv ℝ (soundField
P.C) Y (e3 i)) 1 0 P.cv`. -/
theorem zEnt_limBg (Y : R3) : zEnt (limBg P) 0 Y =
    zMat (fun i j ↦ fderiv ℝ (velField P.U) Y (e3 j) i) (div3 (velField P.U) Y) 0
      (fun i ↦ fderiv ℝ (soundField P.C) Y (e3 i)) (fun i ↦ fderiv ℝ (soundField P.C) Y (e3 i))
      1 0 P.cv := by
  simp only [zEnt, limBg_EC, limBg_EU]
  simp only [limBg, div_self (P.soundField_pos Y).ne']
  rfl

/-- **(4.37)**, second part, for the zero-order coefficient:
`|∇ⁿ(Z_s − Z)| ≲ₙ R_s^{−r+1}⟨X⟩^{−1−n}` on `{|X| ≥ R_s}`. -/
theorem exists_dZ_le (hχ : IsRadialCutoff χ) :
    ∃ K : ℕ → ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3, Rs R0 P.cx s ≤ ‖X‖ → ∀ n,
      ‖iteratedFDeriv ℝ n (fun Y ↦ Zcoef (P.modBg χ R0) s Y - Zcoef (limBg P) 0 Y) X‖ ≤
        K n * (Rs R0 P.cx s ^ (-P.r + 1) * (bracket X)⁻¹) * (bracket X)⁻¹ ^ n := by
  choose KS hKS using P.sound_decay
  obtain ⟨KC, hKC0, hKC⟩ := exists_modSound_symb P hχ
  choose KE hKE using fun k ↦ EC_iteratedFDeriv_le P hχ k
  choose KEU hKEU using fun k ↦ EU_iteratedFDeriv_le P hχ k
  obtain ⟨Kr, hKr0, hKr⟩ := exists_symb_ratio P hχ
  set Kd : ℕ → ℝ := fun n ↦ |KS (n + 1)|
  set Ks : ℕ → ℝ := fun n ↦ |KE n| + (KC (n + 1) + |KS (n + 1)|) +
    leib (fun n ↦ Kr n + 1) Kd n + |KEU n|
  have hL0 : ∀ n, 0 ≤ leib (fun n ↦ Kr n + 1) Kd n := fun n ↦
    leib_nonneg (fun n ↦ by have := hKr0 n; linarith) (fun n ↦ abs_nonneg (KS (n + 1))) n
  have hKs0 : ∀ n, 0 ≤ Ks n := fun n ↦ by
    have := hL0 n; have := hKC0 (n + 1); simp only [Ks]; positivity
  refine ⟨fun n ↦ 150 * Ks n, fun R0 s hR0 hs X hX n ↦ ?_⟩
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  have h1 := coeffSmooth_modBg P hχ hR0' s
  have h2 := coeffSmooth_limBg P
  set R := Rs R0 P.cx s
  set A := R ^ (-P.r + 1) * (bracket X)⁻¹
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le
    (inv_pos.2 (bracket_pos X)).le
  have hAr : bracket X ^ (-P.r) ≤ A := bracket_mul_inv_le_Rs P (by linarith : (0 : ℝ) < R) hX
  have hρ : ∀ n, 0 ≤ (bracket X)⁻¹ ^ n := rho_nonneg X
  have hKsle : ∀ n, |KE n| ≤ Ks n ∧ KC (n + 1) + |KS (n + 1)| ≤ Ks n ∧
      leib (fun n ↦ Kr n + 1) Kd n ≤ Ks n ∧ |KEU n| ≤ Ks n := fun n ↦ by
    have := hL0 n; have := hKC0 (n + 1)
    have := abs_nonneg (KE n); have := abs_nonneg (KEU n); have := abs_nonneg (KS (n + 1))
    simp only [Ks]; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- `⟨X⟩^{−r−n} ≤ A ⟨X⟩^{−n}`
  have hdec : ∀ (K : ℝ) (n : ℕ), 0 ≤ K → K * bracket X ^ (-P.r - n) ≤ K * A * (bracket X)⁻¹ ^ n :=
    fun K n hK ↦ by
      rw [bracket_rpow_sub_nat]
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAr (hρ n)) hK
      linarith
  have sz : ∀ c : ℝ, 0 ≤ c → SGood Ks A X (fun _ ↦ (0 : ℝ)) c := fun c hc ↦
    (SGood.zero (K := Ks) (A := A) (X := X)).mono hKs0 hA hc
  have sEC : SGood Ks A X ((P.modBg χ R0).EC s) 1 := by
    refine sGood_of_le h1.EC hA (Ks := fun n ↦ |KE n|) (fun n ↦ ?_) fun n ↦ (hKsle n).1
    exact (hKE n R0 s hR0 hs X).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_pos_of_pos (bracket_pos X) _).le).trans (hdec _ n (abs_nonneg _)))
  have sEU : ∀ a : Fin 3, SGood Ks A X (fun Y ↦ (P.modBg χ R0).EU s Y a) 1 := fun a ↦ by
    refine sGood_of_le ((EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp h1.EU) hA
      (Ks := fun n ↦ |KEU n|) (fun n ↦ ?_) fun n ↦ (hKsle n).2.2.2
    refine (norm_iteratedFDeriv_coord_le h1.EU a n X).trans ((hKEU n R0 s hR0 hs X).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_pos_of_pos (bracket_pos X) _).le).trans (hdec _ n (abs_nonneg _))
  have sdCs : ∀ a : Fin 3, SGood Ks A X (fun Y ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 a) -
      fderiv ℝ (soundField P.C) Y (e3 a)) 1 := fun a ↦ by
    have hc1 : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 a)) :=
      (h1.Cs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hc2 : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ (soundField P.C) Y (e3 a)) :=
      (h1.C.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    refine sGood_of_le (hc1.sub hc2) hA (Ks := fun n ↦ KC (n + 1) + |KS (n + 1)|)
      (fun n ↦ ?_) fun n ↦ (hKsle n).2.1
    rw [fun_iteratedFDeriv_sub_apply (hc1.contDiffAt.of_le (infty_ge n))
      (hc2.contDiffAt.of_le (infty_ge n))]
    refine (norm_sub_le _ _).trans ?_
    have e1 : bracket X ^ (-P.r + 1) * (bracket X)⁻¹ ^ (n + 1) = bracket X ^ (-P.r - n) := by
      rw [← bracket_rpow_sub_nat]; congr 1; push_cast; ring
    have e2 : -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n := by push_cast; ring
    have t1 : ‖iteratedFDeriv ℝ n (fun Y ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 a)) X‖ ≤
        KC (n + 1) * bracket X ^ (-P.r - n) := by
      refine (norm_iteratedFDeriv_fderiv_apply_le h1.Cs (e3 a) n X).trans ?_
      rw [norm_e3, one_mul, ← e1, ← mul_assoc]
      exact hKC R0 s hR0 hs X (n + 1) (by omega)
    have t2 : ‖iteratedFDeriv ℝ n (fun Y ↦ fderiv ℝ (soundField P.C) Y (e3 a)) X‖ ≤
        KS (n + 1) * bracket X ^ (-P.r - n) := by
      refine (norm_iteratedFDeriv_fderiv_apply_le P.contDiff_sound (e3 a) n X).trans ?_
      rw [norm_e3, one_mul, ← e2]
      exact hKS (n + 1) X
    have t2' : KS (n + 1) * bracket X ^ (-P.r - n) ≤ |KS (n + 1)| * bracket X ^ (-P.r - n) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (bracket_pos X) _).le
    have := hdec (KC (n + 1) + |KS (n + 1)|) n (by have := hKC0 (n + 1); positivity)
    nlinarith
  have srd : ∀ a : Fin 3, SGood Ks A X (fun Y ↦
      (soundField P.C Y / modSound P χ R0 s Y - 1) * fderiv ℝ (soundField P.C) Y (e3 a)) 1 :=
    fun a ↦ by
    have hdC : ContDiff ℝ ∞ (fun Y ↦ fderiv ℝ (soundField P.C) Y (e3 a)) :=
      (h1.C.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hrat : ContDiff ℝ ∞ fun Y ↦ soundField P.C Y / modSound P χ R0 s Y :=
      h1.C.div h1.Cs fun Y ↦ (h1.Cs_pos Y).ne'
    have s0 := hKr R0 s hR0 hs X
    have sr : SymbAt (fun Y ↦ soundField P.C Y / modSound P χ R0 s Y - 1)
        (fun n ↦ Kr n + 1) 1 X := fun n ↦ by
      rcases n with _ | n
      · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        have := s0 0
        simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
        exact (norm_sub_le _ _).trans (by simpa using this)
      · rw [fun_iteratedFDeriv_sub_apply (hrat.contDiffAt.of_le (infty_ge _))
          contDiff_const.contDiffAt, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply,
          sub_zero]
        refine (s0 (n + 1)).trans ?_
        have := rho_nonneg X (n + 1)
        nlinarith
    have s1 : SymbAt (fun Y ↦ fderiv ℝ (soundField P.C) Y (e3 a)) Kd (bracket X ^ (-P.r)) X :=
      fun n ↦ by
      refine (norm_iteratedFDeriv_fderiv_apply_le P.contDiff_sound (e3 a) n X).trans ?_
      rw [norm_e3, one_mul]
      refine (hKS (n + 1) X).trans ?_
      rw [show -P.r + 1 - ((n + 1 : ℕ) : ℝ) = -P.r - n by push_cast; ring, bracket_rpow_sub_nat]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_pos_of_pos (bracket_pos X) _).le) (hρ n)
    have hm := SymbAt.mul (hrat.sub contDiff_const) hdC sr s1
    rw [one_mul] at hm
    refine sGood_of_le ((hrat.sub contDiff_const).mul hdC) hA
      (Ks := leib (fun n ↦ Kr n + 1) Kd) (fun n ↦ (hm n).trans ?_) fun n ↦ (hKsle n).2.2.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAr (hL0 n)) (hρ n)
  have hent := fun a b ↦ sGood_zMat (X := X) (gU := fun _ _ _ ↦ (0 : ℝ))
    (divU := fun _ ↦ 0) (EC := (P.modBg χ R0).EC s)
    (dCs := fun Y i ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 i) -
      fderiv ℝ (soundField P.C) Y (e3 i))
    (dC := fun Y i ↦ fderiv ℝ (soundField P.C) Y (e3 i))
    (ratio := fun Y ↦ soundField P.C Y / modSound P χ R0 s Y - 1)
    (EU := fun Y i ↦ (P.modBg χ R0).EU s Y i) hKs0 hA
    (fun _ _ ↦ sz 1 zero_le_one) (sz 1 zero_le_one) sEC sdCs srd sEU a b
  have e : (fun Y ↦ Zcoef (P.modBg χ R0) s Y - Zcoef (limBg P) 0 Y) = fun Y ↦ matOf (fun a b ↦
      zMat (fun _ _ ↦ (0 : ℝ)) 0 ((P.modBg χ R0).EC s Y)
        (fun i ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 i) - fderiv ℝ (soundField P.C) Y (e3 i))
        (fun i ↦ fderiv ℝ (soundField P.C) Y (e3 i))
        (soundField P.C Y / modSound P χ R0 s Y - 1)
        (fun i ↦ (P.modBg χ R0).EU s Y i) 0 a b) := by
    funext Y
    have h1' : Zcoef (P.modBg χ R0) s Y = matOf (zEnt (P.modBg χ R0) s Y) := rfl
    have h2' : Zcoef (limBg P) 0 Y = matOf (zEnt (limBg P) 0 Y) := rfl
    rw [h1', h2', zEnt_limBg, sub_eq_add_neg, ← matOf_neg, ← matOf_add]
    congr 1
    funext a b
    have := zMat_sub (fun i j ↦ fderiv ℝ (velField P.U) Y (e3 j) i) (div3 (velField P.U) Y)
      ((P.modBg χ R0).EC s Y) (fun i ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 i))
      (fun i ↦ fderiv ℝ (soundField P.C) Y (e3 i)) (soundField P.C Y / modSound P χ R0 s Y)
      (fun i ↦ (P.modBg χ R0).EU s Y i) P.cv a b
    rw [← sub_eq_add_neg]
    exact this
  rw [e]
  refine (norm_iteratedFDeriv_matOf_sum_le (fun a b ↦ (hent a b).1) n X).trans ?_
  calc _ ≤ ∑ _a : Fin 5, ∑ _b : Fin 5, 6 * Ks n * A * (bracket X)⁻¹ ^ n :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hent a b).2 n
    _ = 150 * Ks n * A * (bracket X)⁻¹ ^ n := by simp; ring

/-- `L_{E,s} − L_E` vanishes near `{|X| < R_s}` (Lemma A.1 and (2.14)). -/
theorem LEs_sub_LE_eventually_zero (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ)
    (W : R3 → St5) {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) :
    (LEs P χ R0 s W - LE P W) =ᶠ[nhds X] fun _ ↦ 0 := by
  filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hX] with Y hY
  have hY' : ‖Y‖ < Rs R0 P.cx s := hY
  have hev := P.modSound_eventuallyEq (fun Z hZ ↦ hχ.eq_one Z hZ.le) hR0 hY'
  have hC : modSound P χ R0 s Y = soundField P.C Y := hev.eq_of_nhds
  have hdC : fderiv ℝ (modSound P χ R0 s) Y = fderiv ℝ (soundField P.C) Y := hev.fderiv_eq
  have hZ : Zcoef (P.modBg χ R0) s Y = Zcoef (limBg P) 0 Y := by
    have h1 : Zcoef (P.modBg χ R0) s Y = matOf (zEnt (P.modBg χ R0) s Y) := rfl
    have h2 : Zcoef (limBg P) 0 Y = matOf (zEnt (limBg P) 0 Y) := rfl
    rw [h1, h2, zEnt_limBg]
    congr 1
    have hEC := EC_eq_zero_of_lt P hχ hR0 s hY'
    have hEU := EU_eq_zero_of_lt P hχ hR0 s hY'
    simp only [zEnt, hEC, hEU]
    change zMat _ _ 0 (fun i ↦ fderiv ℝ (modSound P χ R0 s) Y (e3 i)) _
      (soundField P.C Y / modSound P χ R0 s Y) _ P.cv = _
    rw [hdC, hC, div_self (P.soundField_pos Y).ne']
    rfl
  rw [LEs_sub_LE_eq, hC, hZ]
  simp

/-- Assume `IsRadialCutoff χ`, `0 < R0`, and `W` is smooth. Then `LEs P χ R0 s W - LE P W` is
smooth. -/
theorem contDiff_LEs_sub_LE (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ)
    {W : R3 → St5} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (LEs P χ R0 s W - LE P W) :=
  (contDiff_opE (coeffSmooth_modBg P hχ hR0 s) hW).sub (contDiff_opE (coeffSmooth_limBg P) hW)

/-- Assume `IsRadialCutoff χ`, `0 < R0`, `W` is smooth, and `‖X‖ < Rs R0 P.cx s`. Then `lapIter l
(LEs P χ R0 s W - LE P W) X` vanishes. -/
theorem lapIter_LEs_sub_LE_eq_zero (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0) (s : ℝ)
    {W : R3 → St5} (hW : ContDiff ℝ ∞ W) (l : ℕ) {X : R3} (hX : ‖X‖ < Rs R0 P.cx s) :
    lapIter l (LEs P χ R0 s W - LE P W) X = 0 := by
  have h := norm_lapIter_le l (contDiff_LEs_sub_LE P hχ hR0 s hW) X
  rw [iteratedFDeriv_eq_zero_of_eventually (LEs_sub_LE_eventually_zero P hχ hR0 s W hX),
    norm_zero, mul_zero] at h
  exact norm_le_zero_iff.1 h

/-- `(bracket X)⁻¹ ^ m` equals `bracket X ^ (-(m : ℝ))`. -/
theorem inv_pow_eq_rpow (X : R3) (m : ℕ) : (bracket X)⁻¹ ^ m = bracket X ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (bracket_pos X).le, Real.rpow_natCast, inv_pow]

/-- **(4.37)–(J_{2l})**: `|Δˡ(L_{E,s} − L_E)W| ≲ₗ R_s^{−r+1} Σ_{j ≤ 2l+1} ⟨X⟩^{−2l+j−1}|∇ʲW|`. -/
theorem norm_lapIter_LEs_sub_LE_le (hχ : IsRadialCutoff χ) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ W : R3 → St5, ContDiff ℝ ∞ W → ∀ X : R3,
      ‖lapIter l (LEs P χ R0 s W - LE P W) X‖ ≤ C * Rs R0 P.cx s ^ (-P.r + 1) *
        ∑ j ∈ Finset.range (2 * l + 2), bracket X ^ (-(2 * l : ℝ) + j - 1) *
          ‖iteratedFDeriv ℝ j W X‖ := by
  obtain ⟨KA, hKA0, hKA⟩ := exists_dCs_le P hχ
  obtain ⟨KZ, hKZ⟩ := exists_dZ_le P hχ
  set S := ∑ j : Fin 3, ‖Sm j‖
  set SA := ∑ i ∈ Finset.range (2 * l + 1), ((2 * l).choose i : ℝ) * KA i
  set SZ := ∑ i ∈ Finset.range (2 * l + 1), ((2 * l).choose i : ℝ) * |KZ i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hKA0 i)
  have hSZ : 0 ≤ SZ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨3 ^ l * (3 * S * SA + SZ), by positivity, fun R0 s hR0 hs W hW X ↦ ?_⟩
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s
  have hb : 0 < R ^ (-P.r + 1) := Real.rpow_pos_of_pos (by linarith) _
  set Sw := ∑ j ∈ Finset.range (2 * l + 2), bracket X ^ (-(2 * l : ℝ) + j - 1) *
    ‖iteratedFDeriv ℝ j W X‖
  have hSw : 0 ≤ Sw := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (norm_nonneg _)
  have hterm : ∀ j < 2 * l + 2, ∀ m : ℕ, -(2 * l : ℝ) + j - 1 = -(m : ℝ) →
      (bracket X)⁻¹ ^ m * ‖iteratedFDeriv ℝ j W X‖ ≤ Sw := fun j hj m hm ↦ by
    rw [inv_pow_eq_rpow, ← hm]
    exact Finset.single_le_sum (f := fun j : ℕ ↦ bracket X ^ (-(2 * l : ℝ) + j - 1) *
      ‖iteratedFDeriv ℝ j W X‖) (fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
        (norm_nonneg _)) (Finset.mem_range.2 hj)
  rcases lt_or_ge ‖X‖ R with hX | hX
  · rw [lapIter_LEs_sub_LE_eq_zero P hχ hR0' s hW l hX, norm_zero]
    have : 0 ≤ 3 ^ l * (3 * S * SA + SZ) := by positivity
    positivity
  -- the decomposition
  set a : Fin 3 → R3 → (St5 →L[ℂ] St5) := fun j Y ↦
    (modSound P χ R0 s Y - soundField P.C Y) • Sm j
  set dZ : R3 → (St5 →L[ℂ] St5) := fun Y ↦ Zcoef (P.modBg χ R0) s Y - Zcoef (limBg P) 0 Y
  have hdiff : ContDiff ℝ ∞ (fun Y ↦ modSound P χ R0 s Y - soundField P.C Y) :=
    (contDiff_modSound P hχ R0 s).sub P.contDiff_sound
  have ha : ∀ j, ContDiff ℝ ∞ (a j) := fun j ↦ hdiff.smul contDiff_const
  have hdZ : ContDiff ℝ ∞ dZ :=
    (modBg_smooth P hχ hR0' s).contDiff_Zcoef.sub (limBg_smooth P 0).contDiff_Zcoef
  have hAj : ∀ j : Fin 3, ContDiff ℝ ∞ (fun Y ↦ a j Y (pd j W Y)) := fun j ↦
    contDiff_apply (ha j) (LinearStability.contDiff_pd hW j)
  have hZW : ContDiff ℝ ∞ (fun Y ↦ dZ Y (W Y)) := contDiff_apply hdZ hW
  have hsum := contDiff_finset_sum Finset.univ hAj
  have hneg : ContDiff ℝ ∞ (-∑ j : Fin 3, fun Y ↦ a j Y (pd j W Y)) := hsum.neg
  have e : LEs P χ R0 s W - LE P W = (-∑ j : Fin 3, fun Y ↦ a j Y (pd j W Y)) +
      fun Y ↦ dZ Y (W Y) := by
    funext Y; rw [LEs_sub_LE_eq]; simp [a, dZ]
  rw [e, lapIter_add _ hneg hZW, lapIter_neg _ hsum, lapIter_sum _ _ hAj]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hA1 : ∀ j : Fin 3, ‖lapIter l (fun Y ↦ a j Y (pd j W Y)) X‖ ≤
      3 ^ l * (SA * (S * R ^ (-P.r + 1) * Sw)) := by
    intro j
    refine (norm_lapIter_apply_le (ha j) (LinearStability.contDiff_pd hW j) l X).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hil : i ≤ 2 * l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖iteratedFDeriv ℝ i (a j) X‖ ≤ KA i * R ^ (-P.r + 1) * (bracket X)⁻¹ ^ i * S := by
      refine (norm_iteratedFDeriv_smul_const_le hdiff (Sm j) i X).trans ?_
      exact mul_le_mul (hKA R0 s hR0 hs X hX i) (Finset.single_le_sum
        (f := fun j : Fin 3 ↦ ‖Sm j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
        (norm_nonneg _) (by have := hKA0 i; have := rho_nonneg X i; positivity)
    have h2 := norm_iteratedFDeriv_pd_le hW j (2 * l - i) X
    have h3 := hterm (2 * l - i + 1) (by omega) i (by
      have h0 : (2 * l - i : ℕ) + i = 2 * l := by omega
      have h0' := congrArg (Nat.cast : ℕ → ℝ) h0
      push_cast at h0' ⊢; linarith)
    have hc := (Nat.cast_nonneg ((2 * l).choose i) : (0 : ℝ) ≤ _)
    have hK := hKA0 i
    calc ((2 * l).choose i : ℝ) * ‖iteratedFDeriv ℝ i (a j) X‖ *
          ‖iteratedFDeriv ℝ (2 * l - i) (pd j W) X‖
        ≤ ((2 * l).choose i : ℝ) * (KA i * R ^ (-P.r + 1) * (bracket X)⁻¹ ^ i * S) *
            ‖iteratedFDeriv ℝ (2 * l - i + 1) W X‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _)
            (mul_nonneg hc (mul_nonneg (mul_nonneg (mul_nonneg hK hb.le) (rho_nonneg X i)) hS))
      _ = ((2 * l).choose i : ℝ) * KA i * (S * R ^ (-P.r + 1)) *
            ((bracket X)⁻¹ ^ i * ‖iteratedFDeriv ℝ (2 * l - i + 1) W X‖) := by ring
      _ ≤ ((2 * l).choose i : ℝ) * KA i * (S * R ^ (-P.r + 1)) * Sw := by gcongr
      _ = _ := by ring
  have hZ1 : ‖lapIter l (fun Y ↦ dZ Y (W Y)) X‖ ≤ 3 ^ l * (SZ * (R ^ (-P.r + 1) * Sw)) := by
    refine (norm_lapIter_apply_le hdZ hW l X).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hil : i ≤ 2 * l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖iteratedFDeriv ℝ i dZ X‖ ≤ |KZ i| * R ^ (-P.r + 1) * (bracket X)⁻¹ ^ (i + 1) := by
      have h0 := hKZ R0 s hR0 hs X hX i
      have hρ1 := (inv_pos.2 (bracket_pos X)).le
      calc _ ≤ KZ i * (R ^ (-P.r + 1) * (bracket X)⁻¹) * (bracket X)⁻¹ ^ i := h0
        _ ≤ |KZ i| * (R ^ (-P.r + 1) * (bracket X)⁻¹) * (bracket X)⁻¹ ^ i := by
            have := mul_nonneg hb.le hρ1
            gcongr
            exact le_abs_self _
        _ = _ := by ring
    have h3 := hterm (2 * l - i) (by omega) (i + 1) (by
      have h0 : (2 * l - i : ℕ) + i = 2 * l := by omega
      have h0' := congrArg (Nat.cast : ℕ → ℝ) h0
      push_cast at h0' ⊢; linarith)
    have hc := (Nat.cast_nonneg ((2 * l).choose i) : (0 : ℝ) ≤ _)
    calc ((2 * l).choose i : ℝ) * ‖iteratedFDeriv ℝ i dZ X‖ * ‖iteratedFDeriv ℝ (2 * l - i) W X‖
        ≤ ((2 * l).choose i : ℝ) * (|KZ i| * R ^ (-P.r + 1) * (bracket X)⁻¹ ^ (i + 1)) *
            ‖iteratedFDeriv ℝ (2 * l - i) W X‖ := by gcongr
      _ = ((2 * l).choose i : ℝ) * |KZ i| * R ^ (-P.r + 1) *
            ((bracket X)⁻¹ ^ (i + 1) * ‖iteratedFDeriv ℝ (2 * l - i) W X‖) := by ring
      _ ≤ ((2 * l).choose i : ℝ) * |KZ i| * R ^ (-P.r + 1) * Sw := by gcongr
      _ = _ := by ring
  have hsumA : ‖∑ j : Fin 3, lapIter l (fun Y ↦ a j Y (pd j W Y)) X‖ ≤
      3 * (3 ^ l * (SA * (S * R ^ (-P.r + 1) * Sw))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hA1 j).trans (le_of_eq ?_))
    simp
  calc _ ≤ 3 * (3 ^ l * (SA * (S * R ^ (-P.r + 1) * Sw))) +
        3 ^ l * (SZ * (R ^ (-P.r + 1) * Sw)) := add_le_add hsumA hZ1
    _ = _ := by ring

/-! ### Weighted elliptic regularity: the full derivatives from the `Δ`-ladder -/

/-- If `f` is of differentiability order `n + 1`, then `gradSq (n + 1) f X` expands as the sum `∑
a : Fin 3, gradSq n (pd a f) X`. -/
theorem gradSq_succ_pd {n : ℕ} {f : R3 → St5} (hf : ContDiff ℝ (n + 1) f) (X : R3) :
    gradSq (n + 1) f X = ∑ a : Fin 3, gradSq n (pd a f) X := by
  rw [gradSq_succ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold gradSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HyperbolicEquations.SymmetricSystem.iteratedFDeriv_pd_apply hf.contDiffAt a i]

/-- Coordinate differentiation preserves the class of test fields. -/
theorem isTestField_pd {f : R3 → St5} (hf : IsTestField f) (a : Fin 3) :
    IsTestField (pd a f) :=
  ⟨LinearStability.contDiff_pd hf.1 a, hasCompactSupport_pd hf.2 a⟩

/-- `I_{n+1}(f) = Σ_a I_n(∂_a f)` (with the weight shifted by `2`). -/
theorem Iw_succ_eq {f : R3 → St5} (hf : IsTestField f) (η : ℝ) (n : ℕ) :
    Iw 1 η (n + 1) f = ∑ a : Fin 3, Iw 1 (η + 2) n (pd a f) := by
  unfold Iw
  rw [← integral_finsetSum _ fun a _ ↦ integrable_bracket_gradSq (isTestField_pd hf a) _ n]
  congr 1; funext X
  rw [gradSq_succ_pd (n := n) (hf.1.of_le (by exact_mod_cast le_top)), Finset.mul_sum]
  congr 1; funext a
  congr 2; push_cast; ring

/-- If `IsTestField f`, then `Iw 1 η 0 f` is bounded above by `ladN η f 0`. -/
theorem Iw_zero_le_ladN {f : R3 → St5} (hf : IsTestField f) (η : ℝ) :
    Iw 1 η 0 f ≤ ladN η f 0 := by
  unfold Iw ladN
  refine integral_mono (integrable_bracket_gradSq hf _ 0) (integrable_dens hf.1 hf.2 0 _) fun X ↦
      ?_
  simp only [gradSq_zero, hd_zero, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_wNormSq _) (Real.rpow_pos_of_pos (bracket_pos X) _).le

/-- The top rung controls `Σ_a ∫ ⟨X⟩^{2(2k+1)+η}|Δᵏ∂_a f|²`. -/
theorem sum_lap_pd_le_ladN {f : R3 → St5} (hf : IsTestField f) (η : ℝ) (k : ℕ) :
    ∑ a : Fin 3, ∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η + 2)) *
      ‖lapIter k (pd a f) X‖ ^ 2 ≤ ladN η f (2 * k + 1) := by
  have hint : ∀ a : Fin 3, Integrable fun X ↦ bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η + 2)) *
      ‖lapIter k (pd a f) X‖ ^ 2 := fun a ↦ by
    have := integrable_bracket_gradSq ⟨contDiff_lapIter k (LinearStability.contDiff_pd hf.1 a),
      hasCompactSupport_lapIter k (hasCompactSupport_pd hf.2 a)⟩
      (2 * ((2 * k : ℕ) : ℝ) * 1 + (η + 2)) 0
    simpa only [gradSq_zero] using this
  rw [← integral_finsetSum _ fun a _ ↦ hint a, ladN]
  refine integral_mono (integrable_finsetSum _ fun a _ ↦ hint a)
    (integrable_dens hf.1 hf.2 _ _) fun X ↦ ?_
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [ladD, hodd, ite_false, hdiv, ← Finset.mul_sum]
  have e : (2 * ((2 * k : ℕ) : ℝ) * 1 + (η + 2)) = 2 * ((2 * k + 1 : ℕ) : ℝ) + η := by
    push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_)
    (Real.rpow_pos_of_pos (bracket_pos X) _).le
  rw [← pd_lapIter k hf.1 a]
  exact norm_sq_le_wNormSq _

/-- One step of the ladder estimate for odd orders, from bounds on the first derivatives. -/
private theorem Iw_succ_le_of_bounds (η : ℝ) (k : ℕ) {f : R3 → St5}
    (hf : IsTestField f) (c : ℝ)
    (h : ∀ a : Fin 3, Iw 1 (η + 2) (2 * k) (pd a f) ≤ 2 *
      (∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η + 2)) *
        ‖lapIter k (pd a f) X‖ ^ 2) + c * Iw 1 (η + 2) 0 (pd a f)) :
    Iw 1 η (2 * k + 1) f ≤ 2 * ladN η f (2 * k + 1) + c * Iw 1 η 1 f := by
  let A (a : Fin 3) : ℝ := ∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + (η + 2)) *
    ‖lapIter k (pd a f) X‖ ^ 2
  let B (a : Fin 3) : ℝ := Iw 1 (η + 2) 0 (pd a f)
  have hA : (∑ a, A a) ≤ ladN η f (2 * k + 1) := sum_lap_pd_le_ladN hf η k
  have hB : Iw 1 η 1 f = ∑ a, B a := Iw_succ_eq hf η 0
  have hsumA : (∑ a, 2 * A a) = 2 * ∑ a, A a := (Finset.mul_sum ..).symm
  have hsumB : (∑ a, c * B a) = c * ∑ a, B a := (Finset.mul_sum ..).symm
  calc
    _ = ∑ a : Fin 3, Iw 1 (η + 2) (2 * k) (pd a f) := Iw_succ_eq hf η (2 * k)
    _ ≤ ∑ a : Fin 3, (2 * A a + c * B a) := Finset.sum_le_sum fun a _ ↦ h a
    _ = 2 * (∑ a, A a) + c * (∑ a, B a) :=
      (Finset.sum_add_distrib ..).trans (congrArg₂ (· + ·) hsumA hsumB)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
      (congrArg (c * ·) hB.symm).le

/-- The odd-order weighted norm is bounded by the ladder norm of the same order and that of order
`0`. -/
private theorem Iw_le_ladder_of_succ (η : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f →
      Iw 1 η (2 * (k + 1) + 1) f ≤ C * (ladN η f (2 * (k + 1) + 1) + ladN η f 0) := by
  obtain ⟨C3, hC3⟩ := interp_B3 one_pos le_rfl (η + 2) (k + 1) one_pos
  let c3 := |C3|
  obtain ⟨C2, hC2⟩ := interp_B2 one_pos le_rfl η (n := 1) (m := 2 * (k + 1) + 1) (by omega)
    (ν := 1 / (2 * (c3 + 1))) (by positivity)
  refine ⟨4 + 2 * c3 * |C2| + 4, by positivity, fun f hf ↦ ?_⟩
  let I := Iw 1 η (2 * (k + 1) + 1) f
  have hI0 := Iw_zero_le_ladN hf η
  have hN0 := ladN_nonneg η f 0
  have hNt := ladN_nonneg η f (2 * (k + 1) + 1)
  have hIw0 := Iw_nonneg 1 η 0 f
  have hII : ∀ a : Fin 3, Iw 1 (η + 2) (2 * (k + 1)) (pd a f) ≤ 2 *
      (∫ X, bracket X ^ (2 * ((2 * (k + 1) : ℕ) : ℝ) * 1 + (η + 2)) *
        ‖lapIter (k + 1) (pd a f) X‖ ^ 2) + c3 * Iw 1 (η + 2) 0 (pd a f) := by
    intro a
    let Y := Iw 1 (η + 2) 0 (pd a f)
    have hY : C3 * Y ≤ c3 * Y :=
      mul_le_mul_of_nonneg_right (le_abs_self C3) (Iw_nonneg 1 (η + 2) 0 (pd a f))
    have h3a := hC3 (pd a f) (isTestField_pd hf a)
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h3a
    exact h3a.trans (add_le_add le_rfl hY)
  have h1 : I ≤ 2 * ladN η f (2 * (k + 1) + 1) + c3 * Iw 1 η 1 f :=
    Iw_succ_le_of_bounds η (k + 1) hf c3 hII
  have h2 := hC2 f hf
  have hc3 : 0 ≤ c3 := abs_nonneg _
  have h3 : c3 * Iw 1 η 1 f ≤ c3 * (1 / (2 * (c3 + 1)) * I + C2 * Iw 1 η 0 f) :=
    mul_le_mul_of_nonneg_left h2 hc3
  have h4 : c3 * (1 / (2 * (c3 + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hI : 0 ≤ I := Iw_nonneg _ _ _ _
  have h5 : C2 * Iw 1 η 0 f ≤ |C2| * ladN η f 0 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hIw0).trans
      (mul_le_mul_of_nonneg_left hI0 (abs_nonneg _))
  have h6 : c3 * (C2 * Iw 1 η 0 f) ≤ c3 * (|C2| * ladN η f 0) := mul_le_mul_of_nonneg_left h5 hc3
  have h7 : c3 * (1 / (2 * (c3 + 1)) * I) ≤ 1 / 2 * I := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4 hI
  have hP0 : 0 ≤ c3 * |C2| * ladN η f 0 := by positivity
  have hPt : 0 ≤ c3 * |C2| * ladN η f (2 * (k + 1) + 1) := by positivity
  rw [mul_add] at h3
  linarith only [h1, h3, h6, h7, hP0, hPt, hNt, hN0]

/-- **Lemmas B.2, B.3 (B.2b)**: all `I_j` (`j ≤ 2k+1`, weights `⟨X⟩^{2j+η}`) are controlled by the
two ends `N_{2k+1}, N_0` of the `Δ`-ladder. -/
theorem Iw_le_ladder (η : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f →
      Iw 1 η (2 * k + 1) f ≤ C * (ladN η f (2 * k + 1) + ladN η f 0) := by
  rcases k with _ | k
  · refine ⟨1, zero_le_one, fun f hf ↦ ?_⟩
    change Iw 1 η 1 f ≤ 1 * (ladN η f 1 + ladN η f 0)
    rw [one_mul]
    have h1 : Iw 1 η 1 f ≤ ladN η f 1 := by
      rw [Iw_succ_eq hf η 0]
      have e (a : Fin 3) : Iw 1 (η + 2) 0 (pd a f) =
          ∫ X, bracket X ^ (2 * ((2 * 0 : ℕ) : ℝ) * 1 + (η + 2)) *
            ‖lapIter 0 (pd a f) X‖ ^ 2 := by
        unfold Iw
        exact integral_congr_ae (ae_of_all _ fun X ↦ by simp [gradSq_zero, lapIter])
      simp only [e]
      exact sum_lap_pd_le_ladN hf η 0
    exact h1.trans (le_add_of_nonneg_right (ladN_nonneg η f 0))
  · exact Iw_le_ladder_of_succ η k

/-- All `I_j`, `j ≤ 2k+1`, are controlled by the two ends of the ladder. -/
theorem Iw_le_ladder_all (η : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f → ∀ j ≤ 2 * k + 1,
      Iw 1 η j f ≤ C * (ladN η f (2 * k + 1) + ladN η f 0) := by
  obtain ⟨Ct, hCt0, hCt⟩ := Iw_le_ladder η k
  have hj : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f → j ≤ 2 * k + 1 →
      Iw 1 η j f ≤ C * (ladN η f (2 * k + 1) + ladN η f 0) := by
    intro j
    rcases lt_or_ge j (2 * k + 1) with hlt | hge
    · obtain ⟨Cj, hCj⟩ := interp_B2 one_pos le_rfl η hlt one_pos
      refine ⟨Ct + |Cj|, by positivity, fun f hf _ ↦ ?_⟩
      have h1 := hCj f hf
      have h2 := hCt f hf
      have h3 := Iw_zero_le_ladN hf η
      have h4 : Cj * Iw 1 η 0 f ≤ |Cj| * ladN η f 0 :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Iw_nonneg _ _ _ _)).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      have := ladN_nonneg η f 0
      have := ladN_nonneg η f (2 * k + 1)
      have : 0 ≤ |Cj| * ladN η f (2 * k + 1) := by positivity
      nlinarith
    · refine ⟨Ct, hCt0, fun f hf hj ↦ ?_⟩
      rw [show j = 2 * k + 1 by omega]
      exact hCt f hf
  choose Cj hCj0 hCj using hj
  refine ⟨∑ j ∈ Finset.range (2 * k + 2), Cj j,
    Finset.sum_nonneg fun j _ ↦ hCj0 j, fun f hf j hjk ↦ ?_⟩
  refine (hCj j f hf hjk).trans (mul_le_mul_of_nonneg_right ?_ (by
    have := ladN_nonneg η f 0; have := ladN_nonneg η f (2 * k + 1); positivity))
  exact Finset.single_le_sum (f := Cj) (fun j _ ↦ hCj0 j) (Finset.mem_range.2 (by omega))

/-- `xNormSq φ η ϖ (2 * k + 1) W` equals `(∫ X, φ X ^ (2 * (2 * k + 1)) * bracket X ^ η * ladD W
(2 * k + 1) X) + ϖ * ladN η W 0`. -/
theorem xNormSq_odd_eq (φ : R3 → ℝ) (η ϖ : ℝ) (k : ℕ) (W : R3 → St5) :
    xNormSq φ η ϖ (2 * k + 1) W =
      (∫ X, φ X ^ (2 * (2 * k + 1)) * bracket X ^ η * ladD W (2 * k + 1) X) + ϖ * ladN η W 0 :=
  xNormSq_succ_eq φ η ϖ (2 * k) W

/-- The ladder ends are bounded by `‖·‖²_{X^{2k+1}_η}` (`φ₁ ≳ ⟨X⟩`, `ϖ > 0`). -/
theorem ladder_le_xNormSq (w : Phi1Weight P χ) (η : ℝ) {ϖ : ℝ} (hϖ : 0 < ϖ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, IsTestField f →
      ladN η f (2 * k + 1) + ladN η f 0 ≤ C * xNormSq w.field η ϖ (2 * k + 1) f ∧
        0 ≤ xNormSq w.field η ϖ (2 * k + 1) f := by
  obtain ⟨c, K, hc, hcomp⟩ := w.comparable
  refine ⟨(c ^ (2 * (2 * k + 1)))⁻¹ + ϖ⁻¹, by positivity, fun f hf ↦ ?_⟩
  have hφ : Continuous w.field := w.contDiff_field'.continuous
  have h1 := ladN_le_top hφ hc (fun X ↦ (hcomp X).1) η (2 * k + 1) hf.1 hf.2
  rw [xNormSq_odd_eq]
  set T := ∫ X, w.field X ^ (2 * (2 * k + 1)) * bracket X ^ η * ladD f (2 * k + 1) X
  have hN := ladN_nonneg η f (2 * k + 1)
  have hN0 := ladN_nonneg η f 0
  have hcp : 0 < c ^ (2 * (2 * k + 1)) := by positivity
  have hT : 0 ≤ T := le_trans (by positivity) h1
  refine ⟨?_, by positivity⟩
  have e1 : ladN η f (2 * k + 1) ≤ (c ^ (2 * (2 * k + 1)))⁻¹ * T := by
    rw [le_inv_mul_iff₀ hcp]; exact h1
  have e2 : ladN η f 0 = ϖ⁻¹ * (ϖ * ladN η f 0) := by field_simp
  have : 0 ≤ (c ^ (2 * (2 * k + 1)))⁻¹ * (ϖ * ladN η f 0) := by positivity
  have : 0 ≤ ϖ⁻¹ * T := by positivity
  nlinarith

/-- The `X^{2k}_{η̲}` norm is bounded by the ladder ends `N_{2k}, N_0` (`φ₁ ≲ ⟨X⟩`). -/
theorem xNormSq_even_le (w : Phi1Weight P χ) (ηl ϖ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → St5, ContDiff ℝ ∞ f → HasCompactSupport f →
      xNormSq w.field ηl ϖ (2 * k) f ≤ C * (ladN ηl f (2 * k) + ladN ηl f 0) := by
  obtain ⟨c, K, hc, hcomp⟩ := w.comparable
  have hK : 0 ≤ K := by
    have h := (hcomp 0).2
    have := w.field_pos 0
    have := bracket_pos (0 : R3)
    by_contra hneg; push Not at hneg; nlinarith
  refine ⟨K ^ (2 * (2 * k)) + |ϖ| + 1, by positivity, fun f hf hfc ↦ ?_⟩
  have hN := ladN_nonneg ηl f (2 * k)
  have hN0 := ladN_nonneg ηl f 0
  rcases k with _ | k
  · rw [xNormSq_zero_eq]
    have : 0 ≤ (K ^ (2 * (2 * 0)) + |ϖ|) * (ladN ηl f (2 * 0) + ladN ηl f 0) := by positivity
    nlinarith
  · have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [e, xNormSq_succ_eq]
    have hφ : Continuous w.field := w.contDiff_field'.continuous
    have h1 := top_le_ladN hφ (fun X ↦ ⟨(w.field_pos X).le, (hcomp X).2⟩) ηl (2 * k + 1 + 1)
      hf hfc
    rw [← e] at h1 ⊢
    have h2 : ϖ * ladN ηl f 0 ≤ |ϖ| * ladN ηl f 0 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hN0
    have : 0 ≤ K ^ (2 * (2 * (k + 1))) * ladN ηl f 0 := by positivity
    have : 0 ≤ |ϖ| * ladN ηl f (2 * (k + 1)) := by positivity
    nlinarith

/-- If `0 < t`, then `(t ^ a) ^ 2 * t ^ b` equals `t ^ (2 * a + b)`. -/
theorem rpow_sq_mul {t : ℝ} (ht : 0 < t) (a b : ℝ) : (t ^ a) ^ 2 * t ^ b = t ^ (2 * a + b) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; push_cast; ring_nf

/-- The squared norm of `iteratedFDeriv ℝ j W X` is bounded above by `9 ^ j * gradSq j W X`. -/
theorem norm_iteratedFDeriv_sq_le_gradSq (j : ℕ) (W : R3 → St5) (X : R3) :
    ‖iteratedFDeriv ℝ j W X‖ ^ 2 ≤ 9 ^ j * gradSq j W X := by
  have h := norm_iteratedFDeriv_le_gradSq j W X
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (gradSq_nonneg _ _ _), ← pow_mul, show (3 : ℝ) ^ (j * 2) = 9 ^ j by
    rw [pow_mul']; norm_num] at h2
  exact h2

/-- **Proof of Proposition 4.10, the integral**: `N_{2l}((L_{E,s} − L_E)W)` with weight `η̲` is
bounded by `R_s^{−2r+η̲−η} Σ_{j ≤ 2l+1} I_j(W)` with weight `η` (support in `{|X| ≥ R_s}`). -/
theorem ladN_LEs_sub_LE_le (hχ : IsRadialCutoff χ) (l : ℕ) {ηl η : ℝ} (hηl : ηl ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ W : R3 → St5, IsTestField W →
      ladN ηl (LEs P χ R0 s W - LE P W) (2 * l) ≤ C * Rs R0 P.cx s ^ (-2 * P.r + ηl - η) *
        ∑ j ∈ Finset.range (2 * l + 2), 9 ^ j * Iw 1 η j W := by
  obtain ⟨Cp, hCp0, hCp⟩ := norm_lapIter_LEs_sub_LE_le P hχ l
  refine ⟨3 / 2 * Cp ^ 2 * (2 * l + 2), by positivity, fun R0 s hR0 hs W hW ↦ ?_⟩
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s
  have hRp : 0 < R := by linarith
  set D := LEs P χ R0 s W - LE P W
  have hD : ContDiff ℝ ∞ D := contDiff_LEs_sub_LE P hχ hR0' s hW.1
  have hDc : HasCompactSupport D := (hasCompactSupport_opE hW.2).sub (hasCompactSupport_opE hW.2)
  set e := -2 * P.r + ηl - η
  have hRe : 0 ≤ R ^ e := (Real.rpow_pos_of_pos hRp _).le
  set c := 3 / 2 * Cp ^ 2 * (2 * l + 2 : ℝ)
  have hc : 0 ≤ c := by positivity
  have hint : ∀ j ∈ Finset.range (2 * l + 2), Integrable fun X ↦
      9 ^ j * (bracket X ^ (2 * (j : ℝ) * 1 + η) * gradSq j W X) := fun j _ ↦
    (integrable_bracket_gradSq hW _ j).const_mul _
  have hRHS : c * R ^ e * ∑ j ∈ Finset.range (2 * l + 2), 9 ^ j * Iw 1 η j W =
      ∫ X, c * R ^ e * ∑ j ∈ Finset.range (2 * l + 2),
        9 ^ j * (bracket X ^ (2 * (j : ℝ) * 1 + η) * gradSq j W X) := by
    rw [integral_const_mul, integral_finsetSum _ hint]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]; rfl
  rw [hRHS, ladN]
  refine integral_mono (integrable_dens hD hDc _ _)
    ((integrable_finsetSum _ hint).const_mul _) fun X ↦ ?_
  have heven : Even (2 * l) := even_two_mul l
  have hdiv : 2 * l / 2 = l := by omega
  simp only [ladD, heven, ite_true, hdiv]
  set t := bracket X
  have ht : 0 < t := bracket_pos X
  have hg : ∀ j, 0 ≤ gradSq j W X := fun j ↦ gradSq_nonneg j W X
  have hRHS0 : 0 ≤ c * R ^ e * ∑ j ∈ Finset.range (2 * l + 2),
      9 ^ j * (t ^ (2 * (j : ℝ) * 1 + η) * gradSq j W X) :=
    mul_nonneg (mul_nonneg hc hRe) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.rpow_pos_of_pos ht _).le (hg j)))
  rcases lt_or_ge ‖X‖ R with hX | hX
  · have h0 : wNormSq (lapIter l D X) = 0 := by
      rw [lapIter_LEs_sub_LE_eq_zero P hχ hR0' s hW.1 l hX]; simp [wNormSq]
    rw [h0, mul_zero]
    exact hRHS0
  -- `|Δˡ D| ≤ Cp R^{−r+1} Σ_j T_j`
  set T : ℕ → ℝ := fun j ↦ t ^ (-(2 * l : ℝ) + j - 1) * ‖iteratedFDeriv ℝ j W X‖
  have hT0 : ∀ j, 0 ≤ T j := fun j ↦ mul_nonneg (Real.rpow_pos_of_pos ht _).le (norm_nonneg _)
  have h1 := hCp R0 s hR0 hs W hW.1 X
  have hw := wNormSq_le (lapIter l D X)
  have hsq : ‖lapIter l D X‖ ^ 2 ≤ (Cp * R ^ (-P.r + 1)) ^ 2 *
      ((2 * l + 2 : ℝ) * ∑ j ∈ Finset.range (2 * l + 2), T j ^ 2) := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 * l + 2)) (f := T)
    rw [Finset.card_range] at h3
    push_cast at h3
    calc ‖lapIter l D X‖ ^ 2 ≤ (Cp * R ^ (-P.r + 1) * ∑ j ∈ Finset.range (2 * l + 2), T j) ^ 2 :=
          h2
      _ = (Cp * R ^ (-P.r + 1)) ^ 2 * (∑ j ∈ Finset.range (2 * l + 2), T j) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  -- each term
  have hTj : ∀ j ∈ Finset.range (2 * l + 2), t ^ (2 * ((2 * l : ℕ) : ℝ) + ηl) * T j ^ 2 ≤
      R ^ (ηl - η - 2) * (9 ^ j * (t ^ (2 * (j : ℝ) * 1 + η) * gradSq j W X)) := by
    intro j _
    have e1 : T j ^ 2 = (t ^ (-(2 * l : ℝ) + j - 1)) ^ 2 * ‖iteratedFDeriv ℝ j W X‖ ^ 2 := by
      simp only [T]; ring
    have e2 : t ^ (2 * ((2 * l : ℕ) : ℝ) + ηl) * (t ^ (-(2 * l : ℝ) + j - 1)) ^ 2 =
        t ^ (2 * (j : ℝ) * 1 + η) * t ^ (ηl - η - 2) := by
      rw [mul_comm, rpow_sq_mul ht, ← Real.rpow_add ht]; congr 1; push_cast; ring
    have e3 : t ^ (ηl - η - 2) ≤ R ^ (ηl - η - 2) :=
      bracket_rpow_le_rpow_of_le_norm hRp (by linarith) hX
    have h9 := norm_iteratedFDeriv_sq_le_gradSq j W X
    rw [e1, ← mul_assoc, e2]
    have hp1 := (Real.rpow_pos_of_pos ht (2 * (j : ℝ) * 1 + η)).le
    have hp2 := (Real.rpow_pos_of_pos ht (ηl - η - 2)).le
    calc t ^ (2 * (j : ℝ) * 1 + η) * t ^ (ηl - η - 2) * ‖iteratedFDeriv ℝ j W X‖ ^ 2
        ≤ t ^ (2 * (j : ℝ) * 1 + η) * R ^ (ηl - η - 2) * (9 ^ j * gradSq j W X) := by
          gcongr
      _ = _ := by ring
  have hRpow : (R ^ (-P.r + 1)) ^ 2 * R ^ (ηl - η - 2) = R ^ e := by
    rw [rpow_sq_mul hRp]; congr 1; simp only [e]; ring
  set a := 2 * ((2 * l : ℕ) : ℝ) + ηl
  set R' := R ^ (-P.r + 1)
  have hta := (Real.rpow_pos_of_pos ht a).le
  calc t ^ a * wNormSq (lapIter l D X)
      ≤ t ^ a * (3 / 2 * ((Cp * R') ^ 2 *
          ((2 * l + 2 : ℝ) * ∑ j ∈ Finset.range (2 * l + 2), T j ^ 2))) := by
        gcongr; exact hw.trans (by gcongr)
    _ = c * R' ^ 2 * (t ^ a * ∑ j ∈ Finset.range (2 * l + 2), T j ^ 2) := by
        simp only [c]; ring
    _ = c * R' ^ 2 * ∑ j ∈ Finset.range (2 * l + 2), t ^ a * T j ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ c * R' ^ 2 * ∑ j ∈ Finset.range (2 * l + 2),
          R ^ (ηl - η - 2) * (9 ^ j * (t ^ (2 * (j : ℝ) * 1 + η) * gradSq j W X)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hTj) (by positivity)
    _ = c * (R' ^ 2 * R ^ (ηl - η - 2)) * ∑ j ∈ Finset.range (2 * l + 2),
          9 ^ j * (t ^ (2 * (j : ℝ) * 1 + η) * gradSq j W X) := by
        rw [← Finset.mul_sum]; ring
    _ = _ := by rw [hRpow]

/-- Assume `l ≤ k`, `0 ≤ CI`, `∀ j ≤ 2 * k + 1, Iw 1 η j f ≤ CI * L`, and `L ≤ CX * x`. Then `∑ j`
belongs to `Finset.range (2 * l + 2), 9 ^ j * Iw 1 η j f ≤ (∑ j ∈ Finset.range (2 * l + 2), (9 :
ℝ) ^ j) * (CI * (CX * x))`. -/
theorem sum_Iw_le (η : ℝ) (k l : ℕ) (hl : l ≤ k) {CI CX x L : ℝ} (hCI : 0 ≤ CI)
    {f : R3 → St5} (hI : ∀ j ≤ 2 * k + 1, Iw 1 η j f ≤ CI * L) (hL : L ≤ CX * x) :
    ∑ j ∈ Finset.range (2 * l + 2), 9 ^ j * Iw 1 η j f ≤
      (∑ j ∈ Finset.range (2 * l + 2), (9 : ℝ) ^ j) * (CI * (CX * x)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * k + 1 := by have := Finset.mem_range.1 hj; omega
  exact mul_le_mul_of_nonneg_left ((hI j hj').trans (mul_le_mul_of_nonneg_left hL hCI))
    (by positivity)

end Proof

/-- **Proposition 4.10.** -/
theorem LEs_sub_LE_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (w : Phi1Weight P χ)
    {ηl η : ℝ} (hηl : ηl ≤ η) (hη : η ≤ etaBar P) (k : ℕ) {ϖ1 ϖ2 : ℝ} (hϖ1 : 0 < ϖ1)
    (hϖ2 : 0 < ϖ2) :
    ∃ C : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ W ∈ radialTest,
      xNormSq w.field ηl ϖ1 (2 * k) (LEs P χ R0 s W - LE P W) ≤
        C * Rs R0 P.cx s ^ (-2 * P.r + ηl - η) * xNormSq w.field η ϖ2 (2 * k + 1) W := by
  -- `η ≤ η̄` and `ϖ₁ > 0` are not needed: the constant depends on `ϖ₁` through `|ϖ₁|`.
  have _ := hη; have _ := hϖ1
  obtain ⟨CL, hCL0, hCL⟩ := xNormSq_even_le P w ηl ϖ1 k
  obtain ⟨Ck, hCk0, hCk⟩ := ladN_LEs_sub_LE_le P hχ k hηl
  obtain ⟨C0, hC00, hC0⟩ := ladN_LEs_sub_LE_le P hχ 0 hηl
  obtain ⟨CI, hCI0, hCI⟩ := Iw_le_ladder_all η k
  obtain ⟨CX, hCX0, hCX⟩ := ladder_le_xNormSq P w η hϖ2 k
  set Sk := ∑ j ∈ Finset.range (2 * k + 2), (9 : ℝ) ^ j
  set S0 := ∑ j ∈ Finset.range (2 * 0 + 2), (9 : ℝ) ^ j
  have hSk : 0 ≤ Sk := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨CL * (Ck * Sk + C0 * S0) * (CI * CX), fun R0 s hR0 hs W hW ↦ ?_⟩
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hWt : IsTestField W := ⟨hW.1, hW.2.1⟩
  set D := LEs P χ R0 s W - LE P W
  have hD : ContDiff ℝ ∞ D := contDiff_LEs_sub_LE P hχ hR0' s hW.1
  have hDc : HasCompactSupport D :=
    (hasCompactSupport_opE hW.2.1).sub (hasCompactSupport_opE hW.2.1)
  set e := -2 * P.r + ηl - η
  have hRe : 0 ≤ Rs R0 P.cx s ^ e := (Real.rpow_pos_of_pos (by linarith) _).le
  obtain ⟨hL, hx0⟩ := hCX W hWt
  set x := xNormSq w.field η ϖ2 (2 * k + 1) W
  set L := ladN η W (2 * k + 1) + ladN η W 0
  have hL0 : 0 ≤ L := add_nonneg (ladN_nonneg _ _ _) (ladN_nonneg _ _ _)
  have hI : ∀ j ≤ 2 * k + 1, Iw 1 η j W ≤ CI * L := fun j hj ↦ hCI W hWt j hj
  have hk := (hCk R0 s hR0 hs W hWt).trans (mul_le_mul_of_nonneg_left
    (sum_Iw_le η k k le_rfl hCI0 hI hL) (mul_nonneg hCk0 hRe))
  have h0 := (hC0 R0 s hR0 hs W hWt).trans (mul_le_mul_of_nonneg_left
    (sum_Iw_le η k 0 (Nat.zero_le _) hCI0 hI hL) (mul_nonneg hC00 hRe))
  rw [show 2 * 0 = 0 from rfl] at h0
  refine (hCL D hD hDc).trans ?_
  calc CL * (ladN ηl D (2 * k) + ladN ηl D 0)
      ≤ CL * (Ck * Rs R0 P.cx s ^ e * (Sk * (CI * (CX * x))) +
          C0 * Rs R0 P.cx s ^ e * (S0 * (CI * (CX * x)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hk h0) hCL0
    _ = _ := by ring

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
