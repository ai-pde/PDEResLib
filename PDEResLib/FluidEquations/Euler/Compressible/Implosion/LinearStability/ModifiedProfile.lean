import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.L2Energy

/-!
# Order-one bounds for the modified profile and the cut-off errors (Lemma 3.2, Lemma A.1)

* `exists_profile_bounds`: the bounds (3.1a) of order `≤ 1` used in §4.1;
* `modSound_fderiv_le`: `|∇C̄_s| ≲ ⟨X⟩^{−r}` ((3.3a) with `k = 1`);
* `EC_le`, `EU_le`: `|E_C|, |E_U| ≲ ⟨X⟩^{−r}` ((A.4), (A.5) with `k = 0`),

uniformly in `s ≥ 0` and `R₀ ≥ 1`. They follow from the explicit formulas
`∇C̄_s = χ_{R_s}∇C̄ + (C̄ − R_s^{−r+1})∇χ_{R_s}`, `C̄_sE_C = ⅓(1 − χ_{R_s})(∇·Ū)R_s^{−r+1} −
(R_s^{−r+1} − C̄)Ū·∇χ_{R_s}` (`modBg_Cs_mul_EC`) and `E_U = C̄_s⁻¹(3C̄_s∇C̄_s − 3C̄∇C̄)`
(`EU_eq_of_vel`), using that `∇χ_{R_s}` is supported in `{R_s ≤ |X| ≤ 2R_s}` and is `O(R_s⁻¹)`.
-/

open Real Set MeasureTheory
open PDEResLib (bracket bracket_pos one_le_bracket)
open scoped ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

/-- `bracket X ^ (-P.r + 1 - ((1 : ℕ) : ℝ))` equals `bracket X ^ (-P.r)`. -/
theorem rpow_exp_one (P : ImplodingProfile) (X : R3) :
    bracket X ^ (-P.r + 1 - ((1 : ℕ) : ℝ)) = bracket X ^ (-P.r) := by norm_num

/-- `bracket X ^ (-P.r + 1 - ((0 : ℕ) : ℝ))` equals `bracket X ^ (1 - P.r)`. -/
theorem rpow_exp_zero (P : ImplodingProfile) (X : R3) :
    bracket X ^ (-P.r + 1 - ((0 : ℕ) : ℝ)) = bracket X ^ (1 - P.r) := by ring_nf

/-- The constants of (3.1a) used at order `≤ 1`. -/
theorem exists_profile_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ X : R3,
    ‖fderiv ℝ (velField P.U) X‖ ≤ K * bracket X ^ (-P.r) ∧
    ‖velField P.U X‖ ≤ K * bracket X ^ (1 - P.r) ∧
    ‖fderiv ℝ (soundField P.C) X‖ ≤ K * bracket X ^ (-P.r) ∧
    |soundField P.C X| ≤ K * bracket X ^ (1 - P.r) := by
  obtain ⟨K1, hK1⟩ := P.vel_decay 1
  obtain ⟨K0, hK0⟩ := P.vel_decay 0
  obtain ⟨L1, hL1⟩ := P.sound_decay 1
  obtain ⟨c, L0, -, hL0⟩ := P.sound_comparable
  refine ⟨max (max K1 K0) (max (max L1 L0) 1), le_max_of_le_right (le_max_right _ _),
    fun X => ?_⟩
  have hp : ∀ a : ℝ, 0 ≤ bracket X ^ a := fun a => (Real.rpow_pos_of_pos (bracket_pos X) a).le
  have m : ∀ {a b : ℝ} (e : ℝ), a ≤ b → a * bracket X ^ e ≤ b * bracket X ^ e := fun e h =>
    mul_le_mul_of_nonneg_right h (hp e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hK1 X
    rw [norm_iteratedFDeriv_one, rpow_exp_one] at this
    exact this.trans (m _ ((le_max_left _ _).trans (le_max_left _ _)))
  · have := hK0 X
    rw [norm_iteratedFDeriv_zero, rpow_exp_zero] at this
    exact this.trans (m _ ((le_max_right _ _).trans (le_max_left _ _)))
  · have := hL1 X
    rw [norm_iteratedFDeriv_one, rpow_exp_one] at this
    exact this.trans (m _ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  · rw [abs_of_pos (P.soundField_pos X)]
    have := (hL0 X).2
    rw [show -P.r + 1 = 1 - P.r by ring] at this
    exact this.trans (m _ ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))


/-! ### The cutoff -/

/-- If `IsRadialCutoff χ` and `‖Y‖ < 1 ∨ 2 < ‖Y‖`, then the Fréchet derivative of `χ` at `Y`
vanishes. -/
theorem fderiv_cutoff_eq_zero {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {Y : R3}
    (hY : ‖Y‖ < 1 ∨ 2 < ‖Y‖) : fderiv ℝ χ Y = 0 := by
  rcases hY with hY | hY
  · have h : χ =ᶠ[nhds Y] fun _ => 1 := by
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hY] with Z hZ
      exact hχ.eq_one Z (le_of_lt hZ)
    rw [h.fderiv_eq]; exact fderiv_const_apply _
  · have h : χ =ᶠ[nhds Y] fun _ => 0 := by
      have hn : {Z | 2 < ‖Z‖} ∈ nhds Y := (isOpen_lt continuous_const continuous_norm).mem_nhds hY
      filter_upwards [hn] with Z hZ
      exact hχ.eq_zero Z (le_of_lt hZ)
    rw [h.fderiv_eq]; exact fderiv_const_apply _

/-- If `IsRadialCutoff χ`, then there exists `Kχ : ℝ` such that `Kχ` is nonnegative and for every
`Y`, the norm of `fderiv ℝ χ Y` is bounded above by `Kχ`. -/
theorem exists_fderiv_cutoff_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ Kχ : ℝ, 0 ≤ Kχ ∧ ∀ Y, ‖fderiv ℝ χ Y‖ ≤ Kχ := by
  have hc : Continuous (fderiv ℝ χ) := hχ.contDiff.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ χ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun Y hY => ?_
    exact fderiv_cutoff_eq_zero hχ (Or.inr (by simpa using hY))
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max K 0, le_max_right _ _, fun Y => (hK Y).trans (le_max_left _ _)⟩

/-- `∇χ_R(X) = R⁻¹∇χ(X/R)` vanishes off `{R ≤ |X| ≤ 2R}` and is `≤ Kχ√5/⟨X⟩` on it (`R ≥ 1`). -/
theorem norm_fderiv_cutoffR_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {Kχ : ℝ} (hK0 : 0 ≤ Kχ)
    (hK : ∀ Y, ‖fderiv ℝ χ Y‖ ≤ Kχ) {R : ℝ} (hR : 1 ≤ R) (X : R3) :
    ‖fderiv ℝ (cutoffR χ R) X‖ ≤ Kχ * √5 * bracket X ^ (-1 : ℝ) ∧
      (fderiv ℝ (cutoffR χ R) X ≠ 0 → R ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * R) := by
  have hR0 : 0 < R := by linarith
  have hd := hasFDerivAt_cutoffR (R := R) (X := X) (hχ.contDiff.differentiable (by simp) _)
  rw [hd.fderiv]
  have hn : ‖R⁻¹ • X‖ = ‖X‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]; ring
  have hsupp : fderiv ℝ χ (R⁻¹ • X) ≠ 0 → R ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * R := fun h => by
    by_contra hc
    apply h
    refine fderiv_cutoff_eq_zero hχ ?_
    rw [hn]
    rcases not_and_or.1 hc with h1 | h1
    · left; rw [div_lt_one hR0]; linarith
    · right; rw [lt_div_iff₀ hR0]; linarith
  refine ⟨?_, fun h => hsupp fun h' => h (by rw [h', smul_zero])⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
  by_cases h0 : fderiv ℝ χ (R⁻¹ • X) = 0
  · rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hK0 (Real.sqrt_nonneg _))
      (Real.rpow_pos_of_pos (bracket_pos X) _).le
  · obtain ⟨h1, h2⟩ := hsupp h0
    have hj := one_le_bracket X
    have hjR : bracket X ≤ √5 * R := by
      unfold bracket
      rw [show √5 * R = √(5 * R ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR0.le]]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
    rw [Real.rpow_neg_one]
    have hj0 : 0 < bracket X := by linarith
    rw [inv_mul_le_iff₀ hR0]
    calc ‖fderiv ℝ χ (R⁻¹ • X)‖ ≤ Kχ := hK _
      _ ≤ R * (Kχ * √5 * (bracket X)⁻¹) := by
        rw [show R * (Kχ * √5 * (bracket X)⁻¹) = Kχ * (√5 * R / bracket X) by field_simp]
        refine le_mul_of_one_le_right hK0 ?_
        rw [le_div_iff₀ hj0]; linarith

/-! ### `∇C̄_s`, `E_C`, `E_U` -/

/-- Assume `1 ≤ R0`, `0 ≤ s`, and `‖X‖ ≤ 2 * Rs R0 P.cx s`. Then `Rs R0 P.cx s ^ (-P.r + 1)` is
bounded above by `√5 ^ (P.r - 1) * bracket X ^ (-P.r + 1)`. -/
theorem Rs_rpow_le {R0 s : ℝ} (hR0 : 1 ≤ R0) (hs : 0 ≤ s) {X : R3}
    (hX : ‖X‖ ≤ 2 * Rs R0 P.cx s) :
    Rs R0 P.cx s ^ (-P.r + 1) ≤ √5 ^ (P.r - 1) * bracket X ^ (-P.r + 1) := by
  have hR := one_le_Rs P hR0 hs
  set R := Rs R0 P.cx s
  have hjR : bracket X ≤ √5 * R := by
    unfold bracket
    rw [show √5 * R = √(5 * R ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
  have h5 : (0 : ℝ) < √5 := by positivity
  have hj0 := bracket_pos X
  have h1 : bracket X / √5 ≤ R := by rw [div_le_iff₀ h5]; linarith
  have h2 := rpow_le_of_nonpos (by positivity) h1 (show -P.r + 1 ≤ 0 by linarith [P.one_lt_r])
  rw [Real.div_rpow hj0.le h5.le] at h2
  refine h2.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.rpow_neg h5.le, mul_comm]
  ring_nf

/-- The norm of `gradient f X` equals the norm of `fderiv ℝ f X`. -/
theorem norm_gradient_eq (f : R3 → ℝ) (X : R3) : ‖gradient f X‖ = ‖fderiv ℝ f X‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

/-- **(3.3a) with `k = 1`**: `|∇C̄_s| ≲ ⟨X⟩^{−r}`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem modSound_fderiv_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      ‖fderiv ℝ (modSound P χ R0 s) X‖ ≤ K * bracket X ^ (-P.r) := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  obtain ⟨Kχ, hKχ0, hKχ⟩ := exists_fderiv_cutoff_le hχ
  set κ := √5 ^ (P.r - 1)
  have hκ : 0 ≤ κ := by positivity
  refine ⟨K + (K + κ) * (Kχ * √5), fun R0 s hR0 hs X => ?_⟩
  have hR := one_le_Rs P hR0 hs
  set R := Rs R0 P.cx s
  set t := cutoffR χ R
  set b := R ^ (-P.r + 1)
  have hb0 : 0 ≤ b := (Real.rpow_pos_of_pos (by linarith) _).le
  obtain ⟨b1, -, b3, b4⟩ := hb X
  have hC : HasFDerivAt (soundField P.C) (fderiv ℝ (soundField P.C) X) X :=
    ((P.contDiff_sound.differentiable (by simp)) X).hasFDerivAt
  have ht : HasFDerivAt t (fderiv ℝ t X) X :=
    ((hχ.contDiff.comp (contDiff_const_smul _)).differentiable (by simp) X).hasFDerivAt
  have H := (hC.mul ht).add ((ht.const_sub 1).const_mul b)
  have he : modSound P χ R0 s = fun Y => soundField P.C Y * t Y + b * (1 - t Y) := rfl
  rw [he, HasFDerivAt.fderiv (f := fun Y => soundField P.C Y * t Y + b * (1 - t Y)) H]
  obtain ⟨hnt, hsupp⟩ := norm_fderiv_cutoffR_le hχ hKχ0 hKχ hR X
  have ht01 : |t X| ≤ 1 := by
    have h1 := hχ.nonneg (R⁻¹ • X)
    have h2 := hχ.le_one (R⁻¹ • X)
    change |χ (R⁻¹ • X)| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hj0 := bracket_pos X
  have hG : 0 ≤ bracket X ^ (-P.r) := (Real.rpow_pos_of_pos hj0 _).le
  -- the norm of the derivative
  have hn : ‖soundField P.C X • fderiv ℝ t X + t X • fderiv ℝ (soundField P.C) X +
      b • -fderiv ℝ t X‖ ≤ ‖fderiv ℝ (soundField P.C) X‖ +
        (|soundField P.C X| + b) * ‖fderiv ℝ t X‖ := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hb0]
    nlinarith [mul_le_of_le_one_left (norm_nonneg (fderiv ℝ (soundField P.C) X)) ht01,
      norm_nonneg (fderiv ℝ t X)]
  refine hn.trans ?_
  by_cases h0 : fderiv ℝ t X = 0
  · rw [h0, norm_zero, mul_zero, add_zero]
    have : 0 ≤ (K + κ) * (Kχ * √5) * bracket X ^ (-P.r) := by positivity
    nlinarith
  · obtain ⟨h1, h2⟩ := hsupp h0
    have hbκ : b ≤ κ * bracket X ^ (-P.r + 1) := Rs_rpow_le P hR0 hs h2
    have hCb : |soundField P.C X| + b ≤ (K + κ) * bracket X ^ (-P.r + 1) := by
      rw [show -P.r + 1 = 1 - P.r by ring] at hbκ ⊢; nlinarith
    have hprod : bracket X ^ (-P.r + 1) * bracket X ^ (-1 : ℝ) = bracket X ^ (-P.r) := by
      rw [← Real.rpow_add hj0]; ring_nf
    have hj1 : 0 ≤ bracket X ^ (-P.r + 1) := (Real.rpow_pos_of_pos hj0 _).le
    calc ‖fderiv ℝ (soundField P.C) X‖ + (|soundField P.C X| + b) * ‖fderiv ℝ t X‖
        ≤ K * bracket X ^ (-P.r) + ((K + κ) * bracket X ^ (-P.r + 1)) *
            (Kχ * √5 * bracket X ^ (-1 : ℝ)) := by
          gcongr
      _ = (K + (K + κ) * (Kχ * √5)) * bracket X ^ (-P.r) := by rw [← hprod]; ring

/-- `C̄/C̄_s ≤ K` and `(C̄ + R_s^{−r+1})/C̄_s ≤ K` uniformly (from (3.3a)). -/
theorem exists_ratio_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      |soundField P.C X| + Rs R0 P.cx s ^ (-P.r + 1) ≤ L * modSound P χ R0 s X := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  obtain ⟨c, KC, hc, hcomp⟩ := modSound_comparable P hχ
  refine ⟨(K + 1) / c, by positivity, fun R0 s hR0 hs X => ?_⟩
  have h1 := (hcomp R0 s hR0 hs X).1
  have h4 := (hb X).2.2.2
  rw [show (1 : ℝ) - P.r = -P.r + 1 by ring] at h4
  have hg : 0 ≤ bracket X ^ (-P.r + 1) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hb0 : 0 ≤ Rs R0 P.cx s ^ (-P.r + 1) :=
    (Real.rpow_pos_of_pos (by linarith [one_le_Rs P hR0 hs]) _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have e1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ K + 1 by linarith)
  have e2 := mul_le_mul_of_nonneg_right h4 hc.le
  nlinarith [mul_nonneg hc.le hg, mul_nonneg hc.le hb0]

/-- **(A.4) with `k = 0`**: `|E_C| ≲ ⟨X⟩^{−r}`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem EC_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      |(P.modBg χ R0).EC s X| ≤ K * bracket X ^ (-P.r) := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  obtain ⟨Kχ, hKχ0, hKχ⟩ := exists_fderiv_cutoff_le hχ
  obtain ⟨L, hL0, hL⟩ := exists_ratio_le P hχ
  refine ⟨L * K + L * (Kχ * √5 * K), fun R0 s hR0 hs X => ?_⟩
  have hR := one_le_Rs P hR0 hs
  have hR0' : (0 : ℝ) < R0 := by linarith
  set R := Rs R0 P.cx s
  set b := R ^ (-P.r + 1)
  have hb0 : 0 ≤ b := (Real.rpow_pos_of_pos (by linarith) _).le
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s X
  have hEC := P.modBg_Cs_mul_EC hR0' (hχ.contDiff.differentiable (by simp) _) hpos.ne'
  set Cs := modSound P χ R0 s X
  have hEC' : (P.modBg χ R0).EC s X = Cs⁻¹ *
      (1 / 3 * (1 - cutoffR χ R X) * div3 (velField P.U) X * b -
        (b - soundField P.C X) * fderiv ℝ (cutoffR χ R) X (velField P.U X)) := by
    rw [← hEC]
    change _ = Cs⁻¹ * (Cs * _)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  obtain ⟨b1, b2, -, b4⟩ := hb X
  obtain ⟨hnt, hsupp⟩ := norm_fderiv_cutoffR_le hχ hKχ0 hKχ hR X
  have hj0 := bracket_pos X
  have hG : 0 ≤ bracket X ^ (-P.r) := (Real.rpow_pos_of_pos hj0 _).le
  have ht : |1 - cutoffR χ R X| ≤ 1 := by
    have h1 := hχ.nonneg (R⁻¹ • X)
    have h2 := hχ.le_one (R⁻¹ • X)
    change |1 - χ (R⁻¹ • X)| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hdiv : |div3 (velField P.U) X| ≤ 3 * (K * bracket X ^ (-P.r)) :=
    (abs_div3_le X).trans (by linarith)
  -- first term
  have t1 : |1 / 3 * (1 - cutoffR χ R X) * div3 (velField P.U) X * b| ≤
      K * bracket X ^ (-P.r) * b := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb0]
    have : |(1 : ℝ) / 3| = 1 / 3 := by norm_num
    rw [this]
    have := mul_le_mul ht hdiv (abs_nonneg _) zero_le_one
    nlinarith
  -- second term
  have hU : ‖velField P.U X‖ ≤ K * bracket X ^ (-P.r + 1) := by
    rw [show -P.r + 1 = 1 - P.r by ring]; exact b2
  have hprod : bracket X ^ (-1 : ℝ) * bracket X ^ (-P.r + 1) = bracket X ^ (-P.r) := by
    rw [← Real.rpow_add hj0]; ring_nf
  have t2 : |(b - soundField P.C X) * fderiv ℝ (cutoffR χ R) X (velField P.U X)| ≤
      (|soundField P.C X| + b) * (Kχ * √5 * K * bracket X ^ (-P.r)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · calc |b - soundField P.C X| ≤ |b| + |soundField P.C X| := abs_sub _ _
        _ = |soundField P.C X| + b := by rw [abs_of_nonneg hb0]; ring
    · rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (cutoffR χ R) X).le_opNorm _).trans ?_
      have hj1 : 0 ≤ bracket X ^ (-P.r + 1) := (Real.rpow_pos_of_pos hj0 _).le
      calc ‖fderiv ℝ (cutoffR χ R) X‖ * ‖velField P.U X‖
          ≤ (Kχ * √5 * bracket X ^ (-1 : ℝ)) * (K * bracket X ^ (-P.r + 1)) :=
            mul_le_mul hnt hU (norm_nonneg _) (by positivity)
        _ = Kχ * √5 * K * bracket X ^ (-P.r) := by rw [← hprod]; ring
  have hLb := hL R0 s hR0 hs X
  rw [hEC', abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  have hbL : b ≤ L * Cs := by linarith [abs_nonneg (soundField P.C X)]
  calc |1 / 3 * (1 - cutoffR χ R X) * div3 (velField P.U) X * b -
        (b - soundField P.C X) * fderiv ℝ (cutoffR χ R) X (velField P.U X)|
      ≤ K * bracket X ^ (-P.r) * b + (|soundField P.C X| + b) * (Kχ * √5 * K *
          bracket X ^ (-P.r)) :=
        (abs_sub _ _).trans (add_le_add t1 t2)
    _ ≤ K * bracket X ^ (-P.r) * (L * Cs) + (L * Cs) * (Kχ * √5 * K * bracket X ^ (-P.r)) := by
        gcongr
    _ = Cs * ((L * K + L * (Kχ * √5 * K)) * bracket X ^ (-P.r)) := by ring

/-- **(A.5) with `k = 0`**: `|E_U| ≲ ⟨X⟩^{−r}`, uniformly in `s ≥ 0`, `R₀ ≥ 1`. -/
theorem EU_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ K : ℝ, ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      ‖(P.modBg χ R0).EU s X‖ ≤ K * bracket X ^ (-P.r) := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  obtain ⟨K1, hK1'⟩ := modSound_fderiv_le P hχ
  obtain ⟨L, hL0, hL⟩ := exists_ratio_le P hχ
  refine ⟨3 * |K1| + 3 * L * K, fun R0 s hR0 hs X => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have hpos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s X
  have hd : DifferentiableAt ℝ (modSound P χ R0 s) X :=
    ((contDiff_modSound P hχ R0 s).differentiable (by simp)) X
  rw [Background.EU_eq_of_vel _ hd hpos.ne' (P.modBg_vel χ R0 X)]
  change ‖(modSound P χ R0 s X)⁻¹ • ((3 * modSound P χ R0 s X) •
    gradient (modSound P χ R0 s) X - (3 * soundField P.C X) • gradient (soundField P.C) X)‖ ≤ _
  have hG : 0 ≤ bracket X ^ (-P.r) := (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have h1 := hK1' R0 s hR0 hs X
  have h3 := (hb X).2.2.1
  have hLb := hL R0 s hR0 hs X
  have hrat : |soundField P.C X| ≤ L * modSound P χ R0 s X := by
    have : 0 ≤ Rs R0 P.cx s ^ (-P.r + 1) :=
      (Real.rpow_pos_of_pos (by linarith [one_le_Rs P hR0 hs]) _).le
    linarith
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_gradient_eq, norm_gradient_eq, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpos]
  have : |(3 : ℝ)| = 3 := by norm_num
  rw [this]
  have e1 : 3 * modSound P χ R0 s X * ‖fderiv ℝ (modSound P χ R0 s) X‖ ≤
      3 * modSound P χ R0 s X * (|K1| * bracket X ^ (-P.r)) :=
    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hG))
      (by positivity)
  have e2 : 3 * |soundField P.C X| * ‖fderiv ℝ (soundField P.C) X‖ ≤
      3 * (L * modSound P χ R0 s X) * (K * bracket X ^ (-P.r)) :=
    mul_le_mul (by linarith) h3 (norm_nonneg _) (by positivity)
  nlinarith

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
