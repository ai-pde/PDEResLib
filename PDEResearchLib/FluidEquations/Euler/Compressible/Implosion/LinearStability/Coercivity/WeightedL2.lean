import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.ModifiedProfile
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.WeightedEnergy
import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Linear.Hk.Energy
import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.LaplacianLeibniz

/-!
# Weighted `L²` coercivity (BCGJVY §4.1, (4.16), (4.17))

`IsTestField`; (4.16) `coercivity_l2_LE`, `coercivity_l2`; (4.17) `coercivity_l2_local`;
`LEs_eq_LE`; auxiliary facts on the forms.
-/

open PDEResLib (bracket bracket_pos continuous_bracket_rpow norm_le_bracket one_le_bracket)
open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

/-- The test fields (not necessarily radial). -/
def IsTestField (W : R3 → St5) : Prop := ContDiff ℝ ∞ W ∧ HasCompactSupport W

/-! ### Weighted `L²` estimates (4.16), (4.17) -/

/-- The limiting background has smooth coefficients. -/
theorem coeffSmooth_limBg : CoeffSmooth (limBg P) 0 where
  Ub := P.contDiff_vel
  C := P.contDiff_sound
  Cs := P.contDiff_sound
  Cs_pos := P.soundField_pos
  EC := by
    rw [show (limBg P).EC 0 = fun _ => 0 from funext (limBg_EC P 0)]
    exact contDiff_const
  EU := by
    rw [show (limBg P).EU 0 = fun _ => 0 from funext (limBg_EU P 0)]
    exact contDiff_const

/-- The absolute value of `P.cx` is bounded above by `1`. -/
theorem abs_cx_le_one : |P.cx| ≤ 1 := by
  rw [abs_of_pos (cx_pos P)]
  unfold ImplodingProfile.cx
  rw [div_le_one (by linarith [P.one_lt_r])]
  linarith [P.one_lt_r]

/-- **(4.16)** for the limiting operator `L_E`: for every test field `W` (radial or not) and
`η ∈ [−6, η̄]`,
`Re ⟨L_E W, W⟩_{X^0_η} ≤ ∫ (3c̄_v + ½c̄_x(η + 3) + C⟨X⟩^{−r}) |W|²_w ⟨X⟩^η`, with `C` independent
of `η`. -/
theorem coercivity_l2_LE (hr : P.r ≤ 2) :
    ∃ C : ℝ, ∀ η ∈ Icc (-6) (etaBar P), ∀ W : R3 → St5, IsTestField W →
      RCLike.re (l2Inner η (LE P W) W) ≤
        ∫ X, (3 * P.cv + P.cx / 2 * (η + 3) + C * bracket X ^ (-P.r)) * bracket X ^ η *
          wNormSq (W X) := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  set Kη := 6 + |etaBar P|
  refine ⟨errConst K Kη, fun η hη W hW => ?_⟩
  have hηK : |η| ≤ Kη := by
    rcases hη with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> linarith [le_abs_self (etaBar P), neg_abs_le (etaBar P)]
  have h := re_l2Inner_opE_le (coeffSmooth_limBg P) η hW (E := fun X =>
    errConst K Kη * (bracket X ^ (-P.r) + 0 * bracket X ^ (-1 : ℝ)))
    (continuous_const.mul ((continuous_bracket_rpow _).add
      (continuous_const.mul (continuous_bracket_rpow _)))) fun X => by
      obtain ⟨b1, b2, b3, b4⟩ := hb X
      refine errFun_le (limBg P) 0 η X hr (by linarith) hηK le_rfl
        ((abs_cx_le_one P).trans hK1) b1 b2 b3 (by rw [add_zero]; exact b4) ?_ b3 ?_ ?_
      · change |soundField P.C X / soundField P.C X| ≤ K
        rw [div_self (P.soundField_pos X).ne', abs_one]; exact hK1
      · rw [limBg_EC, abs_zero]
        exact mul_nonneg (by linarith) (Real.rpow_pos_of_pos (bracket_pos X) _).le
      · rw [limBg_EU, norm_zero]
        exact mul_nonneg (by linarith) (Real.rpow_pos_of_pos (bracket_pos X) _).le
  simp only [zero_mul, add_zero] at h
  exact h

/-- The modified background has smooth coefficients (from Lemma 3.2 / Lemma A.1). -/
theorem coeffSmooth_modBg {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 < R0)
    (s : ℝ) : CoeffSmooth (P.modBg χ R0) s where
  Ub := P.contDiff_vel
  C := P.contDiff_sound
  Cs := contDiff_modSound P hχ R0 s
  Cs_pos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0 s
  EC := (contDiff_EC_EU P hχ hR0 s).1
  EU := (contDiff_EC_EU P hχ hR0 s).2

/-- The error density of (4.16) for `L_{E,s}` is `≲ ⟨X⟩^{−r} + R_s^{−r+1}⟨X⟩^{−1}`, uniformly in
`η ∈ [−6, η̄]`, `R₀ ≥ 1`, `s ≥ 0` (Lemma 3.2, Lemma A.1). -/
theorem errFun_modBg_le {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (hr : P.r ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Icc (-6) (etaBar P), ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s → ∀ X : R3,
      errFun (P.modBg χ R0) s η X ≤
        C * (bracket X ^ (-P.r) + Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (-1 : ℝ)) := by
  obtain ⟨K, hK1, hb⟩ := exists_profile_bounds P
  obtain ⟨c, KC, hc, hcomp⟩ := modSound_comparable P hχ
  obtain ⟨K1, hK1'⟩ := modSound_fderiv_le P hχ
  obtain ⟨KE, hKE⟩ := EC_le P hχ
  obtain ⟨KU, hKU⟩ := EU_le P hχ
  set Kη := 6 + |etaBar P|
  set L := max (max (max K KC) (max K1 KE)) (max KU (K / c))
  have hKL : K ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hKCL : KC ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK1L : K1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKEL : KE ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKUL : KU ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hKcL : K / c ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL0 : 0 ≤ L := by linarith
  have hKη0 : 0 ≤ Kη := by positivity
  have hEC0 : 0 ≤ errConst L Kη := by unfold errConst; positivity
  refine ⟨errConst L Kη * (1 + L), by positivity, fun η hη R0 s hR0 hs X => ?_⟩
  have hηK : |η| ≤ Kη := by
    rcases hη with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> linarith [le_abs_self (etaBar P), neg_abs_le (etaBar P)]
  have hR0' : (0 : ℝ) < R0 := by linarith
  set ρ := Rs R0 P.cx s ^ (-P.r + 1)
  have hρ : 0 ≤ ρ := (Real.rpow_pos_of_pos (Rs_pos hR0' _ _) _).le
  obtain ⟨b1, b2, b3, b4⟩ := hb X
  have hj := bracket_pos X
  have hp : ∀ a : ℝ, 0 ≤ bracket X ^ a := fun a => (Real.rpow_pos_of_pos hj a).le
  have hcX := hcomp R0 s hR0 hs X
  have hCs_pos := P.modSound_pos (fun Y => ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0' s X
  have e1 : ‖fderiv ℝ (modSound P χ R0 s) X‖ ≤ L * bracket X ^ (-P.r) := by
    have := hK1' R0 s hR0 hs X
    exact this.trans (mul_le_mul_of_nonneg_right hK1L (hp _))
  have e2 : |modSound P χ R0 s X| ≤ L * bracket X ^ (1 - P.r) + L * ρ := by
    rw [abs_of_pos hCs_pos]
    have h1 : modSound P χ R0 s X ≤ KC * (bracket X ^ (1 - P.r) + ρ) := by
      have := hcX.2
      rw [show bracket X ^ (-P.r + 1) = bracket X ^ (1 - P.r) by ring_nf] at this
      exact this
    have h2 := mul_le_mul_of_nonneg_right hKCL (add_nonneg (hp (1 - P.r)) hρ)
    linarith
  have e3 : |soundField P.C X / modSound P χ R0 s X| ≤ L := by
    rw [abs_div, abs_of_pos (P.soundField_pos X), abs_of_pos hCs_pos,
      div_le_iff₀ hCs_pos]
    have h1 := b4
    rw [abs_of_pos (P.soundField_pos X)] at h1
    have h2 : c * (bracket X ^ (1 - P.r) + ρ) ≤ modSound P χ R0 s X := by
      have := hcX.1
      rw [show bracket X ^ (-P.r + 1) = bracket X ^ (1 - P.r) by ring_nf] at this
      exact this
    have h3 : c * bracket X ^ (1 - P.r) ≤ modSound P χ R0 s X := by
      nlinarith [mul_nonneg hc.le hρ]
    have h4 : K * bracket X ^ (1 - P.r) = K / c * (c * bracket X ^ (1 - P.r)) := by
      field_simp
    nlinarith [hp (1 - P.r), mul_le_mul_of_nonneg_right hKcL hCs_pos.le,
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ K / c by positivity)]
  have e4 : |(P.modBg χ R0).EC s X| ≤ L * bracket X ^ (-P.r) := by
    have := hKE R0 s hR0 hs X
    exact this.trans (mul_le_mul_of_nonneg_right hKEL (hp _))
  have e5 : ‖(P.modBg χ R0).EU s X‖ ≤ L * bracket X ^ (-P.r) := by
    have := hKU R0 s hR0 hs X
    exact this.trans (mul_le_mul_of_nonneg_right hKUL (hp _))
  have hf := errFun_le (P.modBg χ R0) s η X (ρ := L * ρ) hr hL0 hηK (by positivity)
    ((abs_cx_le_one P).trans (by linarith))
    (b1.trans (mul_le_mul_of_nonneg_right hKL (hp _)))
    (b2.trans (mul_le_mul_of_nonneg_right hKL (hp _))) e1 e2 e3
    (b3.trans (mul_le_mul_of_nonneg_right hKL (hp _))) e4 e5
  refine hf.trans ?_
  have hI := hp (-1)
  have hG := hp (-P.r)
  nlinarith [mul_nonneg hEC0 hG, mul_nonneg hEC0 (mul_nonneg hρ hI),
    mul_nonneg (mul_nonneg hEC0 hL0) hG, mul_nonneg (mul_nonneg hEC0 hL0) (mul_nonneg hρ hI)]

/-- **(4.16)** for `L_{E,s}` (corrected error term, see the module docstring). Proved from
the weighted energy identity, modulo the bounds of Lemma 3.2 and Lemma A.1. -/
theorem coercivity_l2 {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (hr : P.r ≤ 2) :
    ∃ C : ℝ, ∀ η ∈ Icc (-6) (etaBar P), ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s →
      ∀ W : R3 → St5, IsTestField W →
      RCLike.re (l2Inner η (LEs P χ R0 s W) W) ≤
        ∫ X, (3 * P.cv + P.cx / 2 * (η + 3) +
          C * (bracket X ^ (-P.r) + Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (-1 : ℝ))) *
              bracket X ^ η *
            wNormSq (W X) := by
  obtain ⟨C, -, hC⟩ := errFun_modBg_le P hχ hr
  refine ⟨C, fun η hη R0 s hR0 hs W hW => ?_⟩
  exact re_l2Inner_opE_le (coeffSmooth_modBg P hχ (by linarith) s) η hW (E := fun X =>
    C * (bracket X ^ (-P.r) + Rs R0 P.cx s ^ (-P.r + 1) * bracket X ^ (-1 : ℝ)))
    (continuous_const.mul ((continuous_bracket_rpow _).add
      (continuous_const.mul (continuous_bracket_rpow _)))) (hC η hη R0 s hR0 hs)

/-- **(4.17)**: for `η ∈ [−6, η̄)` there are `R_η, C̄_η` with
`Re ⟨L_{E,s}W, W⟩_{X^0_η} ≤ −(3/2)λ_η ‖W‖²_{X^0_η} + C̄_η ∫_{|X| ≤ R_η} |W|²`, uniformly in
`s ≥ 0`, `R₀ ≥ 1`. -/
theorem coercivity_l2_local {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (hr : P.r ≤ 2) :
    ∀ η ∈ Ico (-6) (etaBar P), ∃ Rη Cη : ℝ, 0 < Rη ∧ ∀ R0 s : ℝ, 1 ≤ R0 → 0 ≤ s →
      ∀ W : R3 → St5, IsTestField W →
      RCLike.re (l2Inner η (LEs P χ R0 s W) W) ≤
        -(3 / 2) * lamEta P η * RCLike.re (l2Inner η W W) +
          Cη * ∫ X in Metric.closedBall 0 Rη, ‖W X‖ ^ 2 := by
  obtain ⟨C, hC⟩ := coercivity_l2 P hχ hr
  intro η hη
  have hlam := lamEta_pos P hη.2
  set lam := lamEta P η
  set A := |C|
  set Rη := 4 * A / lam + 1
  have hRη : 0 < Rη := by positivity
  set B := √(1 + Rη ^ 2) ^ |η|
  refine ⟨Rη, 3 * A * B, hRη, fun R0 s hR0 hs W hW => ?_⟩
  have hR0' : (0 : ℝ) < R0 := by linarith
  have h1 := hC η ⟨hη.1, hη.2.le⟩ R0 s hR0 hs W hW
  set ρ := Rs R0 P.cx s ^ (-P.r + 1)
  have hρ1 : ρ ≤ 1 := by
    have hRs : 1 ≤ Rs R0 P.cx s := by
      unfold Rs
      exact one_le_mul_of_one_le_of_one_le hR0 (Real.one_le_exp (mul_nonneg (cx_pos P).le hs))
    exact Real.rpow_le_one_of_one_le_of_nonpos hRs (by linarith [P.one_lt_r])
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos (Rs_pos hR0' _ _) _).le
  have hcW := hW.1.continuous
  have hm : 3 * P.cv + P.cx / 2 * (η + 3) = -2 * lam := by
    simp only [lam, lamEta]; ring
  -- pointwise bound
  have hpt : ∀ X, (3 * P.cv + P.cx / 2 * (η + 3) +
      C * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * bracket X ^ η * wNormSq (W X) ≤
      -(3 / 2) * lam * (bracket X ^ η * wNormSq (W X)) +
        (Metric.closedBall (0 : R3) Rη).indicator (fun X => 3 * A * B * ‖W X‖ ^ 2) X := by
    intro X
    have hj1 := one_le_bracket X
    have hj0 : 0 < bracket X := by linarith
    have hp : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos hj0 _).le
    have hwN := wNormSq_nonneg (W X)
    have hG : bracket X ^ (-P.r) ≤ bracket X ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hj1 (by linarith [P.one_lt_r])
    have hI : bracket X ^ (-1 : ℝ) = 1 / bracket X := by rw [Real.rpow_neg_one]; ring
    have he : C * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ)) ≤ 2 * A / bracket X := by
      have h0 : 0 ≤ bracket X ^ (-P.r) := (Real.rpow_pos_of_pos hj0 _).le
      have h2 : bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ) ≤ 2 / bracket X := by
        rw [hI] at hG ⊢
        have : ρ * (1 / bracket X) ≤ 1 / bracket X :=
          mul_le_of_le_one_left (by positivity) hρ1
        have e2 : 2 / bracket X = 1 / bracket X + 1 / bracket X := by ring
        linarith
      calc C * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))
          ≤ A * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ A * (2 / bracket X) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
        _ = 2 * A / bracket X := by ring
    rw [hm]
    by_cases hX : X ∈ Metric.closedBall (0 : R3) Rη
    · rw [Set.indicator_of_mem hX]
      have hXn : ‖X‖ ≤ Rη := by simpa using hX
      have hjB : bracket X ^ η ≤ B := by
        refine (Real.rpow_le_rpow_of_exponent_le hj1 (le_abs_self η)).trans ?_
        refine Real.rpow_le_rpow hj0.le ?_ (abs_nonneg η)
        unfold bracket
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
      have hwW : wNormSq (W X) ≤ 3 / 2 * ‖W X‖ ^ 2 := by
        rw [wNormSq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
          (by unfold wt; split_ifs <;> norm_num) (sq_nonneg _)
      have h2A : 2 * A / bracket X ≤ 2 * A := div_le_self (by positivity) hj1
      have hB0 : 0 ≤ B := by positivity
      have key : (2 * A / bracket X) * (bracket X ^ η * wNormSq (W X)) ≤ 3 * A * B * ‖W X‖ ^ 2 := by
        calc (2 * A / bracket X) * (bracket X ^ η * wNormSq (W X))
            ≤ (2 * A) * (B * (3 / 2 * ‖W X‖ ^ 2)) := by
              gcongr
          _ = 3 * A * B * ‖W X‖ ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg hp hwN), mul_nonneg hp hwN]
    · rw [Set.indicator_of_notMem hX, add_zero]
      have hXn : Rη < ‖X‖ := by simpa using hX
      have hlt : 2 * A / bracket X ≤ lam / 2 := by
        rw [div_le_iff₀ (by linarith)]
        have : Rη ≤ bracket X := hXn.le.trans (norm_le_bracket X)
        have h4 : 4 * A ≤ lam * (Rη - 1) := by
          simp only [Rη]; field_simp; linarith
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (he.trans hlt) (mul_nonneg hp hwN),
        mul_nonneg hp hwN]
  -- integrate
  have hint1 : Integrable fun X => bracket X ^ η * wNormSq (W X) :=
    ((continuous_bracket_rpow η).mul (by unfold wNormSq; fun_prop)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hW.2 fun X h0 => by simp [h0, wNormSq])
  have hint2 : Integrable fun X => 3 * A * B * ‖W X‖ ^ 2 :=
    (continuous_const.mul (hcW.norm.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hW.2 fun X h0 => by simp [h0])
  have hint0 : Integrable fun X => (3 * P.cv + P.cx / 2 * (η + 3) +
      C * (bracket X ^ (-P.r) + ρ * bracket X ^ (-1 : ℝ))) * bracket X ^ η * wNormSq (W X) :=
    (((continuous_const.add (continuous_const.mul ((continuous_bracket_rpow _).add
      (continuous_const.mul (continuous_bracket_rpow _))))).mul (continuous_bracket_rpow η)).mul
      (by unfold wNormSq; fun_prop)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hW.2 fun X h0 => by simp [h0, wNormSq])
  have hre : RCLike.re (l2Inner η W W) = ∫ X, bracket X ^ η * wNormSq (W X) := by
    unfold l2Inner
    simp only [wInner_self, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    rfl
  refine h1.trans ((integral_mono hint0 ((hint1.const_mul _).add
    (hint2.indicator measurableSet_closedBall)) hpt).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hint1.const_mul _) (hint2.indicator measurableSet_closedBall),
    integral_const_mul, integral_indicator measurableSet_closedBall, hre,
    integral_const_mul]

/-! ### Auxiliary facts on the forms -/

/-- If `1 ≤ k`, then `xInner φ1 η ϖ (2 * k) V W` equals `topInner φ1 η (2 * k) V W + (ϖ : ℂ) *
l2Inner η V W`. -/
theorem xInner_two_mul (φ1 : R3 → ℝ) (η ϖ : ℝ) {k : ℕ} (hk : 1 ≤ k) (V W : R3 → St5) :
    xInner φ1 η ϖ (2 * k) V W = topInner φ1 η (2 * k) V W + (ϖ : ℂ) * l2Inner η V W := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  rw [hm]; rfl

/-- If `1 ≤ k`, then the real part of `xInner φ1 η ϖ (2 * k) V W` equals `RCLike.re (topInner φ1 η
(2 * k) V W) + ϖ * RCLike.re (l2Inner η V W)`. -/
theorem re_xInner_two_mul (φ1 : R3 → ℝ) (η ϖ : ℝ) {k : ℕ} (hk : 1 ≤ k) (V W : R3 → St5) :
    RCLike.re (xInner φ1 η ϖ (2 * k) V W) =
      RCLike.re (topInner φ1 η (2 * k) V W) + ϖ * RCLike.re (l2Inner η V W) := by
  rw [xInner_two_mul φ1 η ϖ hk, map_add, RCLike.re_to_complex, RCLike.re_to_complex,
    RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- The real part of `topInner φ1 η n W W` is nonnegative. -/
theorem re_topInner_self_nonneg (φ1 : R3 → ℝ) (η : ℝ) (n : ℕ) (W : R3 → St5) :
    0 ≤ RCLike.re (topInner φ1 η n W W) := by
  obtain ⟨T, hT, he⟩ := topInner_self φ1 η n W
  rw [he]; simpa using hT

/-- The real part of `l2Inner η W W` is the integral `∫ X, bracket X ^ η * wNormSq (W X)`. -/
theorem re_l2Inner_self (η : ℝ) (W : R3 → St5) :
    RCLike.re (l2Inner η W W) = ∫ X, bracket X ^ η * wNormSq (W X) := by
  rw [l2Inner_self]; simp

/-- `wNormSq v` is bounded above by `3 / 2 * ‖v‖ ^ 2`. -/
theorem wNormSq_le (v : St5) : wNormSq v ≤ 3 / 2 * ‖v‖ ^ 2 := by
  rw [wNormSq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
    (by unfold wt; split_ifs <;> norm_num) (sq_nonneg _)

/-- Assume `f` is continuous, `W` has compact support, and `∀ X, W X = 0 → f X = 0`. Then `f` is
integrable. -/
theorem integrable_of_test {f : R3 → ℝ} (hf : Continuous f) {W : R3 → St5}
    (hW : HasCompactSupport W) (h : ∀ X, W X = 0 → f X = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (hasCompactSupport_of_zero hW h)

/-- `∫ ⟨X⟩^{η−r}|W|² ≤ ‖W‖²_{X^0_η}`. -/
theorem integral_bracket_sub_le (η : ℝ) {W : R3 → St5} (hW : IsTestField W) :
    ∫ X, bracket X ^ (η - P.r) * ‖W X‖ ^ 2 ≤ RCLike.re (l2Inner η W W) := by
  rw [re_l2Inner_self]
  have hc := hW.1.continuous
  refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul (hc.norm.pow 2)) hW.2
    fun X h0 => by simp [h0]) (integrable_of_test ((continuous_bracket_rpow _).mul
      (LinearStability.continuous_wNormSq' hc)) hW.2 fun X h0 => by simp [h0, wNormSq]) fun X => ?_
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_bracket X)
    (by linarith [P.one_lt_r])) (norm_sq_le_wNormSq _) (sq_nonneg _)
    (Real.rpow_pos_of_pos (bracket_pos X) _).le

/-- `∫ X, bracket X ^ a * ‖W X‖ ^ 2` is nonnegative. -/
theorem integral_bracket_sub_nonneg (a : ℝ) (W : R3 → St5) :
    0 ≤ ∫ X, bracket X ^ a * ‖W X‖ ^ 2 :=
  integral_nonneg fun X => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (sq_nonneg _)

end LinearStability

end FluidEquations.CompressibleEuler.Implosion
