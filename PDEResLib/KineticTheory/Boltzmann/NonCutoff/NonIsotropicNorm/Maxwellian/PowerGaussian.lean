import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.PeetreInequality
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierPositiveBounded

/-!
# Gaussian convolution with a radial power

The upper bound in AMUXY JFA (2012), Lemma 2.5. The Gaussian can carry
any polynomial weight. The singular power only needs local integrability.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖z‖ ^ α` is bounded above by `2 ^ |α| * bracket z ^ α * (if ‖z‖ < 1 then ‖z‖ ^ α else 1)`. -/
private theorem norm_rpow_le_bracket_mul_local (α : ℝ) (z : E) :
    ‖z‖ ^ α ≤ 2 ^ |α| * bracket z ^ α *
      (if ‖z‖ < 1 then ‖z‖ ^ α else 1) := by
  have htwo : 1 ≤ (2 : ℝ) ^ |α| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  by_cases hz : ‖z‖ < 1
  · rw [ite_eq_left hz]
    apply le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _)
    rcases le_or_gt 0 α with ha | ha
    · exact one_le_mul_of_one_le_of_one_le htwo (Real.one_le_rpow (one_le_bracket z) ha)
    · have hle := Real.rpow_le_rpow_of_nonpos (bracket_pos z)
        (bracket_le_two_of_norm_le_one hz.le) ha.le
      calc
        1 = 2 ^ |α| * 2 ^ α := by
          rw [← Real.rpow_add (by norm_num), abs_of_neg ha, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  · rw [ite_eq_right hz, mul_one]
    rcases le_or_gt 0 α with ha | ha
    · exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_bracket z) ha).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (bracket_pos z).le α) htwo)
    · have hz₀ : 0 < ‖z‖ := zero_lt_one.trans_le (le_of_not_gt hz)
      have hh := Real.rpow_le_rpow_of_nonpos (bracket_pos z)
        (bracket_le_two_mul_norm (le_of_not_gt hz)) ha.le
      rw [Real.mul_rpow (by norm_num) hz₀.le] at hh
      calc
        ‖z‖ ^ α = 2 ^ |α| * (2 ^ α * ‖z‖ ^ α) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), abs_of_neg ha,
            neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `bracket z ^ p` is bounded above by `2 ^ |p / 2| * bracket u ^ p * bracket (z + u) ^ |p|`. -/
private theorem bracket_rpow_shift_le (p : ℝ) (z u : E) :
    bracket z ^ p ≤ 2 ^ |p / 2| * bracket u ^ p * bracket (z + u) ^ |p| := by
  have hp := Peetre.peetre z (-u) (p / 2)
  rw [norm_neg, sub_neg_eq_add] at hp
  have h₁ (v : E) (a : ℝ) : (1 + ‖v‖ ^ 2) ^ (a / 2) = bracket v ^ a := by
    rw [← rpow_bracket_two_mul]
    congr 1
    ring
  have ha : |p / 2| = |p| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hs : (1 + ‖z + u‖ ^ 2) ^ |p / 2| = bracket (z + u) ^ |p| := by
    rw [ha, h₁]
  rw [h₁ z, show -(p / 2) = -p / 2 by ring, h₁ u, hs] at hp
  rw [Real.rpow_neg (bracket_pos u).le, ← div_eq_mul_inv, div_le_iff₀ (bracket_rpow_pos _ _)] at hp
  exact hp.trans_eq (by ring)

/-- A singular power times a polynomial weight convolved with a weighted
Gaussian is bounded above by the corresponding Japanese-bracket power. -/
theorem exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (α β δ : ℝ) (hα : -(Module.finrank ℝ E : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E,
      (∫⁻ z : E, ENNReal.ofReal
        (‖z‖ ^ α * bracket z ^ β * bracket (z + u) ^ δ *
          Real.exp (-(ρ * ‖z + u‖ ^ 2)))) ≤
        C * ENNReal.ofReal (bracket u ^ (α + β)) := by
  let p := α + β
  let M : ℝ := 2 ^ |α| * 2 ^ |p / 2|
  let W (v : E) := Real.exp (-(ρ / 2 * ‖v‖ ^ 2))
  let k (z : E) : ℝ≥0∞ := (ball (0 : E) 1).indicator (fun v ↦ ENNReal.ofReal (‖v‖ ^ α)) z
  let A : ℝ≥0∞ := ∫⁻ z : E, k z
  let B : ℝ≥0∞ := ∫⁻ v : E, ENNReal.ofReal (W v)
  have hA : A ≠ ⊤ := by
    dsimp only [A, k]
    rw [lintegral_indicator measurableSet_ball]
    apply ne_top_of_le_ne_top (lintegral_ball_norm_rpow_lt_top (volume : Measure E) hα).ne
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (‖z‖ ^ α) ≤ ‖z‖ₑ ^ α
    by_cases hz : ‖z‖ = 0
    · have hh : ‖z‖ₑ = 0 := by rw [← ofReal_norm, hz, ENNReal.ofReal_zero]
      rw [hh, hz]
      by_cases hα₀ : α = 0
      · simp [hα₀]
      · simp [Real.zero_rpow hα₀]
    · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
  have hB : B ≠ ⊤ := by
    have hρ' : 0 < ρ / 2 := by linarith
    have hi : Integrable W := by
      have h := (FourierPositiveBounded.integrable_gaussianFn (V := E) hρ').norm
      simpa only [FourierPositiveBounded.norm_gaussianFn, W, neg_mul] using h
    have h := (hasFiniteIntegral_iff_eNorm.mp hi.2).ne
    simpa only [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _), W, B] using h
  obtain ⟨D, hD, hdecay⟩ := bracket_pow_mul_exp_le (E := E) (2 * ⌈|(|p| + δ)|⌉₊) hρ
  have hW (v : E) : 0 ≤ W v := Real.exp_nonneg _
  have hW₁ (v : E) : W v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hdecay' (v : E) : bracket v ^ (|p| + δ) * Real.exp (-(ρ * ‖v‖ ^ 2)) ≤ D * W v :=
    (mul_le_mul_of_nonneg_right (bracket_rpow_le_pow v (|p| + δ)) (Real.exp_nonneg _)).trans
      (hdecay v)
  have hk : Measurable k := (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
    measurableSet_ball
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨ENNReal.ofReal (M * D) * (A + B),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩), fun u ↦ ?_⟩
  have hpt (z : E) : ENNReal.ofReal (‖z‖ ^ α * bracket z ^ β * bracket (z + u) ^ δ *
      Real.exp (-(ρ * ‖z + u‖ ^ 2))) ≤
        (ENNReal.ofReal (M * D) * ENNReal.ofReal (bracket u ^ p)) *
          (k z + ENNReal.ofReal (W (z + u))) := by
    have he : ‖z‖ ^ α * bracket z ^ β * bracket (z + u) ^ δ *
        Real.exp (-(ρ * ‖z + u‖ ^ 2)) ≤
          (M * D * bracket u ^ p) *
            ((if ‖z‖ < 1 then ‖z‖ ^ α else 1) * W (z + u)) := by
      let L := if ‖z‖ < 1 then ‖z‖ ^ α else 1
      have hL : 0 ≤ L := by dsimp only [L]; split_ifs <;> positivity
      calc
        _ ≤ (2 ^ |α| * bracket z ^ α * L) * bracket z ^ β *
            bracket (z + u) ^ δ * Real.exp (-(ρ * ‖z + u‖ ^ 2)) := by
          gcongr <;> first
            | exact norm_rpow_le_bracket_mul_local α z
            | exact Real.rpow_nonneg (bracket_pos _).le _
        _ = 2 ^ |α| * L * bracket z ^ p *
            (bracket (z + u) ^ δ * Real.exp (-(ρ * ‖z + u‖ ^ 2))) := by
          dsimp only [p]
          rw [Real.rpow_add (bracket_pos z)]
          ring
        _ ≤ 2 ^ |α| * L * (2 ^ |p / 2| * bracket u ^ p * bracket (z + u) ^ |p|) *
            (bracket (z + u) ^ δ * Real.exp (-(ρ * ‖z + u‖ ^ 2))) := by
          gcongr <;> first
            | exact bracket_rpow_shift_le p z u
            | exact mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (Real.exp_nonneg _)
        _ = (M * bracket u ^ p * L) *
            (bracket (z + u) ^ (|p| + δ) * Real.exp (-(ρ * ‖z + u‖ ^ 2))) := by
          rw [Real.rpow_add (bracket_pos (z + u))]
          dsimp only [M]
          ring
        _ ≤ (M * bracket u ^ p * L) * (D * W (z + u)) :=
          mul_le_mul_of_nonneg_left (hdecay' _)
            (mul_nonneg (mul_nonneg hM (bracket_rpow_pos _ _).le) hL)
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal he).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM hD) (bracket_rpow_pos _ _).le),
      ENNReal.ofReal_mul (mul_nonneg hM hD)]
    apply mul_le_mul_right
    by_cases hz : ‖z‖ < 1
    · rw [ite_eq_left hz]
      have hkz : k z = ENNReal.ofReal (‖z‖ ^ α) := by
        simp [k, hz]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hW₁ _))).trans
        (hkz ▸ le_self_add)
    · simp only [ite_eq_right hz, one_mul]
      exact le_add_self
  have hWm : Measurable fun z : E ↦ ENNReal.ofReal (W (z + u)) := by unfold W; fun_prop
  have htrans : (∫⁻ z : E, ENNReal.ofReal (W (z + u))) = B := by
    have hm : Measurable fun v : E ↦ ENNReal.ofReal (W v) := by unfold W; fun_prop
    exact (measurePreserving_add_right (volume : Measure E) u).lintegral_comp hm
  refine (lintegral_mono hpt).trans_eq ?_
  have hsum : Measurable fun z : E ↦ k z + ENNReal.ofReal (W (z + u)) := hk.add hWm
  rw [lintegral_const_mul _ hsum, lintegral_add_left hk, htrans]
  change _ = ENNReal.ofReal (M * D) * (A + B) * ENNReal.ofReal (bracket u ^ p)
  dsimp only [A]
  ac_rfl

/-- Lower bound for Gaussian convolution with a power and a bracket weight
(AMUXY JFA 2012, Lemma 2.5). The lower bound holds for every exponent
because the integration can be restricted away from the singularity. -/
theorem exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_ge [Nontrivial E]
    (α β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ u : E,
      C * ENNReal.ofReal (bracket u ^ (α + β)) ≤
        ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ α * bracket z ^ β *
          Real.exp (-(ρ * ‖z + u‖ ^ 2))) := by
  obtain ⟨e, he⟩ := exists_norm_eq E (show 0 ≤ (2 : ℝ) by positivity)
  let V := min (volume (ball e 1)) (volume (ball (-e) 1))
  have hV : 0 < V :=
    lt_min (measure_ball_pos volume e one_pos) (measure_ball_pos volume (-e) one_pos)
  have hVtop : V ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (min_le_left _ _)
  let p := α + β
  let D : ℝ := 2 ^ |α| * (2 ^ |p / 2| * 4 ^ |p|)
  have hD : 0 < D := by dsimp [D]; positivity
  let B : ℝ := Real.exp (-(ρ * 3 ^ 2)) / D
  have hB : 0 < B := div_pos (Real.exp_pos _) hD
  refine ⟨ENNReal.ofReal B * V, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hB).ne' hV.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVtop, fun u ↦ ?_⟩
  obtain ⟨a, ha, hau, hva⟩ : ∃ a : E, ‖a‖ = 2 ∧ 2 ≤ ‖a - u‖ ∧ V ≤ volume (ball a 1) := by
    by_cases h : 2 ≤ ‖e - u‖
    · exact ⟨e, he, h, min_le_left _ _⟩
    · have ht := norm_sub_le (e - u) (-e - u)
      rw [show (e - u) - (-e - u) = (2 : ℝ) • e by module, norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), he] at ht
      exact ⟨-e, by simpa using he, by linarith [lt_of_not_ge h], min_le_right _ _⟩
  let F (w : E) := ENNReal.ofReal
    (‖w - u‖ ^ α * bracket (w - u) ^ β * Real.exp (-(ρ * ‖w‖ ^ 2)))
  have hFm : Measurable F :=
    (((by fun_prop : Measurable fun w : E ↦ ‖w - u‖ ^ α).mul
      ((continuous_bracket_rpow β).measurable.comp (by fun_prop))).mul
      (by fun_prop)).ennreal_ofReal
  have htrans : (∫⁻ z : E, F (z + u)) = ∫⁻ w : E, F w :=
    (measurePreserving_add_right (volume : Measure E) u).lintegral_comp hFm
  have hpoint (w : E) (hw : w ∈ ball a 1) :
      ENNReal.ofReal B * ENNReal.ofReal (bracket u ^ p) ≤ F w := by
    have hd : ‖w - a‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hw
    have hw₃ : ‖w‖ ≤ 3 := by
      have ht := norm_add_le (w - a) a
      rw [sub_add_cancel] at ht
      linarith
    let z := w - u
    have hz : 1 ≤ ‖z‖ := by
      have ht := norm_add_le (a - w) (w - u)
      rw [sub_add_sub_cancel, norm_sub_rev a w] at ht
      dsimp [z]
      linarith
    have hα : bracket z ^ α ≤ 2 ^ |α| * ‖z‖ ^ α := by
      rcases le_or_gt 0 α with h | h
      · rw [abs_of_nonneg h, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
        exact Real.rpow_le_rpow (bracket_pos _).le (bracket_le_two_mul_norm hz) h
      · exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hz) (norm_le_bracket z) h.le).trans
          (le_mul_of_one_le_left (by positivity)
            (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
    have hsum : z + u = w := sub_add_cancel _ _
    have hbr : bracket w ^ |p| ≤ (4 : ℝ) ^ |p| :=
      Real.rpow_le_rpow (bracket_pos _).le
        ((bracket_le_one_add w).trans (by linarith)) (abs_nonneg _)
    have hweight : bracket u ^ p ≤ D * (‖z‖ ^ α * bracket z ^ β) := by
      calc
        _ ≤ 2 ^ |p / 2| * bracket z ^ p * bracket w ^ |p| := by
          simpa only [add_comm u z, hsum] using bracket_rpow_shift_le p u z
        _ = 2 ^ |p / 2| * (bracket z ^ α * bracket z ^ β) * bracket w ^ |p| := by
          dsimp only [p]
          rw [Real.rpow_add (bracket_pos z)]
        _ ≤ 2 ^ |p / 2| * ((2 ^ |α| * ‖z‖ ^ α) * bracket z ^ β) * 4 ^ |p| := by
          have := bracket_rpow_nonneg w |p|
          have := bracket_rpow_nonneg z β
          gcongr
        _ = _ := by dsimp only [D]; ring
    rw [← ENNReal.ofReal_mul hB.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      B * bracket u ^ p ≤ B * (D * (‖z‖ ^ α * bracket z ^ β)) :=
        mul_le_mul_of_nonneg_left hweight hB.le
      _ = ‖z‖ ^ α * bracket z ^ β * Real.exp (-(ρ * 3 ^ 2)) := by
        dsimp only [B]
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (bracket_rpow_nonneg _ _))
        exact Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw₃ _) hρ))
  calc
    _ ≤ (ENNReal.ofReal B * ENNReal.ofReal (bracket u ^ p)) * volume (ball a 1) := by
      simpa only [mul_right_comm] using
        mul_le_mul_right hva (ENNReal.ofReal B * ENNReal.ofReal (bracket u ^ p))
    _ = ∫⁻ _ in ball a 1, ENNReal.ofReal B * ENNReal.ofReal (bracket u ^ p) := by
      rw [setLIntegral_const]
    _ ≤ ∫⁻ w in ball a 1, F w := setLIntegral_mono' measurableSet_ball hpoint
    _ ≤ ∫⁻ w : E, F w := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [← htrans]
      simp only [F, add_sub_cancel_right]

/-- Gaussian averages with different distributions of weight between the
radial power and the bracket are comparable when their total exponents agree.
This is the Gaussian integral comparison in AMUXY JFA 2012, Proposition 2.10. -/
theorem exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_comparable [Nontrivial E]
    {α β α' β' : ℝ} (hα : -(Module.finrank ℝ E : ℝ) < α)
    (hα' : -(Module.finrank ℝ E : ℝ) < α') (hsum : α + β = α' + β')
    {ρ : ℝ} (hρ : 0 < ρ) :
    let I (a b : ℝ) (u : E) := ∫⁻ z : E, ENNReal.ofReal
      (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖z + u‖ ^ 2)))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E,
      I α β u ≤ C * I α' β' u ∧ I α' β' u ≤ C * I α β u := by
  let I (a b : ℝ) (u : E) := ∫⁻ z : E, ENNReal.ofReal
    (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖z + u‖ ^ 2)))
  obtain ⟨A, hA, hAt, hL⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_ge (E := E) α β hρ.le
  obtain ⟨A', hA', hAt', hL'⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_ge (E := E) α' β' hρ.le
  obtain ⟨B, hBt, hU⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := E) α β 0 hα hρ
  obtain ⟨B', hBt', hU'⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := E) α' β' 0 hα' hρ
  simp only [Real.rpow_zero, mul_one, ← hsum] at hU' hU hL'
  let C := max (B * A'⁻¹) (B' * A⁻¹)
  have hinv {a : ℝ≥0∞} (ha : 0 < a) (hat : a ≠ ⊤) :
      a⁻¹ * a = 1 := ENNReal.inv_mul_cancel ha.ne' hat
  refine ⟨C, max_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hBt
    (ENNReal.inv_ne_top.mpr hA'.ne'))) (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top hBt' (ENNReal.inv_ne_top.mpr hA.ne'))) |>.ne, fun u ↦ ?_⟩
  let W := ENNReal.ofReal (bracket u ^ (α + β))
  have hcompare {a b F G : ℝ≥0∞} (ha : 0 < a) (hat : a ≠ ⊤)
      (hf : F ≤ b * W) (hg : a * W ≤ G) (hc : b * a⁻¹ ≤ C) :
      F ≤ C * G := by
    calc
      F ≤ b * W := hf
      _ = (b * a⁻¹) * (a * W) := by
        rw [mul_assoc b, ← mul_assoc a⁻¹, hinv ha hat, one_mul]
      _ ≤ C * G := mul_le_mul' hc hg
  exact ⟨hcompare hA' hAt' (hU u) (hL' u) (le_max_left _ _),
    hcompare hA hAt (hU' u) (hL u) (le_max_right _ _)⟩

/-- Under an isometry of a subspace, the transverse part of the Gaussian
shift factors out of the radial power integral. -/
private theorem lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (L : Submodule ℝ E) (e : L ≃ₗᵢ[ℝ] F)
    (a b ρ : ℝ) (u : L) (w : Lᗮ) :
    (∫⁻ z : L, ENNReal.ofReal (‖z‖ ^ a * bracket z ^ b *
      Real.exp (-(ρ * ‖(↑z : E) + ↑u + ↑w‖ ^ 2)))) =
      (∫⁻ z : F, ENNReal.ofReal (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖z + e u‖ ^ 2)))) *
      ENNReal.ofReal (Real.exp (-(ρ * ‖(↑w : E)‖ ^ 2))) := by
  let A (a b : ℝ) (z : F) := ENNReal.ofReal
    (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖z + e u‖ ^ 2)))
  let I (a b : ℝ) := ∫⁻ z : L, ENNReal.ofReal
    (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖(↑z : E) + ↑u + ↑w‖ ^ 2)))
  let J (a b : ℝ) := ∫⁻ z : L, ENNReal.ofReal
    (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖z + u‖ ^ 2)))
  have hJ (a b : ℝ) : J a b = ∫⁻ z : F, A a b z := by
    have hA : Measurable (A a b) :=
      (((by fun_prop : Measurable fun z : F ↦ ‖z‖ ^ a).mul
        (continuous_bracket_rpow b).measurable).mul (by fun_prop)).ennreal_ofReal
    rw [← e.measurePreserving.lintegral_comp hA]
    apply lintegral_congr
    intro z
    simp only [A, ← map_add e, e.norm_map, bracket]
  let M := ENNReal.ofReal (Real.exp (-(ρ * ‖(↑w : E)‖ ^ 2)))
  have hI (a b : ℝ) : I a b = J a b * M := by
    have hF : Measurable (fun z : L ↦ ENNReal.ofReal
        (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖z + u‖ ^ 2)))) :=
      (((by fun_prop : Measurable fun z : L ↦ ‖z‖ ^ a).mul
        (continuous_bracket_rpow b).measurable).mul (by fun_prop)).ennreal_ofReal
    rw [← lintegral_mul_const M hF]
    apply lintegral_congr
    intro z
    have ho : inner ℝ ((↑z : E) + ↑u) (↑w : E) = 0 :=
      (L.mem_orthogonal _).mp w.property _ (L.add_mem z.property u.property)
    have hsq : ‖(↑z : E) + ↑u + ↑w‖ ^ 2 = ‖z + u‖ ^ 2 + ‖(↑w : E)‖ ^ 2 :=
      by simpa only [pow_two, ← Submodule.coe_add, Submodule.norm_coe] using
        norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    dsimp only [M]
    rw [hsq, mul_add, neg_add, Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (bracket_rpow_nonneg _ _)) (Real.exp_nonneg _)
  exact (hI a b).trans (congrArg (· * M) (hJ a b))

/-- In a Gaussian average over a subspace, the orthogonal part of the shift
factors out. Hence the weight comparison is uniform even in this part of
the shift. This gives the plane comparison in AMUXY JFA 2012, Proposition 2.10. -/
theorem exists_lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_comparable
    {m : ℕ} (hm : 0 < m) {α β α' β' : ℝ}
    (hα : -(m : ℝ) < α) (hα' : -(m : ℝ) < α') (hsum : α + β = α' + β')
    {ρ : ℝ} (hρ : 0 < ρ) :
    let I (L : Submodule ℝ E) (a b : ℝ) (u : L) (w : Lᗮ) := ∫⁻ z : L, ENNReal.ofReal
      (‖z‖ ^ a * bracket z ^ b * Real.exp (-(ρ * ‖(↑z : E) + ↑u + ↑w‖ ^ 2)))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ L : Submodule ℝ E, Module.finrank ℝ L = m →
      ∀ (u : L) (w : Lᗮ), I L α β u w ≤ C * I L α' β' u w ∧
        I L α' β' u w ≤ C * I L α β u w := by
  let F := EuclideanSpace ℝ (Fin m)
  have hf : Module.finrank ℝ F = m := finrank_euclideanSpace_fin
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [hf])
  obtain ⟨C, hC, hc⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_comparable
    (E := F) (by simpa only [hf] using hα) (by simpa only [hf] using hα') hsum hρ
  refine ⟨C, hC, fun L hL u w ↦ ?_⟩
  let e : L ≃ₗᵢ[ℝ] F := ((stdOrthonormalBasis ℝ L).reindex (finCongr hL)).repr
  dsimp only
  rw [lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_eq L e,
    lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_eq L e, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_left (hc (e u)).1 _, mul_le_mul_left (hc (e u)).2 _⟩

/-- A Gaussian average of radial weights over a subspace is comparable to
the bracket of the projected shift times the orthogonal Gaussian factor. -/
theorem exists_lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_bounds
    {m : ℕ} (hm : 0 < m) {α β : ℝ} (hα : -(m : ℝ) < α)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let I (L : Submodule ℝ E) (u : L) (w : Lᗮ) := ∫⁻ z : L, ENNReal.ofReal
      (‖z‖ ^ α * bracket z ^ β * Real.exp (-(ρ * ‖(↑z : E) + ↑u + ↑w‖ ^ 2)))
    let W (L : Submodule ℝ E) (u : L) (w : Lᗮ) :=
      ENNReal.ofReal (bracket u ^ (α + β)) * ENNReal.ofReal (Real.exp (-(ρ * ‖(↑w : E)‖ ^ 2)))
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧
      ∀ (L : Submodule ℝ E), Module.finrank ℝ L = m →
        ∀ (u : L) (w : Lᗮ), A * W L u w ≤ I L u w ∧ I L u w ≤ B * W L u w := by
  intro I W
  let F := EuclideanSpace ℝ (Fin m)
  have hf : Module.finrank ℝ F = m := finrank_euclideanSpace_fin
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [hf])
  obtain ⟨A, hA, hAt, ha⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_ge (E := F) α β hρ.le
  obtain ⟨B, hB, hb⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := F) α β 0 (by simpa only [hf] using hα) hρ
  refine ⟨A, B, hA, hAt, hB, fun L hL u w ↦ ?_⟩
  let e : L ≃ₗᵢ[ℝ] F := ((stdOrthonormalBasis ℝ L).reindex (finCongr hL)).repr
  dsimp only [I, W]
  rw [lintegral_submodule_norm_rpow_mul_bracket_mul_gaussian_eq L e, ← mul_assoc, ← mul_assoc]
  have H₁ := ha (e u)
  have H₂ := hb (e u)
  have hU : bracket (e u) = bracket u := by simp only [bracket, e.norm_map]
  rw [hU] at H₁
  simp only [hU, Real.rpow_zero, mul_one] at H₂
  exact ⟨mul_le_mul_left H₁ _, mul_le_mul_left H₂ _⟩

end PDEResLib
