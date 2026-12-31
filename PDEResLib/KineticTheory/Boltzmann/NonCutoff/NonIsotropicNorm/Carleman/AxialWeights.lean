import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals

/-!
# Averaging longitudinal and transverse weights

A longitudinal weight with integrable decay gains one power on averaging.
A transverse weight with negative exponent is controlled at the endpoints
by an integrable power. This is the scalar angular bound used in the
discarded-region estimates of AMUXY JFA (2012), Proposition 2.10.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace PDEResLib

/-- If `x ∈ Ioo (0 : ℝ) 1`, then `1 + R ^ 2 * (1 - x ^ 2)` is positive. -/
private theorem axial_le_sq (R x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 1 + R ^ 2 * (1 - x ^ 2) := by
  have h := pow_le_pow_left₀ hx.1.le hx.2.le 2
  exact lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith)))

/-- Bound of the integral over `(0, 1)` by `bracket R ^ (p - 1)` (step in the proof of
`exists_lintegral_axial_bracket_weights_le`). -/
private theorem exists_lintegral_axial_bracket_weights_le_step {p q : ℝ} (hq : 1 < q) {B : ℝ → ℝ≥0∞}
    (hB_def : B = fun r ↦ ENNReal.ofReal (bracket r ^ (-q))) (hB : Measurable B) {M : ℝ≥0∞}
    (hM_def : M = ∫⁻ r : ℝ, B r) {a : ℝ} (ha_def : a = min p 0 / 2) {N : ℝ≥0∞}
    (hN_def : N = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ a)) {C₁ : ℝ≥0∞}
    (hC₁_def : C₁ = ENNReal.ofReal ((2 : ℝ) ^ (|p| + 1))) {C₂ : ℝ≥0∞}
    (hC₂_def : C₂ = ENNReal.ofReal ((2 : ℝ) ^ q)) {C₃ : ℝ≥0∞}
    (hC₃_def : C₃ = ENNReal.ofReal ((2 : ℝ) ^ (|p| + |p - 1|))) {R : ℝ} (hR : 0 ≤ R) {S : Set ℝ}
    (hS_def : S = Ioo (0 : ℝ) 1) {U : ℝ} (hU_def : U = bracket R) (hU : 0 < U) (hU₁ : 1 ≤ U)
    {T : ℝ → ℝ≥0∞}
    (hT_def : T = fun x ↦ ENNReal.ofReal ((1 + R ^ 2 * (1 - x ^ 2)) ^ (p / 2) * bracket (R * x) ^
    (-q))) (hT : ∀ x ∈ S,
    let V := √(1 + R ^ 2 * (1 - x ^ 2));
    T x = ENNReal.ofReal (V ^ p * bracket (R * x) ^ (-q))) (hW : ∀ x ∈ S,
    let V := √(1 + R ^ 2 * (1 - x ^ 2));
    1 ≤ V ∧ V ≤ U ∧ U * √(1 - x) ≤ V) (hR₁ : 1 ≤ R) : ∫⁻ x in Ioo 0 1, ENNReal.ofReal ((1 + R ^ 2 *
    (1 - x ^ 2)) ^ (p / 2) * bracket (R * x) ^ (-q)) ≤ (C₁ * M + C₂ * N + C₃) * ENNReal.ofReal
    (bracket R ^ (p - 1)) := by
  subst hT_def hU_def hS_def hC₃_def hC₂_def hC₁_def hN_def ha_def hM_def hB_def
  set B : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (bracket r ^ (-q)) with hB_def
  set M : ℝ≥0∞ := ∫⁻ r : ℝ, B r with hM_def
  set a : ℝ := min p 0 / 2 with ha_def
  set N : ℝ≥0∞ := ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ a) with hN_def
  set C₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (|p| + 1)) with hC₁_def
  set C₂ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ q) with hC₂_def
  set C₃ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (|p| + |p - 1|)) with hC₃_def
  set S : Set ℝ := Ioo (0 : ℝ) 1 with hS_def
  set U : ℝ := bracket R with hU_def
  set T : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((1 + R ^ 2 * (1 - x ^ 2)) ^ (p / 2) * bracket (R * x) ^
      (-q)) with hT_def
  let L (x : ℝ) := ENNReal.ofReal ((2 : ℝ) ^ |p| * U ^ p) * B (R * x)
  let E (x : ℝ) := ENNReal.ofReal ((2 : ℝ) ^ q * U ^ (p - q)) *
    ENNReal.ofReal ((1 - x) ^ a)
  have hL : Measurable L :=
    measurable_const.mul (hB.comp (by fun_prop : Measurable fun x : ℝ ↦ R * x))
  have hdom (x : ℝ) (hx : x ∈ S) : T x ≤ L x + E x := by
    let V := Real.sqrt (1 + R ^ 2 * (1 - x ^ 2))
    obtain ⟨hV₁, hVU, hUV⟩ := hW x hx
    have hV : 0 < V := zero_lt_one.trans_le hV₁
    have hT' : T x = ENNReal.ofReal (V ^ p * bracket (R * x) ^ (-q)) := hT x hx
    rw [hT']
    by_cases hx' : x ≤ 1 / 2
    · have hl : U ≤ 2 * V := by
        have hs : 1 / 2 ≤ Real.sqrt (1 - x) := by
          rw [← sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ) / 2) (Real.sqrt_nonneg _),
            Real.sq_sqrt (by linarith)]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hs hU.le]
      have hVp : V ^ p ≤ 2 ^ |p| * U ^ p := by
        rcases le_or_gt 0 p with h | h
        · exact (Real.rpow_le_rpow hV.le hVU h).trans
            (le_mul_of_one_le_left (by positivity)
              (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
        · have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < U / 2)
            (by linarith : U / 2 ≤ V) h.le
          rw [Real.div_rpow hU.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
            ← abs_of_neg h, mul_comm] at hh
          exact hh
      refine le_trans ?_ le_self_add
      dsimp [L, B]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hVp (bracket_rpow_nonneg _ _))
    · have hs : U ≤ 2 * bracket (R * x) := by
        have hx'' : R ≤ 2 * (R * x) := by
          nlinarith [mul_nonneg hR (show 0 ≤ x - 1 / 2 by linarith)]
        dsimp only [U]
        rw [← sq_le_sq₀ (bracket_pos _).le (mul_nonneg (by norm_num) (bracket_pos _).le),
          mul_pow, bracket_sq, bracket_sq,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith [pow_le_pow_left₀ hR hx'' 2]
      have hlong := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < U / 2)
        (show U / 2 ≤ bracket (R * x) by linarith) (show -q ≤ 0 by linarith)
      rw [Real.div_rpow hU.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_neg] at hlong
      have htrans : V ^ p ≤ U ^ p * (1 - x) ^ a := by
        rcases le_or_gt 0 p with h | h
        · simpa only [a, min_eq_right h, zero_div, Real.rpow_zero, mul_one] using
            Real.rpow_le_rpow hV.le hVU h
        · have hp' := Real.rpow_le_rpow_of_nonpos
              (mul_pos hU (Real.sqrt_pos.2 (by linarith [hx.2]))) hUV h.le
          have hh : Real.sqrt (1 - x) ^ p = (1 - x) ^ (p / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_nonneg.mpr hx.2.le)]
            congr 1
            ring
          rw [Real.mul_rpow hU.le (Real.sqrt_nonneg _), hh] at hp'
          simpa only [a, min_eq_left h.le] using hp'
      refine le_trans ?_ le_add_self
      dsimp [E]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (U ^ p * (1 - x) ^ a) * (U ^ (-q) * 2 ^ q) :=
          mul_le_mul htrans hlong (bracket_rpow_nonneg _ _)
            (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg (by linarith [hx.2]) _))
        _ = _ := by rw [show p - q = p + (-q) by ring, Real.rpow_add hU]; ring
  have hscale : (∫⁻ x : ℝ, B (R * x)) = ENNReal.ofReal (R⁻¹) * M := by
    have hmeas : Measurable (fun x : ℝ ↦ R * x) := by fun_prop
    have hr : 0 < R := zero_lt_one.trans_le hR₁
    rw [← lintegral_map hB hmeas, Real.map_volume_mul_left hr.ne', lintegral_smul_measure]
    simp [M, abs_of_pos hr]
  have hC₁ : (∫⁻ x in S, L x) ≤ C₁ * M * ENNReal.ofReal (U ^ (p - 1)) := by
    have hh : U ≤ 2 * R := by
      have hn : 1 ≤ ‖R‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg hR] using hR₁
      simpa [Real.norm_eq_abs, abs_of_nonneg hR] using bracket_le_two_mul_norm hn
    have hh' : R⁻¹ ≤ 2 * U⁻¹ := by
      rw [inv_eq_one_div, div_le_iff₀ (zero_lt_one.trans_le hR₁)]
      calc
        1 = U⁻¹ * U := (inv_mul_cancel₀ hU.ne').symm
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hU.le)]
    dsimp only [L]
    have hB' : Measurable fun x : ℝ ↦ B (R * x) := hB.comp (by fun_prop)
    rw [lintegral_const_mul _ hB']
    calc
      _ ≤ ENNReal.ofReal (2 ^ |p| * U ^ p) * (∫⁻ x : ℝ, B (R * x)) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ ≤ ENNReal.ofReal (2 ^ |p| * U ^ p) * (ENNReal.ofReal (2 * U⁻¹) * M) := by
        rw [hscale]
        gcongr
      _ = (ENNReal.ofReal (2 ^ |p| * U ^ p) * ENNReal.ofReal (2 * U⁻¹)) * M := by
        rw [mul_assoc]
      _ = (C₁ * ENNReal.ofReal (U ^ (p - 1))) * M := by
        congr 1
        dsimp only [C₁]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply congrArg ENNReal.ofReal
        rw [show p - 1 = p + (-1) by ring, Real.rpow_add hU, Real.rpow_neg_one,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
      _ = _ := by ac_rfl
  have hC₂ : (∫⁻ x in S, E x) ≤ C₂ * N * ENNReal.ofReal (U ^ (p - 1)) := by
    dsimp only [E, C₂]
    have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 - x) ^ a) := by fun_prop
    rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul (by positivity), mul_right_comm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hU₁ (by linarith))) _
  calc
    _ ≤ ∫⁻ x in S, L x + E x := setLIntegral_mono' measurableSet_Ioo hdom
    _ = _ + _ := lintegral_add_left hL E
    _ ≤ (C₁ * M + C₂ * N) * ENNReal.ofReal (U ^ (p - 1)) := by
      rw [add_mul]
      exact add_le_add hC₁ hC₂
    _ ≤ _ := mul_le_mul_left le_self_add _

/-- On a half interval of axial directions, an integrable longitudinal
weight gains one power while the transverse weight retains its exponent.
The endpoint condition on the transverse exponent is (p > -2). -/
theorem exists_lintegral_axial_bracket_weights_le {p q : ℝ} (hp : -2 < p) (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 0 ≤ R →
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal
        ((1 + R ^ 2 * (1 - x ^ 2)) ^ (p / 2) * bracket (R * x) ^ (-q))) ≤
        C * ENNReal.ofReal (bracket R ^ (p - 1)) := by
  let B (r : ℝ) := ENNReal.ofReal (bracket r ^ (-q))
  have hB : Measurable B := (continuous_bracket_rpow _).measurable.ennreal_ofReal
  let M := ∫⁻ r : ℝ, B r
  have hM : M ≠ ⊤ := by
    have hi : Integrable (fun r : ℝ ↦ bracket r ^ (-q)) := by
      simp_rw [bracket_rpow_eq]
      exact integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (by simpa using hq)
    simpa only [M, B, ofReal_norm,
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _)] using hi.lintegral_lt_top.ne
  let a := min p 0 / 2
  have ha : -1 < a := by dsimp [a]; rcases min_cases p 0 with h | h <;> rw [h.1] <;> linarith
  let N := ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ a)
  have hN : N ≠ ⊤ := by
    have himage : (fun x : ℝ ↦ 1 - x) '' Ioo 0 1 = Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · intro hx
        exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩
    have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1)
      (f := fun x : ℝ ↦ 1 - x) (f' := fun _ ↦ -1) measurableSet_Ioo
      (fun x _ ↦ ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt)
      (fun x _ y _ h ↦ by linarith) (fun x ↦ ENNReal.ofReal (x ^ a))
    simp only [himage, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hj
    simpa only [N, ← hj, lintegral_Ioo_rpow ha one_pos] using ENNReal.ofReal_ne_top
  let C₁ := ENNReal.ofReal ((2 : ℝ) ^ (|p| + 1))
  let C₂ := ENNReal.ofReal ((2 : ℝ) ^ q)
  let C₃ := ENNReal.ofReal ((2 : ℝ) ^ (|p| + |p - 1|))
  refine ⟨C₁ * M + C₂ * N + C₃,
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN⟩, ENNReal.ofReal_ne_top⟩,
    fun R hR ↦ ?_⟩
  let S := Ioo (0 : ℝ) 1
  let U := bracket R
  have hU : 0 < U := bracket_pos _
  have hU₁ : 1 ≤ U := one_le_bracket _
  let T (x : ℝ) := ENNReal.ofReal
    ((1 + R ^ 2 * (1 - x ^ 2)) ^ (p / 2) * bracket (R * x) ^ (-q))
  have hT (x : ℝ) (hx : x ∈ S) :
      let V := Real.sqrt (1 + R ^ 2 * (1 - x ^ 2))
      T x = ENNReal.ofReal (V ^ p * bracket (R * x) ^ (-q)) := by
    dsimp only [T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (axial_le_sq R x hx).le,
      show (1 / 2 : ℝ) * p = p / 2 by ring]
  have hW (x : ℝ) (hx : x ∈ S) :
      let V := Real.sqrt (1 + R ^ 2 * (1 - x ^ 2))
      1 ≤ V ∧ V ≤ U ∧ U * Real.sqrt (1 - x) ≤ V := by
    dsimp only
    have hz := (axial_le_sq R x hx).le
    have hxs : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
    have hmul := mul_le_mul_of_nonneg_left hxs (sq_nonneg R)
    have hUsq : U ^ 2 = 1 + R ^ 2 := by
      dsimp only [U]
      rw [bracket_sq, Real.norm_eq_abs, sq_abs]
    refine ⟨?_, ?_, ?_⟩
    · calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt
          (le_add_of_nonneg_right (mul_nonneg (sq_nonneg R) (by linarith [hxs, hx.2])))
    · rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hU.le, Real.sq_sqrt hz, hUsq]
      nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg x)]
    · rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow, hUsq,
        Real.sq_sqrt (sub_nonneg.mpr hx.2.le), Real.sq_sqrt hz]
      nlinarith
  by_cases hR₁ : 1 ≤ R
  · exact exists_lintegral_axial_bracket_weights_le_step hq rfl hB rfl rfl rfl rfl rfl rfl hR rfl
      rfl hU hU₁ rfl hT hW hR₁
  · have hU₂ : U ≤ 2 := bracket_le_two_of_norm_le_one (by
      simpa [Real.norm_eq_abs, abs_of_nonneg hR] using (le_of_not_ge hR₁))
    have hsmall (x : ℝ) (hx : x ∈ S) : T x ≤ C₃ * ENNReal.ofReal (U ^ (p - 1)) := by
      let V := Real.sqrt (1 + R ^ 2 * (1 - x ^ 2))
      obtain ⟨hV₁, hVU, _⟩ := hW x hx
      have hV₂ : V ≤ 2 := hVU.trans hU₂
      have hpV : V ^ p ≤ (2 : ℝ) ^ |p| := by
        rcases le_or_gt 0 p with h | h
        · rw [abs_of_nonneg h]
          exact Real.rpow_le_rpow (zero_le_one.trans hV₁) hV₂ h
        · exact (Real.rpow_le_rpow_of_exponent_le hV₁ h.le).trans
            (by rw [Real.rpow_zero]; exact Real.one_le_rpow (by norm_num) (abs_nonneg _))
      have hlong : bracket (R * x) ^ (-q) ≤ 1 := by
        exact (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith :
          -q ≤ 0)).trans_eq (Real.rpow_zero _)
      have hinv : 1 ≤ (2 : ℝ) ^ |p - 1| * U ^ (p - 1) := by
        rcases le_or_gt 0 (p - 1) with h | h
        · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (abs_nonneg _))
            (Real.one_le_rpow hU₁ h)
        · have hh := Real.rpow_le_rpow_of_nonpos hU hU₂ h.le
          calc
            1 = (2 : ℝ) ^ |p - 1| * 2 ^ (p - 1) := by
              rw [← Real.rpow_add (by norm_num), abs_of_neg h, neg_add_cancel, Real.rpow_zero]
            _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
      rw [hT x hx]
      dsimp only [C₃]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ V ^ p := mul_le_of_le_one_right (by positivity) hlong
        _ ≤ _ := hpV
        _ ≤ 2 ^ |p| * (2 ^ |p - 1| * U ^ (p - 1)) := le_mul_of_one_le_right (by positivity) hinv
        _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
    refine (setLIntegral_mono' measurableSet_Ioo hsmall).trans ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    exact mul_le_mul_left le_add_self _

/-- In dimension three, the surface integral of a function of the axial
coordinate is (2\pi) times the integral over the unit interval on each
side of zero. -/
theorem lintegral_toSphere_comp_inner_eq_lintegral_Ioo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 3) {e : E} (he : ‖e‖ = 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω : sphere (0 : E) 1, F (inner ℝ e (ω : E)) ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioo (-1 : ℝ) 1, F t := by
  rw [lintegral_toSphere_comp_inner (by omega) he hF, hd]
  norm_num only [Nat.reduceSub, pow_one, UnitSphereArea.unitSphereArea_two]
  congr 1
  have hi : Real.cos '' Ioo 0 Real.pi = Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyn : y ∈ Icc 0 Real.pi := ⟨hy.1.le, hy.2.le⟩
      have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
      have h₀ : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have h₁ := Real.strictAntiOn_cos hyn hπ hy.2
      have h₂ := Real.strictAntiOn_cos h₀ hyn hy.1
      simpa only [mem_Ioo, Real.cos_pi, Real.cos_zero] using And.intro h₁ h₂
    · intro h
      exact ⟨Real.arccos x, ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi.mpr h.1⟩,
        Real.cos_arccos h.1.le h.2.le⟩
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 Real.pi)
    (f := Real.cos) (f' := fun t ↦ -Real.sin t) measurableSet_Ioo
    (fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self) F
  rw [hi] at hj
  simp only [abs_neg] at hj
  refine (setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)).trans hj.symm
  rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)]

/-- In dimension three, angular averaging of a longitudinal bracket
weight and a transverse bracket weight gains one power. -/
theorem exists_lintegral_toSphere_axial_bracket_weights_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 3) {p q : ℝ} (hp : -2 < p) (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : E,
      (∫⁻ e : sphere (0 : E) 1, ENNReal.ofReal
        ((1 + ‖v‖ ^ 2 - inner ℝ v (e : E) ^ 2) ^ (p / 2) *
          bracket (inner ℝ v (e : E)) ^ (-q)) ∂(volume : Measure E).toSphere) ≤
        C * ENNReal.ofReal (bracket v ^ (p - 1)) := by
  obtain ⟨D, hD, hd'⟩ := exists_lintegral_axial_bracket_weights_le hp hq
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E (show 0 ≤ (1 : ℝ) from zero_le_one)
  refine ⟨ENNReal.ofReal (2 * Real.pi) * (D + D),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hD, hD⟩), fun v ↦ ?_⟩
  let R := ‖v‖
  obtain ⟨e, he, hv⟩ : ∃ e : E, ‖e‖ = 1 ∧ R • e = v := by
    by_cases h : v = 0
    · exact ⟨e₀, he₀, by simp [R, h]⟩
    · have hn := norm_ne_zero_iff.mpr h
      exact ⟨R⁻¹ • v, by simp [R, norm_smul, hn], by simp [R, smul_smul, hn]⟩
  let F (x : ℝ) := ENNReal.ofReal
    ((1 + R ^ 2 * (1 - x ^ 2)) ^ (p / 2) * bracket (R * x) ^ (-q))
  have hm : Measurable F :=
    ((by fun_prop : Measurable fun x : ℝ ↦ (1 + R ^ 2 * (1 - x ^ 2)) ^ (p / 2)).mul
      ((continuous_bracket_rpow _).measurable.comp (by fun_prop))).ennreal_ofReal
  have hF (x : ℝ) : F (-x) = F x := by simp [F, mul_neg, bracket_neg]
  have hpos : (∫⁻ x in Ioo (-1 : ℝ) 0, F x) = ∫⁻ x in Ioo (0 : ℝ) 1, F x := by
    have hi : (fun x : ℝ ↦ -x) '' Ioo 0 1 = Ioo (-1 : ℝ) 0 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · intro hx
        exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg _⟩
    have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1)
      (f := fun x : ℝ ↦ -x) (f' := fun _ ↦ -1) measurableSet_Ioo
      (fun x _ ↦ ((hasDerivAt_id x).neg).hasDerivWithinAt)
      (fun x _ y _ h ↦ by linarith) F
    simpa only [hi, abs_neg, abs_one, ENNReal.ofReal_one, one_mul, hF] using hj
  have hsplit : (∫⁻ x in Ioo (-1 : ℝ) 1, F x) =
      (∫⁻ x in Ioo (0 : ℝ) 1, F x) + ∫⁻ x in Ioo (0 : ℝ) 1, F x := by
    have hset : Ioo (-1 : ℝ) 1 = Ioo (-1) 0 ∪ Ioo 0 1 ∪ {0} := by
      ext x
      simp only [mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro hx
        rcases lt_trichotomy x 0 with h | h | h
        · exact Or.inl (Or.inl ⟨hx.1, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨h, hx.2⟩)
      · rintro ((h | h) | rfl)
        · exact ⟨h.1, h.2.trans one_pos⟩
        · exact ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩
        · norm_num
    have hdis : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (lt_asymm hx.2 hx'.1)
    have hdis' : Disjoint (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) {0} := by
      rw [Set.disjoint_left]
      intro x hx hx'
      rcases Set.mem_singleton_iff.mp hx' with rfl
      simp at hx
    rw [hset, lintegral_union (measurableSet_singleton _) hdis',
      lintegral_union measurableSet_Ioo hdis]
    simp only [hpos, lintegral_singleton, measure_singleton, mul_zero, add_zero]
  have hvF (ω : sphere (0 : E) 1) :
      ENNReal.ofReal ((1 + ‖v‖ ^ 2 - inner ℝ v (ω : E) ^ 2) ^ (p / 2) *
        bracket (inner ℝ v (ω : E)) ^ (-q)) = F (inner ℝ e (ω : E)) := by
    have hi : inner ℝ v (ω : E) = R * inner ℝ e (ω : E) := by
      rw [← hv, real_inner_smul_left]
    rw [hi]
    dsimp only [F]
    congr 3
    ring
  rw [lintegral_congr hvF, lintegral_toSphere_comp_inner_eq_lintegral_Ioo hd he hm, hsplit,
    mul_assoc, add_mul]
  apply mul_le_mul_right
  have h := hd' R (norm_nonneg v)
  have hb : bracket R = bracket v := by simp [R, bracket]
  rw [hb] at h
  exact add_le_add h h

end PDEResLib
