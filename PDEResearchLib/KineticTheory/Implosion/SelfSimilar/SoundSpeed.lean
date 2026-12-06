import PDEResearchLib.KineticTheory.Implosion.SelfSimilar.Ansatz
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# The modified sound speed and the profile errors (BCGJVY Lemma 3.2, (2.18))

Part of `KineticTheory/Implosion/SelfSimilar.lean`. The modified sound speed (`Cs_comparable`,
`Cs_deriv_le`, Lemma 3.2), the profile errors (`errorM`, `errorRho`, `errorU`, `errorP`,
`errorC`), calculus along the characteristics and Gaussian moments.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

open PDEResLib (bracket bracket_le_of_norm_le bracket_pos norm_lt_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion

namespace Background

variable (B : Background)

/-! ### The modified sound speed (BCGJVY Lemma 3.2) -/

/-- Two-sided bound on `C̄_s` at a fixed time with `R_s ≥ 1`. -/
theorem Cs_bounds {s : ℝ} (hR : 1 ≤ B.Rs s) {c₀ K : ℝ} (hc0 : 0 < c₀)
    (hsc : ∀ X : Vel 3, c₀ * bracket X ^ (-B.r + 1) ≤ soundField B.P.C X ∧
      soundField B.P.C X ≤ K * bracket X ^ (-B.r + 1)) (X : Vel 3) :
    min (c₀ / (1 + √2 ^ (B.r - 1))) (min (c₀ * √5 ^ (-B.r + 1)) 1 / 2) *
        (bracket X ^ (-B.r + 1) + B.Rs s ^ (-B.r + 1)) ≤ B.Cs s X ∧
      B.Cs s X ≤ max K 1 * (bracket X ^ (-B.r + 1) + B.Rs s ^ (-B.r + 1)) := by
  set R := B.Rs s with hRdef
  set a := bracket X ^ (-B.r + 1) with ha
  set b := R ^ (-B.r + 1) with hb
  set χv := B.χ (R⁻¹ • X) with hχv
  have hr := B.P.one_lt_r
  have hz : -B.r + 1 < 0 := by simp only [Background.r]; linarith
  have hR0 : 0 < R := by linarith
  have hJ := bracket_pos X
  have ha0 : 0 < a := Real.rpow_pos_of_pos hJ _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hR0 _
  have hχ0 := B.χ_nonneg (R⁻¹ • X)
  have hχ1 := B.χ_le_one (R⁻¹ • X)
  obtain ⟨hl, hu⟩ := hsc X
  have hCs : B.Cs s X = soundField B.P.C X * χv + b * (1 - χv) := rfl
  have hnorm : ‖R⁻¹ • X‖ = ‖X‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, inv_mul_eq_div]
  have hK1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  refine ⟨?_, ?_⟩
  · rcases le_or_gt ‖X‖ R with hXR | hXR
    · -- inside: `χ = 1`, `C̄_s = C̄`
      have hχe : χv = 1 := B.χ_eq_one _ (by rw [hnorm, div_le_one hR0]; exact hXR)
      have hJR : bracket X ≤ √2 * R := by
        have := bracket_le_of_norm_le hR le_rfl (by simpa using hXR); norm_num at this; exact this
      have hba : b ≤ √2 ^ (B.r - 1) * a := by
        have h1 : (√2 * R) ^ (-B.r + 1) ≤ a := Real.rpow_le_rpow_of_nonpos hJ hJR hz.le
        rw [Real.mul_rpow (by positivity) hR0.le] at h1
        have h2 : √2 ^ (-B.r + 1) * √2 ^ (B.r - 1) = 1 := by
          rw [← Real.rpow_add (by positivity)]; simp
        calc b = √2 ^ (B.r - 1) * (√2 ^ (-B.r + 1) * b) := by
              rw [← mul_assoc, mul_comm (√2 ^ (B.r - 1)), h2, one_mul]
          _ ≤ √2 ^ (B.r - 1) * a := by gcongr
      have hp : 0 < 1 + √2 ^ (B.r - 1) := by positivity
      calc min (c₀ / (1 + √2 ^ (B.r - 1))) (min (c₀ * √5 ^ (-B.r + 1)) 1 / 2) * (a + b)
          ≤ c₀ / (1 + √2 ^ (B.r - 1)) * (a + b) := by
            gcongr; exact min_le_left _ _
        _ ≤ c₀ / (1 + √2 ^ (B.r - 1)) * ((1 + √2 ^ (B.r - 1)) * a) := by gcongr; linarith
        _ = c₀ * a := by field_simp
        _ ≤ B.Cs s X := by rw [hCs, hχe]; simpa using hl
    · -- outside: `a ≤ b`
      have hab : a ≤ b := Real.rpow_le_rpow_of_nonpos hR0
        (hXR.le.trans (norm_lt_bracket X).le) hz.le
      have hm : min (c₀ * √5 ^ (-B.r + 1)) 1 * b ≤ B.Cs s X := by
        rcases le_or_gt (2 * R) ‖X‖ with h2R | h2R
        · have hχe : χv = 0 := B.χ_eq_zero _ (by rw [hnorm, le_div_iff₀ hR0]; exact h2R)
          rw [hCs, hχe]; simp only [mul_zero, sub_zero, mul_one, zero_add]
          nlinarith [min_le_right (c₀ * √5 ^ (-B.r + 1)) 1]
        · have hJR : bracket X ≤ √5 * R := by
            have := bracket_le_of_norm_le hR (by norm_num : (1 : ℝ) ≤ 2) h2R.le
            norm_num at this; exact this
          have h1 : (√5 * R) ^ (-B.r + 1) ≤ a := Real.rpow_le_rpow_of_nonpos hJ hJR hz.le
          rw [Real.mul_rpow (by positivity) hR0.le] at h1
          have hCb : c₀ * √5 ^ (-B.r + 1) * b ≤ soundField B.P.C X := by
            calc c₀ * √5 ^ (-B.r + 1) * b = c₀ * (√5 ^ (-B.r + 1) * b) := by ring
              _ ≤ c₀ * a := by gcongr
              _ ≤ _ := hl
          set m := min (c₀ * √5 ^ (-B.r + 1)) 1
          have hm1 : m * b ≤ soundField B.P.C X :=
            le_trans (by gcongr; exact min_le_left _ _) hCb
          have hm2 : m * b ≤ b := by nlinarith [min_le_right (c₀ * √5 ^ (-B.r + 1)) 1]
          rw [hCs]
          nlinarith [mul_le_mul_of_nonneg_right hm1 hχ0,
            mul_le_mul_of_nonneg_right hm2 (sub_nonneg.2 hχ1)]
      have hm0 : 0 ≤ min (c₀ * √5 ^ (-B.r + 1)) 1 := le_min (by positivity) zero_le_one
      calc min (c₀ / (1 + √2 ^ (B.r - 1))) (min (c₀ * √5 ^ (-B.r + 1)) 1 / 2) * (a + b)
          ≤ min (c₀ * √5 ^ (-B.r + 1)) 1 / 2 * (a + b) := by
            gcongr; exact min_le_right _ _
        _ ≤ min (c₀ * √5 ^ (-B.r + 1)) 1 / 2 * (b + b) := by gcongr
        _ = min (c₀ * √5 ^ (-B.r + 1)) 1 * b := by ring
        _ ≤ B.Cs s X := hm
  · have h1 : soundField B.P.C X * χv ≤ max K 1 * a := by
      have hC0 : 0 ≤ soundField B.P.C X := (B.soundField_pos X).le
      calc soundField B.P.C X * χv ≤ soundField B.P.C X := by nlinarith
        _ ≤ K * a := hu
        _ ≤ max K 1 * a := by gcongr; exact le_max_left _ _
    have h2 : b * (1 - χv) ≤ max K 1 * b := by nlinarith
    rw [hCs]; nlinarith

/-- `C̄_s ≍ ⟨X⟩^{−r+1} + R_s^{−r+1}` uniformly in `s ≥ 0` and `R₀ ≥ 1` (BCGJVY Lemma 3.2,
(3.3a)). -/
theorem Cs_comparable : ∃ c C : ℝ, 0 < c ∧ ∀ (R0 : ℝ) (h : 1 ≤ R0) (s : ℝ), 0 ≤ s → ∀ X,
    c * (bracket X ^ (-B.r + 1) + (B.withR0 R0 h).Rs s ^ (-B.r + 1)) ≤ (B.withR0 R0 h).Cs s X ∧
      (B.withR0 R0 h).Cs s X ≤ C * (bracket X ^ (-B.r + 1) + (B.withR0 R0 h).Rs s ^ (-B.r + 1)) :=
          by
  obtain ⟨c₀, K, hc0, hsc⟩ := B.P.sound_comparable
  have hr := B.P.one_lt_r
  have hm : 0 < min (c₀ * √5 ^ (-B.r + 1)) 1 := lt_min (by positivity) one_pos
  refine ⟨min (c₀ / (1 + √2 ^ (B.r - 1))) (min (c₀ * √5 ^ (-B.r + 1)) 1 / 2), max K 1,
    lt_min (by positivity) (by positivity), fun R0 h s hs X => ?_⟩
  have hR : 1 ≤ (B.withR0 R0 h).Rs s := by
    simp only [Rs, withR0]
    have : 1 ≤ Real.exp (s / B.P.r) := Real.one_le_exp (div_nonneg hs (by linarith))
    nlinarith
  exact (B.withR0 R0 h).Cs_bounds hR hc0 hsc X

/-- The derivatives of the cutoff are bounded. -/
theorem chi_deriv_bound (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y, ‖iteratedFDeriv ℝ j B.χ Y‖ ≤ K := by
  have hc : Continuous (iteratedFDeriv ℝ j B.χ) :=
    B.contDiff_χ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Vel 3) 2).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun Y => ?_⟩
  by_cases hY : ‖Y‖ ≤ 2
  · exact (hK Y (by simpa using hY)).trans (le_max_left _ _)
  · have hev : B.χ =ᶠ[𝓝 Y] fun _ => 0 := by
      have hU : IsOpen {Z : Vel 3 | 2 < ‖Z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hU.mem_nhds (not_le.mp hY)] with Z hZ
      exact B.χ_eq_zero Z (le_of_lt hZ)
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero]
    simp

/-- The derivatives of the cutoff vanish off the annulus `1 ≤ |Y| ≤ 2`. -/
theorem chi_deriv_eq_zero {j : ℕ} (hj : j ≠ 0) {Y : Vel 3} (hY : ‖Y‖ < 1 ∨ 2 < ‖Y‖) :
    iteratedFDeriv ℝ j B.χ Y = 0 := by
  rcases hY with hY | hY
  · have hev : B.χ =ᶠ[𝓝 Y] fun _ => 1 := by
      have hU : IsOpen {Z : Vel 3 | ‖Z‖ < 1} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hU.mem_nhds hY] with Z hZ
      exact B.χ_eq_one Z hZ.le
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_const_of_ne hj]
    rfl
  · have hev : B.χ =ᶠ[𝓝 Y] fun _ => 0 := by
      have hU : IsOpen {Z : Vel 3 | 2 < ‖Z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hU.mem_nhds hY] with Z hZ
      exact B.χ_eq_zero Z hZ.le
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero]
    rfl

/-- Derivatives of the rescaled cutoff `χ(X/R)`. -/
theorem chiR_iteratedFDeriv {R : ℝ} (j : ℕ) (X : Vel 3) :
    iteratedFDeriv ℝ j (fun Y => B.χ (R⁻¹ • Y)) X =
      (iteratedFDeriv ℝ j B.χ (R⁻¹ • X)).compContinuousLinearMap
        (fun _ => R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) := by
  have h := (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)).iteratedFDeriv_comp_right B.contDiff_χ X
    (i := j) (by exact_mod_cast le_top)
  exact h

/-- `|∇ʲ[χ(·/R)](X)| ≤ |∇ʲχ(X/R)| R^{−j}`. -/
theorem norm_chiR_iteratedFDeriv_le {R : ℝ} (hR : 0 < R) (j : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ j (fun Y => B.χ (R⁻¹ • Y)) X‖ ≤
      ‖iteratedFDeriv ℝ j B.χ (R⁻¹ • X)‖ * R⁻¹ ^ j := by
  rw [chiR_iteratedFDeriv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  calc ‖R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)‖ ≤ ‖R⁻¹‖ * ‖ContinuousLinearMap.id ℝ (Vel 3)‖ :=
        (norm_smul _ _).le
    _ ≤ R⁻¹ * 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        gcongr; exact ContinuousLinearMap.norm_id_le
    _ = R⁻¹ := mul_one _

/-- `|∇ᵏ C̄_s| ≲ₖ ⟨X⟩^{−r+1−k}` for `k ≥ 1`, uniformly in `s ≥ 0`, `R₀ ≥ 1` (Lemma 3.2,
(3.3a)). -/
theorem Cs_deriv_le (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ (R0 : ℝ) (h : 1 ≤ R0) (s : ℝ), 0 ≤ s →
    ∀ X, ‖iteratedFDeriv ℝ k ((B.withR0 R0 h).Cs s) X‖ ≤ C * bracket X ^ (-B.r + 1 - k) := by
  have hr := B.P.one_lt_r
  -- uniform constants
  choose Kc hKc using B.P.sound_decay
  set A := ∑ i ∈ Finset.range (k + 1), |Kc i| with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hA : ∀ i ≤ k, ∀ Y : Vel 3,
      ‖iteratedFDeriv ℝ i (soundField B.P.C) Y‖ ≤ A * bracket Y ^ (-B.r + 1 - i) := by
    intro i hi Y
    have hw : 0 < bracket Y ^ (-B.r + 1 - i) := Real.rpow_pos_of_pos (bracket_pos Y) _
    calc _ ≤ Kc i * bracket Y ^ (-B.P.r + 1 - i) := hKc i Y
      _ ≤ |Kc i| * bracket Y ^ (-B.r + 1 - i) := by gcongr; exact le_abs_self _
      _ ≤ A * bracket Y ^ (-B.r + 1 - i) := by
          gcongr
          exact Finset.single_le_sum (f := fun i => |Kc i|) (fun i _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega))
  choose Kx hKx0 hKx using B.chi_deriv_bound
  set Kχ := ∑ j ∈ Finset.range (k + 1), Kx j
  have hKχ0 : 0 ≤ Kχ := Finset.sum_nonneg fun j _ => hKx0 j
  have hKχ : ∀ j ≤ k, ∀ Y, ‖iteratedFDeriv ℝ j B.χ Y‖ ≤ Kχ := fun j hj Y =>
    (hKx j Y).trans (Finset.single_le_sum (fun j _ => hKx0 j) (Finset.mem_range.2 (by omega)))
  set Mc := (A + √5 ^ (B.r - 1)) * (Kχ + 1) * √5 ^ k with hMc
  refine ⟨2 ^ k * Mc, fun R0 h s hs X => ?_⟩
  set B' := B.withR0 R0 h
  set R := B'.Rs s with hRdef
  have hR : 1 ≤ R := by
    simp only [R, B', Rs, withR0]
    have : 1 ≤ Real.exp (s / B.P.r) := Real.one_le_exp (div_nonneg hs (by linarith))
    nlinarith
  have hR0 : 0 < R := by linarith
  set b := R ^ (-B.r + 1) with hb
  set f : Vel 3 → ℝ := fun Y => soundField B.P.C Y - b with hf
  set χR : Vel 3 → ℝ := fun Y => B.χ (R⁻¹ • Y) with hχR
  have hCs : B'.Cs s = fun Y => b + f Y * χR Y := by
    funext Y; simp only [Cs, B', withR0, f, χR, b, R]; ring
  have hfs : ContDiff ℝ ∞ f := (B.P.contDiff_sound.sub contDiff_const)
  have hχs : ContDiff ℝ ∞ χR := B.contDiff_χ.comp (contDiff_const_smul _)
  have hk0 : k ≠ 0 := by omega
  have hD : iteratedFDeriv ℝ k (B'.Cs s) X = iteratedFDeriv ℝ k (fun Y => f Y * χR Y) X := by
    rw [hCs, fun_iteratedFDeriv_add_apply contDiffAt_const
      (((hfs.mul hχs).of_le (by exact_mod_cast le_top)).contDiffAt),
      iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, zero_add]
  rw [hD]
  refine (norm_iteratedFDeriv_mul_le hfs hχs X (by exact_mod_cast le_top)).trans ?_
  -- the derivatives of `f`
  have hfi : ∀ i, 1 ≤ i → iteratedFDeriv ℝ i f X = iteratedFDeriv ℝ i (soundField B.P.C) X := by
    intro i hi
    rw [hf, fun_iteratedFDeriv_sub_apply (B.P.contDiff_sound.contDiffAt.of_le
      (by exact_mod_cast le_top)) contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
      Pi.zero_apply, sub_zero]
  have hJ := bracket_pos X
  have hw : ∀ i ≤ k, bracket X ^ (-B.r + 1 - i) * bracket X ^ (-((k - i : ℕ) : ℝ)) =
      bracket X ^ (-B.r + 1 - k) := by
    intro i hi
    rw [← Real.rpow_add hJ, Nat.cast_sub hi]; ring_nf
  have hMA : A ≤ Mc := by
    have h1 : 1 ≤ √5 ^ k := one_le_pow₀ (by rw [Real.one_le_sqrt]; norm_num)
    have h2 : 0 ≤ √5 ^ (B.r - 1) := by positivity
    calc A ≤ (A + √5 ^ (B.r - 1)) * 1 * 1 := by linarith
      _ ≤ Mc := by rw [hMc]; gcongr; linarith
  have hterm : ∀ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i f X‖ *
      ‖iteratedFDeriv ℝ (k - i) χR X‖ ≤ Mc * bracket X ^ (-B.r + 1 - k) := by
    intro i hi
    have hik : i ≤ k := by simp at hi; omega
    have hMw : 0 ≤ Mc * bracket X ^ (-B.r + 1 - k) := by positivity
    rcases Nat.lt_or_ge i k with hlt | hge
    · -- `∇^{k−i}χ_R ≠ 0` only on the annulus
      have hχb := B.norm_chiR_iteratedFDeriv_le hR0 (k - i) X
      by_cases hann : R ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * R
      · have hJR : bracket X ≤ √5 * R := by
          have := bracket_le_of_norm_le hR (by norm_num : (1 : ℝ) ≤ 2) hann.2
          norm_num at this; exact this
        have hRJ : R ≤ bracket X := hann.1.trans (norm_lt_bracket X).le
        have hRi : R⁻¹ ≤ √5 * (bracket X)⁻¹ := by
          rw [inv_le_comm₀ hR0 (by positivity), mul_inv, inv_inv]
          calc (√5)⁻¹ * bracket X ≤ (√5)⁻¹ * (√5 * R) := by gcongr
            _ = R := by field_simp
        have hpow : R⁻¹ ^ (k - i) ≤ √5 ^ k * bracket X ^ (-((k - i : ℕ) : ℝ)) := by
          calc R⁻¹ ^ (k - i) ≤ (√5 * (bracket X)⁻¹) ^ (k - i) := by gcongr
            _ = √5 ^ (k - i) * bracket X ^ (-((k - i : ℕ) : ℝ)) := by
                rw [mul_pow, Real.rpow_neg hJ.le, Real.rpow_natCast, inv_pow]
            _ ≤ √5 ^ k * bracket X ^ (-((k - i : ℕ) : ℝ)) := by
                gcongr
                · exact Real.one_le_sqrt.mpr (by norm_num)
                · omega
        have hfX : ‖iteratedFDeriv ℝ i f X‖ ≤ (A + √5 ^ (B.r - 1)) * bracket X ^ (-B.r + 1 - i) :=
            by
          rcases Nat.eq_zero_or_pos i with h0 | hpos
          · subst h0
            rw [norm_iteratedFDeriv_zero, hf, Real.norm_eq_abs]
            have hC := hA 0 (by omega) X
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hC
            have hbX : b ≤ √5 ^ (B.r - 1) * bracket X ^ (-B.r + 1) := by
              have hx : 0 < bracket X / √5 := by positivity
              have h1 : R ^ (-B.r + 1) ≤ (bracket X / √5) ^ (-B.r + 1) :=
                Real.rpow_le_rpow_of_nonpos hx (by
                  rw [div_le_iff₀ (by positivity)]; linarith [mul_comm (√5) R])
                  (by simp only [Background.r]; linarith)
              rw [Real.div_rpow hJ.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg
                (by positivity), neg_add, neg_neg, mul_comm] at h1
              simpa [b, sub_eq_add_neg, add_comm] using h1
            have hb0 : 0 < b := Real.rpow_pos_of_pos hR0 _
            simp only [CharP.cast_eq_zero, sub_zero] at hC ⊢
            calc |soundField B.P.C X - b| ≤ |soundField B.P.C X| + |b| := abs_sub _ _
              _ ≤ A * bracket X ^ (-B.r + 1) + √5 ^ (B.r - 1) * bracket X ^ (-B.r + 1) := by
                  rw [abs_of_pos hb0]; linarith
              _ = _ := by ring
          · rw [hfi i hpos]
            calc _ ≤ A * bracket X ^ (-B.r + 1 - i) := hA i hik X
              _ ≤ _ := by gcongr; linarith [Real.rpow_nonneg (Real.sqrt_nonneg 5) (B.r - 1)]
        calc ‖iteratedFDeriv ℝ i f X‖ * ‖iteratedFDeriv ℝ (k - i) χR X‖
            ≤ ((A + √5 ^ (B.r - 1)) * bracket X ^ (-B.r + 1 - i)) *
              (Kχ * (√5 ^ k * bracket X ^ (-((k - i : ℕ) : ℝ)))) := by
              refine mul_le_mul hfX (hχb.trans ?_) (norm_nonneg _) (by positivity)
              gcongr
              exact hKχ _ (by omega) _
          _ = (A + √5 ^ (B.r - 1)) * Kχ * √5 ^ k *
              (bracket X ^ (-B.r + 1 - i) * bracket X ^ (-((k - i : ℕ) : ℝ))) := by ring
          _ ≤ Mc * bracket X ^ (-B.r + 1 - k) := by
              rw [hw i hik, hMc]; gcongr; linarith
      · have hz : iteratedFDeriv ℝ (k - i) B.χ (R⁻¹ • X) = 0 := by
          refine B.chi_deriv_eq_zero (by omega) ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0), ← div_eq_inv_mul]
          rcases not_and_or.mp hann with h1 | h1
          · left; rw [div_lt_one hR0]; exact not_le.mp h1
          · right; rw [lt_div_iff₀ hR0]; linarith [not_le.mp h1]
        rw [hz, norm_zero, zero_mul] at hχb
        have : ‖iteratedFDeriv ℝ (k - i) χR X‖ = 0 := le_antisymm hχb (norm_nonneg _)
        rw [this, mul_zero]; exact hMw
    · have hi : i = k := le_antisymm hik hge
      subst hi
      rw [Nat.sub_self, norm_iteratedFDeriv_zero, hfi i hk, Real.norm_eq_abs]
      have h1 : |χR X| ≤ 1 := abs_le.mpr ⟨by linarith [B.χ_nonneg (R⁻¹ • X)], B.χ_le_one _⟩
      calc ‖iteratedFDeriv ℝ i (soundField B.P.C) X‖ * |χR X|
          ≤ (A * bracket X ^ (-B.r + 1 - i)) * 1 := by
            gcongr
            exact hA i le_rfl X
        _ ≤ Mc * bracket X ^ (-B.r + 1 - i) := by
            rw [mul_one]; gcongr
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f X‖ *
        ‖iteratedFDeriv ℝ (k - i) χR X‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Mc * bracket X ^ (-B.r + 1 - k)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
    _ = 2 ^ k * Mc * bracket X ^ (-B.r + 1 - k) := by
        rw [← Finset.sum_mul]
        have h2 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [h2]; ring

/-! ### Profile errors (2.18) -/

/-- The micro-error `E_M = (∂_s + T) M`, `T = V·∇_X + c̄_x X·∇_X + c̄_v V·∇_V` (2.18a), (2.22a).
(BCGJVY (2.18a) and (A.1a) print `c̄_x V·∇_V`; `c̄_v` is what (2.2b) and "E_M = (∂_s + T)M"
require.) -/
def errorM (s : ℝ) (X V : Vel 3) : ℝ :=
  deriv (fun τ => B.M τ X V) s + fderiv ℝ (fun Y => B.M s Y V) X (B.cx • X + V) +
    fderiv ℝ (B.M s X) V (B.cv • V)

/-- `E_ρ = C̄_s⁻³ ⟨E_M, 1⟩_V` (2.18a). -/
def errorRho (s : ℝ) (X : Vel 3) : ℝ := (B.Cs s X)⁻¹ ^ 3 * ∫ V, B.errorM s X V

/-- `E_U = C̄_s⁻⁴ ⟨E_M, V − Ū⟩_V` (2.18a). -/
def errorU (s : ℝ) (X : Vel 3) : Vel 3 :=
  (B.Cs s X)⁻¹ ^ 4 • ∫ V, B.errorM s X V • (V - B.Ubar X)

/-- `E_P = C̄_s⁻⁵ ⟨E_M, |V − Ū|²/3⟩_V` (2.18a). -/
def errorP (s : ℝ) (X : Vel 3) : ℝ :=
  (B.Cs s X)⁻¹ ^ 5 * ∫ V, B.errorM s X V * (‖V - B.Ubar X‖ ^ 2 / 3)

/-- `E_C = [∂_s + (c̄_x X + Ū)·∇] log C̄_s + ⅓ ∇·Ū − c̄_v` (2.18c). -/
def errorC (s : ℝ) (X : Vel 3) : ℝ :=
  deriv (fun τ => Real.log (B.Cs τ X)) s +
    fderiv ℝ (fun Y => Real.log (B.Cs s Y)) X (B.cx • X + B.Ubar X) +
    1 / 3 * div3 B.Ubar X - B.cv

end Background

/-! ### Calculus along the characteristics and Gaussian moments -/

/-- `(s, X, V) ↦ f s X V` on `ℝ × ℝ³ × ℝ³`. -/
def unc3 (f : ℝ → Vel 3 → Vel 3 → ℝ) (p : ℝ × Vel 3 × Vel 3) : ℝ := f p.1 p.2.1 p.2.2

/-- The self-similar transport derivative `(∂_s + (c_x X + V)·∇_X + c_v V·∇_V) f`. -/
def ssDeriv (cx cv : ℝ) (f : ℝ → Vel 3 → Vel 3 → ℝ) (s : ℝ) (X V : Vel 3) : ℝ :=
  deriv (fun τ => f τ X V) s + fderiv ℝ (fun Y => f s Y V) X (cx • X + V) +
    fderiv ℝ (f s X) V (cv • V)

/-- The transport derivative in terms of the total derivative. -/
theorem ssDeriv_eq {cx cv : ℝ} {f : ℝ → Vel 3 → Vel 3 → ℝ} {s : ℝ} {X V : Vel 3}
    {L : ℝ × Vel 3 × Vel 3 →L[ℝ] ℝ} (hf : HasFDerivAt (unc3 f) L (s, X, V)) :
    ssDeriv cx cv f s X V = L (1, cx • X + V, cv • V) := by
  have h1 : deriv (fun τ => f τ X V) s = L (1, 0, 0) := by
    have := hf.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (X, V)))
    exact this.deriv
  have h2 : fderiv ℝ (fun Y => f s Y V) X (cx • X + V) = L (0, cx • X + V, 0) := by
    have hin : HasFDerivAt (fun Y : Vel 3 => (s, Y, V))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Vel 3)).prod 0)) X :=
      (hasFDerivAt_const s X).prodMk ((hasFDerivAt_id X).prodMk (hasFDerivAt_const V X))
    have h := (hf.comp X hin).fderiv
    have e : (fun Y => f s Y V) = unc3 f ∘ (fun Y => (s, Y, V)) := rfl
    rw [e, h]; simp
  have h3 : fderiv ℝ (f s X) V (cv • V) = L (0, 0, cv • V) := by
    have hin : HasFDerivAt (fun W : Vel 3 => (s, X, W))
        ((0 : Vel 3 →L[ℝ] ℝ).prod ((0 : Vel 3 →L[ℝ] Vel 3).prod (ContinuousLinearMap.id ℝ _))) V :=
      (hasFDerivAt_const s V).prodMk ((hasFDerivAt_const X V).prodMk (hasFDerivAt_id V))
    have h := (hf.comp V hin).fderiv
    have e : f s X = unc3 f ∘ (fun W => (s, X, W)) := rfl
    rw [e, h]; rfl
  rw [ssDeriv, h1, h2, h3, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- `t ↦ s + t` has derivative `1`. -/
theorem hasDerivAt_shift (s : ℝ) : HasDerivAt (fun t : ℝ => s + t) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_add s

/-- `t ↦ y + t z` has derivative `z`. -/
theorem hasDerivAt_line (y z : Vel 3) : HasDerivAt (fun t : ℝ => y + t • z) z 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add y

/-- The transport derivative as a derivative along the characteristic line. -/
theorem ssDeriv_eq_line {cx cv : ℝ} {f : ℝ → Vel 3 → Vel 3 → ℝ} {s : ℝ} {X V : Vel 3}
    (hf : DifferentiableAt ℝ (unc3 f) (s, X, V)) :
    ssDeriv cx cv f s X V =
      deriv (fun t => f (s + t) (X + t • (cx • X + V)) (V + t • (cv • V))) 0 := by
  rw [ssDeriv_eq hf.hasFDerivAt]
  have hγ : HasDerivAt (fun t : ℝ => (s + t, X + t • (cx • X + V), V + t • (cv • V)))
      (1, cx • X + V, cv • V) 0 := by
    refine (hasDerivAt_shift s).prodMk
      ((hasDerivAt_line X (cx • X + V)).prodMk (hasDerivAt_line V (cv • V)))
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)).deriv.symm

/-- Odd moments of a Maxwellian vanish. -/
theorem integral_maxwellian_mul_odd {ρ θ : ℝ} {u : Vel 3} (f : Vel 3 → ℝ)
    (hf : ∀ w, f (-w) = -f w) : ∫ v, maxwellian ρ u θ v * f (v - u) = 0 := by
  have h1 : ∫ v, maxwellian ρ u θ v * f (v - u) = ∫ w, maxwellian ρ u θ (u + w) * f w := by
    rw [← integral_add_left_eq_self _ u]; simp
  have h2 : ∫ w, maxwellian ρ u θ (u + -w) * f (-w) = ∫ w, maxwellian ρ u θ (u + w) * f w :=
    integral_neg_eq_self (fun w => maxwellian ρ u θ (u + w) * f w) _
  have h3 : ∀ w, maxwellian ρ u θ (u + -w) = maxwellian ρ u θ (u + w) := by
    intro w; simp [maxwellian]
  simp_rw [h3, hf, mul_neg, integral_neg] at h2
  rw [h1]; linarith

/-- Linearity of the integral for five integrable terms. -/
theorem integral_five {T1 T2 T3 T4 T5 : Vel 3 → ℝ} (h1 : Integrable T1) (h2 : Integrable T2)
    (h3 : Integrable T3) (h4 : Integrable T4) (h5 : Integrable T5) :
    ∫ V, (T1 V + T2 V - T3 V - T4 V + T5 V) =
      (∫ V, T1 V) + (∫ V, T2 V) - (∫ V, T3 V) - (∫ V, T4 V) + ∫ V, T5 V := by
  have e1 := integral_add (((h1.add h2).sub h3).sub h4) h5
  have e2 := integral_sub ((h1.add h2).sub h3) h4
  have e3 := integral_sub (h1.add h2) h3
  have e4 := integral_add h1 h2
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]

end KineticTheory.Implosion

end
