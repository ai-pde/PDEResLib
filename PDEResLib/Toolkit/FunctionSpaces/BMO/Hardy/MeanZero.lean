import PDEResLib.Toolkit.FunctionSpaces.BMO.Basic

/-!
# Bounded mean-zero functions on cubes

A function `φ` supported in the open cube `Q = cube c r`, with `|φ| ≤ B` a.e. and `∫ φ = 0`
(`BMO.BddMeanZero φ c r B`) is `B |Q|` times an atom. This file collects the two facts about such
functions used in the duality `(H¹)* = BMO`:

* `BddMeanZero.abs_integral_mul_le` — `|∫ φ f| ≤ B ∫_Q |f − a|` for every constant `a`;
* `exists_bddMeanZero_integral_mul_eq` — the **sign test function**: there is `φ` with `B = 1` and
  `∫ φ f = ½ ∫_Q |f − f_Q|`, so mean oscillations are detected by testing against atoms;
* `meanOsc_eq_ofReal` — the mean oscillation of a real function as a real integral.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ}

/-- A cube has finite volume. -/
theorem volume_cube_lt_top (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (cube c r) < ∞ := by
  rw [volume_cube c hr]; exact ENNReal.ofReal_lt_top

/-- The cube with centre `c` and half-side `r` has volume `(2r)ⁿ`. -/
theorem volume_real_cube (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cube c r) = (2 * r) ^ n := by
  rw [measureReal_def, volume_cube c hr, ENNReal.toReal_ofReal (by positivity)]

/-- A cube with positive half-side has positive volume. -/
theorem volume_real_cube_pos (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (cube c r) := by
  rw [volume_real_cube c hr.le]; positivity

/-- `φ` is supported in the open cube `cube c r`, bounded by `B` a.e., and has mean zero; i.e.
`φ` is `B (2r)ⁿ` times an atom. -/
structure BddMeanZero (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n))
    (r B : ℝ) : Prop where
  /-- `r` is positive. -/
  pos : 0 < r
  /-- `φ` is almost everywhere strongly measurable with respect to `volume`. -/
  aestronglyMeasurable : AEStronglyMeasurable φ volume
  /-- The support of `φ` is contained in `cube c r`. -/
  support_subset : Function.support φ ⊆ cube c r
  /-- For almost every `x`, the absolute value of `φ x` is bounded above by `B`. -/
  ae_abs_le : ∀ᵐ x, |φ x| ≤ B
  /-- The profile has mean zero. -/
  integral_eq_zero : ∫ x, φ x = 0

namespace BddMeanZero

variable {φ : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)} {r B : ℝ}

/-- A bounded function supported in a cube with mean zero is integrable. -/
theorem integrable (h : BddMeanZero φ c r B) : Integrable φ :=
  (integrableOn_iff_integrable_of_support_subset h.support_subset).mp <|
    IntegrableOn.of_bound (volume_cube_lt_top c h.pos.le) h.aestronglyMeasurable.restrict B
      (ae_restrict_of_ae h.ae_abs_le)

/-- The integral of `φ f` only sees the cube that carries `φ`. -/
theorem integral_eq_setIntegral (h : BddMeanZero φ c r B) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, φ x * f x = ∫ x in cube c r, φ x * f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [Function.notMem_support.mp fun h' ↦ hx (h.support_subset h'), zero_mul]).symm

/-- Testing a function against a bounded mean-zero `φ` only sees its oscillation:
`|∫ φ f| ≤ B ∫_Q |f − a|` for every constant `a`. -/
theorem abs_integral_mul_le (h : BddMeanZero φ c r B) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f (cube c r)) (a : ℝ) :
    |∫ x, φ x * f x| ≤ B * ∫ x in cube c r, |f x - a| := by
  have hφQ : IntegrableOn φ (cube c r) := h.integrable.integrableOn
  have hφ0 : ∫ x in cube c r, φ x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.mp fun h' ↦ hx (h.support_subset h'), h.integral_eq_zero]
  have hfa : IntegrableOn (fun x ↦ |f x - a|) (cube c r) :=
    (hf.sub (integrableOn_const (volume_cube_lt_top c h.pos.le).ne)).norm
  have hint : IntegrableOn (fun x ↦ φ x * (f x - a)) (cube c r) := by
    refine Integrable.mono' (hfa.const_mul B) (h.aestronglyMeasurable.restrict.mul
      (hf.sub (integrableOn_const (volume_cube_lt_top c h.pos.le).ne)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae h.ae_abs_le] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hφf : IntegrableOn (fun x ↦ φ x * f x) (cube c r) :=
    (hint.add (hφQ.mul_const a)).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; ring)
  have heq : ∫ x, φ x * f x = ∫ x in cube c r, φ x * (f x - a) := by
    have h1 := integral_sub hφf (hφQ.mul_const a)
    simp only [integral_mul_const, hφ0, zero_mul, sub_zero] at h1
    rw [h.integral_eq_setIntegral, ← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  rw [heq, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfa.const_mul B) ?_
  filter_upwards [ae_restrict_of_ae h.ae_abs_le] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

end BddMeanZero

/-- The mean oscillation of a real function on a cube, as a real integral. -/
theorem meanOsc_eq_ofReal {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (cube c r)) :
    meanOsc f (cube c r) = ENNReal.ofReal
      ((∫ x in cube c r, |f x - ⨍ y in cube c r, f y|) / volume.real (cube c r)) := by
  have hI : Integrable (fun x ↦ f x - ⨍ y in cube c r, f y) (volume.restrict (cube c r)) :=
    hf.sub (integrableOn_const (volume_cube_lt_top c hr.le).ne)
  rw [meanOsc, setLAverage_eq, ← ofReal_integral_norm_eq_lintegral_eNorm hI,
    ENNReal.ofReal_div_of_pos (volume_real_cube_pos c hr), measureReal_def,
    ENNReal.ofReal_toReal (volume_cube_lt_top c hr.le).ne]
  simp only [Real.norm_eq_abs]

/-- The sign `±1` of a real number (`+1` at `0`). -/
private def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- `sgn` is measurable. -/
private theorem measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The sign function is bounded by `1`. -/
private theorem abs_sgn_le (t : ℝ) : |sgn t| ≤ 1 := by
  unfold sgn; split_ifs <;> simp

/-- `sgn t * t = |t|`. -/
private theorem sgn_mul_self (t : ℝ) : sgn t * t = |t| := by
  unfold sgn; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

/-- **Sign test function**: `φ = ½ 𝟙_Q (s − s_Q)` with `s = sign (f − f_Q)` is bounded by `1`, has
mean zero, and `∫ φ f = ½ ∫_Q |f − f_Q|`. -/
theorem exists_bddMeanZero_integral_mul_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (cube c r)) :
    ∃ φ, BddMeanZero φ c r 1 ∧
      ∫ x, φ x * f x = (∫ x in cube c r, |f x - ⨍ y in cube c r, f y|) / 2 := by
  set Q := cube c r
  have hQ : volume Q < ∞ := volume_cube_lt_top c hr.le
  set m := ⨍ y in Q, f y
  set s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ sgn (f x - m)
  have hs_int : IntegrableOn s Q :=
    IntegrableOn.of_bound hQ (measurable_sgn.comp_aemeasurable
      (hf.aemeasurable.sub_const m)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ abs_sgn_le _)
  set sQ := ⨍ y in Q, s y
  have hvol : volume.real Q ≠ 0 := (volume_real_cube_pos c hr).ne'
  have hsQ_eq : ∫ x in Q, s x = volume.real Q * sQ := by
    simp only [sQ, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
  have hm_eq : ∫ x in Q, f x = volume.real Q * m := by
    simp only [m, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol, one_mul]
  have hsQ : |sQ| ≤ 1 := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := s) hQ
      (C := 1) fun x _ ↦ abs_sgn_le _
    rw [Real.norm_eq_abs, hsQ_eq, abs_mul, abs_of_pos (volume_real_cube_pos c hr), one_mul] at h1
    exact le_of_mul_le_mul_left (by linarith) (volume_real_cube_pos c hr)
  have hfm : IntegrableOn (fun x ↦ |f x - m|) Q := (hf.sub (integrableOn_const hQ.ne)).norm
  refine ⟨Q.indicator fun x ↦ (s x - sQ) / 2, ⟨hr, ?_, Set.support_indicator_subset, ?_, ?_⟩, ?_⟩
  · exact (aestronglyMeasurable_indicator_iff (measurableSet_cube c r)).mpr
      ((hs_int.sub (integrableOn_const hQ.ne)).div_const 2).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx, abs_div, abs_two, div_le_one two_pos]
      exact (abs_sub _ _).trans (by linarith [abs_sgn_le (f x - m)])
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  · rw [integral_indicator (measurableSet_cube c r), integral_div,
      setAverage_sub_setAverage hQ.ne, zero_div]
  · have hprod : ∀ x, (s x - sQ) / 2 * f x = (|f x - m| + m * s x - sQ * f x) / 2 := fun x ↦ by
      rw [← sgn_mul_self (f x - m)]; ring
    have hind : ∀ x, Q.indicator (fun x ↦ (s x - sQ) / 2) x * f x =
        Q.indicator (fun x ↦ (|f x - m| + m * s x - sQ * f x) / 2) x := fun x ↦ by
      by_cases hx : x ∈ Q
      · rw [indicator_of_mem hx, indicator_of_mem hx, hprod]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    have hI1 : IntegrableOn (fun x ↦ |f x - m| + m * s x) Q := hfm.add (hs_int.const_mul m)
    rw [integral_congr_ae (ae_of_all _ hind), integral_indicator (measurableSet_cube c r),
      integral_div, integral_sub hI1 (hf.const_mul sQ),
      integral_add hfm (hs_int.const_mul m), integral_const_mul, integral_const_mul, hsQ_eq,
      hm_eq]
    ring

end BMO
