import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The profile of the extension problem for the fractional Laplacian
 For `0 < s < 1` the function `Φ_s(r) = Γ(s)⁻¹ ∫_0^∞ t^{s−1} e^{−t − r²/(4t)} dt` is the decaying
solution of `(r^{1−2s} Φ')' = r^{1−2s} Φ` with `Φ(0) = 1`. The substitution `t ↦ r²/(4t)` exchanges
`s` and `−s`, and this turns the derivative into the profile of the exponent `1 − s`: `r^{1−2s}
Φ_s'(r) = −c_s Φ_{1−s}(r)`, `c_s = 2^{1−2s} Γ(1 − s) / Γ(s)`. Since `c_s c_{1−s} = 1`, using this
twice gives the equation, and at `r = 0` it gives the weighted normal derivative. The function is a
multiple of `r^s K_s(r)`, but no Bessel functions are used.

## Main definitions

* `extensionProfile s`: the function `Φ_s`.
* `extensionConst s`: the constant `c_s`.

## Main results

* `extensionProfile_zero`, `extensionProfile_pos`, `extensionProfile_le_one`,
  `continuous_extensionProfile`, `extensionProfile_le_exp`: elementary properties.
* `hasDerivAt_extensionProfile`: `Φ_s'(r) = −c_s r^{2s−1} Φ_{1−s}(r)`.
* `hasDerivAt_rpow_mul_deriv_extensionProfile`: the differential equation.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEResLib

variable {s a r : ℝ}

/-! ### The integral `∫ t^{s−1} e^{−(t + a/t)} dt` -/

/-- The integral `∫_0^∞ t^{s−1} e^{−(t + a/t)} dt`. -/
def subordinationIntegral (s a : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(t + a / t))

/-- Measurability of the integrand. -/
theorem aestronglyMeasurable_subordination (s a : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t + a / t))) μ :=
  (by fun_prop : Measurable fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t + a / t))).aestronglyMeasurable

/-- The integrand is dominated by the integrand of the Gamma function, for `a ≥ 0`. -/
theorem norm_subordination_le (s : ℝ) (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    ‖t ^ (s - 1) * Real.exp (-(t + a / t))‖ ≤ Real.exp (-t) * t ^ (s - 1) := by
  rw [Real.norm_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  have : 0 ≤ a / t := by positivity
  linarith

/-- The integrand is integrable for `s > 0`, `a ≥ 0`. -/
theorem integrableOn_subordination (hs : 0 < s) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t + a / t))) (Ioi 0) :=
  (Real.GammaIntegral_convergent hs).mono' (aestronglyMeasurable_subordination s a _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ ht ↦ norm_subordination_le s ha ht))

/-- The integrand after the substitution `t ↦ a / t`. -/
theorem subordination_substitution (s : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • (a * ((a * t ^ (-1 : ℝ)) ^ (s - 1) *
      Real.exp (-(a * t ^ (-1 : ℝ) + a / (a * t ^ (-1 : ℝ)))))) =
        a ^ s * (t ^ (-s - 1) * Real.exp (-(t + a / t))) := by
  have h1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
  have h2 : a / (a * t⁻¹) = t := by field_simp
  rw [h1, h2, Real.mul_rpow ha.le (by positivity), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
    smul_eq_mul, abs_neg, abs_one, one_mul, ← div_eq_mul_inv, add_comm (a / t)]
  have h3 : a * a ^ (s - 1) = a ^ s := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne', sub_add_cancel]
  have h4 : t ^ ((-1 : ℝ) - 1) * t ^ (-(s - 1)) = t ^ (-s - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [← h3, ← h4]
  ring

/-- **The substitution `t ↦ a / t`**: `K_s(a) = a^s K_{−s}(a)`. -/
theorem subordinationIntegral_eq (s : ℝ) (ha : 0 < a) :
    subordinationIntegral s a = a ^ s * subordinationIntegral (-s) a := by
  have h1 := integral_comp_rpow_Ioi
    (fun y : ℝ ↦ a * ((a * y) ^ (s - 1) * Real.exp (-(a * y + a / (a * y)))))
    (neg_ne_zero.2 one_ne_zero)
  have h2 := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t + a / t))) 0 ha
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at h2
  rw [subordinationIntegral, ← h2, ← h1, subordinationIntegral, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ subordination_substitution s ha ht

/-- The integrand is integrable for `s < 0`, `a > 0`. -/
theorem integrableOn_subordination_of_neg (hs : s < 0) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t + a / t))) (Ioi 0) := by
  have h1 := integrableOn_subordination (neg_pos.2 hs) ha.le
  have h2 : IntegrableOn (fun y : ℝ ↦ a * ((a * y) ^ (-s - 1) *
      Real.exp (-(a * y + a / (a * y))))) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ t ^ (-s - 1) * Real.exp (-(t + a / t))) 0 ha).2 (by rwa [mul_zero])
    exact this.const_mul a
  have h3 := (integrableOn_Ioi_comp_rpow_iff _ (neg_ne_zero.2 one_ne_zero)).2 h2
  have h4 : IntegrableOn (fun t : ℝ ↦ a ^ (-s) * (t ^ (-(-s) - 1) * Real.exp (-(t + a / t))))
      (Ioi 0) := h3.congr_fun (fun t ht ↦ subordination_substitution (-s) ha ht) measurableSet_Ioi
  have h5 := h4.const_mul (a ^ (-s))⁻¹
  refine IntegrableOn.congr_fun h5 (fun t _ ↦ ?_) measurableSet_Ioi
  rw [neg_neg, inv_mul_cancel_left₀ (by positivity)]

/-- **The derivative in `a`**: `K_s'(a) = −K_{s−1}(a)` for `0 < s < 1` and `a > 0`. -/
theorem hasDerivAt_subordinationIntegral (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    HasDerivAt (subordinationIntegral s) (-subordinationIntegral (s - 1) a) a := by
  have hbi := integrableOn_subordination_of_neg (s := s - 1) (by linarith) (half_pos ha)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun a t ↦ t ^ (s - 1) * Real.exp (-(t + a / t)))
    (F' := fun a t ↦ -(t ^ (s - 1 - 1) * Real.exp (-(t + a / t))))
    (bound := fun t ↦ t ^ (s - 1 - 1) * Real.exp (-(t + a / 2 / t)))
    (Ioi_mem_nhds (half_lt_self ha))
    (.of_forall fun b ↦ aestronglyMeasurable_subordination s b _)
    (integrableOn_subordination hs ha.le) (aestronglyMeasurable_subordination (s - 1) a _).neg
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht b hb ↦ ?_)) hbi
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht b _ ↦ ?_))
  · have := h.2
    rw [integral_neg] at this
    exact this
  · have ht : 0 < t := ht
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    have hb : a / 2 < b := hb
    gcongr
  · have ht : 0 < t := ht
    have h1 : HasDerivAt (fun b : ℝ ↦ -(t + b / t)) (-(1 / t)) b :=
      (((hasDerivAt_id b).div_const t).const_add t).neg
    have h2 := (h1.exp).const_mul (t ^ (s - 1))
    have e : t ^ (s - 1) * (Real.exp (-(t + b / t)) * -(1 / t)) =
        -(t ^ (s - 1 - 1) * Real.exp (-(t + b / t))) := by
      rw [Real.rpow_sub_one ht.ne' (s - 1)]
      ring
    rwa [e] at h2

/-! ### The profile -/

/-- **The profile of the extension problem**,
`Φ_s(r) = Γ(s)⁻¹ ∫_0^∞ t^{s−1} e^{−t − r²/(4t)} dt`. -/
def extensionProfile (s r : ℝ) : ℝ := (Real.Gamma s)⁻¹ * subordinationIntegral s (r ^ 2 / 4)

/-- The constant `c_s = 2^{1−2s} Γ(1 − s) / Γ(s)` of the extension problem. -/
def extensionConst (s : ℝ) : ℝ := 2 ^ (1 - 2 * s) * Real.Gamma (1 - s) / Real.Gamma s

/-- The constant `c_s` is positive for `0 < s < 1`. -/
theorem extensionConst_pos (hs : 0 < s) (hs1 : s < 1) : 0 < extensionConst s := by
  have h1 := Real.Gamma_pos_of_pos hs
  have h2 := Real.Gamma_pos_of_pos (sub_pos.2 hs1)
  rw [extensionConst]
  positivity

/-- `c_s c_{1−s} = 1`. -/
theorem extensionConst_mul (hs : 0 < s) (hs1 : s < 1) :
    extensionConst s * extensionConst (1 - s) = 1 := by
  have h1 := (Real.Gamma_pos_of_pos hs).ne'
  have h2 := (Real.Gamma_pos_of_pos (sub_pos.2 hs1)).ne'
  have h3 : (2 : ℝ) ^ (1 - 2 * s) * 2 ^ (1 - 2 * (1 - s)) = 1 := by
    rw [← Real.rpow_add two_pos, show 1 - 2 * s + (1 - 2 * (1 - s)) = 0 by ring, Real.rpow_zero]
  rw [extensionConst, extensionConst, sub_sub_cancel]
  field_simp
  exact h3

/-- `Φ_s(0) = 1`. -/
theorem extensionProfile_zero (hs : 0 < s) : extensionProfile s 0 = 1 := by
  have h : subordinationIntegral s (0 ^ 2 / 4) = Real.Gamma s := by
    rw [subordinationIntegral, Real.Gamma_eq_integral hs]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [mul_comm]
  rw [extensionProfile, h, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hs).ne']

/-- The profile is even. -/
theorem extensionProfile_neg (s r : ℝ) : extensionProfile s (-r) = extensionProfile s r := by
  rw [extensionProfile, extensionProfile, neg_sq]

/-- The profile is nonnegative. -/
theorem extensionProfile_nonneg (hs : 0 < s) (r : ℝ) : 0 ≤ extensionProfile s r :=
  mul_nonneg (inv_nonneg.2 (Real.Gamma_pos_of_pos hs).le)
    (setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)

/-- **The profile is continuous** on `ℝ`. -/
theorem continuous_extensionProfile (hs : 0 < s) : Continuous (extensionProfile s) := by
  refine continuous_const.mul (continuous_of_dominated
    (F := fun r t ↦ t ^ (s - 1) * Real.exp (-(t + r ^ 2 / 4 / t)))
    (fun r ↦ aestronglyMeasurable_subordination s _ _)
    (fun r ↦ (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦
      norm_subordination_le s (by positivity) ht)) (Real.GammaIntegral_convergent hs)
    (.of_forall fun t ↦ by fun_prop))

/-- The profile is decreasing in `|r|`. -/
theorem extensionProfile_anti (hs : 0 < s) {r₁ r₂ : ℝ} (h : |r₁| ≤ |r₂|) :
    extensionProfile s r₂ ≤ extensionProfile s r₁ := by
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_subordination hs (by positivity)) (integrableOn_subordination hs (by positivity))
    measurableSet_Ioi fun t ht ↦ ?_) (inv_nonneg.2 (Real.Gamma_pos_of_pos hs).le)
  have ht : 0 < t := ht
  have h1 : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq.2 h
  gcongr

/-- `Φ_s ≤ 1`. -/
theorem extensionProfile_le_one (hs : 0 < s) (r : ℝ) : extensionProfile s r ≤ 1 :=
  (extensionProfile_anti hs (by simp)).trans_eq (extensionProfile_zero hs)

/-- **Exponential decay**: `Φ_s(r) ≤ 2^s e^{−r/2}`. -/
theorem extensionProfile_le_exp (hs : 0 < s) (r : ℝ) :
    extensionProfile s r ≤ 2 ^ s * Real.exp (-(r / 2)) := by
  have hG := Real.Gamma_pos_of_pos hs
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hs one_half_pos
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(1 / 2 * t))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h1
    exact absurd h1 (by positivity)
  have h2 : subordinationIntegral s (r ^ 2 / 4) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-(r / 2)) * (t ^ (s - 1) * Real.exp (-(1 / 2 * t))) := by
    refine setIntegral_mono_on (integrableOn_subordination hs (by positivity)) (hi.const_mul _)
      measurableSet_Ioi fun t ht ↦ ?_
    have ht : 0 < t := ht
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h3 : r / 2 ≤ t / 2 + r ^ 2 / 4 / t := by
      rw [div_add_div _ _ two_ne_zero ht.ne', div_le_div_iff₀ two_pos (by positivity)]
      nlinarith [sq_nonneg (t - r)]
    linarith
  rw [integral_const_mul, h1] at h2
  have h4 : (1 / (1 / 2 : ℝ)) ^ s = 2 ^ s := by norm_num
  rw [h4] at h2
  calc extensionProfile s r ≤ (Real.Gamma s)⁻¹ * (Real.exp (-(r / 2)) * (2 ^ s * Real.Gamma s)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hG.le)
    _ = 2 ^ s * Real.exp (-(r / 2)) := by field_simp

/-- Quadratic decay: `r² Φ_s(r) ≤ 8 · 2^s` for `r ≥ 0`. -/
theorem sq_mul_extensionProfile_le (hs : 0 < s) (hr : 0 ≤ r) :
    r ^ 2 * extensionProfile s r ≤ 8 * 2 ^ s := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ r / 2)
  have h2 : r ^ 2 ≤ 8 * Real.exp (r / 2) := by nlinarith
  calc r ^ 2 * extensionProfile s r
      ≤ 8 * Real.exp (r / 2) * (2 ^ s * Real.exp (-(r / 2))) :=
        mul_le_mul h2 (extensionProfile_le_exp hs r) (extensionProfile_nonneg hs r) (by positivity)
    _ = 8 * 2 ^ s * (Real.exp (r / 2) * Real.exp (-(r / 2))) := by ring
    _ = 8 * 2 ^ s := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The derivative of the profile**: `Φ_s'(r) = −c_s r^{2s−1} Φ_{1−s}(r)` for `r > 0`. -/
theorem hasDerivAt_extensionProfile (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    HasDerivAt (extensionProfile s)
      (-(extensionConst s * r ^ (2 * s - 1) * extensionProfile (1 - s) r)) r := by
  have ha : 0 < r ^ 2 / 4 := by positivity
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 4) (r / 2) r := by
    have := (hasDerivAt_pow 2 r).div_const 4
    convert this using 1
    push_cast
    ring
  have h2 := ((hasDerivAt_subordinationIntegral hs hs1 ha).comp r h1).const_mul (Real.Gamma s)⁻¹
  have h3 : subordinationIntegral (s - 1) (r ^ 2 / 4) =
      (r ^ 2 / 4) ^ (s - 1) * subordinationIntegral (1 - s) (r ^ 2 / 4) := by
    rw [subordinationIntegral_eq (s - 1) ha, neg_sub]
  have h4 : (r ^ 2 / 4) ^ (s - 1) * (r / 2) = 2 ^ (1 - 2 * s) * r ^ (2 * s - 1) := by
    have e1 : r ^ 2 / 4 = (r / 2) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      ring
    rw [e1, ← Real.rpow_mul (by positivity), ← Real.rpow_add_one (by positivity),
      show 2 * (s - 1) + 1 = 2 * s - 1 by ring, Real.div_rpow hr.le zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, neg_sub, mul_comm]
  have h5 := (Real.Gamma_pos_of_pos (sub_pos.2 hs1)).ne'
  have e : (Real.Gamma s)⁻¹ * (-subordinationIntegral (s - 1) (r ^ 2 / 4) * (r / 2)) =
      -(extensionConst s * r ^ (2 * s - 1) * extensionProfile (1 - s) r) := by
    rw [h3, extensionConst, extensionProfile]
    calc _ = -((Real.Gamma s)⁻¹ * ((r ^ 2 / 4) ^ (s - 1) * (r / 2)) *
          subordinationIntegral (1 - s) (r ^ 2 / 4)) := by ring
      _ = _ := by
        rw [h4]
        field_simp
  rwa [e] at h2

/-- **The weighted derivative of the profile**: `r^{1−2s} Φ_s'(r) = −c_s Φ_{1−s}(r)` for `r > 0`. -/
theorem rpow_mul_deriv_extensionProfile (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    r ^ (1 - 2 * s) * deriv (extensionProfile s) r =
      -(extensionConst s * extensionProfile (1 - s) r) := by
  have h : r ^ (1 - 2 * s) * r ^ (2 * s - 1) = 1 := by
    rw [← Real.rpow_add hr, show 1 - 2 * s + (2 * s - 1) = 0 by ring, Real.rpow_zero]
  rw [(hasDerivAt_extensionProfile hs hs1 hr).deriv]
  linear_combination -(extensionConst s * extensionProfile (1 - s) r) * h

/-- **The differential equation of the profile**: `(r^{1−2s} Φ_s')' = r^{1−2s} Φ_s` for `r > 0`. -/
theorem hasDerivAt_rpow_mul_deriv_extensionProfile (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    HasDerivAt (fun r ↦ r ^ (1 - 2 * s) * deriv (extensionProfile s) r)
      (r ^ (1 - 2 * s) * extensionProfile s r) r := by
  have h1 := ((hasDerivAt_extensionProfile (s := 1 - s) (by linarith) (by linarith) hr).const_mul
    (extensionConst s)).neg
  have h2 := extensionConst_mul hs hs1
  rw [sub_sub_cancel, show 2 * (1 - s) - 1 = 1 - 2 * s by ring] at h1
  have e : -(extensionConst s *
      -(extensionConst (1 - s) * r ^ (1 - 2 * s) * extensionProfile s r)) =
      r ^ (1 - 2 * s) * extensionProfile s r := by
    linear_combination r ^ (1 - 2 * s) * extensionProfile s r * h2
  rw [e] at h1
  exact h1.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦
    rpow_mul_deriv_extensionProfile hs hs1 ht)

end PDEResLib
