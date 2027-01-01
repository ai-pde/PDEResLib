import Mathlib.Basic.NNReal.Defs

/-!
# The Sobolev conjugate exponent

The Sobolev conjugate `p* = np/(n - p)` of an exponent `1 ≤ p < n` in dimension `n`, characterized
by `1/p* = 1/p - 1/n`. It is the target exponent of the Gagliardo–Nirenberg–Sobolev inequality
`‖u‖_{L^{p*}} ≤ C ‖Du‖_{Lᵖ}` (`Sobolev/Embeddings/SobolevInequality/Basic.lean`).

## Main definitions

* `PDEResLib.sobolevConjugate n p`: `p* = np/(n - p)` in `ℝ≥0` (junk value `0` for `n ≤ p`).

## Main results

* `PDEResLib.inv_sobolevConjugate`: `(p* : ℝ)⁻¹ = p⁻¹ - n⁻¹` for `0 < p < n`, the form of the
  hypothesis of Mathlib's Gagliardo–Nirenberg–Sobolev inequality
  (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`).
* `PDEResLib.coe_sobolevConjugate`, `PDEResLib.sobolevConjugate_pos`,
  `PDEResLib.lt_sobolevConjugate` (`p < p*`), `PDEResLib.sobolevConjugate_one` (`1* = n/(n-1)`)
  and `PDEResLib.sobolevConjugate_of_le` (the junk value).
* `PDEResLib.exists_le_sobolevConjugate`: every `r` with `1/p - 1/n < 1/r` satisfies `r ≤ s*` for
  some `1 ≤ s ≤ p`, `s < n`.

## Implementation notes

The exponent lives in `ℝ≥0`, the type of the exponents `p p'` of Mathlib's
Gagliardo–Nirenberg–Sobolev inequality, so that `inv_sobolevConjugate` is literally its
hypothesis `(p' : ℝ)⁻¹ = p⁻¹ - n⁻¹`; it is coerced to `ℝ≥0∞` in `eLpNorm`.
-/

open scoped NNReal

namespace PDEResLib

/-- The **Sobolev conjugate** `p* = np/(n - p)` of an exponent `p < n` in dimension `n`, so that
`1/p* = 1/p - 1/n` (`PDEResLib.inv_sobolevConjugate`). The value for `n ≤ p` is `0`. -/
noncomputable def sobolevConjugate (n : ℕ) (p : ℝ≥0) : ℝ≥0 :=
  n * p / (n - p)

variable {n : ℕ} {p : ℝ≥0}

/-- The junk value: `p* = 0` for `n ≤ p`. -/
theorem sobolevConjugate_of_le (h : (n : ℝ≥0) ≤ p) : sobolevConjugate n p = 0 := by
  simp [sobolevConjugate, tsub_eq_zero_of_le h]

/-- `p* = np/(n - p)` in `ℝ`, for `p ≤ n`. -/
theorem coe_sobolevConjugate (h : p ≤ n) :
    (sobolevConjugate n p : ℝ) = n * p / (n - p) := by
  rw [sobolevConjugate, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast]

/-- **The defining relation** `1/p* = 1/p - 1/n`, for `0 < p < n`, in the form of the hypothesis
of Mathlib's Gagliardo–Nirenberg–Sobolev inequality. -/
theorem inv_sobolevConjugate (hp : 0 < p) (h : p < n) :
    (sobolevConjugate n p : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  have hp' : (0 : ℝ) < p := hp
  have hpn : (p : ℝ) < n := by exact_mod_cast h
  have hn : (0 : ℝ) < n := hp'.trans hpn
  rw [coe_sobolevConjugate h.le]
  field_simp

/-- `p* > 0` for `0 < p < n`. -/
theorem sobolevConjugate_pos (hp : 0 < p) (h : p < n) : 0 < sobolevConjugate n p := by
  have hpn : (p : ℝ) < n := by exact_mod_cast h
  rw [← NNReal.coe_pos, coe_sobolevConjugate h.le]
  exact div_pos (mul_pos ((NNReal.coe_pos.2 hp).trans hpn) hp) (sub_pos.2 hpn)

/-- `p < p*` for `0 < p < n`. -/
theorem lt_sobolevConjugate (hp : 0 < p) (h : p < n) : p < sobolevConjugate n p := by
  have hp' : (0 : ℝ) < p := hp
  have hpn : (p : ℝ) < n := by exact_mod_cast h
  rw [← NNReal.coe_lt_coe, coe_sobolevConjugate h.le, lt_div_iff₀ (sub_pos.2 hpn)]
  nlinarith

/-- **Subcritical exponents lie below a Sobolev conjugate**: for `n ≥ 2`, `1 ≤ p`, `0 < r` and
`1/p - 1/n < 1/r`, there is `1 ≤ s ≤ p` with `s < n` and `r ≤ s*` (`s = max 1 (nr/(n + r))`). -/
theorem exists_le_sobolevConjugate {p r : ℝ≥0} (hn : 2 ≤ n) (hp : 1 ≤ p) (hr : 0 < r)
    (hpr : 1 / (p : ℝ) - 1 / (n : ℝ) < 1 / (r : ℝ)) :
    ∃ s : ℝ≥0, 1 ≤ s ∧ s ≤ p ∧ s < n ∧ r ≤ sobolevConjugate n s := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0 : (0 : ℝ) < r := hr
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hnr : ((n * r / (n + r) : ℝ≥0) : ℝ) = n * r / (n + r) := by push_cast; rfl
  have hsn : max 1 (n * r / (n + r)) < (n : ℝ≥0) := by
    refine max_lt (by exact_mod_cast hn) ?_
    rw [← NNReal.coe_lt_coe, hnr, NNReal.coe_natCast, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨max 1 (n * r / (n + r)), le_max_left _ _, max_le hp ?_, hsn, ?_⟩
  · rw [sub_lt_iff_lt_add, div_add_div _ _ hr0.ne' hn0.ne', div_lt_div_iff₀ hp0 (by positivity)]
      at hpr
    rw [← NNReal.coe_le_coe, hnr, div_le_iff₀ (by positivity)]
    linarith
  · have h : ((n * r / (n + r) : ℝ≥0) : ℝ) ≤ (max 1 (n * r / (n + r)) : ℝ≥0) :=
      NNReal.coe_le_coe.2 (le_max_right _ _)
    rw [hnr, div_le_iff₀ (by positivity)] at h
    rw [← NNReal.coe_le_coe, coe_sobolevConjugate hsn.le,
      le_div_iff₀ (sub_pos.2 (by exact_mod_cast hsn))]
    linarith

/-- The Sobolev conjugate of `1` is `n/(n - 1)`, the Hölder conjugate of `n`. -/
theorem sobolevConjugate_one (n : ℕ) : sobolevConjugate n 1 = n / (n - 1) := by
  simp [sobolevConjugate]

end PDEResLib
