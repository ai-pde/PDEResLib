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

/-- The Sobolev conjugate of `1` is `n/(n - 1)`, the Hölder conjugate of `n`. -/
theorem sobolevConjugate_one (n : ℕ) : sobolevConjugate n 1 = n / (n - 1) := by
  simp [sobolevConjugate]

end PDEResLib
