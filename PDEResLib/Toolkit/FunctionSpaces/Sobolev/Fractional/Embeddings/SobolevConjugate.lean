import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Conjugate
import Mathlib.Basic.ENNReal.Basic

/-!
# The fractional Sobolev conjugate exponent

The fractional Sobolev conjugate `p*_s = np/(n - sp)` of an exponent `p` with `sp < n` in
dimension `n`, characterized by `1/p*_s = 1/p - s/n`. It is the target exponent of the fractional
Sobolev inequality `‖u‖_{L^{p*_s}} ≤ C [u]_{W^{s,p}}`
(`Sobolev/Fractional/Embeddings/SobolevInequality.lean`), and it extends Core's Sobolev conjugate
`sobolevConjugate n p = np/(n - p)` (`Sobolev/Embeddings/SobolevInequality/Conjugate.lean`) to real
orders `s`.

## Main definitions

* `PDEResLib.fracSobolevConjugate n s p`: `p*_s = np/(n - sp)` in `ℝ≥0` (junk value `0` for
  `n ≤ sp`).

## Main results

* `PDEResLib.inv_fracSobolevConjugate`: `(p*_s : ℝ)⁻¹ = p⁻¹ - s/n` for `0 < p`, `0 ≤ s`, `sp < n`.
* `PDEResLib.fracSobolevConjugate_one`: `fracSobolevConjugate n 1 p = sobolevConjugate n p`.
* `PDEResLib.coe_fracSobolevConjugate`, `coe_fracSobolevConjugate_eq_ofReal`,
  `fracSobolevConjugate_pos`, `le_fracSobolevConjugate` (`p ≤ p*_s`), `lt_fracSobolevConjugate`
  (`p < p*_s` for `s > 0`), `fracSobolevConjugate_zero` (`p*_0 = p`) and
  `fracSobolevConjugate_of_le` (the junk value).

## Implementation notes

As Core's `sobolevConjugate`, the exponent lives in `ℝ≥0` and is coerced to `ℝ≥0∞` in `eLpNorm`.
It is defined as `Real.toNNReal (np/(n - sp))`, so that its coercion to `ℝ≥0∞` is
`ENNReal.ofReal (np/(n - sp))` by definition, and the value for `sp ≥ n` is `0`. The order `s` is
real, as in `fracDiffENorm`; for `s < 0` the formula is kept (it is not a junk value).
-/

open scoped NNReal ENNReal

namespace PDEResLib

/-! ### The fractional Sobolev conjugate -/

section Conjugate

/-- The **fractional Sobolev conjugate** `p*_s = np/(n - sp)` of an exponent `p` with `sp < n`,
in dimension `n`, so that `1/p*_s = 1/p - s/n` (`PDEResLib.inv_fracSobolevConjugate`). The value
for `n ≤ sp` is `0`. For `s = 1` it is Core's `sobolevConjugate` (`fracSobolevConjugate_one`). -/
noncomputable def fracSobolevConjugate (n : ℕ) (s : ℝ) (p : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (n * p / (n - s * p))

variable {n : ℕ} {s : ℝ} {p : ℝ≥0}

/-- The junk value: `p*_s = 0` for `n ≤ sp`. -/
theorem fracSobolevConjugate_of_le (h : (n : ℝ) ≤ s * p) : fracSobolevConjugate n s p = 0 := by
  rw [fracSobolevConjugate, Real.toNNReal_eq_zero]
  exact div_nonpos_iff.2 (Or.inl ⟨by positivity, by linarith⟩)

/-- `p*_s = np/(n - sp)` in `ℝ`, for `sp < n`. -/
theorem coe_fracSobolevConjugate (h : s * p < n) :
    (fracSobolevConjugate n s p : ℝ) = n * p / (n - s * p) :=
  Real.coe_toNNReal _ (div_nonneg (by positivity) (by linarith))

/-- The coercion of `p*_s` to `ℝ≥0∞` is `ENNReal.ofReal (np/(n - sp))` (for all `n, s, p`). -/
theorem coe_fracSobolevConjugate_eq_ofReal :
    (fracSobolevConjugate n s p : ℝ≥0∞) = ENNReal.ofReal (n * p / (n - s * p)) :=
  rfl

/-- **The defining relation** `1/p*_s = 1/p - s/n`, for `0 < p`, `0 ≤ s` and `sp < n`. -/
theorem inv_fracSobolevConjugate (hp : 0 < p) (hs : 0 ≤ s) (h : s * p < n) :
    (fracSobolevConjugate n s p : ℝ)⁻¹ = (p : ℝ)⁻¹ - s / n := by
  have hp' : (0 : ℝ) < p := hp
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h
  have hd : (0 : ℝ) < n - s * p := by linarith
  rw [coe_fracSobolevConjugate h]
  field_simp

/-- `p*_s > 0` for `0 < p`, `0 ≤ s` and `sp < n`. -/
theorem fracSobolevConjugate_pos (hp : 0 < p) (hs : 0 ≤ s) (h : s * p < n) :
    0 < fracSobolevConjugate n s p := by
  have hp' : (0 : ℝ) < p := hp
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h
  rw [← NNReal.coe_pos, coe_fracSobolevConjugate h]
  exact div_pos (by positivity) (by linarith)

/-- `p ≤ p*_s` for `0 ≤ s` and `sp < n`. -/
theorem le_fracSobolevConjugate (hs : 0 ≤ s) (h : s * p < n) : p ≤ fracSobolevConjugate n s p := by
  have hd : (0 : ℝ) < n - s * p := by linarith
  rw [← NNReal.coe_le_coe, coe_fracSobolevConjugate h, le_div_iff₀ hd]
  have : (0 : ℝ) ≤ p * (s * p) := by positivity
  linarith

/-- `p < p*_s` for `0 < p`, `0 < s` and `sp < n`. -/
theorem lt_fracSobolevConjugate (hp : 0 < p) (hs : 0 < s) (h : s * p < n) :
    p < fracSobolevConjugate n s p := by
  have hp' : (0 : ℝ) < p := hp
  have hd : (0 : ℝ) < n - s * p := by linarith
  rw [← NNReal.coe_lt_coe, coe_fracSobolevConjugate h, lt_div_iff₀ hd]
  have : (0 : ℝ) < p * (s * p) := by positivity
  linarith

/-- The fractional Sobolev conjugate of order `0` is `p` itself (`n ≠ 0`). -/
theorem fracSobolevConjugate_zero (hn : n ≠ 0) (p : ℝ≥0) : fracSobolevConjugate n 0 p = p := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← NNReal.coe_inj, coe_fracSobolevConjugate (by simpa using Nat.pos_of_ne_zero hn), zero_mul,
    sub_zero]
  exact mul_div_cancel_left₀ _ hn'

/-- **Order one**: the fractional Sobolev conjugate of order `s = 1` is Core's Sobolev conjugate
`p* = np/(n - p)` (including the junk value `0` for `n ≤ p`). -/
theorem fracSobolevConjugate_one (n : ℕ) (p : ℝ≥0) :
    fracSobolevConjugate n 1 p = sobolevConjugate n p := by
  rcases lt_or_ge p (n : ℝ≥0) with h | h
  · have h' : (1 : ℝ) * p < n := by rw [one_mul]; exact_mod_cast h
    rw [← NNReal.coe_inj, coe_fracSobolevConjugate h', coe_sobolevConjugate h.le, one_mul]
  · have h' : (n : ℝ) ≤ 1 * p := by rw [one_mul]; exact_mod_cast h
    rw [fracSobolevConjugate_of_le h', sobolevConjugate_of_le h]

end Conjugate

end PDEResLib
