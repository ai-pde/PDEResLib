import PDEResLib.Toolkit.ODE.AbsolutelyContinuous

/-!
# Grönwall's inequality, integral form

Let `β ≥ 0` be integrable on `[a, b]` and let `φ` satisfy the integral inequality

  `φ t ≤ α t + ∫_a^t β s φ s ds`   for all `t ∈ [a, b]`

(with `β φ` integrable). Then for `t ∈ [a, b]`

  `φ t ≤ α t + ∫_a^t α s β s exp (∫_s^t β) ds`

(if `α β` is integrable), and if `α` is monotone, `φ t ≤ α t exp (∫_a^t β)`. No continuity or
sign condition on `φ` or `α` is assumed, and `β` only needs to be nonnegative a.e.

## Main results

* `PDEResLib.le_add_integral_mul_exp_of_le_add_integral_mul`: Grönwall's inequality (integral form)
  with a general `α`.
* `PDEResLib.le_mul_exp_of_le_add_integral_mul`: the case of a monotone `α`,
  `φ t ≤ α t exp (∫_a^t β)`; `PDEResLib.le_mul_exp_of_le_add_integral_mul_const` for a constant `α`.
* `PDEResLib.nonpos_of_le_integral_mul`: `φ ≤ ∫_a^t β φ` implies `φ ≤ 0` (uniqueness arguments).

## Implementation notes

The differential Grönwall inequalities are in `Toolkit/ODE/Inequalities/GronwallInequalities.lean`
and Mathlib's `Mathlib/Analysis/ODE/Gronwall.lean` (`gronwallBound`). The proof here applies
Grönwall's inequality for absolutely continuous functions
(`Gronwall.mul_exp_neg_integral_sub_le_of_ae_deriv_le`) to `R t = c + ∫_a^t β φ`, whose derivative
is `β φ ≤ β R + (α - c) β` almost everywhere.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace PDEResLib

variable {φ α β : ℝ → ℝ} {a b : ℝ}

/-- The core estimate: if `φ t ≤ c + γ t + ∫_a^t β φ`, then `R t = c + ∫_a^t β φ` satisfies
`R' ≤ β R + γ β`, hence `R b e^{-∫_a^b β} - c ≤ ∫_a^b γ β e^{-∫_a^s β} ds`. -/
private theorem add_integral_mul_exp_neg_sub_le {γ : ℝ → ℝ} {c : ℝ} (hab : a ≤ b)
    (hβ : IntervalIntegrable β volume a b) (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s ↦ β s * φ s) volume a b)
    (hγβ : IntervalIntegrable (fun s ↦ γ s * β s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ c + γ t + ∫ s in a..t, β s * φ s) :
    (c + ∫ s in a..b, β s * φ s) * Real.exp (-∫ s in a..b, β s) - c ≤
      ∫ s in a..b, γ s * β s * Real.exp (-∫ r in a..s, β r) := by
  have h := Gronwall.mul_exp_neg_integral_sub_le_of_ae_deriv_le hab
    ((contDiffOn_const (c := c)).absolutelyContinuousOnInterval.fun_add
      (hβφ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)) hβ hγβ (by
    filter_upwards [ae_restrict_of_ae hβφ.ae_hasDerivAt_integral, hβ0,
      ae_restrict_mem measurableSet_Icc] with x hx hβx hxI
    rw [((hx (Icc_subset_uIcc hxI) a left_mem_uIcc).const_add c).deriv]
    linarith [mul_le_mul_of_nonneg_left (hφ x hxI) hβx])
  simpa using h

/-- **Grönwall's inequality (integral form).** Let `β ≥ 0` a.e. on `[a, b]` be integrable, and let
`φ t ≤ α t + ∫_a^t β s φ s ds` for `t ∈ [a, b]`, with `β φ` and `α β` integrable on `[a, b]`. Then
`φ t ≤ α t + ∫_a^t α s β s exp (∫_s^t β) ds` for `t ∈ [a, b]`. -/
theorem le_add_integral_mul_exp_of_le_add_integral_mul (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s ↦ β s * φ s) volume a b)
    (hαβ : IntervalIntegrable (fun s ↦ α s * β s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ α t + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have h := add_integral_mul_exp_neg_sub_le (c := 0) ht.1 (hβ.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hβ0)
    (hβφ.mono_set hsub) (hαβ.mono_set hsub) fun s hs ↦ by simpa using hφ s ⟨hs.1, hs.2.trans ht.2⟩
  have hexp : ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) =
      Real.exp (∫ s in a..t, β s) * ∫ s in a..t, α s * β s * Real.exp (-∫ r in a..s, β r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← intervalIntegral.integral_interval_sub_left (hβ.mono_set hsub)
      (hβ.mono_set ((uIcc_subset_uIcc left_mem_uIcc hs).trans hsub)), sub_eq_add_neg, Real.exp_add]
    ring
  rw [zero_add, sub_zero, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)] at h
  linarith [hφ t ht]

/-- **Grönwall's inequality (integral form), monotone `α`.** Let `β ≥ 0` a.e. on `[a, b]` be
integrable, `α` monotone on `[a, b]`, and `φ t ≤ α t + ∫_a^t β s φ s ds` for `t ∈ [a, b]`, with
`β φ` integrable. Then `φ t ≤ α t exp (∫_a^t β)` for `t ∈ [a, b]`. -/
theorem le_mul_exp_of_le_add_integral_mul (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s ↦ β s * φ s) volume a b) (hα : MonotoneOn α (Icc a b))
    (hφ : ∀ t ∈ Icc a b, φ t ≤ α t + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ α t * Real.exp (∫ s in a..t, β s) := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have h := add_integral_mul_exp_neg_sub_le (c := α t) (γ := 0) ht.1 (hβ.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hβ0)
    (hβφ.mono_set hsub) (by simp) fun s hs ↦ (hφ s ⟨hs.1, hs.2.trans ht.2⟩).trans (by
      simpa using hα ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
  simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, sub_nonpos] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  exact (hφ t ht).trans h

/-- **Grönwall's inequality (integral form), constant `α`**: if `φ t ≤ C + ∫_a^t β s φ s ds` on
`[a, b]`, with `β ≥ 0` a.e. integrable and `β φ` integrable, then `φ t ≤ C exp (∫_a^t β)`. -/
theorem le_mul_exp_of_le_add_integral_mul_const {C : ℝ} (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s ↦ β s * φ s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ C + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ C * Real.exp (∫ s in a..t, β s) :=
  le_mul_exp_of_le_add_integral_mul (α := fun _ ↦ C) hβ hβ0 hβφ monotoneOn_const hφ ht

/-- **Grönwall's inequality, homogeneous case**: if `φ t ≤ ∫_a^t β s φ s ds` on `[a, b]`, with
`β ≥ 0` a.e. integrable and `β φ` integrable, then `φ ≤ 0` on `[a, b]`. -/
theorem nonpos_of_le_integral_mul (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s ↦ β s * φ s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) : φ t ≤ 0 := by
  simpa using le_mul_exp_of_le_add_integral_mul_const (C := 0) hβ hβ0 hβφ
    (fun s hs ↦ by simpa using hφ s hs) ht

end PDEResLib
