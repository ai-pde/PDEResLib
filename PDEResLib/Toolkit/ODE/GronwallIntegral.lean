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

The differential Grönwall inequalities are in `Toolkit/ODE/Inequalities/GronwallInequalities.lean` and Mathlib's
`Mathlib/Analysis/ODE/Gronwall.lean` (`gronwallBound`). The proof here uses Mathlib's calculus of
absolutely continuous functions: with `R t = ∫_a^t β φ` and `B t = ∫_a^t β`, the function
`R e^{-B}` is absolutely continuous (`e^{-B}` is, by domination,
`AbsolutelyContinuousOnInterval.of_dist_le_mul`) with derivative `β (φ - R) e^{-B} ≤ α β e^{-B}`
a.e., and the fundamental theorem of calculus for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) integrates the inequality.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace PDEResLib

variable {φ α β : ℝ → ℝ} {a b : ℝ}

/-- `|e^{-u} - e^{-v}| ≤ |u - v|` for `u, v ≥ 0`. -/
private theorem abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this hv hu (le_of_not_ge huv)
  have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.add_one_le_exp (-(v - u))
  have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; ring_nf
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h4]
  nlinarith [Real.exp_pos (-u)]

/-- The core estimate: with `R = ∫_a^· β φ` and `B = ∫_a^· β`,
`R b e^{-B b} ≤ ∫_a^b α β e^{-B}`, and `∫_a^b β e^{-B} = 1 - e^{-B b}`. -/
private theorem integral_mul_exp_neg_le_aux (hab : a ≤ b) (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s => β s * φ s) volume a b)
    (hαβ : IntervalIntegrable (fun s => α s * β s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ α t + ∫ s in a..t, β s * φ s) :
    (∫ s in a..b, β s * φ s) * Real.exp (-∫ s in a..b, β s) ≤
        ∫ s in a..b, α s * β s * Real.exp (-∫ r in a..s, β r) ∧
      ∫ s in a..b, β s * Real.exp (-∫ r in a..s, β r) = 1 - Real.exp (-∫ s in a..b, β s) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  set R : ℝ → ℝ := fun t => ∫ s in a..t, β s * φ s with hR
  set B : ℝ → ℝ := fun t => ∫ s in a..t, β s with hB
  set E : ℝ → ℝ := fun t => Real.exp (-B t) with hE
  have hRac : AbsolutelyContinuousOnInterval R a b :=
    hβφ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hBac : AbsolutelyContinuousOnInterval B a b :=
    hβ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hB0 : ∀ x ∈ Icc a b, 0 ≤ B x := fun x hx =>
    intervalIntegral.integral_nonneg_of_ae_restrict hx.1
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hx.2) hβ0)
  have hEac : AbsolutelyContinuousOnInterval E a b := by
    refine hBac.of_dist_le_mul zero_le_one fun x hx y hy => ?_
    rw [hu] at hx hy
    rw [one_mul, Real.dist_eq, Real.dist_eq]
    exact abs_exp_neg_sub_exp_neg_le (hB0 x hx) (hB0 y hy)
  have hEc : ContinuousOn E (uIcc a b) := hEac.continuousOn
  -- derivatives a.e.
  have hderiv : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt R (β x * φ x) x ∧
      HasDerivAt E (E x * -β x) x := by
    filter_upwards [hβφ.ae_hasDerivAt_integral, hβ.ae_hasDerivAt_integral] with x h1 h2 hx
    exact ⟨h1 hx a left_mem_uIcc, (h2 hx a left_mem_uIcc).neg.exp⟩
  -- `∫_a^b β E = 1 - E b`
  have hEFTC := hEac.integral_deriv_eq_sub
  have hdE : ∀ᵐ x ∂volume.restrict (Ι a b), deriv E x = -(β x * E x) := by
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [hderiv] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI)).2.deriv]
    ring
  have hβE : ∫ s in a..b, β s * E s = 1 - E b := by
    have h := hEFTC
    rw [intervalIntegral.integral_congr_ae_restrict hdE, intervalIntegral.integral_neg] at h
    have hEa : E a = 1 := by simp [hE, hB]
    linarith
  refine ⟨?_, hβE⟩
  -- the comparison for `F = R E`
  have hFac : AbsolutelyContinuousOnInterval (fun t => R t * E t) a b := hRac.fun_mul hEac
  have hFTC := hFac.integral_deriv_eq_sub
  have hRa : R a = 0 := by simp [hR]
  rw [hRa, zero_mul, sub_zero] at hFTC
  have hαβE : IntervalIntegrable (fun s => α s * β s * E s) volume a b := hαβ.mul_continuousOn hEc
  rw [← hFTC]
  refine intervalIntegral.integral_mono_ae_restrict hab hFac.intervalIntegrable_deriv hαβE ?_
  filter_upwards [ae_restrict_of_ae hderiv, hβ0, ae_restrict_mem measurableSet_Icc]
    with x hx hβx hxI
  obtain ⟨hRd, hEd⟩ := hx (hu ▸ hxI)
  have hFd : HasDerivAt (fun t => R t * E t) (β x * φ x * E x + R x * (E x * -β x)) x :=
    hRd.mul hEd
  rw [hFd.deriv]
  have hφx := hφ x hxI
  have hEx : 0 < E x := Real.exp_pos _
  have : β x * (φ x - R x) ≤ β x * α x := mul_le_mul_of_nonneg_left (by simp only [hR]; linarith)
    hβx
  nlinarith

/-- **Grönwall's inequality (integral form).** Let `β ≥ 0` a.e. on `[a, b]` be integrable, and let
`φ t ≤ α t + ∫_a^t β s φ s ds` for `t ∈ [a, b]`, with `β φ` and `α β` integrable on `[a, b]`. Then
`φ t ≤ α t + ∫_a^t α s β s exp (∫_s^t β) ds` for `t ∈ [a, b]`. -/
theorem le_add_integral_mul_exp_of_le_add_integral_mul (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s => β s * φ s) volume a b)
    (hαβ : IntervalIntegrable (fun s => α s * β s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ α t + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ α t + ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hβt : IntervalIntegrable β volume a t := hβ.mono_set hsub
  obtain ⟨h1, -⟩ := integral_mul_exp_neg_le_aux ht.1 hβt
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hβ0)
    (hβφ.mono_set hsub) (hαβ.mono_set hsub)
    (fun s hs => hφ s ⟨hs.1, hs.2.trans ht.2⟩)
  set B : ℝ → ℝ := fun t => ∫ s in a..t, β s with hB
  have hR : ∫ s in a..t, β s * φ s ≤ ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) := by
    have hexp : ∫ s in a..t, α s * β s * Real.exp (∫ r in s..t, β r) =
        Real.exp (B t) * ∫ s in a..t, α s * β s * Real.exp (-B s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs' : s ∈ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
        (uIcc_subset_uIcc left_mem_uIcc right_mem_uIcc hs)
      have e : ∫ r in s..t, β r = B t - B s :=
        (intervalIntegral.integral_interval_sub_left (hβ.mono_set hsub)
          (hβ.mono_set (uIcc_subset_uIcc left_mem_uIcc hs'))).symm
      rw [e, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hexp]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (B t)).le
    rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  linarith [hφ t ht]

/-- **Grönwall's inequality (integral form), monotone `α`.** Let `β ≥ 0` a.e. on `[a, b]` be
integrable, `α` monotone on `[a, b]`, and `φ t ≤ α t + ∫_a^t β s φ s ds` for `t ∈ [a, b]`, with
`β φ` integrable. Then `φ t ≤ α t exp (∫_a^t β)` for `t ∈ [a, b]`. -/
theorem le_mul_exp_of_le_add_integral_mul (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s => β s * φ s) volume a b) (hα : MonotoneOn α (Icc a b))
    (hφ : ∀ t ∈ Icc a b, φ t ≤ α t + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ α t * Real.exp (∫ s in a..t, β s) := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hβt : IntervalIntegrable β volume a t := hβ.mono_set hsub
  obtain ⟨h1, h2⟩ := integral_mul_exp_neg_le_aux (α := fun _ => α t) ht.1 hβt
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hβ0)
    (hβφ.mono_set hsub) (hβt.const_mul (α t))
    (fun s hs => (hφ s ⟨hs.1, hs.2.trans ht.2⟩).trans (by
      gcongr; exact hα ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2))
  set B : ℝ := ∫ s in a..t, β s
  have h3 : ∫ s in a..t, α t * β s * Real.exp (-∫ r in a..s, β r) =
      α t * (1 - Real.exp (-B)) := by
    rw [← h2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos B).le
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4
  have e : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : Real.exp B * (α t * (1 - Real.exp (-B))) = α t * Real.exp B - α t := by
    linear_combination (-(α t)) * e
  linarith [hφ t ht]

/-- **Grönwall's inequality (integral form), constant `α`**: if `φ t ≤ C + ∫_a^t β s φ s ds` on
`[a, b]`, with `β ≥ 0` a.e. integrable and `β φ` integrable, then `φ t ≤ C exp (∫_a^t β)`. -/
theorem le_mul_exp_of_le_add_integral_mul_const {C : ℝ} (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s => β s * φ s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ C + ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) :
    φ t ≤ C * Real.exp (∫ s in a..t, β s) :=
  le_mul_exp_of_le_add_integral_mul (α := fun _ => C) hβ hβ0 hβφ monotoneOn_const hφ ht

/-- **Grönwall's inequality, homogeneous case**: if `φ t ≤ ∫_a^t β s φ s ds` on `[a, b]`, with
`β ≥ 0` a.e. integrable and `β φ` integrable, then `φ ≤ 0` on `[a, b]`. -/
theorem nonpos_of_le_integral_mul (hβ : IntervalIntegrable β volume a b)
    (hβ0 : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβφ : IntervalIntegrable (fun s => β s * φ s) volume a b)
    (hφ : ∀ t ∈ Icc a b, φ t ≤ ∫ s in a..t, β s * φ s) {t : ℝ} (ht : t ∈ Icc a b) : φ t ≤ 0 := by
  simpa using le_mul_exp_of_le_add_integral_mul_const (C := 0) hβ hβ0 hβφ
    (fun s hs => by simpa using hφ s hs) ht

end PDEResLib
