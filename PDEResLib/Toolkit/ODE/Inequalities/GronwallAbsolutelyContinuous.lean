import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gronwall's inequality for indefinite integrals

Energy and entropy functionals of weak solutions are not differentiable, but they are indefinite
integrals: `E(t) = E(a) + ∫ₐᵗ e`. If the density obeys the dissipative inequality
`e ≤ -κ E + σ` almost everywhere, then

  `E(t) ≤ e^{-κ (t - a)} E(a) + ∫ₐᵗ e^{-κ (t - τ)} σ(τ) dτ`.

This is the Duhamel form of Gronwall's inequality used for decay with a source. It is the case
`β = -κ` of Grönwall's inequality for an absolutely continuous function with `R' ≤ β R + f` almost
everywhere, which is proved by integrating the derivative of `R(t) e^{-∫ₐᵗ β}`.

## Main results

* `sub_le_integral_of_ae_hasDerivAt_le`: an absolutely continuous function with `F' ≤ g` a.e.
  satisfies `F b - F a ≤ ∫ g`.
* `mul_exp_neg_integral_sub_le_of_ae_deriv_le`: Grönwall's inequality with an integrable coefficient
  `β` and an integrable source.
* `le_exp_neg_mul_add_integral_of_ae_le`: the inequality above.
-/

open MeasureTheory Set Real intervalIntegral

namespace Gronwall

/-- **Integration of a differential inequality**: an absolutely continuous function whose
derivative is almost everywhere at most `g` increases by at most `∫ g`. -/
theorem sub_le_integral_of_ae_hasDerivAt_le {F f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt F (f x) x ∧ f x ≤ g x) :
    F b - F a ≤ ∫ x in a..b, g x := by
  rw [← hF.integral_deriv_eq_sub]
  exact integral_mono_ae_restrict hab hF.intervalIntegrable_deriv hg
    (h.mono fun x hx ↦ hx.1.deriv.trans_le hx.2)

/-- **Grönwall's inequality for absolutely continuous functions**: if `R' ≤ β R + f` almost
everywhere on `[a, b]` with `β` and `f` integrable, then
`R(b) e^{-∫ₐᵇ β} - R(a) ≤ ∫ₐᵇ f(s) e^{-∫ₐˢ β} ds`. No sign of `β` or `f` is assumed. -/
theorem mul_exp_neg_integral_sub_le_of_ae_deriv_le {R f β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hR : AbsolutelyContinuousOnInterval R a b) (hβ : IntervalIntegrable β volume a b)
    (hf : IntervalIntegrable f volume a b)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), deriv R x ≤ β x * R x + f x) :
    R b * rexp (-∫ s in a..b, β s) - R a ≤ ∫ s in a..b, f s * rexp (-∫ r in a..s, β r) := by
  have hB := hβ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨C, hC⟩ := hB.exists_bound
  obtain ⟨K, hK⟩ := ((contDiff_exp.comp contDiff_neg).contDiffOn (n := 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval (fun s ↦ rexp (-∫ r in a..s, β r)) a b :=
    hK.comp_absolutelyContinuousOnInterval (fun x hx ↦ abs_le.1 (hC x hx)) hB
  have hbound := sub_le_integral_of_ae_hasDerivAt_le hab (hR.fun_mul hE)
    (hf.mul_continuousOn hE.continuousOn)
    (f := fun x ↦ deriv R x * rexp (-∫ r in a..x, β r) +
      R x * (rexp (-∫ r in a..x, β r) * -β x)) (by
      filter_upwards [h, ae_restrict_of_ae hR.ae_differentiableAt,
        ae_restrict_of_ae hβ.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Icc]
        with x hx hRx hβx hxI
      have hxu := Icc_subset_uIcc hxI
      refine ⟨(hRx hxu).hasDerivAt.mul (hβx hxu a left_mem_uIcc).neg.exp, ?_⟩
      linarith [mul_le_mul_of_nonneg_right hx (exp_pos (-∫ r in a..x, β r)).le])
  simpa using hbound

/-- **Gronwall's inequality, Duhamel form, for indefinite integrals.** Let
`E(t) = E(a) + ∫ₐᵗ e` on `[a, b]` with `e`, `σ` integrable and `e ≤ -κ E + σ` almost everywhere
on `(a, b]`. Then `E(t) ≤ e^{-κ(t-a)} E(a) + ∫ₐᵗ e^{-κ(t-τ)} σ(τ) dτ` for `t ∈ [a, b]`. -/
theorem le_exp_neg_mul_add_integral_of_ae_le {E e σ : ℝ → ℝ} {κ a b t : ℝ}
    (hE : ∀ s ∈ Icc a b, E s = E a + ∫ τ in a..s, e τ) (he : IntervalIntegrable e volume a b)
    (hσ : IntervalIntegrable σ volume a b)
    (hle : ∀ᵐ τ ∂volume.restrict (Ioc a b), e τ ≤ -κ * E τ + σ τ) (ht : t ∈ Icc a b) :
    E t ≤ rexp (-κ * (t - a)) * E a + ∫ τ in a..t, rexp (-κ * (t - τ)) * σ τ := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have he' := he.mono_set hsub
  have h := mul_exp_neg_integral_sub_le_of_ae_deriv_le (β := fun _ ↦ -κ) ht.1
    ((contDiffOn_const (c := E a)).absolutelyContinuousOnInterval.fun_add
      (he'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc))
    intervalIntegrable_const (hσ.mono_set hsub) (by
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [ae_restrict_of_ae he'.ae_hasDerivAt_integral,
        ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hle] with τ hd hτ hl
      rw [((hd (Icc_subset_uIcc (Ioc_subset_Icc_self hτ)) a left_mem_uIcc).const_add (E a)).deriv,
        ← hE τ ⟨hτ.1.le, hτ.2.trans ht.2⟩]
      exact hl)
  have hI : ∫ τ in a..t, rexp (-κ * (t - τ)) * σ τ =
      rexp (-κ * (t - a)) * ∫ τ in a..t, σ τ * rexp (κ * (τ - a)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun τ _ ↦ ?_
    rw [show -κ * (t - τ) = -κ * (t - a) + κ * (τ - a) by ring, Real.exp_add]
    ring
  simp only [← hE t ht, intervalIntegral.integral_const, integral_same, add_zero, smul_eq_mul,
    mul_neg, neg_neg, mul_comm _ κ] at h
  rw [hI, ← mul_add, neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  linarith

end Gronwall
