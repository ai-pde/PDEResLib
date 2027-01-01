import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gronwall's inequality for indefinite integrals

Energy and entropy functionals of weak solutions are not differentiable, but they are indefinite
integrals: `E(t) = E(a) + ∫ₐᵗ e`. If the density obeys the dissipative inequality
`e ≤ -κ E + σ` almost everywhere, then

  `E(t) ≤ e^{-κ (t - a)} E(a) + ∫ₐᵗ e^{-κ (t - τ)} σ(τ) dτ`.

This is the Duhamel form of Gronwall's inequality used for decay with a source. The proof applies
integration by parts for absolutely continuous functions to `e^{κ τ} E(τ)`.

## Main results

* `sub_le_integral_of_ae_hasDerivAt_le`: an absolutely continuous function with `F' ≤ g` a.e.
  satisfies `F b - F a ≤ ∫ g`.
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
  have hF : AbsolutelyContinuousOnInterval (fun s ↦ E a + ∫ τ in a..s, e τ) a t :=
    (ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const).fun_add
      (he'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hX : AbsolutelyContinuousOnInterval (fun s ↦ rexp (κ * s)) a t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hbound := sub_le_integral_of_ae_hasDerivAt_le ht.1 (hX.fun_mul hF)
    ((hσ.mono_set hsub).continuousOn_mul (by fun_prop : ContinuousOn (fun τ ↦ rexp (κ * τ)) _))
    (f := fun τ ↦ rexp (κ * τ) * κ * (E a + ∫ s in a..τ, e s) + rexp (κ * τ) * e τ) (by
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [ae_restrict_of_ae he'.ae_hasDerivAt_integral,
        ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hle] with τ hd hτ hl
      have hexp : HasDerivAt (fun s ↦ rexp (κ * s)) (rexp (κ * τ) * κ) τ := by
        simpa using ((hasDerivAt_id τ).const_mul κ).exp
      refine ⟨hexp.mul
        ((hd (Icc_subset_uIcc (Ioc_subset_Icc_self hτ)) a left_mem_uIcc).const_add (E a)), ?_⟩
      rw [← hE τ ⟨hτ.1.le, hτ.2.trans ht.2⟩, mul_assoc, ← mul_add]
      gcongr
      linarith)
  simp only [integral_same, add_zero, ← hE t ht] at hbound
  have hexp : rexp (-κ * t) * rexp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  calc E t = rexp (-κ * t) * (rexp (κ * t) * E t) := by rw [← mul_assoc, hexp, one_mul]
    _ ≤ rexp (-κ * t) * (rexp (κ * a) * E a + ∫ τ in a..t, rexp (κ * τ) * σ τ) := by
        gcongr; linarith
    _ = _ := by
        rw [mul_add, ← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_const_mul]
        refine congrArg₂ (· + ·) ?_ (integral_congr fun τ _ ↦ ?_)
        · congr 2; ring
        · rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring

end Gronwall
