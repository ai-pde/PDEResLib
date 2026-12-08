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

* `le_exp_neg_mul_add_integral_of_ae_le`: the inequality above.
-/

open MeasureTheory Set Real intervalIntegral

namespace Gronwall

/-- **Gronwall's inequality, Duhamel form, for indefinite integrals.** Let
`E(t) = E(a) + ∫ₐᵗ e` on `[a, b]` with `e`, `σ` integrable and `e ≤ -κ E + σ` almost everywhere
on `(a, b]`. Then `E(t) ≤ e^{-κ(t-a)} E(a) + ∫ₐᵗ e^{-κ(t-τ)} σ(τ) dτ` for `t ∈ [a, b]`. -/
theorem le_exp_neg_mul_add_integral_of_ae_le {E e σ : ℝ → ℝ} {κ a b t : ℝ}
    (hE : ∀ s ∈ Icc a b, E s = E a + ∫ τ in a..s, e τ) (he : IntervalIntegrable e volume a b)
    (hσ : IntervalIntegrable σ volume a b)
    (hle : ∀ᵐ τ ∂volume.restrict (Ioc a b), e τ ≤ -κ * E τ + σ τ) (ht : t ∈ Icc a b) :
    E t ≤ rexp (-κ * (t - a)) * E a + ∫ τ in a..t, rexp (-κ * (t - τ)) * σ τ := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc le_rfl ht.2
  have he' : IntervalIntegrable e volume a t := he.mono_set hsub
  have hσ' : IntervalIntegrable σ volume a t := hσ.mono_set hsub
  -- the indefinite integral and the exponential are absolutely continuous on `[a, t]`
  set F : ℝ → ℝ := fun s => E a + ∫ τ in a..s, e τ with hFdef
  have hF : AbsolutelyContinuousOnInterval F a t := by
    have h1 := he'.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have h2 := (ContDiffOn.absolutelyContinuousOnInterval (f := fun _ : ℝ => E a) (a := a)
      (b := t) contDiffOn_const).add h1
    convert h2 using 1
    · rfl
    · funext x; simp [hFdef]
  have hX : AbsolutelyContinuousOnInterval (fun s => rexp (κ * s)) a t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hEF : ∀ s ∈ Icc a t, E s = F s := fun s hs => hE s ⟨hs.1, hs.2.trans ht.2⟩
  -- integration by parts: `e^{κt} F(t) - e^{κa} F(a) = ∫ₐᵗ (κ e^{κτ} F + e^{κτ} F')`
  have hparts := hX.integral_deriv_mul_eq_sub hF
  have hderivF : ∀ᵐ τ, τ ∈ uIoc a t → deriv F τ = e τ := by
    filter_upwards [he'.ae_hasDerivAt_integral] with τ hτ hmem
    have h := hτ (uIoc_subset_uIcc hmem) a (by simp)
    exact (h.const_add (E a)).deriv
  have hbound : ∫ τ in a..t, (deriv (fun s => rexp (κ * s)) τ * F τ +
      rexp (κ * τ) * deriv F τ) ≤ ∫ τ in a..t, rexp (κ * τ) * σ τ := by
    have hint : IntervalIntegrable (fun τ => deriv (fun s => rexp (κ * s)) τ * F τ +
        rexp (κ * τ) * deriv F τ) volume a t :=
      (hX.intervalIntegrable_deriv.mul_continuousOn hF.continuousOn).add
        (hF.intervalIntegrable_deriv.continuousOn_mul hX.continuousOn)
    refine integral_mono_ae_restrict ht.1 hint
      (hσ'.continuousOn_mul (by fun_prop : ContinuousOn (fun τ => rexp (κ * τ)) _)) ?_
    have hdexp : ∀ τ, deriv (fun s => rexp (κ * s)) τ = κ * rexp (κ * τ) := fun τ => by
      have h := ((hasDerivAt_id τ).const_mul κ).exp
      simp only [id, mul_one] at h
      rw [h.deriv]; ring
    have ha : ∀ᵐ τ : ℝ, τ ≠ a := by
      rw [ae_iff]; simp
    have hle'' := (ae_restrict_iff' measurableSet_Ioc).1 hle
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hderivF, hle'', ha] with τ hd hl hτa hτ
    have hτI : τ ∈ Ioc a t := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτa), hτ.2⟩
    have hdτ : deriv F τ = e τ := hd (by rwa [uIoc_of_le ht.1])
    have hlτ := hl ⟨hτI.1, hτI.2.trans ht.2⟩
    rw [hdexp, hdτ, ← hEF τ hτ]
    have hpos := (Real.exp_pos (κ * τ)).le
    nlinarith [mul_le_mul_of_nonneg_left hlτ hpos]
  rw [hparts, ← hEF t ⟨ht.1, le_rfl⟩, ← hEF a ⟨le_rfl, ht.1⟩] at hbound
  have hexp : rexp (-κ * t) * rexp (κ * t) = 1 := by rw [← Real.exp_add]; simp
  calc E t = rexp (-κ * t) * (rexp (κ * t) * E t) := by rw [← mul_assoc, hexp, one_mul]
    _ ≤ rexp (-κ * t) * (rexp (κ * a) * E a + ∫ τ in a..t, rexp (κ * τ) * σ τ) := by
        gcongr; linarith
    _ = _ := by
        rw [mul_add, ← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_const_mul]
        congr 1
        · congr 2; ring
        refine integral_congr fun τ _ => ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

end Gronwall
