import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grönwall inequalities (differential form)

Companion to `pde_latex/PDE/Methods/ODEMethods/GronwallInequalities.tex`.  The
differential Grönwall inequality used throughout energy methods: if a continuous
energy `E` satisfies `E' ≤ C E` on the interior of a time interval, then
`E(t) ≤ E(0) e^{Ct}`.  Proof by the integrating factor `g(t) = E(t) e^{−Ct}`, which
has nonpositive derivative and is therefore antitone.

* `le_mul_exp_of_hasDerivAt_le_Icc` — on `[0, T]`;
* `le_mul_exp_of_hasDerivAt_le` — on `[0, ∞)`;
* `mul_exp_le_of_le_hasDerivAt_Icc`, `mul_exp_le_of_le_hasDerivAt` — the reverse (lower-bound)
  forms `E' ≥ C E ⇒ E(t) ≥ E(0) e^{Ct}`.

(The integral form for absolutely continuous functions is
`AbsolutelyContinuousOnInterval.le_exp_mul_mul_add_integral` in
`PDE.Methods.ODEMethods.AbsolutelyContinuous`; Grönwall's inequality in integral form,
`φ t ≤ α t + ∫_a^t β φ`, is in `Toolkit/ODE/GronwallIntegral.lean`.)
-/

open Set

namespace Gronwall

/-- The integrating factor `g(τ) = E(τ) e^{−Cτ}` has derivative `(E' − C E) e^{−Cτ}`. -/
theorem hasDerivAt_mul_exp_neg {E : ℝ → ℝ} {E' C τ : ℝ} (hE : HasDerivAt E E' τ) :
    HasDerivAt (fun τ ↦ E τ * Real.exp (-C * τ)) ((E' - C * E τ) * Real.exp (-C * τ)) τ := by
  have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (-C * τ)) (Real.exp (-C * τ) * -C) τ :=
    (Real.hasDerivAt_exp (-C * τ)).comp τ
      (((hasDerivAt_id' τ).const_mul (-C)).congr_deriv (mul_one _))
  have h : HasDerivAt (fun τ ↦ E τ * Real.exp (-C * τ))
      (E' * Real.exp (-C * τ) + E τ * (Real.exp (-C * τ) * -C)) τ := hE.mul he
  exact h.congr_deriv (by ring)

/-- **Grönwall on `[0, T]`.** If `E` is continuous on `[0, T]`, differentiable on `(0, T)`
with `E' ≤ C E`, then `E(t) ≤ E(0) e^{Ct}` for `t ∈ [0, T]`. -/
theorem le_mul_exp_of_hasDerivAt_le_Icc {E E' : ℝ → ℝ} {C T : ℝ}
    (hcont : ContinuousOn E (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t) (hineq : ∀ t ∈ Ioo 0 T, E' t ≤ C * E t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : E t ≤ E 0 * Real.exp (C * t) := by
  set g : ℝ → ℝ := fun τ ↦ E τ * Real.exp (-C * τ) with hg
  have hgc : ContinuousOn g (Icc 0 T) := hcont.mul (Continuous.continuousOn (by fun_prop))
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hgc ?_ ?_
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact (hasDerivAt_mul_exp_neg (hderiv τ hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      rw [(hasDerivAt_mul_exp_neg (hderiv τ hτ)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq τ hτ]) (Real.exp_pos _).le
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : g t ≤ g 0 := hanti h0 ht ht.1
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at hle
  have hprod : Real.exp (-C * t) * Real.exp (C * t) = 1 := by
    rw [← Real.exp_add, show -C * t + C * t = 0 by ring, Real.exp_zero]
  calc E t = E t * Real.exp (-C * t) * Real.exp (C * t) := by rw [mul_assoc, hprod, mul_one]
    _ ≤ E 0 * Real.exp (C * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **Grönwall on `[0, ∞)`.** If `E` is continuous on `[0, ∞)`, differentiable on `(0, ∞)`
with `E' ≤ C E`, then `E(t) ≤ E(0) e^{Ct}` for `t ≥ 0`. -/
theorem le_mul_exp_of_hasDerivAt_le {E E' : ℝ → ℝ} {C : ℝ} (hcont : ContinuousOn E (Ici 0))
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t) (hineq : ∀ t, 0 < t → E' t ≤ C * E t)
    {t : ℝ} (ht : 0 ≤ t) : E t ≤ E 0 * Real.exp (C * t) :=
  le_mul_exp_of_hasDerivAt_le_Icc (T := t + 1) (hcont.mono fun τ hτ ↦ hτ.1)
    (fun τ hτ ↦ hderiv τ hτ.1) (fun τ hτ ↦ hineq τ hτ.1) ⟨ht, by linarith⟩

/-- A function continuous on `[0, ∞)` with zero derivative on `(0, ∞)` is constant there. -/
theorem eq_of_hasDerivAt_zero {E : ℝ → ℝ} (hcont : ContinuousOn E (Ici 0))
    (hderiv : ∀ t, 0 < t → HasDerivAt E 0 t) {t : ℝ} (ht : 0 ≤ t) : E t = E 0 := by
  have h1 := le_mul_exp_of_hasDerivAt_le (E' := fun _ ↦ 0) (C := 0) hcont hderiv
    (fun τ _ ↦ by simp) ht
  have h2 := le_mul_exp_of_hasDerivAt_le (E := fun τ ↦ -E τ) (E' := fun _ ↦ 0) (C := 0)
    hcont.neg (fun τ hτ ↦ (hderiv τ hτ).neg.congr_deriv neg_zero) (fun τ _ ↦ by simp) ht
  simp only [zero_mul, Real.exp_zero, mul_one] at h1 h2
  linarith

/-- **Endpoint constancy on `[a, b]`.** A function continuous on `[a, b]` with zero derivative on
the open interval `(a, b)` is constant on `[a, b]` (mean value theorem; no derivative is needed at
the endpoints). -/
theorem eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x : ℝ} (hx : x ∈ Icc a b) : f x = f a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hax
    (hcont.mono (Icc_subset_Icc_right hx.2)) (fun z hz ↦ hderiv z (Ioo_subset_Ioo_right hx.2 hz))
  have hne : x - a ≠ 0 := sub_ne_zero.mpr hax.ne'
  have h0 : f x - f a = 0 := by
    have h := hc.symm
    rwa [div_eq_iff hne, zero_mul] at h
  linarith

/-- **Uniqueness for the linear ODE `Y' = λ(t) Y` with bounded coefficient**: a function
continuous on `[0, T]`, differentiable on `(0, T)` with `Y' = λ Y`, `|λ| ≤ K`, and `Y(0) = 0`
vanishes on `[0, T]` (Grönwall applied to `Y²`). -/
theorem eq_zero_of_hasDerivAt_mul_Icc {Y lam : ℝ → ℝ} {K T : ℝ} (hcont : ContinuousOn Y (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt Y (lam t * Y t) t) (hlam : ∀ t ∈ Ioo 0 T, |lam t| ≤ K)
    (h0 : Y 0 = 0) : ∀ t ∈ Icc 0 T, Y t = 0 := by
  intro t ht
  -- Apply Gronwall to E(t) = Y(t)²: derivative is 2 λ Y² ≤ 2K Y²
  have hle := le_mul_exp_of_hasDerivAt_le_Icc (E := fun s ↦ Y s ^ 2)
    (E' := fun s ↦ 2 * lam s * Y s ^ 2) (C := 2 * K)
    (hcont.pow 2)
    (fun s hs ↦ ((hderiv s hs).fun_pow 2).congr_deriv (by push_cast; ring))
    (fun s hs ↦ by nlinarith [hlam s hs, sq_nonneg (Y s), le_abs_self (lam s)])
    ht
  -- Y(0)² = 0, so Y(t)² ≤ 0
  rw [h0, zero_pow two_ne_zero, zero_mul] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (Y t)))

end Gronwall

namespace Gronwall

/-- **Grönwall with a forcing term on `[0, T]`.** If `E` is continuous on `[0, T]`, differentiable
on `(0, T)` with `E' ≤ C E + F`, where `C ≥ 0` and `F ≥ 0` is continuous on `[0,T]`, then
`E(t) ≤ (E(0) + ∫₀ᵗ F) e^{Ct}` for `t ∈ [0, T]`.  Proof: `g(τ) = E(τ) e^{−Cτ} − ∫₀^τ F` has
derivative `(E' − CE) e^{−Cτ} − F ≤ F (e^{−Cτ} − 1) ≤ 0`, hence is antitone. -/
theorem le_add_integral_mul_exp_of_hasDerivAt_le_add_Icc {E E' F : ℝ → ℝ} {C T : ℝ} (hC : 0 ≤ C)
    (hcont : ContinuousOn E (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hFcont : ContinuousOn F (Icc 0 T)) (hF0 : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hineq : ∀ t ∈ Ioo 0 T, E' t ≤ C * E t + F t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ (E 0 + ∫ s in (0 : ℝ)..t, F s) * Real.exp (C * t) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hIoo {τ : ℝ} (hτ : τ ∈ Ioo 0 t) : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_le ht.2⟩
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (φ := F)
    (g := fun τ ↦ E τ * Real.exp (-C * τ)) ht.1
    ((hcont.mono hsub).mul (by fun_prop : ContinuousOn (fun τ ↦ Real.exp (-C * τ)) _))
    (fun τ hτ ↦ (hasDerivAt_mul_exp_neg (hderiv τ (hIoo hτ))).hasDerivWithinAt)
    (hFcont.mono hsub).integrableOn_Icc fun τ hτ ↦ by
      have h3 := hF0 τ (Ioo_subset_Icc_self (hIoo hτ))
      refine (mul_le_mul_of_nonneg_right (by linarith [hineq τ (hIoo hτ)] : _ ≤ F τ)
        (Real.exp_pos _).le).trans (mul_le_of_le_one_right h3 ?_)
      exact Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  linarith

end Gronwall

namespace Gronwall

/-! ### Lower bounds (reverse differential Grönwall) -/

/-- **Reverse Grönwall on `[0, T]`.** If `E` is continuous on `[0, T]`, differentiable on `(0, T)`
with `E' ≥ C E`, then `E(t) ≥ E(0) e^{Ct}` for `t ∈ [0, T]` (Grönwall applied to `−E`). -/
theorem mul_exp_le_of_le_hasDerivAt_Icc {E E' : ℝ → ℝ} {C T : ℝ}
    (hcont : ContinuousOn E (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t) (hineq : ∀ t ∈ Ioo 0 T, C * E t ≤ E' t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : E 0 * Real.exp (C * t) ≤ E t := by
  have h := le_mul_exp_of_hasDerivAt_le_Icc (E := fun τ ↦ -E τ) (E' := fun τ ↦ -E' τ) (C := C)
    hcont.neg (fun τ hτ ↦ (hderiv τ hτ).neg)
    (fun τ hτ ↦ by show -E' τ ≤ C * -E τ; linarith [hineq τ hτ]) ht
  have h' : -E t ≤ -E 0 * Real.exp (C * t) := h
  linarith

/-- **Reverse Grönwall on `[0, ∞)`.** If `E` is continuous on `[0, ∞)`, differentiable on
`(0, ∞)` with `E' ≥ C E`, then `E(t) ≥ E(0) e^{Ct}` for `t ≥ 0`. -/
theorem mul_exp_le_of_le_hasDerivAt {E E' : ℝ → ℝ} {C : ℝ} (hcont : ContinuousOn E (Ici 0))
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t) (hineq : ∀ t, 0 < t → C * E t ≤ E' t)
    {t : ℝ} (ht : 0 ≤ t) : E 0 * Real.exp (C * t) ≤ E t :=
  mul_exp_le_of_le_hasDerivAt_Icc (T := t + 1) (hcont.mono fun τ hτ ↦ hτ.1)
    (fun τ hτ ↦ hderiv τ hτ.1) (fun τ hτ ↦ hineq τ hτ.1) ⟨ht, by linarith⟩

end Gronwall
