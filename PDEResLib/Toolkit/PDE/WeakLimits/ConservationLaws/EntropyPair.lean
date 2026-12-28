import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two entropy pairs of a scalar conservation law

For `f ∈ C¹(ℝ)` let `F(u) = ∫₀ᵘ f'(s)² ds`. The pairs `(u, f)` and `(f, F)` are entropy pairs of the
scalar conservation law `∂ₜ u + ∂ₓ f(u) = 0`. This file has the facts on `F`, and on probability
measures that commute with the two pairs, which are used in the compactness theorem of Tartar.

## Main definitions

* `PDEResLib.entropyFlux f`: the function `F(u) = ∫₀ᵘ f'(s)² ds`.
* `PDEResLib.IsNowhereAffine f`: `f` is not affine on any interval with more than one point.

## Main results

* `PDEResLib.sq_sub_le_entropyFlux`: `(f b - f a)² ≤ (b - a) (F b - F a)`.
* `PDEResLib.eq_add_mul_of_sq_sub_eq`: in the case of equality, `f` is affine between `a` and `b`.
* `PDEResLib.integral_eq_of_commutation`: if a probability measure `ν` on a bounded interval
  satisfies `⟨u F - f²⟩ = ⟨u⟩⟨F⟩ - ⟨f⟩²`, then `⟨f⟩ = f(⟨u⟩)`; if `f` is nowhere affine, then
  `ν` is a Dirac mass (`PDEResLib.eq_dirac_of_commutation`).

## References

* L. Tartar, *Compensated compactness and applications to partial differential equations* (1979).
* G.-Q. Chen, Y.-G. Lu, *The study on application way of the compensated compactness theory* (1989),
  for the proof with two entropy pairs.
-/

open MeasureTheory Set Filter
open scoped Interval

noncomputable section

namespace PDEResLib

variable {f : ℝ → ℝ}

/-- The entropy flux `F(u) = ∫₀ᵘ f'(s)² ds` of the entropy `f` for the conservation law
`∂ₜ u + ∂ₓ f(u) = 0`. -/
def entropyFlux (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, deriv f s ^ 2

/-- `f` is **nowhere affine**: it is not affine on any interval with more than one point. -/
def IsNowhereAffine (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ¬ ∃ m : ℝ, ∀ x ∈ Icc a b, f x = f a + m * (x - a)

/-- `F' = f'²`. -/
theorem hasDerivAt_entropyFlux (hf : ContDiff ℝ 1 f) (u : ℝ) :
    HasDerivAt (entropyFlux f) (deriv f u ^ 2) u := by
  have hc : Continuous fun s ↦ deriv f s ^ 2 := (hf.continuous_deriv le_rfl).pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- `F` is continuous. -/
theorem continuous_entropyFlux (hf : ContDiff ℝ 1 f) : Continuous (entropyFlux f) :=
  continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_entropyFlux hf u).continuousAt

/-- `∫ₐᵇ (f' - m)² = F b - F a - 2 m (f b - f a) + m² (b - a)`. -/
theorem integral_deriv_sub_sq (hf : ContDiff ℝ 1 f) (a b m : ℝ) :
    ∫ s in a..b, (deriv f s - m) ^ 2 =
      entropyFlux f b - entropyFlux f a - 2 * m * (f b - f a) + m ^ 2 * (b - a) := by
  have h (x : ℝ) : HasDerivAt (fun x ↦ entropyFlux f x - 2 * m * f x + m ^ 2 * x)
      ((deriv f x - m) ^ 2) x := by
    have h1 := ((hasDerivAt_entropyFlux hf x).sub
      ((hf.differentiable one_ne_zero x).hasDerivAt.const_mul (2 * m))).add
        ((hasDerivAt_id x).const_mul (m ^ 2))
    convert! h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    ((((hf.continuous_deriv le_rfl).sub continuous_const).pow 2).intervalIntegrable _ _)]
  ring

/-- **The Cauchy–Schwarz inequality for the two entropy pairs**:
`(f b - f a)² ≤ (b - a) (F b - F a)`. -/
theorem sq_sub_le_entropyFlux (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    (f b - f a) ^ 2 ≤ (b - a) * (entropyFlux f b - entropyFlux f a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a (le_of_not_ge hab)]
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 := integral_deriv_sub_sq hf a b ((f b - f a) / (b - a))
  have h2 : 0 ≤ ∫ s in a..b, (deriv f s - (f b - f a) / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  rw [h1] at h2
  have h3 : (b - a) * (entropyFlux f b - entropyFlux f a - 2 * ((f b - f a) / (b - a)) *
      (f b - f a) + ((f b - f a) / (b - a)) ^ 2 * (b - a)) =
      (b - a) * (entropyFlux f b - entropyFlux f a) - (f b - f a) ^ 2 := by
    field_simp
    ring
  linarith [mul_nonneg hba.le h2]

/-- **The case of equality**: if `(f b - f a)² = (b - a) (F b - F a)` with `a < b`, then `f` is affine
on `[a, b]`. -/
theorem eq_add_mul_of_sq_sub_eq (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a < b)
    (h : (f b - f a) ^ 2 = (b - a) * (entropyFlux f b - entropyFlux f a)) :
    ∃ m : ℝ, ∀ x ∈ Icc a b, f x = f a + m * (x - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set m := (f b - f a) / (b - a) with hm
  have hc : Continuous fun s ↦ (deriv f s - m) ^ 2 :=
    ((hf.continuous_deriv le_rfl).sub continuous_const).pow 2
  have h0 : ∫ s in a..b, (deriv f s - m) ^ 2 = 0 := by
    rw [integral_deriv_sub_sq hf]
    have h1 : f b - f a = m * (b - a) := by rw [hm, div_mul_cancel₀ _ hba.ne']
    rw [h1] at h ⊢
    have h2 : entropyFlux f b - entropyFlux f a = m ^ 2 * (b - a) := by
      refine mul_left_cancel₀ hba.ne' ?_
      rw [← h]
      ring
    rw [h2]
    ring
  have hd (x : ℝ) (hx : x ∈ Icc a b) : deriv f x = m := by
    by_contra hne
    have h1 : 0 < ∫ s in a..b, (deriv f s - m) ^ 2 :=
      intervalIntegral.integral_pos hab hc.continuousOn (fun _ _ ↦ sq_nonneg _)
        ⟨x, hx, by have := sub_ne_zero.2 hne; positivity⟩
    exact h1.ne' h0
  refine ⟨m, fun x hx ↦ ?_⟩
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
    (fun y _ ↦ (hf.differentiable one_ne_zero y).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  have h2 : ∫ y in a..x, deriv f y = ∫ _ in a..x, m :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx.1] at hy
      exact hd y ⟨hy.1, hy.2.trans hx.2⟩
  rw [h2, intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-! ### Measures that commute with the two pairs -/

section Commutation

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {M : ℝ}

/-- A continuous function is integrable for a probability measure on a bounded interval. -/
theorem integrable_of_ae_abs_le {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ y ∂ν, |y| ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable g ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono' (integrable_const C) hg.aestronglyMeasurable ?_
  filter_upwards [hν] with y hy using hC y (abs_le.1 hy)

/-- If `ν` commutes with the two entropy pairs, then
`∫ ((y - ū) (F y - F ū) - (f y - f ū)²) dν = -(⟨f⟩ - f ū)²`, `ū = ⟨u⟩`. -/
private theorem integral_defect_eq (hf : ContDiff ℝ 1 f) (hν : ∀ᵐ y ∂ν, |y| ≤ M)
    (h : ∫ y, (y * entropyFlux f y - f y ^ 2) ∂ν =
      (∫ y, y ∂ν) * ∫ y, entropyFlux f y ∂ν - (∫ y, f y ∂ν) ^ 2) :
    ∫ y, ((y - ∫ z, z ∂ν) * (entropyFlux f y - entropyFlux f (∫ z, z ∂ν)) -
      (f y - f (∫ z, z ∂ν)) ^ 2) ∂ν = -(∫ y, f y ∂ν - f (∫ z, z ∂ν)) ^ 2 := by
  set a := ∫ z, z ∂ν with ha
  have hF := continuous_entropyFlux hf
  have h1 : Integrable (fun y ↦ y * entropyFlux f y - f y ^ 2) ν :=
    integrable_of_ae_abs_le hν ((continuous_id.mul hF).sub (hf.continuous.pow 2))
  have h2 : Integrable (fun y ↦ a * entropyFlux f y) ν :=
    (integrable_of_ae_abs_le hν hF).const_mul a
  have h3 : Integrable (fun y ↦ entropyFlux f a * y) ν :=
    (integrable_of_ae_abs_le hν continuous_id).const_mul _
  have h4 : Integrable (fun y ↦ 2 * f a * f y) ν :=
    (integrable_of_ae_abs_le hν hf.continuous).const_mul _
  have e : (fun y ↦ (y - a) * (entropyFlux f y - entropyFlux f a) - (f y - f a) ^ 2) =
      fun y ↦ (y * entropyFlux f y - f y ^ 2) - a * entropyFlux f y - entropyFlux f a * y +
        2 * f a * f y + (a * entropyFlux f a - f a ^ 2) := by
    funext y
    ring
  have h5 : Integrable (fun y ↦ (y * entropyFlux f y - f y ^ 2) - a * entropyFlux f y) ν :=
    h1.sub h2
  have h6 : Integrable (fun y ↦ (y * entropyFlux f y - f y ^ 2) - a * entropyFlux f y -
    entropyFlux f a * y) ν := h5.sub h3
  have h7 : Integrable (fun y ↦ (y * entropyFlux f y - f y ^ 2) - a * entropyFlux f y -
    entropyFlux f a * y + 2 * f a * f y) ν := h6.add h4
  rw [e, integral_add h7 (integrable_const _), integral_add h6 h4, integral_sub h5 h3,
    integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, h, ← ha]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Commutation determines the mean of `f`**: if `⟨u F - f²⟩ = ⟨u⟩⟨F⟩ - ⟨f⟩²` for a probability
measure `ν` on a bounded interval, then `⟨f⟩ = f(⟨u⟩)`, and `ν`-almost every `y` satisfies the
equality `(f y - f ū)² = (y - ū) (F y - F ū)`, `ū = ⟨u⟩`. -/
theorem integral_eq_of_commutation (hf : ContDiff ℝ 1 f) (hν : ∀ᵐ y ∂ν, |y| ≤ M)
    (h : ∫ y, (y * entropyFlux f y - f y ^ 2) ∂ν =
      (∫ y, y ∂ν) * ∫ y, entropyFlux f y ∂ν - (∫ y, f y ∂ν) ^ 2) :
    ∫ y, f y ∂ν = f (∫ y, y ∂ν) ∧ ∀ᵐ y ∂ν, (f y - f (∫ z, z ∂ν)) ^ 2 =
      (y - ∫ z, z ∂ν) * (entropyFlux f y - entropyFlux f (∫ z, z ∂ν)) := by
  have h1 := integral_defect_eq hf hν h
  set a := ∫ z, z ∂ν
  have h2 (y : ℝ) : 0 ≤ (y - a) * (entropyFlux f y - entropyFlux f a) - (f y - f a) ^ 2 :=
    sub_nonneg.2 (sq_sub_le_entropyFlux hf a y)
  have h3 := integral_nonneg (μ := ν) h2
  have h4 : (∫ y, f y ∂ν - f a) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  refine ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4), ?_⟩
  have hi : Integrable (fun y ↦ (y - a) * (entropyFlux f y - entropyFlux f a) -
      (f y - f a) ^ 2) ν := integrable_of_ae_abs_le hν
    (((continuous_id.sub continuous_const).mul
      ((continuous_entropyFlux hf).sub continuous_const)).sub
        ((hf.continuous.sub continuous_const).pow 2))
  rw [h4, neg_zero] at h1
  filter_upwards [(integral_eq_zero_iff_of_nonneg h2 hi).1 h1] with y hy
  exact (sub_eq_zero.1 hy).symm

/-- **For a nowhere affine `f`, a probability measure that commutes with the two entropy pairs is a
Dirac mass.** -/
theorem eq_dirac_of_commutation (hf : ContDiff ℝ 1 f) (hna : IsNowhereAffine f)
    (hν : ∀ᵐ y ∂ν, |y| ≤ M) (h : ∫ y, (y * entropyFlux f y - f y ^ 2) ∂ν =
      (∫ y, y ∂ν) * ∫ y, entropyFlux f y ∂ν - (∫ y, f y ∂ν) ^ 2) :
    ν = Measure.dirac (∫ y, y ∂ν) := by
  have h1 := (integral_eq_of_commutation hf hν h).2
  set a := ∫ z, z ∂ν
  have h2 : ∀ᵐ y ∂ν, y = a := by
    filter_upwards [h1] with y hy
    rcases lt_trichotomy y a with hlt | heq | hgt
    · exact absurd (eq_add_mul_of_sq_sub_eq hf hlt (by linarith)) (hna y a hlt)
    · exact heq
    · exact absurd (eq_add_mul_of_sq_sub_eq hf hgt hy) (hna a y hgt)
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases has : a ∈ s
  · rw [indicator_of_mem has, Pi.one_apply, ← measure_univ (μ := ν)]
    refine measure_congr ?_
    filter_upwards [h2] with y hy
    exact ⟨fun _ ↦ mem_univ y, fun _ ↦ hy.symm ▸ has⟩
  · rw [indicator_of_notMem has]
    have h3 : s ⊆ {y | y = a}ᶜ := fun y hy hya ↦ has (hya ▸ hy)
    exact measure_mono_null h3 h2

end Commutation

end PDEResLib
