import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Averages along segments

The difference `g(x + w) − g(x)` of a continuous function is the derivative in the direction `w`, in
the sense of distributions, of the average of `g` over the segment from `x` to `x + w`. The average
has the Hölder bound of `g`, so that difference quotients of Hölder functions are divergences of
fields which are bounded in `C^α`, uniformly in the step.

## Main definitions

* `segmentAverage w g x`: the average `∫₀¹ g(x + t w) dt`.

## Main results

* `HolderBound.segmentAverage`: the Hölder bound of the average.
* `integral_translate_sub_mul`: the integration by parts formula.
-/

open MeasureTheory Set Metric Function
open scoped Topology

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **average along a segment**, `∫₀¹ g(x + t w) dt`. -/
def segmentAverage (w : E) (g : E → F) (x : E) : F := ∫ t in (0 : ℝ)..1, g (x + t • w)

/-- The average has the Hölder bound of the function. -/
theorem HolderBound.segmentAverage {α M : ℝ} {g : E → F} {S T : Set E} {w : E}
    (hg : HolderBound α M g S) (hgc : ContinuousOn g S)
    (hT : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ S) :
    HolderBound α M (segmentAverage w g) T := by
  have hI : ∀ {t : ℝ}, t ∈ uIoc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hint : ∀ x ∈ T, IntervalIntegrable (fun t : ℝ ↦ g (x + t • w)) volume 0 1 := fun x hx ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hgc.comp (by fun_prop) fun t ht ↦ hT x hx t ht
  refine ⟨hg.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hg.norm_le _ (hT x hx t (hI ht))).trans_eq ?_
    simp
  · rw [PDEResLib.segmentAverage, PDEResLib.segmentAverage,
      ← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * dist x y ^ α)
      fun t ht ↦ ?_).trans_eq ?_
    · simpa using hg.norm_sub_le _ (hT x hx t (hI ht)) _ (hT y hy t (hI ht))
    · simp

section Integration

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Exchange of the average along a segment with the integral over the space. -/
theorem integral_segmentAverage_mul {k ψ : E → ℝ} (hk : Continuous k) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (w : E) :
    ∫ x, segmentAverage w k x * ψ x ∂μ = ∫ t in (0 : ℝ)..1, ∫ x, k (x + t • w) * ψ x ∂μ := by
  have h1 : Integrable (uncurry fun (t : ℝ) (x : E) ↦ k (x + t • w) * ψ x)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) := by
    have h2 : IntegrableOn (uncurry fun (t : ℝ) (x : E) ↦ k (x + t • w) * ψ x)
        (Icc (0 : ℝ) 1 ×ˢ tsupport ψ) (volume.prod μ) := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hψc) (Continuous.continuousOn ?_)
      simp only [uncurry_def]
      fun_prop
    have h3 : IntegrableOn (uncurry fun (t : ℝ) (x : E) ↦ k (x + t • w) * ψ x)
        (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ) := by
      refine h2.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, -⟩, hx⟩
      have h4 : x ∉ tsupport ψ := fun h ↦ hx ⟨ht, h⟩
      simp [uncurry, image_eq_zero_of_notMem_tsupport h4]
    have h5 : IntegrableOn (uncurry fun (t : ℝ) (x : E) ↦ k (x + t • w) * ψ x)
        (uIoc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ) := by
      rw [uIoc_of_le zero_le_one]
      exact h3.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h5
  rw [intervalIntegral_integral_swap h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (intervalIntegral.integral_mul_const _ _).symm

/-- **Differences as derivatives of averages.** For a continuous function `g` with compact support
and a test function `φ`, `∫ (g(x + w) − g(x)) φ(x) dx = −∫ (∫₀¹ g(x + t w) dt) Dφ(x) w dx`. -/
theorem integral_translate_sub_mul {g φ : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (w : E) :
    ∫ x, (g (x + w) - g x) * φ x ∂μ = -∫ x, segmentAverage w g x * fderiv ℝ φ x w ∂μ := by
  have hD : Continuous fun x ↦ fderiv ℝ φ x w :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDc : HasCompactSupport fun x ↦ fderiv ℝ φ x w := hφc.fderiv_apply ℝ w
  have hw : Continuous fun x : E ↦ x + w := by fun_prop
  have hw' : Continuous fun x : E ↦ x + -w := by fun_prop
  -- the average of the derivative of the test function
  have h1 : ∀ x, segmentAverage (-w) (fun y ↦ fderiv ℝ φ y w) x = φ x - φ (x + -w) := fun x ↦ by
    have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ φ (x + t • -w)) (-fderiv ℝ φ (x + t • -w) w) t :=
      fun t ↦ by
        have h3 : HasDerivAt (fun t : ℝ ↦ x + t • -w) (-w) t := by
          simpa using ((hasDerivAt_id t).smul_const (-w)).const_add x
        rw [← map_neg]
        exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h3
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ ↦ h2 t)
      ((hD.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • -w)).neg.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_neg] at h4
    simp only [one_smul, zero_smul, add_zero] at h4
    rw [segmentAverage]
    linarith
  have h5 : ∫ x, segmentAverage w g x * fderiv ℝ φ x w ∂μ =
      ∫ x, segmentAverage (-w) (fun y ↦ fderiv ℝ φ y w) x * g x ∂μ := by
    rw [integral_segmentAverage_mul hg hD hDc, integral_segmentAverage_mul hD hg hgc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h6 := integral_add_right_eq_self (μ := μ)
      (fun x ↦ fderiv ℝ φ (x + t • -w) w * g x) (t • w)
    simp only [smul_neg, add_neg_cancel_right] at h6 ⊢
    rw [← h6]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have i1 : Integrable (fun x ↦ g (x + w) * φ x) μ :=
    ((hg.comp hw).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have i2 : Integrable (fun x ↦ g x * φ x) μ :=
    (hg.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have i3 : Integrable (fun x ↦ φ x * g x) μ :=
    (hφ.continuous.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have i4 : Integrable (fun x ↦ φ (x + -w) * g x) μ :=
    ((hφ.continuous.comp hw').mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have h7 : ∫ x, g (x + w) * φ x ∂μ = ∫ x, φ (x + -w) * g x ∂μ := by
    have h8 := integral_add_right_eq_self (μ := μ) (fun x ↦ φ (x + -w) * g x) w
    simp only [add_neg_cancel_right] at h8
    rw [← h8]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [h5]
  simp only [h1, sub_mul]
  rw [integral_sub i1 i2, integral_sub i3 i4, h7]
  have h9 : ∫ x, g x * φ x ∂μ = ∫ x, φ x * g x ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [h9]
  ring

end Integration

end PDEResLib
