import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Averages along segments

The difference `g(x + w) − g(x)` of a function is the derivative in the direction `w`, in
the sense of distributions, of the average of `g` over the segment from `x` to `x + w`. The average
has the Hölder bound of `g`, so that difference quotients of Hölder functions are divergences of
fields which are bounded in `C^α`, uniformly in the step.

## Main definitions

* `segmentAverage w g x`: the average `∫₀¹ g(x + t w) dt`.

## Main results

* `HolderBound.segmentAverage`: the Hölder bound of the average.
* `integral_translate_sub_mul`: the integration by parts formula, for integrable functions.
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

omit [NormedSpace ℝ F] in
/-- The translates of an integrable function along a segment form an integrable function of the
position on the segment and the point. -/
theorem integrable_uncurry_comp_add_smul {k : E → F} (hk : Integrable k μ) (w : E) :
    Integrable (uncurry fun (t : ℝ) (x : E) ↦ k (x + t • w))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) := by
  have hq : QuasiMeasurePreserving (fun z : ℝ × E ↦ z.2 + z.1 • w)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) μ :=
    .prod_of_right (by fun_prop : Continuous fun z : ℝ × E ↦ z.2 + z.1 • w).aemeasurable
      (ae_of_all _ fun t ↦ (measurePreserving_add_right μ (t • w)).quasiMeasurePreserving)
  refine (integrable_prod_iff (hk.1.comp_quasiMeasurePreserving hq)).2
    ⟨ae_of_all _ fun t ↦ hk.comp_add_right (t • w), ?_⟩
  have h1 : ∀ t : ℝ, ∫ x, ‖uncurry (fun (t : ℝ) (x : E) ↦ k (x + t • w)) (t, x)‖ ∂μ =
      ∫ x, ‖k x‖ ∂μ := fun t ↦ integral_add_right_eq_self (fun x ↦ ‖k x‖) (t • w)
  have h2 : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := ⟨by simp [uIoc]⟩
  exact (integrable_const (∫ x, ‖k x‖ ∂μ)).congr (ae_of_all _ fun t ↦ (h1 t).symm)

/-- The averages of an integrable function along segments are integrable. -/
theorem integrable_segmentAverage {k : E → F} (hk : Integrable k μ) (w : E) :
    Integrable (segmentAverage w k) μ := by
  refine (integrable_uncurry_comp_add_smul hk w).integral_prod_right.congr (ae_of_all _ fun x ↦ ?_)
  simp [segmentAverage, intervalIntegral.integral_of_le, uIoc_of_le]

/-- Exchange of the average along a segment with the integral over the space. -/
theorem integral_segmentAverage_mul {k ψ : E → ℝ} (hk : Integrable k μ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (w : E) :
    ∫ x, segmentAverage w k x * ψ x ∂μ = ∫ t in (0 : ℝ)..1, ∫ x, k (x + t • w) * ψ x ∂μ := by
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ
  have h1 : Integrable (uncurry fun (t : ℝ) (x : E) ↦ k (x + t • w) * ψ x)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) :=
    (integrable_uncurry_comp_add_smul hk w).mul_bdd
      (hψ.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z ↦ hC z.2)
  rw [intervalIntegral_integral_swap h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (intervalIntegral.integral_mul_const _ _).symm

/-- **Differences as derivatives of averages.** For an integrable function `g` and a test function
`φ`, `∫ (g(x + w) − g(x)) φ(x) dx = −∫ (∫₀¹ g(x + t w) dt) Dφ(x) w dx`. -/
theorem integral_translate_sub_mul {g φ : E → ℝ} (hg : Integrable g μ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (w : E) :
    ∫ x, (g (x + w) - g x) * φ x ∂μ = -∫ x, segmentAverage w g x * fderiv ℝ φ x w ∂μ := by
  have hD : Continuous fun x ↦ fderiv ℝ φ x w :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDc : HasCompactSupport fun x ↦ fderiv ℝ φ x w := hφc.fderiv_apply ℝ w
  -- the average of the derivative of the test function
  have h1 : ∀ x, ∫ t in (0 : ℝ)..1, fderiv ℝ φ (x + -(t • w)) w = φ x - φ (x + -w) := fun x ↦ by
    have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ φ (x + t • -w)) (-fderiv ℝ φ (x + t • -w) w) t :=
      fun t ↦ by
        have h3 : HasDerivAt (fun t : ℝ ↦ x + t • -w) (-w) t := by
          simpa using ((hasDerivAt_id t).smul_const (-w)).const_add x
        rw [← map_neg]
        exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h3
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ ↦ h2 t)
      ((hD.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • -w)).neg.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_neg] at h4
    simp only [one_smul, zero_smul, smul_neg, neg_zero, add_zero] at h4
    linarith
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous hD
  obtain ⟨C', hC'⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have h2 : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := ⟨by simp [uIoc]⟩
  have h3 : Integrable (uncurry fun (t : ℝ) (x : E) ↦ g x * fderiv ℝ φ (x + -(t • w)) w)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) :=
    (hg.comp_snd _).mul_bdd (hD.comp (by fun_prop :
      Continuous fun z : ℝ × E ↦ z.2 + -(z.1 • w))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hC (z.2 + -(z.1 • w)))
  have h5 : ∫ x, segmentAverage w g x * fderiv ℝ φ x w ∂μ =
      ∫ x, g x * (φ x - φ (x + -w)) ∂μ := by
    have h6 : ∀ t : ℝ, ∫ x, g (x + t • w) * fderiv ℝ φ x w ∂μ =
        ∫ x, g x * fderiv ℝ φ (x + -(t • w)) w ∂μ := fun t ↦ by
      simpa using integral_add_right_eq_self (μ := μ)
        (fun x ↦ g x * fderiv ℝ φ (x + -(t • w)) w) (t • w)
    rw [integral_segmentAverage_mul hg hD hDc]
    simp only [h6]
    rw [intervalIntegral_integral_swap h3]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [intervalIntegral.integral_const_mul, h1]
  have hφm := hφ.continuous
  have i1 : Integrable (fun x ↦ g (x + w) * φ x) μ :=
    (hg.comp_add_right w).mul_bdd hφm.aestronglyMeasurable (ae_of_all _ hC')
  have i2 : Integrable (fun x ↦ g x * φ x) μ :=
    hg.mul_bdd hφm.aestronglyMeasurable (ae_of_all _ hC')
  have i3 : Integrable (fun x ↦ g x * φ (x + -w)) μ :=
    hg.mul_bdd (hφm.comp (continuous_add_const (-w))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hC' (x + -w))
  have h7 : ∫ x, g (x + w) * φ x ∂μ = ∫ x, g x * φ (x + -w) ∂μ := by
    simpa using integral_add_right_eq_self (μ := μ) (fun x ↦ g x * φ (x + -w)) w
  rw [h5]
  simp only [sub_mul, mul_sub]
  rw [integral_sub i1 i2, integral_sub i2 i3, h7]
  ring

end Integration

end PDEResLib
