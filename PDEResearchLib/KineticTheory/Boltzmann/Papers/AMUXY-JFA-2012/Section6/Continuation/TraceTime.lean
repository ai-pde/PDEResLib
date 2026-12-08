import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.TraceGluing
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Time translation and restriction of evolution traces

Trace primitives can be restricted to shorter intervals, translated in time and changed on null
sets. These operations are used to restart an autonomous evolution at an interior time.

## Main results

* `IsTracePrimitive.restrict_right`, `IsTracePrimitive.translate`, `IsTracePrimitive.congr_ae`.
-/

open Filter MeasureTheory Set

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Translation `t ↦ t − d` maps Lebesgue measure on `(a + d, b + d)` to Lebesgue measure on
`(a, b)`. -/
theorem measurePreserving_sub_restrict_Ioo (a b d : ℝ) :
    MeasurePreserving (fun t : ℝ => t - d) (volume.restrict (Ioo (a + d) (b + d)))
      (volume.restrict (Ioo a b)) := by
  have h := measurePreserving_add_right (volume : Measure ℝ) (-d)
  have hpre : (fun t : ℝ => t + -d) ⁻¹' Ioo a b = Ioo (a + d) (b + d) := by
    ext t
    simp only [mem_preimage, mem_Ioo, ← sub_eq_add_neg, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  rw [← hpre]
  exact h.restrict_preimage measurableSet_Ioo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Restrict a primitive to a shorter interval starting at the same time. -/
theorem IsTracePrimitive.restrict_right {a b c : ℝ} {q₀ : E} {q r : ℝ → E}
    (h : IsTracePrimitive a c q₀ q r) (hb : b ≤ c) : IsTracePrimitive a b q₀ q r :=
  ⟨h.1.mono_set (Ioo_subset_Ioo_right hb), ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_right hb) h.2⟩

omit [CompleteSpace E] in
/-- Translate an autonomous evolution interval and its two time fields. -/
theorem IsTracePrimitive.translate {a b : ℝ} {q₀ : E} {q r : ℝ → E}
    (h : IsTracePrimitive a b q₀ q r) (d : ℝ) :
    IsTracePrimitive (a + d) (b + d) q₀ (fun t => q (t - d)) (fun t => r (t - d)) := by
  let hpres := measurePreserving_sub_restrict_Ioo a b d
  refine ⟨hpres.integrable_comp_of_integrable h.1, ?_⟩
  filter_upwards [hpres.quasiMeasurePreserving.ae h.2] with t ht
  rwa [intervalIntegral.integral_comp_sub_right, add_sub_cancel_right]

omit [CompleteSpace E] in
/-- The primitive equations are insensitive to changes on null sets. -/
theorem IsTracePrimitive.congr_ae {a b : ℝ} {q₀ : E} {q q' r r' : ℝ → E}
    (h : IsTracePrimitive a b q₀ q r)
    (hq : q =ᵐ[volume.restrict (Ioo a b)] q') (hr : r =ᵐ[volume.restrict (Ioo a b)] r') :
    IsTracePrimitive a b q₀ q' r' := by
  refine ⟨h.1.congr hr, ?_⟩
  filter_upwards [h.2, hq, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
    with t ht hqt ht'
  rw [← hqt, ht, intervalIntegral.integral_of_le ht'.1.le, intervalIntegral.integral_of_le ht'.1.le]
  exact congrArg (q₀ + ·) (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioo_right ht'.2) hr))

end KineticTheory.Boltzmann.AMUXY.JFA
