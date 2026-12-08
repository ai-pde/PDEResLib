import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EndpointTest
import PDEResearchLib.Toolkit.PDE.Continuation.SegmentFamily

/-!
# Gluing finite time primitives at a common trace

A trace primitive on `(a, b)` is a function whose value at almost every time is the initial trace
plus the integral of its derivative. This file shows that two trace primitives on `(a, b)` and
`(b, c)` with matching trace at `b` glue to a primitive on `(a, c)`.

## Main results

* `IsTracePrimitive`: the primitive equation.
* `IsTracePrimitive.join`: gluing at a common trace.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A trace equation on a time interval, with the given initial trace
and the stated time derivative. -/
def IsTracePrimitive (a b : ℝ) (q₀ : E) (q r : ℝ → E) : Prop :=
  IntegrableOn r (Ioo a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b), q t = q₀ + ∫ s in a..t, r s

/-- The union of `(a, b)` and `(b, c)` is `(a, c)` up to the null set `{b}`. -/
theorem ae_Ioo_join {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (Ioo a b ∪ Ioo b c : Set ℝ) =ᵐ[volume] Ioo a c := by
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by
    simpa only [mem_singleton_iff] using (countable_singleton b).ae_notMem (volume : Measure ℝ)
  filter_upwards [hb] with t ht
  change (t ∈ Ioo a b ∪ Ioo b c) = (t ∈ Ioo a c)
  apply propext
  simp only [mem_union, mem_Ioo]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨hb, hc⟩)
    · exact ⟨ha, hb.trans hbc⟩
    · exact ⟨hab.trans hb, hc⟩
  · rintro ⟨ha, hc⟩
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact Or.inl ⟨ha, hlt⟩
    · exact Or.inr ⟨hgt, hc⟩

omit [CompleteSpace E] in
/-- Below the switching time `b`, the integral of `(Iio b).piecewise r s` is the integral of `r`. -/
theorem piecewise_primitive_integral_left {a b t : ℝ} {r s : ℝ → E}
    (ha : a ≤ t) (ht : t ≤ b) :
    (∫ x in a..t, (Iio b).piecewise r s x) = ∫ x in a..t, r x := by
  simp only [intervalIntegral.integral_of_le ha, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  exact piecewise_eq_of_mem (Iio b) r s (hx.2.trans_le ht)

omit [CompleteSpace E] in
/-- Above the switching time `b`, the integral of `(Iio b).piecewise r s` from `b` is the integral
of `s`. -/
theorem piecewise_primitive_integral_right {b t : ℝ} {r s : ℝ → E} (ht : b ≤ t) :
    (∫ x in b..t, (Iio b).piecewise r s x) = ∫ x in b..t, s x := by
  simp only [intervalIntegral.integral_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  exact piecewise_eq_of_notMem (Iio b) r s (not_lt_of_gt hx.1)

/-- Two primitive equations with a common trace at the join give the
primitive equation on the joined interval. -/
theorem IsTracePrimitive.join {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {q₀ : E} {q₁ q₂ r₁ r₂ : ℝ → E}
    (h₁ : IsTracePrimitive a b q₀ q₁ r₁)
    (h₂ : IsTracePrimitive b c (q₀ + ∫ s in a..b, r₁ s) q₂ r₂) :
    IsTracePrimitive a c q₀ ((Iio b).piecewise q₁ q₂) ((Iio b).piecewise r₁ r₂) := by
  let q := (Iio b).piecewise q₁ q₂
  let r := (Iio b).piecewise r₁ r₂
  have hLeft (f g : ℝ → E) :
      (Iio b).piecewise f g =ᵐ[volume.restrict (Ioo a b)] f :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono fun x hx =>
      piecewise_eq_of_mem (Iio b) f g hx.2
  have hRight (f g : ℝ → E) :
      (Iio b).piecewise f g =ᵐ[volume.restrict (Ioo b c)] g :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).mono fun x hx =>
      piecewise_eq_of_notMem (Iio b) f g (not_lt_of_gt hx.1)
  have hr₁ : IntegrableOn r (Ioo a b) := h₁.1.congr (hLeft r₁ r₂).symm
  have hr₂ : IntegrableOn r (Ioo b c) := h₂.1.congr (hRight r₁ r₂).symm
  have he := Measure.restrict_congr_set (ae_Ioo_join hab hbc)
  have hr : IntegrableOn r (Ioo a c) := by
    change Integrable _ (volume.restrict (Ioo a c))
    rw [← he]
    exact hr₁.union hr₂
  refine ⟨hr, ?_⟩
  rw [ae_restrict_Ioo_iff_of_le hab.le hbc.le]
  constructor
  · filter_upwards [h₁.2, hLeft q₁ q₂,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with t ht hq htI
    rw [hq, ht, piecewise_primitive_integral_left htI.1.le htI.2.le]
  · filter_upwards [h₂.2, hRight q₁ q₂,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
      with t ht hq htI
    have hi₁ : IntervalIntegrable r volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hr₁
    have hi₂ : IntervalIntegrable r volume b t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
        (hr₂.mono_set (Ioo_subset_Ioo_right htI.2.le))
    have hI : (∫ s in a..t, r s) = (∫ s in a..b, r₁ s) + ∫ s in b..t, r₂ s :=
      (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm.trans
        (congrArg₂ (· + ·) (piecewise_primitive_integral_left hab.le le_rfl)
          (piecewise_primitive_integral_right htI.1.le))
    change q t = q₀ + ∫ s in a..t, r s
    have hq' : q t = q₂ t := hq
    rw [hq', ht, hI, add_assoc]

end KineticTheory.Boltzmann.AMUXY.JFA
