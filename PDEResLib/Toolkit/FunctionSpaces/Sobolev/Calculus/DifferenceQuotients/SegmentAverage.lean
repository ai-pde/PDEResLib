import PDEResLib.Toolkit.FunctionSpaces.Holder.SegmentAverage
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Segment

/-!
# Averages along segments in `Lᵖ`

The averages of a function in `Lᵖ(S)` over the segments `[x, x + w]` which are contained in `S` are
in `Lᵖ`, with the same bound. The bound does not depend on the length of the segments.

## Main results

* `eLpNorm_segmentAverage_le`: the bound of the average in `Lᵖ`.
* `MemLp.segmentAverage`: the average is in `Lᵖ`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {S T : Set E} {w : E} {p : ℝ≥0∞}

/-- The average of a function measurable on `S` agrees a.e. on `T` with the average of a function
measurable on the whole space, if the segments from the points of `T` stay in `S`. -/
private theorem exists_stronglyMeasurable_segmentAverage_ae_eq (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hg : AEStronglyMeasurable g (μ.restrict S))
    (hTS : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ S) :
    ∃ G : E → F, StronglyMeasurable G ∧ G =ᵐ[μ.restrict S] g ∧
      segmentAverage w g =ᵐ[μ.restrict T] segmentAverage w G := by
  refine ⟨hg.mk g, hg.stronglyMeasurable_mk, hg.ae_eq_mk.symm, ?_⟩
  refine (ae_restrict_iff' hT).2 ?_
  filter_upwards [ae_intervalIntegral_comp_add_smul_congr hS hg.ae_eq_mk w] with x hx hxT
  exact (hx (hTS x hxT)).2

/-- The average of a function measurable on `S` is measurable on every set whose segments stay in
`S`. -/
theorem aestronglyMeasurable_segmentAverage (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hg : AEStronglyMeasurable g (μ.restrict S))
    (hTS : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ S) :
    AEStronglyMeasurable (segmentAverage w g) (μ.restrict T) := by
  obtain ⟨G, hG, -, h⟩ := exists_stronglyMeasurable_segmentAverage_ae_eq hS hT hg hTS
  refine AEStronglyMeasurable.congr (StronglyMeasurable.aestronglyMeasurable ?_) h.symm
  have h1 : StronglyMeasurable fun z : E × ℝ ↦ G (z.1 + z.2 • w) :=
    hG.comp_measurable (measurable_fst.add (measurable_snd.smul measurable_const))
  have h2 : segmentAverage w G = fun x ↦ ∫ t in Ioc (0 : ℝ) 1, G (x + t • w) :=
    funext fun x ↦ intervalIntegral.integral_of_le zero_le_one
  simpa [h2] using h1.integral_prod_right

/-- **Averages along segments in `Lᵖ`**: `‖∫₀¹ g(· + t w) dt‖_{Lᵖ(T)} ≤ ‖g‖_{Lᵖ(S)}` for
`1 ≤ p < ∞`, if the segments from the points of `T` stay in `S`. -/
theorem eLpNorm_segmentAverage_le (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hg : AEStronglyMeasurable g (μ.restrict S))
    (hTS : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ S) (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    eLpNorm (segmentAverage w g) p (μ.restrict T) ≤ eLpNorm g p (μ.restrict S) := by
  have hm := aestronglyMeasurable_segmentAverage hS hT hg hTS
  obtain ⟨G, hG, hGg, h⟩ := exists_stronglyMeasurable_segmentAverage_ae_eq hS hT hg hTS
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  rw [eLpNorm_congr_ae h, ← eLpNorm_congr_ae hGg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hm.congr h),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hG.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  exact setLIntegral_enorm_intervalIntegral_comp_add_smul_rpow_le hG hTS hq

/-- The average along segments of a function in `Lᵖ` is in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.segmentAverage (hg : MemLp g p (μ.restrict S))
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hTS : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ S) (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    MemLp (PDEResLib.segmentAverage w g) p (μ.restrict T) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1)).2 <|
    (eLpNorm_segmentAverage_le hS hT hg.aestronglyMeasurable hTS hp1 hp).trans_lt
      hg.eLpNorm_lt_top

end PDEResLib
