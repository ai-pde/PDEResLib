import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Duality
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence

/-!
# The perimeter of a `C¹` domain

For a bounded set `A` with `C¹` boundary, the perimeter of `A` in an open set `Ω` is the surface
measure of the part of `∂A` in `Ω`:

  `P(A; Ω) = σ(∂A ∩ Ω)`

(`PDEResLib.HasCkBoundary.perimeter_eq`), where `σ` is the boundary measure, that is the
`(n-1)`-dimensional Hausdorff measure on `∂A`. In particular `A` has finite perimeter.

By the divergence theorem, `∫_A div φ = ∫_{∂A} ⟪φ, ν⟫ dσ`. The supremum over the test fields `φ`
on `Ω` with `|φ| ≤ 1` is `∫_{∂A ∩ Ω} |ν| dσ` by duality, and `|ν| = 1` on `∂A`.
-/

open MeasureTheory TopologicalSpace Set Bornology
open scoped ENNReal RealInnerProductSpace Distributions

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A : Set E}

/-- A bounded set with `C¹` boundary is Lebesgue measurable. -/
theorem HasCkBoundary.nullMeasurableSet (h : HasCkBoundary 1 A) (hb : IsBounded A) :
    NullMeasurableSet A (volume : Measure E) := by
  obtain ⟨T⟩ := HasGraphBoundary.nonempty_graphAtlas h hb.isCompact_closure
  exact nullMeasurableSet_of_null_frontier (T.addHaar_frontier_eq_zero volume)

/-- **The perimeter of a bounded `C¹` domain** `A` in an open set `Ω` is the surface measure of
`∂A ∩ Ω`. -/
theorem HasCkBoundary.perimeter_eq (h : HasCkBoundary 1 A) (hb : IsBounded A) (Ω : Opens E) :
    perimeter volume Ω A = boundaryMeasure A Ω := by
  have := (h.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  have hAm := h.nullMeasurableSet hb
  have hν : LocallyIntegrableOn (outwardNormal A) Ω (boundaryMeasure A) :=
    (Integrable.of_bound (h.measurable_outwardNormal le_rfl).aestronglyMeasurable 1
      (.of_forall norm_outwardNormal_le_one)).locallyIntegrable.locallyIntegrableOn _
  have hσ : boundaryMeasure A Ω = ∫⁻ x in Ω, ‖outwardNormal A x‖ₑ ∂boundaryMeasure A := by
    rw [← setLIntegral_one]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_mem_frontier_boundaryMeasure] with x hx
    rw [← ofReal_norm, h.norm_outwardNormal le_rfl hx, ENNReal.ofReal_one]
  rw [hσ, lintegral_eNorm_eq_iSup_testFunction hν,
    perimeter_eq_iSup (hAm.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg _ ?_
  have h0 : ∀ x ∉ (Ω : Set E), φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (φ.tsupport_subset hx')
  have h1 : ∀ x ∉ (Ω : Set E), fderiv ℝ φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx' ↦
      hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ hx'))
  have hdiv := h.setIntegral_divergence_eq hb isOpen_univ (subset_univ _)
    (φ.contDiff.of_le (by simp)).contDiffOn
  have h2 : ∫ x in Ω, ⟪outwardNormal A x, φ x⟫ ∂boundaryMeasure A =
      ∫ x, ⟪outwardNormal A x, φ x⟫ ∂boundaryMeasure A :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) fun x hx ↦ by
      rw [h0 x hx, inner_zero_right]
  rw [h2, inter_comm, ← Measure.restrict_restrict Ω.isOpen.measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h1 x hx], hdiv]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)

/-- A bounded set with `C¹` boundary has finite perimeter. -/
theorem HasCkBoundary.perimeter_lt_top (h : HasCkBoundary 1 A) (hb : IsBounded A) (Ω : Opens E) :
    perimeter volume Ω A < ⊤ := by
  have := (h.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  rw [h.perimeter_eq hb]
  exact measure_lt_top _ _

end PDEResLib
