import PDEResLib.Toolkit.PDE.WeakLimits.Oscillation.Periodic
import PDEResLib.Toolkit.PDE.WeakLimits.YoungMeasures.Existence

/-!
# The Young measure of an oscillating sequence

Let `g` be periodic with respect to a lattice with cell `Y`. The sequence `x ↦ g(n x)` generates the
Young measure which is independent of `x` and equal to the distribution of `g` on `Y`.

## Main results

* `PDEResLib.generatesYoungMeasure_periodic`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [TopologicalSpace F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Young measure of an oscillating sequence**: if `g` is periodic with respect to the lattice of
the basis `b`, then `x ↦ g(n x)` generates the constant Young measure given by the distribution of
`g` on the cell of `b`. -/
theorem generatesYoungMeasure_periodic {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) {g : E → F}
    (hg : Measurable g) (hper : ∀ i x, g (b i + x) = g x) :
    GeneratesYoungMeasure (fun n x ↦ g ((n : ℝ) • x)) (Kernel.const E
      (((μ (ZSpan.fundamentalDomain b))⁻¹ • μ.restrict (ZSpan.fundamentalDomain b)).map g)) μ := by
  intro φ ψ hφ
  have hψg : StronglyMeasurable fun x ↦ ψ (g x) :=
    (ψ.continuous.measurable.comp hg).stronglyMeasurable
  have h1 := (tendsto_integral_smul_comp_smul_of_periodic (μ := μ) b hψg
    (fun x ↦ ψ.norm_coe_le_norm (g x)) (fun i x ↦ by rw [hper]) hφ).comp
    tendsto_natCast_atTop_atTop
  have e : ∫ y, ψ y ∂(((μ (ZSpan.fundamentalDomain b))⁻¹ •
      μ.restrict (ZSpan.fundamentalDomain b)).map g) =
        ⨍ y in ZSpan.fundamentalDomain b, ψ (g y) ∂μ := by
    rw [integral_map hg.aemeasurable ψ.continuous.measurable.aestronglyMeasurable, average,
      Measure.restrict_apply_univ]
  simp only [Kernel.const_apply, e, integral_mul_const]
  exact h1

end PDEResLib
