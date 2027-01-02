import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Singular functions are essentially unbounded

If `‖f x‖ → ∞` as `x → x₀`, `x ≠ x₀`, then `‖f‖_{L^∞(s)} = ∞` for every neighbourhood `s` of `x₀`
(`PDEResLib.eLpNorm_top_eq_top_of_tendsto_norm_atTop`), for a measure which is positive on nonempty
open sets and a point `x₀` which is not isolated.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PDEResLib

/-- **Singular functions are essentially unbounded**: if `‖f x‖ → ∞` as `x → x₀`, `x ≠ x₀`, then
`‖f‖_{L^∞(s)} = ∞` for every neighbourhood `s` of `x₀`. -/
theorem eLpNorm_top_eq_top_of_tendsto_norm_atTop {X G : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup G] {μ : Measure X}
    [μ.IsOpenPosMeasure] {x₀ : X} [(𝓝[≠] x₀).NeBot] {f : X → G} {s : Set X} (hs : s ∈ 𝓝 x₀)
    (h : Tendsto (‖f ·‖) (𝓝[≠] x₀) atTop) : eLpNorm f ⊤ (μ.restrict s) = ⊤ := by
  by_contra hf
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top hf
  have hae : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ (eLpNorm f ⊤ (μ.restrict s)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ.restrict s)] with x hx
    rw [← eLpNorm_exponent_top hm] at hx
    simpa using ENNReal.toReal_mono hf hx
  obtain ⟨U, hU, hxU, hUs⟩ := mem_nhdsWithin.1 (inter_mem (mem_nhdsWithin_of_mem_nhds
    (interior_mem_nhds.2 hs)) (h.eventually_gt_atTop (eLpNorm f ⊤ (μ.restrict s)).toReal))
  have hne : (U ∩ {x₀}ᶜ).Nonempty := (𝓝[≠] x₀).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)) self_mem_nhdsWithin)
  refine (hU.inter isOpen_compl_singleton).measure_pos μ hne |>.ne' ?_
  have h0 := ae_iff.1 (ae_mono (Measure.restrict_mono interior_subset le_rfl) hae)
  rw [Measure.restrict_apply' isOpen_interior.measurableSet] at h0
  refine measure_mono_null ?_ h0
  exact fun x hx ↦ ⟨not_le.2 (hUs hx).2, (hUs hx).1⟩

end PDEResLib
