import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Almost everywhere limits of Hölder functions

If functions which are uniformly Hölder continuous on an open set converge almost everywhere, then
they converge at every point, and the limit is Hölder continuous with the same constant.

## Main results

* `exists_holder_representative_of_tendsto_ae`: the limit has a Hölder continuous representative.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

namespace PDEResLib

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

/-- **Almost everywhere limits of Hölder functions.** If `‖vₙ(x) − vₙ(y)‖ ≤ K |x − y|^α` on an open
set `U` for all `n` and `vₙ → g` a.e. on `U`, then `g` is a.e. equal on `U` to a function with the
same bound. -/
theorem exists_holder_representative_of_tendsto_ae {U : Set X} (hU : IsOpen U) {α K : ℝ}
    (hα : 0 < α) {v : ℕ → X → F} {g : X → F}
    (hv : ∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖v n x - v n y‖ ≤ K * dist x y ^ α)
    (h : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n ↦ v n x) atTop (𝓝 (g x))) :
    ∃ w : X → F, g =ᵐ[μ.restrict U] w ∧ ∀ x ∈ U, ∀ y ∈ U, ‖w x - w y‖ ≤ K * dist x y ^ α := by
  have hlim : ∀ x ∈ U, ∃ l, Tendsto (fun n ↦ v n x) atTop (𝓝 l) := fun x hx ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    -- a point of convergence close to `x`
    have h1 : ∀ᶠ y in 𝓝 x, K * dist x y ^ α < ε / 3 := by
      have h2 : ContinuousAt (fun y ↦ K * dist x y ^ α) x :=
        ((continuous_const.dist continuous_id).continuousAt.rpow_const (.inr hα.le)).const_mul K
      refine h2.eventually_lt_const ?_
      simpa [Real.zero_rpow hα.ne'] using by positivity
    obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (h1.and (hU.mem_nhds hx))
    have h3 : ∃ y ∈ O, Tendsto (fun n ↦ v n y) atTop (𝓝 (g y)) := by
      by_contra! hne
      have h4 : μ.restrict U O = 0 := measure_mono_null (fun y hy ↦ hne y hy) (ae_iff.1 h)
      rw [Measure.restrict_apply hOo.measurableSet] at h4
      exact ((hOo.inter hU).measure_pos μ ⟨x, hxO, hx⟩).ne' h4
    obtain ⟨y, hy, hyt⟩ := h3
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyt.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h5 := (hv m x hx y (hO y hy).2).trans_lt (hO y hy).1
    have h6 := (hv n x hx y (hO y hy).2).trans_lt (hO y hy).1
    rw [← dist_eq_norm] at h5 h6
    calc dist (v m x) (v n x) ≤ dist (v m x) (v m y) + dist (v m y) (v n y) +
          dist (v n y) (v n x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (v n y)]
          exact add_lt_add (add_lt_add h5 (hN m hm n hn)) h6
      _ = ε := by ring
  choose! w hw using hlim
  refine ⟨w, ?_, fun x hx y hy ↦ ?_⟩
  · filter_upwards [h, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact tendsto_nhds_unique hx (hw x hxU)
  · exact le_of_tendsto ((hw x hx).sub (hw y hy)).norm (.of_forall fun n ↦ hv n x hx y hy)

end PDEResLib
