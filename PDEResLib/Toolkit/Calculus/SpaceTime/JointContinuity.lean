import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Joint continuity from separate continuity and equi-Lipschitz bounds

A function `f : ℝ → E → ℝ` (`E` a pseudo-metric space) that is continuous in the time variable
`s ∈ I` for each fixed `z`, and Lipschitz at each `z₀` uniformly in `s ∈ I` (locally, with a
constant depending on `z₀`), is jointly continuous on `I ×ˢ univ`
(`continuousOn_prod_of_continuousWithinAt_of_lipschitz`).
-/

open Set Filter Topology

namespace Toolkit.Calculus

/-- **Joint continuity from continuity in time and local equi-Lipschitz bounds in space.** -/
theorem continuousOn_prod_of_continuousWithinAt_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E → ℝ} {I : Set ℝ}
    (ht : ∀ z, ∀ s ∈ I, ContinuousWithinAt (fun τ ↦ f τ z) I s)
    (hL : ∀ z₀ : E, ∃ δ > 0, ∃ L : ℝ, ∀ s ∈ I, ∀ z, dist z z₀ < δ →
      dist (f s z) (f s z₀) ≤ L * dist z z₀) :
    ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2) (I ×ˢ univ) := by
  rintro ⟨s₀, z₀⟩ ⟨hs₀, -⟩
  obtain ⟨δ, hδ, L, hLz⟩ := hL z₀
  have h1 : Tendsto (fun p : ℝ × E ↦ L * dist p.2 z₀) (𝓝[I ×ˢ univ] (s₀, z₀)) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ × E ↦ dist (f p.1 z₀) (f s₀ z₀)) (𝓝[I ×ˢ univ] (s₀, z₀)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((ht z₀ s₀ hs₀).tendsto.comp
      (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ hp ↦ hp.1))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ (by simpa using h1.add h2))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds z₀ hδ))] with p hp hz
  exact (dist_triangle _ (f p.1 z₀) _).trans (by gcongr; exact hLz _ hp.1 _ hz)

end Toolkit.Calculus
