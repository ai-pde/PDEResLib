import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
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
    (ht : ∀ z, ∀ s ∈ I, ContinuousWithinAt (fun τ => f τ z) I s)
    (hL : ∀ z₀ : E, ∃ δ > 0, ∃ L : ℝ, ∀ s ∈ I, ∀ z, dist z z₀ < δ →
      dist (f s z) (f s z₀) ≤ L * dist z z₀) :
    ContinuousOn (fun p : ℝ × E => f p.1 p.2) (I ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨s₀, z₀⟩ ⟨hs₀, -⟩ ε hε
  obtain ⟨δ₁, hδ₁, L, hLz⟩ := hL z₀
  obtain ⟨δ₂, hδ₂, hτ⟩ := Metric.continuousWithinAt_iff.1 (ht z₀ s₀ hs₀) (ε / 2) (half_pos hε)
  set L' := |L| + 1 with hL'
  have hL'0 : 0 < L' := by positivity
  refine ⟨min δ₁ (min δ₂ (ε / (2 * L'))), by positivity, ?_⟩
  rintro ⟨s, z⟩ ⟨hs, -⟩ hd
  have hd1 : dist s s₀ ≤ dist (s, z) (s₀, z₀) := le_max_left _ _
  have hd2 : dist z z₀ ≤ dist (s, z) (s₀, z₀) := le_max_right _ _
  have hzδ : dist z z₀ < δ₁ := lt_of_le_of_lt hd2 (lt_of_lt_of_le hd (min_le_left _ _))
  have hsδ : dist s s₀ < δ₂ := lt_of_le_of_lt hd1
    (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _)))
  have hzε : dist z z₀ < ε / (2 * L') := lt_of_le_of_lt hd2
    (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _)))
  have h1 : dist (f s z) (f s z₀) < ε / 2 := by
    have h := hLz s hs z hzδ
    have hz0 := dist_nonneg (x := z) (y := z₀)
    calc dist (f s z) (f s z₀) ≤ L * dist z z₀ := h
      _ ≤ L' * dist z z₀ := mul_le_mul_of_nonneg_right (by rw [hL']; linarith [le_abs_self L])
          hz0
      _ < L' * (ε / (2 * L')) := mul_lt_mul_of_pos_left hzε hL'0
      _ = ε / 2 := by field_simp
  have h2 : dist (f s z₀) (f s₀ z₀) < ε / 2 := hτ hs hsδ
  calc dist (f s z) (f s₀ z₀) ≤ dist (f s z) (f s z₀) + dist (f s z₀) (f s₀ z₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end Toolkit.Calculus
