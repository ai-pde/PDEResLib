import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Extension of Hölder functions to the closure

A bounded Hölder function on a set `S` with values in a complete space has limits at all points of
the closure of `S`. The limits define a function on the closure with the same Hölder bound.

## Main results

* `HolderBound.exists_extension_closure`: the extension to the closure.
-/

open Set Filter Metric
open scoped Topology

namespace PDEResLib

variable {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] {α M : ℝ} {f : X → F}
  {S : Set X}

/-- Hölder functions map the traces of the neighborhoods of a point of the closure to a Cauchy
filter. -/
theorem HolderBound.cauchy_map (hf : HolderBound α M f S) (hα : 0 < α) {x : X}
    (hx : x ∈ closure S) : Cauchy (map f (𝓝[S] x)) := by
  have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
  have h1 : Tendsto (fun r : ℝ ↦ M * (2 * r) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun r : ℝ ↦ M * (2 * r) ^ α :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hα.le)
    have h3 := h2.tendsto 0
    rw [mul_zero, Real.zero_rpow hα.ne', mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := ((h1.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  refine ⟨f '' (S ∩ ball x r), image_mem_map (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr0))), ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  rw [dist_eq_norm]
  refine (hf.norm_sub_le y hy.1 z hz.1).trans_lt (lt_of_le_of_lt ?_ hr)
  have h4 : dist y z ≤ 2 * r := by
    linarith [dist_triangle_right y z x, mem_ball.1 hy.2, mem_ball.1 hz.2]
  have := hf.nonneg
  gcongr

/-- **Extension of a Hölder function to the closure**, with the same bound. -/
theorem HolderBound.exists_extension_closure [CompleteSpace F] (hf : HolderBound α M f S)
    (hα : 0 < α) : ∃ g : X → F, EqOn g f S ∧ HolderBound α M g (closure S) ∧
      ∀ x ∈ closure S, Tendsto f (𝓝[S] x) (𝓝 (g x)) := by
  have hex : ∀ x, ∃ y, x ∈ closure S → Tendsto f (𝓝[S] x) (𝓝 y) := fun x ↦ by
    by_cases hx : x ∈ closure S
    · have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
      obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.1 (hf.cauchy_map hα hx)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose g hg using hex
  refine ⟨g, fun x hx ↦ ?_, ⟨hf.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩, hg⟩
  · exact tendsto_nhds_unique
      ((hg x (subset_closure hx)).mono_left (pure_le_nhdsWithin hx)) (tendsto_pure_nhds f x)
  · have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    exact le_of_tendsto (hg x hx).norm (eventually_mem_nhdsWithin.mono hf.norm_le)
  · have hne : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hne' : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    have h1 : Tendsto (fun p : X × X ↦ ‖f p.1 - f p.2‖) (𝓝[S] x ×ˢ 𝓝[S] y) (𝓝 ‖g x - g y‖) :=
      (((hg x hx).comp tendsto_fst).sub ((hg y hy).comp tendsto_snd)).norm
    have h2 : Tendsto (fun p : X × X ↦ M * dist p.1 p.2 ^ α) (𝓝[S] x ×ˢ 𝓝[S] y)
        (𝓝 (M * dist x y ^ α)) := by
      have h3 : Tendsto (fun p : X × X ↦ dist p.1 p.2) (𝓝[S] x ×ˢ 𝓝[S] y) (𝓝 (dist x y)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.comp tendsto_fst).dist
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.comp tendsto_snd)
      exact (h3.rpow_const (Or.inr hα.le)).const_mul M
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := x) (s := S))
      (self_mem_nhdsWithin (a := y) (s := S))] with p hp
    exact hf.norm_sub_le p.1 hp.1 p.2 hp.2

end PDEResLib
