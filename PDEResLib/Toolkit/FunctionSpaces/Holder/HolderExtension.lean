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
  lift α to NNReal using hα.le
  exact (cauchy_nhds.mono' hne nhdsWithin_le_nhds).map_of_le
    (hf.holderOnWith.uniformContinuousOn (by exact_mod_cast hα)) inf_le_right

/-- **Extension of a Hölder function to the closure**, with the same bound. -/
theorem HolderBound.exists_extension_closure [CompleteSpace F] (hf : HolderBound α M f S)
    (hα : 0 < α) : ∃ g : X → F, EqOn g f S ∧ HolderBound α M g (closure S) ∧
      ∀ x ∈ closure S, Tendsto f (𝓝[S] x) (𝓝 (g x)) := by
  have hex : ∀ x ∈ closure S, ∃ y, Tendsto f (𝓝[S] x) (𝓝 y) := fun x hx ↦
    CompleteSpace.complete (hf.cauchy_map hα hx)
  choose! g hg using hex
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
        (𝓝 (M * dist x y ^ α)) :=
      (((tendsto_fst.mono_right nhdsWithin_le_nhds).dist (tendsto_snd.mono_right
        nhdsWithin_le_nhds)).rpow_const (Or.inr hα.le)).const_mul M
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := x) (s := S))
      (self_mem_nhdsWithin (a := y) (s := S))] with p hp
    exact hf.norm_sub_le p.1 hp.1 p.2 hp.2

end PDEResLib
