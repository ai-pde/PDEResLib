import Mathlib.Topology.ExtendFrom
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderBound

/-!
# Extension of Hölder functions to the closure

A bounded Hölder function on a set `S` with values in a complete space has limits at all points of
the closure of `S`. The limits define a function on the closure with the same Hölder bound.

## Main results

* `HolderOnWith.exists_extension_closure`: the extension to the closure for Mathlib's predicate;
* `HolderBound.exists_extension_closure`: the same for bounded Hölder functions.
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

/-- **Extension of a Hölder function to the closure** in terms of Mathlib's predicate: a function
which is `HolderOnWith C r` on `S`, `0 < r`, with values in a complete space, has limits at the
points of `closure S`, and they define a function which is `HolderOnWith C r` on `closure S`. -/
theorem _root_.HolderOnWith.exists_extension_closure {Y : Type*} [PseudoMetricSpace Y]
    [CompleteSpace Y] {C r : NNReal} {f : X → Y} (hf : HolderOnWith C r f S) (hr : 0 < r) :
    ∃ g : X → Y, EqOn g f S ∧ HolderOnWith C r g (closure S) ∧
      ∀ x ∈ closure S, Tendsto f (𝓝[S] x) (𝓝 (g x)) := by
  classical
  have hlim (x : X) (hx : x ∈ closure S) :
      Tendsto f (𝓝[S] x) (𝓝 (S.piecewise f (extendFrom S f) x)) := by
    by_cases hxS : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hxS]
      exact hf.continuousOn hr x hxS
    · simpa [hxS] using tendsto_extendFrom (CompleteSpace.complete
        ((cauchy_nhds.mono' (mem_closure_iff_nhdsWithin_neBot.1 hx) nhdsWithin_le_nhds).map_of_le
          (hf.uniformContinuousOn hr) inf_le_right))
  refine ⟨_, piecewise_eqOn _ _ _, fun x hx y hy ↦ ?_, hlim⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  have := mem_closure_iff_nhdsWithin_neBot.1 hy
  have h1 : Tendsto (fun q : X × X ↦ C * edist q.1 q.2 ^ (r : ℝ)) (𝓝[S] x ×ˢ 𝓝[S] y)
      (𝓝 (C * edist x y ^ (r : ℝ))) :=
    ENNReal.Tendsto.const_mul (((tendsto_fst.mono_right nhdsWithin_le_nhds).edist
      (tendsto_snd.mono_right nhdsWithin_le_nhds)).ennrpow_const _) (.inr ENNReal.coe_ne_top)
  exact le_of_tendsto_of_tendsto (((hlim x hx).comp tendsto_fst).edist
    ((hlim y hy).comp tendsto_snd)) h1 (mem_of_superset
      (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin) fun q hq ↦ hf q.1 hq.1 q.2 hq.2)

/-- **Extension of a Hölder function to the closure**, with the same bound. -/
theorem HolderBound.exists_extension_closure [CompleteSpace F] (hf : HolderBound α M f S)
    (hα : 0 < α) : ∃ g : X → F, EqOn g f S ∧ HolderBound α M g (closure S) ∧
      ∀ x ∈ closure S, Tendsto f (𝓝[S] x) (𝓝 (g x)) := by
  lift α to NNReal using hα.le
  obtain ⟨g, hgf, hg, hlim⟩ := hf.holderOnWith.exists_extension_closure (by exact_mod_cast hα)
  refine ⟨g, hgf, ⟨hf.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩, hlim⟩
  · have := mem_closure_iff_nhdsWithin_neBot.1 hx
    exact le_of_tendsto (hlim x hx).norm (eventually_mem_nhdsWithin.mono hf.norm_le)
  · simpa [dist_eq_norm, hf.nonneg] using hg.dist_le hx hy

end PDEResLib
