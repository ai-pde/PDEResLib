import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionSegments
import PDEResearchLib.Toolkit.PDE.Continuation.UniformStep

/-!
# Continuation from a uniform local time and a nonincreasing energy

This file proves the abstract continuation step behind Theorem 1.4 (p. 1000: "a usual continuation
argument of local solutions, as given in Theorem 5.5, can be carried out"). Suppose every initial
state with energy at most `e` has a segment of length at least `T/2` whose energy stays below the
initial energy. Then, starting from such a state, segments can be glued on consecutive intervals,
forever, and the result solves the trace equation on every finite interval with energy at most the
initial energy.

## Main results

* `exists_globalEvolution_of_local`: the global evolution.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {H W E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedAddCommGroup F]
  (A : W → H) (j : H → E) (r : W → E) (f : W → F) (energy : H → ℝ)

/-- Glue local segments on consecutive intervals. The result satisfies the
same trace equation and energy bound on every finite interval. -/
theorem exists_globalEvolution_of_local {T e : ℝ} (hT : 0 < T)
    (hLocal : ∀ u₀ : H, energy u₀ ≤ e → ∃ t ∈ Ioo (T / 2) T, ∃ u₁ u,
      EvolutionSegment A j r f energy 0 t u₀ u₁ u)
    (u₀ : H) (h₀ : energy u₀ ≤ e) :
    ∃ u : ℝ → W, ∀ S > 0,
      MemLp u 2 (volume.restrict (Ioo 0 S)) ∧
      MemLp (f ∘ u) 2 (volume.restrict (Ioo 0 S)) ∧
      IsTracePrimitive 0 S (j u₀) (j ∘ A ∘ u) (r ∘ u) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 S), energy (A (u t)) ≤ energy u₀ := by
  let C : Set H := {x | energy x ≤ e}
  let P a b x u y := a ≤ b ∧ EvolutionSegment A j r f energy a b x y u
  have hStep (a : ℝ) (_ : 0 ≤ a) (x : H) (hx : x ∈ C) :
      ∃ b, a + T / 2 ≤ b ∧ ∃ u y, P a b x u y ∧ y ∈ C := by
    obtain ⟨t, ht, y, v, hv⟩ := hLocal x hx
    refine ⟨t + a, by linarith [ht.1], (fun s => v (s - a)), y, ?_,
      hv.endpoint_energy_le.trans hx⟩
    exact ⟨by linarith [ht.1], by simpa only [zero_add] using hv.translate a⟩
  obtain ⟨u, hu⟩ := (isSegmentFamily_evolution A j r f energy).exists_forall_of_uniformStep
    (τ := T / 2) (by positivity) hStep (show u₀ ∈ C from h₀)
  refine ⟨u, fun S _ => ?_⟩
  obtain ⟨b, hb, y, _, _, h⟩ := hu S
  have hsub : Ioo 0 S ⊆ Ioo 0 b := Ioo_subset_Ioo_right hb
  have hm := Measure.restrict_mono (μ := (volume : Measure ℝ)) hsub le_rfl
  exact ⟨h.mem.mono_measure hm, h.source.mono_measure hm, h.trace.restrict_right hb,
    ae_restrict_of_ae_restrict_of_subset hsub h.energy_le⟩

end KineticTheory.Boltzmann.AMUXY.JFA
