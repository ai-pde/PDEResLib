import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Gluing local continuous representatives

A function on an open set which is almost everywhere equal to a continuous function near every point
has a single representative which agrees with every local continuous representative.

## Main results

* `exists_ae_eq_forall_eqOn`: the global representative.
* `exists_contDiffOn_ae_eq_of_local`: if the local representatives are of class `Cᵐ`, so is the
  global one.
-/

open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology

namespace PDEResLib

variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace F] [T2Space F] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- **Gluing of local representatives.** If `u` is almost everywhere equal to a continuous function
near every point of an open set `Ω`, then there is a function `v`, equal to `u` almost everywhere on
`Ω`, which agrees on every open set `V ⊆ Ω` with every continuous representative of `u` on `V`. -/
theorem exists_ae_eq_forall_eqOn {Ω : Set X} (hΩ : IsOpen Ω) {u : X → F}
    (h : ∀ x ∈ Ω, ∃ V ⊆ Ω, IsOpen V ∧ x ∈ V ∧ ∃ g : X → F, ContinuousOn g V ∧
      u =ᵐ[μ.restrict V] g) :
    ∃ v : X → F, u =ᵐ[μ.restrict Ω] v ∧ ∀ V ⊆ Ω, IsOpen V → ∀ g : X → F, ContinuousOn g V →
      u =ᵐ[μ.restrict V] g → EqOn v g V := by
  have : Nonempty (X → F) := ⟨u⟩
  choose! V hVΩ hV hxV g hg hug using h
  have huniq : ∀ V₁ V₂ : Set X, IsOpen V₁ → IsOpen V₂ → ∀ g₁ g₂ : X → F, ContinuousOn g₁ V₁ →
      ContinuousOn g₂ V₂ → u =ᵐ[μ.restrict V₁] g₁ → u =ᵐ[μ.restrict V₂] g₂ →
      EqOn g₁ g₂ (V₁ ∩ V₂) := fun V₁ V₂ hV₁ hV₂ g₁ g₂ hg₁ hg₂ hu₁ hu₂ ↦ by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ (hV₁.inter hV₂) (hg₁.mono inter_subset_left)
      (hg₂.mono inter_subset_right)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hu₁,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hu₂] with x h₁ h₂
      using h₁.symm.trans h₂
  have hv : ∀ V' ⊆ Ω, IsOpen V' → ∀ g' : X → F, ContinuousOn g' V' →
      u =ᵐ[μ.restrict V'] g' → EqOn (fun x ↦ g x x) g' V' := fun V' hV'Ω hV' g' hg' hu' x hx ↦
    huniq (V x) V' (hV x (hV'Ω hx)) hV' (g x) g' (hg x (hV'Ω hx)) hg' (hug x (hV'Ω hx)) hu'
      ⟨hxV x (hV'Ω hx), hx⟩
  refine ⟨fun x ↦ g x x, ?_, hv⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  have hxΩ : x ∈ Ω := (not_imp.1 hx).1
  refine ⟨{y | ¬(y ∈ V x → u y = g x y)}, mem_nhdsWithin.2 ⟨V x, hV x hxΩ, hxV x hxΩ, ?_⟩, ?_⟩
  · rintro y ⟨hyV, hy⟩ hy'
    exact hy fun _ ↦ (hy' hyV).trans (hv (V x) (hVΩ x hxΩ) (hV x hxΩ) (g x) (hg x hxΩ) (hug x hxΩ)
      hyV).symm
  · exact ae_iff.1 ((ae_restrict_iff' (hV x hxΩ).measurableSet).1 (hug x hxΩ))

/-- **Gluing local representatives**: if every point of `Ω` has a ball in `Ω` on which `u`
agrees a.e. with a function of class `Cᵐ` on that ball, then `u` agrees a.e. on `Ω` with a
function of class `Cᵐ` on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [μ.IsOpenPosMeasure] {m : ℕ∞} {u : E → G}
    (h : ∀ x ∈ (Ω : Set E), ∃ r > 0, ball x r ⊆ Ω ∧ ∃ g : E → G, ContDiffOn ℝ m g (ball x r) ∧
      u =ᵐ[μ.restrict (ball x r)] g) :
    ∃ g : E → G, ContDiffOn ℝ m g Ω ∧ u =ᵐ[μ.restrict Ω] g := by
  obtain ⟨v, huv, hv⟩ := exists_ae_eq_forall_eqOn (μ := μ) Ω.isOpen (u := u) fun x hx ↦ by
    obtain ⟨r, hr, hrΩ, g, hg, hgu⟩ := h x hx
    exact ⟨ball x r, hrΩ, isOpen_ball, mem_ball_self hr, g, hg.continuousOn, hgu⟩
  refine ⟨v, fun x hx ↦ ?_, huv⟩
  obtain ⟨r, hr, hrΩ, g, hg, hgu⟩ := h x hx
  have hB := ball_mem_nhds x hr
  exact ((hg.contDiffAt hB).congr_of_eventuallyEq (eventually_of_mem hB
    (hv _ hrΩ isOpen_ball g hg.continuousOn hgu))).contDiffWithinAt

end PDEResLib
