import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Closed operators commute with the Bochner integral (Hille's theorem)

An (unbounded) linear operator `A : D → X` on a subspace `D ⊆ X` is **closed** if its graph
`{(x, A x) : x ∈ D}` is closed in `X × X` (`ClosedOperator.graph`, `ClosedOperator.IsClosed`).

**Hille's theorem** (`ClosedOperator.integral_mem_and_map_eq`): if `f, g` are Bochner
integrable with `f t ∈ D` and `A (f t) = g t` for a.e. `t`, then `∫ f ∈ D` and
`A (∫ f) = ∫ g`.  Proof: `t ↦ (f t, g t)` is integrable with values in the closed subspace
`G = graph A`; composing with the continuous quotient map `X × X → (X × X)/G` (which kills `G`)
and using `∫ π ∘ Φ = π (∫ Φ)` shows `∫ (f, g) = (∫ f, ∫ g) ∈ G`.
-/

open MeasureTheory Filter Topology

namespace ClosedOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The graph `{(x, A x) : x ∈ D}` of an operator `A : D → X`, as a subspace of `X × X`. -/
def graph (D : Submodule ℝ X) (A : D →ₗ[ℝ] X) : Submodule ℝ (X × X) :=
  LinearMap.range (D.subtype.prod A)

/-- `p` belongs to `graph D A` if and only if there exists `h : p.1 ∈ D` such that `A ⟨p.1, h⟩`
equals `p.2`. -/
theorem mem_graph_iff {D : Submodule ℝ X} {A : D →ₗ[ℝ] X} {p : X × X} :
    p ∈ graph D A ↔ ∃ h : p.1 ∈ D, A ⟨p.1, h⟩ = p.2 := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.2, by simp⟩
  · rintro ⟨h, hA⟩
    exact ⟨⟨p.1, h⟩, by ext <;> simp [hA]⟩

/-- **Closed operator**: the graph is closed in `X × X`. -/
def IsClosedOperator (D : Submodule ℝ X) (A : D →ₗ[ℝ] X) : Prop :=
  IsClosed (graph D A : Set (X × X))

variable [CompleteSpace X] {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Integrals of functions valued in a closed subspace stay in the subspace.** -/
theorem integral_mem_of_isClosed {G : Submodule ℝ (X × X)} (hG : IsClosed (G : Set (X × X)))
    {Φ : α → X × X} (hΦ : Integrable Φ μ) (hmem : ∀ᵐ t ∂μ, Φ t ∈ G) :
    (∫ t, Φ t ∂μ) ∈ G := by
  haveI : IsClosed (G : Set (X × X)) := hG
  let π : (X × X) →L[ℝ] ((X × X) ⧸ G) := ⟨G.mkQ, Submodule.continuous_mkQ G⟩
  have hπ : ∀ p, π p = G.mkQ p := fun p => rfl
  have h1 : ∫ t, π (Φ t) ∂μ = π (∫ t, Φ t ∂μ) := π.integral_comp_comm hΦ
  have h2 : ∫ t, π (Φ t) ∂μ = 0 := by
    rw [← integral_zero]
    refine integral_congr_ae ?_
    filter_upwards [hmem] with t ht
    rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ht
  rw [h2, hπ, Submodule.mkQ_apply] at h1
  exact (Submodule.Quotient.mk_eq_zero G).mp h1.symm

/-- **Hille's theorem**: a closed operator commutes with the Bochner integral. -/
theorem integral_mem_and_map_eq {D : Submodule ℝ X} {A : D →ₗ[ℝ] X} (hA : IsClosedOperator D A)
    {f g : α → X} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ t ∂μ, ∃ h : f t ∈ D, A ⟨f t, h⟩ = g t) :
    ∃ h : (∫ t, f t ∂μ) ∈ D, A ⟨∫ t, f t ∂μ, h⟩ = ∫ t, g t ∂μ := by
  have hmem : ∀ᵐ t ∂μ, (f t, g t) ∈ graph D A := by
    filter_upwards [hfg] with t ht
    exact mem_graph_iff.mpr ht
  have h := integral_mem_of_isClosed hA (hf.prodMk hg) hmem
  rw [integral_pair hf hg] at h
  exact mem_graph_iff.mp h

end ClosedOperator
