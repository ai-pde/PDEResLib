import PDEResearchLib.Galerkin.Setting
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Abstract Galerkin theory, VII: existence of a Galerkin basis

Every Gelfand triple `V ⊂ H` with `V` separable and infinite-dimensional has a Galerkin basis
(`exists_basis`): extract a linearly independent subfamily (`exists_linearIndependent`) of a dense
sequence `(vₙ)` in `V`, enumerate it (it is infinite since `V` is), apply Gram–Schmidt in `H` to its
image under `ι`, and pull back along the injective `ι`. No compactness of `ι` is needed.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An infinite-dimensional separable energy space admits a Galerkin basis for the Gelfand triple.
-/
theorem exists_basis (G : GelfandTriple V H) [TopologicalSpace.SeparableSpace V]
    (hV : ¬ FiniteDimensional ℝ V) : Nonempty (Basis G) := by
  -- a dense sequence and a linearly independent subfamily with the same span
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq V
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range v)
  have hdense : (Submodule.span ℝ b).topologicalClosure = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [hbspan, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact closure_mono Submodule.subset_span (hv x)
  -- `b` is infinite: otherwise its span is finite-dimensional, closed and dense, hence `⊤`
  have hbinf : b.Infinite := by
    intro hfin
    haveI : FiniteDimensional ℝ (Submodule.span ℝ b) := FiniteDimensional.span_of_finite ℝ hfin
    have htop : Submodule.span ℝ b = ⊤ := by
      rw [← (Submodule.span ℝ b).closed_of_finiteDimensional.submodule_topologicalClosure_eq]
      exact hdense
    exact hV (Module.finite_def.2 (htop ▸ Submodule.fg_span hfin))
  haveI : Infinite b := hbinf.to_subtype
  haveI : Countable b := ((Set.countable_range v).mono hbsub).to_subtype
  obtain ⟨_⟩ := nonempty_denumerable b
  -- enumerate `b`
  set u : ℕ → V := fun n => ((Denumerable.eqv b).symm n : V) with hu
  have hu_li : LinearIndependent ℝ u := hbli.comp _ (Denumerable.eqv b).symm.injective
  have hu_range : Set.range u = b := by
    rw [hu, show (fun n => ((Denumerable.eqv b).symm n : V)) =
      Subtype.val ∘ (Denumerable.eqv b).symm from rfl, Set.range_comp,
      Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
  -- push forward to `H` and orthonormalize
  set f : ℕ → H := fun n => G.ι (u n) with hf
  have hf_li : LinearIndependent ℝ f :=
    hu_li.map' (G.ι : V →ₗ[ℝ] H) (LinearMap.ker_eq_bot_of_injective G.injective)
  have hf_range : Set.range f = G.ι '' Set.range u := by
    rw [hf, show (fun n => G.ι (u n)) = G.ι ∘ u from rfl, Set.range_comp]
  set e : ℕ → H := InnerProductSpace.gramSchmidtNormed ℝ f with he
  have he_span : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range f) := by
    rw [← Set.image_univ, he, InnerProductSpace.span_gramSchmidtNormed, Set.image_univ,
      InnerProductSpace.span_gramSchmidt]
  have he_mem : ∀ k, e k ∈ (Submodule.span ℝ (Set.range u)).map (G.ι : V →ₗ[ℝ] H) := by
    intro k
    rw [Submodule.map_span]
    change e k ∈ Submodule.span ℝ (G.ι '' Set.range u)
    rw [← hf_range, ← he_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  -- pull back along the injective `ι`
  choose w hw hwe using fun k => Submodule.mem_map.1 (he_mem k)
  have hιw : (fun k => G.ι (w k)) = e := funext hwe
  have hw_span : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range u) := by
    apply Submodule.map_injective_of_injective (f := (G.ι : V →ₗ[ℝ] H)) G.injective
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp]
    change Submodule.span ℝ (Set.range (fun k => G.ι (w k))) = _
    rw [hιw, he_span, hf_range]
    rfl
  exact ⟨{ w := w
           orthonormal := hιw ▸ InnerProductSpace.gramSchmidtNormed_orthonormal hf_li
           dense := by rw [hw_span, hu_range]; exact hdense }⟩

end AbstractGalerkin
