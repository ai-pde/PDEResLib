import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Partition
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Variation

/-!
# The variation along an exhaustion

The variation `|Du|(Ω)` is the supremum of `|Du|(U k)` over an increasing sequence of open sets
`U k`, relatively compact in `Ω`, which exhausts `Ω`
(`PDEResLib.variation_eq_iSup_of_exhaustion`). This reduces statements about locally integrable
functions to integrable ones.
-/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal RealInnerProductSpace Distributions

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every open set `Ω` has an increasing sequence of open subsets with compact closure in `Ω`, such
that every compact subset of `Ω` is contained in one of them. -/
theorem exists_opens_exhaustion [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Opens E) :
    ∃ U : ℕ → Opens E, Monotone U ∧ (∀ k, IsCompact (closure (U k : Set E))) ∧
      (∀ k, closure (U k : Set E) ⊆ Ω) ∧
      ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ k, K ⊆ U k := by
  obtain ⟨K, hK, hKi, hU⟩ := exists_isCompact_exhaustion_of_isOpen Ω.isOpen
  have hmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  have hcl : ∀ k, closure (interior (K k)) ⊆ K k := fun k ↦
    closure_minimal interior_subset (hK k).isClosed
  refine ⟨fun k ↦ ⟨interior (K k), isOpen_interior⟩, fun i j hij ↦ interior_mono (hmono hij),
    fun k ↦ (hK k).of_isClosed_subset isClosed_closure (hcl k),
    fun k ↦ (hcl k).trans (hU ▸ subset_iUnion K k), fun L hL hLc ↦ ?_⟩
  refine hLc.elim_directed_cover _ (fun _ ↦ isOpen_interior) (fun x hx ↦ ?_)
    (Monotone.directed_le fun i j hij ↦ interior_mono (hmono hij))
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hU.symm ▸ hL hx : x ∈ ⋃ m, K m)
  exact mem_iUnion.2 ⟨m + 1, hKi m hm⟩

variable [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The variation is the supremum over an exhaustion**. -/
theorem variation_eq_iSup_of_exhaustion {U : ℕ → Opens E} (hU : ∀ k, U k ≤ Ω)
    (hK : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ k, K ⊆ U k) (u : E → F) :
    variation μ Ω u = ⨆ k, variation μ (U k) u := by
  refine le_antisymm (variation_le_iff.2 fun Φ hΦ ↦ ?_) (iSup_le fun k ↦ variation_mono (hU k))
  obtain ⟨k, hk⟩ := hK _ Φ.tsupport_subset Φ.hasCompactSupport
  let Ψ : 𝓓(U k, HSHom E F) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hk⟩
  refine le_trans ?_ (le_iSup _ k)
  have h := ofReal_integral_le_variation (u := u) (μ := μ) Ψ hΦ
  rw [setIntegral_inner_fieldDiv_eq_integral] at h ⊢
  exact h

end PDEResLib
