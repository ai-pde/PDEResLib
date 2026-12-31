import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Density of the Schwartz functions in the tempered distributions

The tempered distributions `𝓢'(E, F)` carry the topology of pointwise convergence. This file proves
that the Schwartz functions are dense in `𝓢'(E, F)`. It follows that two continuous maps on
`𝓢'(E, F)` that agree on the Schwartz functions are equal, so that identities between operators on
Schwartz functions extend to tempered distributions.

## Main results

* `exists_schwartzMap_eq_on_finset`: for a tempered distribution `u` and finitely many test
  functions there is a Schwartz function with the same values as `u` at these test functions.
* `denseRange_toTemperedDistributionCLM`: **the Schwartz functions are dense in the tempered
  distributions**.
* `temperedDistribution_clm_ext`: a continuous linear map on the tempered distributions is
  determined by its values at the Schwartz functions.

## Implementation notes

The proof takes an orthonormal basis `φ₁, …, φₙ` in `L²` of the span of the test functions. The
Schwartz function `∑ₖ conj φₖ • u(φₖ)` has the same values as `u` at these test functions.
-/

open MeasureTheory
open scoped SchwartzMap ComplexConjugate InnerProductSpace

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For a tempered distribution `u` and finitely many test functions there is a Schwartz function
with the same values as `u` at these test functions. -/
theorem exists_schwartzMap_eq_on_finset [CompleteSpace F] (u : 𝓢'(E, F)) {s : Set 𝓢(E, ℂ)}
    (hs : s.Finite) : ∃ f : 𝓢(E, F), ∀ φ ∈ s, (f : 𝓢'(E, F)) φ = u φ := by
  let L : 𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap
  have hL : Function.Injective L := SchwartzMap.injective_toLp two_ne_zero volume
  let V : Submodule ℂ 𝓢(E, ℂ) := Submodule.span ℂ s
  have hV : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hs
  let W := V.map L
  let b := stdOrthonormalBasis ℂ W
  have hb (k) : ∃ φ : 𝓢(E, ℂ), L φ = (b k).val := by
    obtain ⟨φ, -, hφ⟩ := Submodule.mem_map.1 (b k).property
    exact ⟨φ, hφ⟩
  choose φ hφ using hb
  let J : 𝓢(E, ℂ) → F → 𝓢(E, F) := fun ψ v ↦ SchwartzMap.postcompCLM
    ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ ∘L
      Complex.conjCLE.toContinuousLinearMap) ψ
  refine ⟨∑ k, J (φ k) (u (φ k)), fun ψ hψ ↦ ?_⟩
  -- The expansion of `ψ` in the orthonormal basis.
  have h1 : ψ = ∑ k, ⟪L (φ k), L ψ⟫_ℂ • φ k := by
    apply hL
    have h2 := b.sum_repr ⟨L ψ, Submodule.mem_map_of_mem (Submodule.subset_span hψ)⟩
    have h3 := congrArg Subtype.val h2
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner] at h3
    simp only [map_sum, map_smul, hφ]
    exact h3.symm
  have h2 (k) : ⟪L (φ k), L ψ⟫_ℂ = ∫ x, ψ x * conj (φ k x) :=
    SchwartzMap.inner_toL2_toL2_eq (φ k) ψ volume
  rw [map_sum, sum_apply]
  conv_rhs => rw [h1, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SchwartzMap.coe_apply, map_smul, h2, ← integral_smul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [J, mul_smul]

/-- **The Schwartz functions are dense in the tempered distributions** for the topology of pointwise
convergence. -/
theorem denseRange_toTemperedDistributionCLM [CompleteSpace F] :
    DenseRange (SchwartzMap.toTemperedDistributionCLM E F volume) := by
  intro u
  have h := PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) 𝓢(E, ℂ) F
  rw [h.closure_eq_preimage_closure_image]
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, U, hU, hUt⟩ := ht
  obtain ⟨f, hf⟩ := exists_schwartzMap_eq_on_finset u hI
  refine ⟨_, hUt fun φ hφ ↦ ?_, _, ⟨f, rfl⟩, rfl⟩
  rw [hf φ hφ]
  exact mem_of_mem_nhds (hU φ)

/-- A continuous linear map on the tempered distributions is determined by its values at the
Schwartz functions. -/
theorem temperedDistribution_clm_ext [CompleteSpace F] {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℂ X] [T2Space X] {S T : 𝓢'(E, F) →L[ℂ] X}
    (h : ∀ f : 𝓢(E, F), S f = T f) : S = T :=
  DFunLike.coe_injective
    (denseRange_toTemperedDistributionCLM.equalizer S.continuous T.continuous (funext h))

end PDEResLib
