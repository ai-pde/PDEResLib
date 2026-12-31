import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.BesselLifting
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Complete

/-!
# `B^s_{p,q}` is a Banach space for every `s ∈ ℝ`

* `besselCLM` — the Bessel potential `J^σ` as a bounded linear map
  `B^s_{p,q} → B^t_{p,q}`, `t = s − σ` (from `exists_besovNorm_besselPotential_le`);
* `completeSpace` — **completeness for every `s`**: a Cauchy sequence `u_n` in `B^s` is mapped by
  `J^{s−1}` to a Cauchy sequence in `B^1`, which converges because `B^1 ↪ L^p`
  (`completeSpace_of_pos`); then `u_n = J^{1−s} J^{s−1} u_n` converges in `B^s`.
  The space is registered as an instance.
-/

open MeasureTheory TemperedDistribution Filter Topology SchwartzMap
open scoped ENNReal

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {χ : Cutoff V} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (χ) in
/-- The Bessel potential `J^σ : B^s_{p,q} → B^t_{p,q}` (`t = s − σ`) as a bounded linear map. -/
def besselCLM (σ s t : ℝ) (h : t = s - σ) :
    χ.BesovSpace s p q →L[ℂ] χ.BesovSpace t p q :=
  have hK := (χ.exists_besovNorm_besselPotential_le σ).choose_spec
  have hbd : ∀ u : 𝓢'(V, ℂ), χ.besovNorm t p q (besselPotential V ℂ σ u) ≤
      3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * (χ.exists_besovNorm_besselPotential_le σ).choose) *
        χ.besovNorm s p q u := fun u ↦ by
    rw [h]
    exact hK.2 s p q (Fact.out : (1 : ℝ≥0∞) ≤ q) u
  have hKne : 3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) *
      (χ.exists_besovNorm_besselPotential_le σ).choose) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.1)
  LinearMap.mkContinuous
    { toFun := fun u ↦ BesovSpace.mk (besselPotential V ℂ σ u.toDist)
        ((hbd u.toDist).trans_lt (ENNReal.mul_lt_top hKne.lt_top u.besovNorm_toDist_lt_top))
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun c u ↦ by ext; simp }
    (3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) *
      (χ.exists_besovNorm_besselPotential_le σ).choose)).toReal
    (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BesovSpace.norm_def, BesovSpace.toDist_mk]
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hKne u.besovNorm_toDist_ne_top) (hbd _))

/-- The Bessel potential on Besov spaces is the Bessel potential of the underlying distribution. -/
@[simp]
theorem besselCLM_toDist (σ s t : ℝ) (h : t = s - σ) (u : χ.BesovSpace s p q) :
    (χ.besselCLM σ s t h u).toDist = besselPotential V ℂ σ u.toDist := by
  simp [besselCLM]

/-- **Completeness**: `B^s_{p,q}` is a Banach space for every `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`. -/
instance completeSpace (s : ℝ) : CompleteSpace (χ.BesovSpace s p q) := by
  have : CompleteSpace (χ.BesovSpace 1 p q) := χ.completeSpace_of_pos (s := 1) one_pos
  set A := χ.besselCLM (p := p) (q := q) (s - 1) s 1 (by ring)
  set B := χ.besselCLM (p := p) (q := q) (1 - s) 1 s (by ring)
  have hBA : ∀ u, B (A u) = u := fun u ↦ by
    ext
    rw [besselCLM_toDist, besselCLM_toDist, besselPotential_besselPotential_apply]
    have : s - 1 + (1 - s) = 0 := by ring
    rw [this, besselPotential_zero, ContinuousLinearMap.id_apply]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (A.uniformContinuous.comp_cauchySeq hu)
  refine ⟨B v, ?_⟩
  have := (B.continuous.tendsto v).comp hv
  simpa [Function.comp_def, hBA] using this

end Cutoff

end Besov
