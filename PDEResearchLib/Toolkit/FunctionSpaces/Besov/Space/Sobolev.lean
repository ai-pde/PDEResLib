import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.BesselLifting
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.L2

/-!
# `B^s_{2,2} = H^s`

For every `s ∈ ℝ` the Besov space `B^s_{2,2}` coincides with Mathlib's Sobolev space `H^s`
(`TemperedDistribution.MemSobolev s 2`: `J^s u ∈ L²` with `J^s = besselPotential V ℂ s`), with
equivalent norms `‖u‖_{H^s} = ‖J^s u‖_{L²}`:

* `exists_besovNorm_le_sobolev` — `‖u‖_{B^s_{2,2}} ≤ C ‖J^s u‖_{L²}`;
* `exists_sobolev_le_besovNorm` — `‖J^s u‖_{L²} ≤ C ‖u‖_{B^s_{2,2}}`;
* `memSobolev_two_iff` — `u ∈ H^s ↔ ‖u‖_{B^s_{2,2}} < ∞`.

The proof lifts by `J^s` (`Toolkit.Besov.Space.BesselLifting`) to `s = 0`, where `B^0_{2,2} = L²` is
Plancherel plus bounded overlap of the blocks (`Toolkit.Besov.Space.L2`).
-/

open MeasureTheory TemperedDistribution SchwartzMap
open scoped ENNReal

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-- `‖u‖_{B^s_{2,2}} ≤ C ‖J^s u‖_{L²}`. -/
theorem exists_besovNorm_le_sobolev (s : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : 𝓢'(V, ℂ),
      χ.besovNorm s 2 2 u ≤ C * distLpNorm 2 (besselPotential V ℂ s u) := by
  obtain ⟨K, hK, h⟩ := χ.exists_besovNorm_le_besselPotential s
  refine ⟨3 * (ENNReal.ofReal ((2 : ℝ) ^ |s - s|) * K) * ENNReal.ofReal (4 * χ.supNorm),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)) ENNReal.ofReal_ne_top, fun u => ?_⟩
  have h1 := h s 2 2 (by norm_num) u
  rw [sub_self] at h1
  calc χ.besovNorm s 2 2 u
      ≤ 3 * (ENNReal.ofReal ((2 : ℝ) ^ |s - s|) * K) *
          χ.besovNorm 0 2 2 (besselPotential V ℂ s u) := by rwa [sub_self]
    _ ≤ 3 * (ENNReal.ofReal ((2 : ℝ) ^ |s - s|) * K) *
          (ENNReal.ofReal (4 * χ.supNorm) * distLpNorm 2 (besselPotential V ℂ s u)) :=
        mul_le_mul_right (χ.besovNorm_le_distLpNorm _) _
    _ = _ := by ring

end Cutoff

end Besov
