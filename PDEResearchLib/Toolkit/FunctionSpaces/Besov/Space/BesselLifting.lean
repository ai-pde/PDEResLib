import Mathlib.Analysis.Distribution.Sobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.Lifting

/-!
# The lifting property `J^σ : B^s_{p,q} ≅ B^{s−σ}_{p,q}`

For Mathlib's Bessel potential `J^σ = besselPotential V ℂ σ` (the Fourier multiplier with symbol
`(1 + ‖ξ‖²)^{σ/2}`) and a dyadic cutoff `χ`:

* `exists_besovNorm_besselPotential_le` — `‖J^σ u‖_{B^{s−σ}_{p,q}} ≤ C_{σ,s} ‖u‖_{B^s_{p,q}}`, from
  the generic lifting bound (`besovNorm_fourierMultiplierCLM_le`) and the uniform kernel bound
  `‖𝓕⁻(θ_j ⟨ξ⟩^σ)‖_{L¹} ≤ C 2^{jσ}` (`exists_eLpNorm_fourierInv_besselBlock_le`);
* `exists_besovNorm_le_besselPotential` — the reverse inequality
  `‖u‖_{B^s_{p,q}} ≤ C ‖J^σ u‖_{B^{s−σ}_{p,q}}`, since `J^{−σ} J^σ = id`.

So `J^σ` is an isomorphism `B^s_{p,q} → B^{s−σ}_{p,q}` with inverse `J^{−σ}`.
-/

open MeasureTheory SchwartzMap TemperedDistribution
open scoped FourierTransform ENNReal

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-- **Lifting**: `‖J^σ u‖_{B^{s−σ}_{p,q}} ≤ 3 · 2^{|s|} · C_σ · ‖u‖_{B^s_{p,q}}`. -/
theorem exists_besovNorm_besselPotential_le (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)], 1 ≤ q → ∀ u : 𝓢'(V, ℂ),
      χ.besovNorm (s - σ) p q (besselPotential V ℂ σ u) ≤
        3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * C) * χ.besovNorm s p q u := by
  obtain ⟨C, hC, hbound⟩ := χ.exists_eLpNorm_fourierInv_besselBlock_le σ
  refine ⟨C, hC, fun s p q _ hq u => ?_⟩
  exact χ.besovNorm_fourierMultiplierCLM_le (by fun_prop) (χ.besselBlockSchwartz σ)
    (fun j ξ => χ.besselBlockSchwartz_apply σ j ξ) (fun j => hbound j) hq u

/-- **Lifting, reverse inequality**: `‖u‖_{B^s_{p,q}} ≤ C ‖J^σ u‖_{B^{s−σ}_{p,q}}`. -/
theorem exists_besovNorm_le_besselPotential (σ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)], 1 ≤ q → ∀ u : 𝓢'(V, ℂ),
      χ.besovNorm s p q u ≤
        3 * (ENNReal.ofReal ((2 : ℝ) ^ |s - σ|) * C) *
          χ.besovNorm (s - σ) p q (besselPotential V ℂ σ u) := by
  obtain ⟨C, hC, hbound⟩ := χ.exists_besovNorm_besselPotential_le (-σ)
  refine ⟨C, hC, fun s p q _ hq u => ?_⟩
  have h := hbound (s - σ) p q hq (besselPotential V ℂ σ u)
  rwa [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply, sub_neg_eq_add, sub_add_cancel] at h

end Cutoff

end Besov
