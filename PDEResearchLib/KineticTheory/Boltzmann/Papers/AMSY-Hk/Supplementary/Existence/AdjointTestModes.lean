import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-! # Fourier testing in the weighted energy of §7 -/

open MeasureTheory PDEResLib
open scoped NNReal InnerProductSpace SchwartzMap ContDiff PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The sum of the modulated test modes is the weighted conjugate of the
smooth field with the squared spatial derivative symbols. -/
theorem sum_modulated_weightedAdjointModeTest (m₀ : ℝ≥0) (k : ℝ)
    (D : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → S) (x : Position) :
    let ψ (a : SpatialDerivative) := SchwartzMap.smulLeftCLM ℂ
      (bracketWeight (2 * derivativeWeight m₀ k a))
      (SchwartzMap.conjCLM
        (∑ n ∈ D, UnitAddTorus.mFourier n x • ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • φ n))
    (∑ n ∈ D, UnitAddTorus.mFourier (-n) x • weightedAdjointModeTest m₀ k n (φ n)) =
      ψ none + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, ψ (some (.inr ij)) := by
  intro ψ
  simp only [weightedAdjointModeTest, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := D)]
  exact congrArg₂ (· + ·) (sum_modulated_adjointComponentTest m₀ k none D φ x)
    (Finset.sum_congr rfl fun ij _ =>
      sum_modulated_adjointComponentTest m₀ k (some (.inr ij)) D φ x)

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

end KineticTheory.Boltzmann.AMSY
