import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Spatial integrability of the diagonal velocity errors -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- Both diagonal errors for the undifferentiated frozen equation.
Only the low velocity moments of the test are bounded pointwise in space. -/
theorem integral_adjoint_diagonal_errors_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {γ k M : ℝ} (g f : X → V → ℝ) (hf : Measurable (Function.uncurry f)) :
    let U (x : X) := n[k,2,f x]
    let W (x : X) := n[k + γ / 2,2,f x]
    let G₀ (x : X) := n[k,2,g x]
    let G₁ (x : X) := n[k + γ / 2,2,g x]
    let P (x : X) := n[γ,1,f x] * G₁ x * W x
    let R (x : X) := U x ^ 2 + n[1 + γ,1,f x] * G₀ x * U x
    MemLp U 2 ν → MemLp W 2 ν → MemLp G₀ 2 ν → MemLp G₁ 2 ν →
    (∀ᵐ x ∂ν, n[γ,1,f x] ≤ M ∧ n[1 + γ,1,f x] ≤ M) →
    Integrable P ν ∧ Integrable R ν ∧
      (∫ x, P x ∂ν) ≤ M * (eLpNorm G₁ 2 ν).toReal * (eLpNorm W 2 ν).toReal ∧
      (∫ x, R x ∂ν) ≤ (∫ x, U x ^ 2 ∂ν) +
        M * (eLpNorm G₀ 2 ν).toReal * (eLpNorm U 2 ν).toReal :=
  integral_adjoint_diagonal_errors_of_profiles_le ν f hf _ _
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)

end KineticTheory.Boltzmann.AMSY
