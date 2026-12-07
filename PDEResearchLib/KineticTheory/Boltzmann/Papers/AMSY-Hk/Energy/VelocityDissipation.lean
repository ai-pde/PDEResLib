import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.ContinuousCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.AngularAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianWeakTest

/-! # The combined diagonal collision terms in AMSY (6.10) -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- The Maxwellian source of the frozen equation is absorbed against
half of the diagonal velocity loss. Its high-weight coefficient keeps
the angular ratio from (6.5) and (6.8). -/
theorem frozen_Maxwellian_source_le_of_angular_loss {α P M U G W : ℝ}
    (hα : 0 < α) (hG : 0 ≤ G)
    (hW : 0 ≤ W) (hsmall : P ≤ α / 16) :
    (P * G + M * U) * W ≤ α / 2 * W ^ 2 + (α / 256) * G ^ 2 + M ^ 2 / α * U ^ 2 := by
  have h₁ : P * G * W ≤ α / 4 * W ^ 2 + α / 256 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hG) hW
    nlinarith only [h, mul_nonneg hα.le (sq_nonneg (8 * W - G))]
  have h₂ : M * U * W ≤ α / 4 * W ^ 2 + M ^ 2 / α * U ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * α by positivity)
    field_simp [hα.ne']
    nlinarith only [sq_nonneg (α * W - 2 * M * U)]
  rw [add_mul]
  linarith only [h₁, h₂]

end KineticTheory.Boltzmann.AMSY
