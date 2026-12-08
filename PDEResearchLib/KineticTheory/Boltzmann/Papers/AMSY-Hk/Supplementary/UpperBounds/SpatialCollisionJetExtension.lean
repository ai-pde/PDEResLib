import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionPhaseSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision

/-! # The spatial collision commutator in the completed weighted jets -/

open PDEResLib
open scoped NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

variable {m₀ : ℝ≥0}

/-- The contraction weights in §7 already imply the velocity threshold
used for the spatial commutator estimate. -/
theorem spatial_collision_weight_of_contraction_range {m s γ l : ℝ}
    (hm : 1 ≤ m) (hs : s < 1) (hl : 9 + γ ≤ l) (hγ : 0 ≤ γ) :
    3 / 2 + max (4 + γ) (3 + γ + 2 * s) < m * (l - 2) := by
  have hl₂ : 0 ≤ l - 2 := by linarith
  have hmul : l - 2 ≤ m * (l - 2) :=
    le_mul_of_one_le_left hl₂ hm
  have hmax : max (4 + γ) (3 + γ + 2 * s) < m * (l - 2) - 3 / 2 :=
    max_lt (by linarith) (by linarith)
  linarith

/-- The weight condition preceding the energy inequality (6.10) is
sufficient for the same spatial commutator estimate. -/
theorem spatial_collision_weight_of_energy_range {s γ w : ℝ}
    (hs : s < 1) (hγ : γ ≤ 1)
    (hw : (1 / 2 : ℝ) * (w - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ)) :
    3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w := by
  have hmax : max (4 + γ) (3 + γ + 2 * s) < w - 3 / 2 :=
    max_lt (by linarith) (by linarith)
  linarith

end KineticTheory.Boltzmann.AMSY

namespace KineticTheory.Boltzmann.AMSY

open PDEResLib NonCutoff
open scoped NNReal SchwartzMap

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

end KineticTheory.Boltzmann.AMSY
