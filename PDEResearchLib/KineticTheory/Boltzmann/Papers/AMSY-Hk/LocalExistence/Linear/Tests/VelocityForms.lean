import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.LaplacianTests
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Basic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.FourierMultiplierAdjoint

/-! # Velocity forms for transport and viscosity in the projected problem -/

open MeasureTheory PDEResLib FourierMultiplierL2
open scoped NNReal ENNReal InnerProductSpace SchwartzMap LineDeriv Laplacian

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "V" => Vel 3
local notation "H" => WeightedBesselPotentialSpace V ℂ
local notation "U" => BesselPotentialSpace V ℂ
local notation "L" => Lp ℂ 2 (volume : Measure V)

private theorem norm_coord_le_bracket (i : Fin 3) (v : V) : ‖v i‖ ≤ bracket v := by
  have h : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
  exact h.trans (norm_le_bracket _)

/-- The real velocity-coordinate multiplier with the weights from the two
arguments removed. -/
def dividedVelocityCoordinate {r : ℝ} (hr : 1 ≤ r) (i : Fin 3) : BoundedSymbol V where
  m := fun v => (v i / bracket v ^ r : ℝ)
  measurable := Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 _ i).measurable.div
      (continuous_bracket.rpow_const (fun v => Or.inl (bracket_pos v).ne')).measurable)
  bound := 1
  norm_le := fun v => by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos v).le r)]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (bracket_pos v) _)).2
    rw [one_mul]
    exact (norm_coord_le_bracket i v).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hr)

/-- Weighted order-zero realization of a viscous velocity coefficient. -/
def viscousVelocityL2 (p : ℝ) : H 1 p 2 →L[ℂ] L :=
  ((BesselPotentialSpace.besselLpₗᵢ V ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (BesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 1 by norm_num))).comp
    ((WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ 1 p 2).toContinuousLinearEquiv
      |>.toContinuousLinearMap)

theorem viscousVelocityL2_ofSchwartz (p : ℝ) (φ : 𝓢(V, ℂ)) :
    viscousVelocityL2 p (WeightedBesselPotentialSpace.ofSchwartz φ) =
      (SchwartzMap.smulLeftCLM ℂ (bracketWeight p) φ).toLp 2 := by
  apply injective_lp_toTemperedDistribution
  change (BesselPotentialSpace.besselLp
    (BesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 1 by norm_num)
      (WeightedBesselPotentialSpace.toBessel
        (WeightedBesselPotentialSpace.ofSchwartz φ : H 1 p 2))) : 𝓢'(V, ℂ)) = _
  rw [← BesselPotentialSpace.toDistribution_eq_besselLp_of_zero,
    BesselPotentialSpace.toDistribution_inclusion, WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    BesselPotentialSpace.toDistribution_ofSchwartz]
  exact (Lp.toTemperedDistribution_toLp_eq _).symm


local notation "S" => 𝓢(V, ℂ)
local notation "W[" p "]" => (SchwartzMap.smulLeftCLM ℂ (E := V) (bracketWeight p))
local notation "e" i => (EuclideanSpace.single i (1 : ℝ) : V)

local notation "Λ" => (Fin 3 → ℤ)

end KineticTheory.Boltzmann.AMSY
