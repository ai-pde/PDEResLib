import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.GaussianDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection

/-! # The grazing lower bound for the Gaussian semigroup -/

open Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- On the forward hemisphere the lower angular bound of Theorem 1.1 gives the
surface-measure lower bound used to construct the Gaussian semigroup. -/
theorem angularSurfaceLowerBound {K : CollisionKernel 3} {s a c : ℝ}
    (ha : a ≤ Real.pi / 2) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ)) :
    ∀ θ ∈ Ioc 0 a,
      (2 / Real.pi * c) * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ) := by
  intro θ hθ
  have hpow := Real.rpow_add hθ.1 1 (-2 - 2 * s)
  rw [show 1 + (-2 - 2 * s) = -1 - 2 * s by ring, Real.rpow_one] at hpow
  have hsin : 0 ≤ Real.sin θ :=
    (mul_nonneg (div_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two) Real.pi_pos.le) hθ.1.le).trans
      (Real.mul_le_sin hθ.1.le (hθ.2.trans ha))
  calc
    _ = (2 / Real.pi * θ) * (c * θ ^ (-2 - 2 * s)) := by rw [hpow]; ring
    _ ≤ Real.sin θ * K.ang (Real.cos θ) :=
      mul_le_mul (Real.mul_le_sin hθ.1.le (hθ.2.trans ha)) (hang θ hθ)
        (mul_nonneg hc.le (Real.rpow_nonneg hθ.1.le _)) hsin

end KineticTheory.Boltzmann.AMSY
