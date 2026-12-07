import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Spaces

/-! # Fourier coefficients of the additional spatial derivatives -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The extra component has the Fourier coefficient of one more spatial derivative. -/
theorem forwardTrial_spatial_coeff {m₀ : ℝ≥0} {k : ℝ} (u : ForwardTrialSpace m₀ k)
    (a : SecondIndex) (i : Fin 3) (n : Modes) :
    let w := derivativeWeight m₀ (k + 3 * m₀) (some (.inr a))
    phaseFourierCoeff 1 w n ((WithLp.ofLp u.val).2 (a, i)) =
      (SpatialDerivative.symbol (some (.inl i)) n) •
        phaseFourierCoeff 1 w n ((forwardTrialToViscous m₀ k u).val.component (some (.inr a))) :=
  forwardExtraFourier_eq u a i n

end KineticTheory.Boltzmann.AMSY
