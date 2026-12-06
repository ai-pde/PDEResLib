import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives

/-! # The real phase energy spaces of AMUXY JFA (2012) -/

open PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The spatial derivative energy space, with no velocity weights or derivatives. -/
abbrev SpatialSobolevSpace (N : ℕ) :=
  PhaseSobolevSpace (derivativeOrders N 0) (fun _ => ContinuousWeight.one ⊤)

/-- The ordinary mixed-derivative energy space with velocity weight loss. -/
abbrev PolynomialSobolevSpace (N : ℕ) (ℓ : ℝ) :=
  PhaseSobolevSpace (derivativeOrders N N)
    (ContinuousWeight.bracketRpow (Vel 3) ∘ polynomialWeightExponent ℓ)

/-- The mixed-derivative energy space of Theorem 1.5. -/
abbrev ModifiedSobolevSpace (N : ℕ) (s γ ℓ : ℝ) :=
  PhaseSobolevSpace (derivativeOrders N N)
    (ContinuousWeight.bracketRpow (Vel 3) ∘ modifiedWeightExponent s γ ℓ)

end KineticTheory.Boltzmann.AMUXY.JFA
