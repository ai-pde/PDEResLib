import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel

/-! # The parameter ranges in AMUXY ARMA (2011), Theorems 1.2–1.4 -/

namespace KineticTheory.Boltzmann.AMUXY.ARMA

/-- The lower bound on the kinetic exponent used in (1.2). -/
def AdmissibleGamma (s γ : ℝ) : Prop := max (-3) (-3 / 2 - 2 * s) < γ

/-- The upper bound on the kinetic exponent in the non-perturbative uniqueness theorem. -/
def BelowTwo (s γ : ℝ) : Prop := γ < 2 - 2 * s

end KineticTheory.Boltzmann.AMUXY.ARMA
