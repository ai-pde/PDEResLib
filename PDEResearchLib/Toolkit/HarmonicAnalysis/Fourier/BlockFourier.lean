import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.ShortTimeFourier

/-! # Separate Fourier weights on the two blocks of a product -/

open MeasureTheory SchwartzMap FourierTransform
open scoped Real RealInnerProductSpace ENNReal LineDeriv

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Local notation for `WithLp 2 (E × E)`. -/
local notation "P" => WithLp 2 (E × E)

/-- The Fourier weight associated with the operator one minus the Laplacian. -/
def helmholtzWeight (x : E) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖x‖ ^ 2

/-- One minus the Laplacian in the first block of a product. -/
def helmholtzFst (f : 𝓢(P, ℂ)) : 𝓢(P, ℂ) :=
  f - ∑ i, FourierSchwartz.listDeriv
    [WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0),
      WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0)] f

/-- One minus the Laplacian in the second block of a product. -/
def helmholtzSnd (f : 𝓢(P, ℂ)) : 𝓢(P, ℂ) :=
  f - ∑ i, FourierSchwartz.listDeriv
    [WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i),
      WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i)] f

end PDEResLib
