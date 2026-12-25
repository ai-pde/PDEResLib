import PDE.Background.CalculusMeasureTheory.PDEDomains
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic

open Real Set InnerProductSpace

/-- Divergence of a vector field on the canonical three-dimensional PDE
space. -/
noncomputable def div_field (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x)

/-- Divergence computed from the derivative within a set. -/
noncomputable def div_fieldWithin (F : E → E) (s : Set E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderivWithin ℝ F s x)

/-- The Laplacian computed within a set. -/
noncomputable def laplacianWithin (u : E → ℝ) (s : Set E) (x : E) : ℝ :=
  div_fieldWithin (gradientWithin u s) s x

/-- The Laplacian on the canonical three-dimensional PDE space. -/
noncomputable def laplacian (u : E → ℝ) (x : E) : ℝ :=
  div_field (gradient u) x

/-- A function is harmonic on a set when its Laplacian vanishes there. -/
def IsHarmonic (u : E → ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, laplacian u x = 0
