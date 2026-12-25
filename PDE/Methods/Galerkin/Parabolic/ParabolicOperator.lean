import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PDE.FunctionSpaces.SobolevSpace.HkSpaces
import PDE.Background.FunctionalAnalysis.HilbertWeakCompactness
import PDE.Methods.Galerkin.Basis.GalerkinBasis

open MeasureTheory ENNReal Filter Topology NNReal


variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}


--use weak derivative to define the partial derivatives of u, which are in Lp space, so we can integrate them against the coefficients aij, bi, c
noncomputable def partialU (i : Fin d) (u : H1U0 d U hU) : (Fin d → ℝ) → ℝ :=
  ((WkpU.weakDeriv u.val 1 (by norm_num) (fun _ => i)
      : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)




--bookkeeping coefficients, aij matrix of spatially dependent functions, bi vector, c single func
structure ParabolicCoeffs (d : ℕ+) where
  a : Fin d → Fin d → (Fin d → ℝ) → ℝ
  b : Fin d → (Fin d → ℝ) → ℝ
  c : (Fin d → ℝ) → ℝ
  -- Coefficients are measurable (Evans assumes `L∞`); needed for the bilinear-form integrals
  -- to be honest (not Bochner junk) and to split/bound them.
  aMeasurable : ∀ i j, Measurable (a i j)
  bMeasurable : ∀ i, Measurable (b i)
  cMeasurable : Measurable c

namespace ParabolicCoeffs

variable (P : ParabolicCoeffs d)

--Evan's takes aij=aji as asumption for symmetry
def IsSymmetric : Prop := ∀ i j : Fin d, P.a i j = P.a j i

--Linf bound
def IsBounded (M : ℝ) : Prop :=
  (∀ i j : Fin d, ∀ x, |P.a i j x| ≤ M) ∧
  (∀ i : Fin d, ∀ x, |P.b i x| ≤ M) ∧
  (∀ x, |P.c x| ≤ M)

--Defn uniform parabolic
def IsUniformlyParabolic (U : Set (Fin d → ℝ)) (θ : ℝ) : Prop :=
  0 < θ ∧
    ∀ᵐ x ∂(μU d U),
      ∀ ξ : Fin d → ℝ,
        θ * ∑ i : Fin d, ξ i ^ 2
          ≤ ∑ i : Fin d, ∑ j : Fin d, P.a i j x * ξ i * ξ j

end ParabolicCoeffs





--Bilinear form of parabolic operator L
noncomputable def parabilinform
    (P : ParabolicCoeffs d) (u v : H1U0 d U hU) : ℝ :=
  ∫ x,
      (∑ i : Fin d, ∑ j : Fin d, P.a i j x * partialU i u x * partialU j v x)
    + (∑ i : Fin d, P.b i x * partialU i u x * (v : (Fin d → ℝ) → ℝ) x)
    + P.c x * (u : (Fin d → ℝ) → ℝ) x * (v : (Fin d → ℝ) → ℝ) x
    ∂(μU d U)


--proof structure that it is a Bilinear form

variable (P : ParabolicCoeffs d)

-- Bilinearity of `parabilinform` is proved in `ParabolicFormProperties.lean`.

-- See `parabilinform_bound` in `ParabolicFormProperties.lean` for the bilinear form bound.
