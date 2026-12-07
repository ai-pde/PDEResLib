import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.PartialDerivLp

/-!
# Second-order operators in divergence form and their bilinear form

Coefficients `aᵢⱼ`, `bᵢ`, `c` of the operator

  `Lu = −Σᵢⱼ ∂ⱼ(aᵢⱼ ∂ᵢu) + Σᵢ bᵢ ∂ᵢu + c u`

on an open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` (`ParabolicCoeffs`, with the predicates
`IsSymmetric`, `IsBounded`, `IsUniformlyParabolic`), and the bilinear form of `L` on the Sobolev
space `H¹₀(Ω) = H1Zero volume Ω ℝ`,

  `B[u, v] = ∫_Ω Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + Σᵢ bᵢ ∂ᵢu v + c u v` (`parabilinform`),

where `∂ᵢu = WkpSpace.partialDerivLp i le_rfl u ∈ L²(Ω)` is the weak partial derivative. Its
properties (boundedness, Gårding inequality, bilinearity) are in `ParabolicFormProperties.lean`.
-/

open MeasureTheory TopologicalSpace PDEResLib

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coefficients of a second-order operator in divergence form on `ℝᵈ`: the matrix `aᵢⱼ`, the
drift `bᵢ` and the potential `c`, all measurable functions of `x`. -/
structure ParabolicCoeffs (d : ℕ) where
  /-- The matrix of coefficients of the principal second-order part. -/
  a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- The vector of first-order coefficients. -/
  b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- The zeroth-order potential coefficient. -/
  c : EuclideanSpace ℝ (Fin d) → ℝ
  -- Coefficients are measurable (Evans assumes `L∞`); needed for the bilinear-form integrals
  -- to be honest (not Bochner junk) and to split/bound them.
  /-- For every `i j`, `a i j` is measurable. -/
  aMeasurable : ∀ i j, Measurable (a i j)
  /-- For every `i`, `b i` is measurable. -/
  bMeasurable : ∀ i, Measurable (b i)
  /-- `c` is measurable. -/
  cMeasurable : Measurable c

namespace ParabolicCoeffs

variable (P : ParabolicCoeffs d)

/-- Symmetric principal part: `aᵢⱼ = aⱼᵢ`. -/
def IsSymmetric : Prop := ∀ i j : Fin d, P.a i j = P.a j i

/-- `L∞` bound `M` on all coefficients. -/
def IsBounded (M : ℝ) : Prop :=
  (∀ i j : Fin d, ∀ x, |P.a i j x| ≤ M) ∧
  (∀ i : Fin d, ∀ x, |P.b i x| ≤ M) ∧
  (∀ x, |P.c x| ≤ M)

/-- Uniform ellipticity (parabolicity) with constant `θ > 0` a.e. on `U`:
`θ |ξ|² ≤ Σᵢⱼ aᵢⱼ(x) ξᵢ ξⱼ`. -/
def IsUniformlyParabolic (U : Set (EuclideanSpace ℝ (Fin d))) (θ : ℝ) : Prop :=
  0 < θ ∧
    ∀ᵐ x ∂(volume.restrict U),
      ∀ ξ : Fin d → ℝ,
        θ * ∑ i : Fin d, ξ i ^ 2
          ≤ ∑ i : Fin d, ∑ j : Fin d, P.a i j x * ξ i * ξ j

end ParabolicCoeffs

/-- The bilinear form of `L` on `H¹₀(Ω)`:
`B[u, v] = ∫_Ω Σᵢⱼ aᵢⱼ ∂ᵢu ∂ⱼv + Σᵢ bᵢ ∂ᵢu v + c u v`. -/
noncomputable def parabilinform
    (P : ParabolicCoeffs d) (u v : H1Zero volume Ω ℝ) : ℝ :=
  ∫ x in Ω,
      (∑ i : Fin d, ∑ j : Fin d,
        P.a i j x * u.1.partialDerivLp i le_rfl x * v.1.partialDerivLp j le_rfl x)
    + (∑ i : Fin d, P.b i x * u.1.partialDerivLp i le_rfl x * v.1 x)
    + P.c x * u.1 x * v.1 x
