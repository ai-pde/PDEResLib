import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestResiduals
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The real linear test space for the viscous transposition argument -/

open MeasureTheory Set Filter PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(V, ℂ)

/-- One separated test in the initial-value formulation in §7. -/
structure AdjointSeparatedTest (T : ℝ) where
  /-- The spatial Fourier mode of the test. -/
  mode : Λ
  /-- The velocity factor of the test. -/
  velocity : S
  /-- The time factor of the test. -/
  time : 𝓢(ℝ, ℝ)
  compact : HasCompactSupport time
  tsupport_subset : tsupport time ⊆ Iio T

/-- The real vector space spanned by the real combinations of the
separated tests and their conjugate reflected tests. -/
abbrev AdjointTestSpace (T : ℝ) := AdjointSeparatedTest T →₀ ℝ

/-- The mode of a test or of its conjugate reflection (`b = true`). -/
def AdjointSeparatedTest.reflectedMode {T : ℝ} (i : AdjointSeparatedTest T) (b : Bool) : Λ :=
  if b then -i.mode else i.mode

/-- The velocity factor of a test or of its conjugate reflection (`b = true`). -/
def AdjointSeparatedTest.reflectedVelocity {T : ℝ} (i : AdjointSeparatedTest T) (b : Bool) : S :=
  if b then SchwartzMap.conjCLM i.velocity else i.velocity

/-- The separated tests of a finite real test, each with and without reflection. -/
def AdjointTestSpace.indices {T : ℝ} (F : AdjointTestSpace T) :
    Finset (AdjointSeparatedTest T × Bool) :=
  F.support ×ˢ Finset.univ

/-- The time factor of an indexed test, scaled by its coefficient. -/
def AdjointTestSpace.scalarTime {T : ℝ} (F : AdjointTestSpace T)
    (i : AdjointSeparatedTest T × Bool) (t : ℝ) : ℝ :=
  F i.1 * i.1.time t

/-- The smooth field corresponding to a finite real test, at any of the
velocity orders and weights used in the adjoint estimate. -/
def AdjointTestSpace.realized {T : ℝ} (F : AdjointTestSpace T) (s : ℝ) (m₀ : ℝ≥0)
    (k : ℝ) (t : ℝ) : PhaseSobolev s m₀ k :=
  adjointTimeTest s m₀ k F.indices
    (fun i => i.1.reflectedMode i.2) F.scalarTime (fun i => i.1.reflectedVelocity i.2) t

local notation "RealPhaseSobolev(" m ", " w ")" => PhaseSobolev.realSubmodule 1 m (w + 3 * m)

/-- Pointwise action of a linear test image on a finite sum of separated tests. -/
def AdjointTestSpace.Represents {T : ℝ} {μ : Measure ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : AdjointTestSpace T →ₗ[ℝ] Lp H 2 μ)
    (a : AdjointSeparatedTest T → ℝ → H → ℝ) : Prop :=
  ∀ F : AdjointTestSpace T, ∀ᵐ t ∂μ, ∀ u : H,
    ⟪L F t, u⟫_ℝ = ∑ i ∈ F.support, (2 * F i) * a i t u

end KineticTheory.Boltzmann.AMSY
