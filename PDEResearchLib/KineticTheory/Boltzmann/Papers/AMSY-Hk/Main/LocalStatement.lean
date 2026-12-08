import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PhaseSobolevReal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Basic

/-! # The local theorem for nonnegative initial density -/

open MeasureTheory Set
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {m₀ : ℝ≥0} {k : ℝ}

/-- Nonnegativity of the full density, almost everywhere in phase space. -/
def PhaseSobolev.HasNonnegativeDensity (f : PhaseSobolev 0 m₀ k) : Prop :=
  ∀ᵐ x : Position ∂volume, ∀ᵐ v : Vel 3 ∂volume, 0 ≤ f.density x v

/-- The velocity dissipation space in (1.9). Each spatial derivative keeps its
own velocity weight, shifted by gamma over two. The lift represents the same distributions. -/
def HasVelocityDissipation (s γ T : ℝ) (f : ℝ → PhaseSobolev 0 m₀ k) (A : ℝ) : Prop :=
  ∃ u : ℝ → PhaseSobolev s m₀ (k + γ / 2),
    MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ a : SpatialDerivative,
      ∀ᵐ x : Position ∂volume,
        ((u t).derivative a x).toDistribution = ((f t).derivative a x).toDistribution) ∧
    (∫ t in Ioo 0 T, ‖u t‖ ^ 2) < A

/-- The local solution class of Theorem 1.1, including preservation of
nonnegativity. The two quantitative bounds are (1.8) and (1.9). -/
structure IsLocalSolution (K : CollisionKernel 3) (s γ T δ : ℝ)
    (f₀ : PhaseSobolev 0 m₀ k) (f : ℝ → PhaseSobolev 0 m₀ k) : Prop where
  weak : IsWeakSolution K T f₀ f
  /-- For almost every `t` with respect to `volume.restrict (Ioo 0 T)`, `(f
  t).HasNonnegativeDensity`. -/
  nonnegative : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasNonnegativeDensity
  /-- The $L^\infty$ seminorm of `f` for `volume.restrict (Ioo 0 T)` is bounded above by the
  nonnegative extended-real value of `δ`. -/
  bounded : eLpNorm f ⊤ (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal δ
  /-- The velocity dissipation on the time interval is bounded by the square of the ball radius.
  -/
  dissipative : HasVelocityDissipation s γ T f (δ ^ 2)

/-- Nonnegativity of the full density of a real perturbation, almost everywhere in phase space. -/
def RealPhaseSobolev.HasNonnegativeDensity (f : RealPhaseSobolev 0 m₀ k) : Prop :=
  (RealPhaseSobolev.toComplex f).HasNonnegativeDensity

/-- The local solution class of Theorem 1.1 for real perturbations: the weak formulation of [11]
(integrated identity against real smooth test functions), nonnegativity of the density, the
bound (1.8) and the dissipation (1.9). -/
structure IsRealLocalSolution (K : CollisionKernel 3) (s γ T δ : ℝ)
    (f₀ : RealPhaseSobolev 0 m₀ k) (f : ℝ → RealPhaseSobolev 0 m₀ k) : Prop where
  weak : IsPaperWeakSolution K T (RealPhaseSobolev.toComplex f₀)
    fun t => RealPhaseSobolev.toComplex (f t)
  nonnegative : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasNonnegativeDensity
  bounded : eLpNorm f ⊤ (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal δ
  dissipative : HasVelocityDissipation s γ T (fun t => RealPhaseSobolev.toComplex (f t)) (δ ^ 2)

/-- The conclusion of AMSY Theorem 1.1 for the nonnegative initial densities
used in the proof of Theorem 7.1. The weight threshold is measured in bracket
exponents. Uniqueness is equality almost everywhere in time in the solution class. -/
def LocalWellPosedness (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∃ δ₀ > (0 : ℝ), ∀ f₀ : RealPhaseSobolev 0 m₀ k,
      f₀.HasNonnegativeDensity → ‖f₀‖ ≤ δ₀ →
      ∃ T > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ f : ℝ → RealPhaseSobolev 0 m₀ k,
        IsRealLocalSolution K s γ T δ₁ f₀ f ∧
        ∀ g : ℝ → RealPhaseSobolev 0 m₀ k, IsRealLocalSolution K s γ T δ₁ f₀ g →
          g =ᵐ[volume.restrict (Ioo 0 T)] f

/-- The local time and the solution bound in Theorem 1.1 are uniform over the initial ball. -/
def UniformLocalWellPosedness (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∃ δ₀ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∀ f₀ : PhaseSobolev 0 m₀ k, f₀.IsReal → f₀.HasNonnegativeDensity → ‖f₀‖ ≤ δ₀ →
        ∃ f : ℝ → PhaseSobolev 0 m₀ k,
          IsLocalSolution K s γ T δ₁ f₀ f ∧
          ∀ g : ℝ → PhaseSobolev 0 m₀ k, IsLocalSolution K s γ T δ₁ f₀ g →
            g =ᵐ[volume.restrict (Ioo 0 T)] f

/-- Local existence with a preassigned upper bound on the solution radius,
room in the dissipation budget for a restart, and uniqueness on shorter intervals. -/
def UniformLocalWellPosednessWithMargin
    (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k → ∀ ρ > (0 : ℝ),
    ∃ δ₀ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) ρ,
      ∀ f₀ : PhaseSobolev 0 m₀ k, f₀.IsReal → f₀.HasNonnegativeDensity → ‖f₀‖ ≤ δ₀ →
        ∃ f : ℝ → PhaseSobolev 0 m₀ k,
          IsLocalSolution K s γ T (δ / 2) f₀ f ∧
          ∀ U ∈ Ioc (0 : ℝ) T, ∀ g : ℝ → PhaseSobolev 0 m₀ k,
            IsLocalSolution K s γ U δ f₀ g → g =ᵐ[volume.restrict (Ioo 0 U)] f

end KineticTheory.Boltzmann.AMSY
