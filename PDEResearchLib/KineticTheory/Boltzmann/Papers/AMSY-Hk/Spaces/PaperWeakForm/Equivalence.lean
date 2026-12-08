import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Basic
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.LocalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-!
# The mode-wise and the paper weak formulations agree on the solution class

`PaperWeakEquivalence K s γ m₀` states that, above a weight threshold, the mode-wise weak
formulation `IsWeakSolution` and the weak formulation of the paper `IsPaperWeakSolution` agree for
real perturbations that are essentially bounded in time with values in `Y_l` and have the velocity
dissipation (1.9), the integrability that `IsLocalSolution` provides.

The statement is recorded here; it is not yet proved (roadmap §7A, step 2).
-/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The two weak formulations of AMSY (1.4) agree on the solution class of the main theorems. -/
def PaperWeakEquivalence (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k → ∀ (T A : ℝ) (f₀ : PhaseSobolev 0 m₀ k)
    (f : ℝ → PhaseSobolev 0 m₀ k),
    f₀.IsReal → MemLp f ⊤ (volume.restrict (Ioo 0 T)) →
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) →
    HasVelocityDissipation s γ T f A →
    (IsWeakSolution K T f₀ f ↔ IsPaperWeakSolution K T f₀ f)

end KineticTheory.Boltzmann.AMSY
