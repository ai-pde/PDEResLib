import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.LocalStatement
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestResiduals
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedWeakEquation

/-! # Passing the separated weak tests to the inviscid frozen equation -/

open MeasureTheory Set PDEResLib Filter Topology WeakConv
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℂ)

/-- The residual on a separated test of the inviscid frozen equation. -/
def frozenPhaseTestResidual {w : ℝ} (K : CollisionKernel 3) (n : Fin 3 → ℤ)
    (φ : S) (η : 𝓢(ℝ, ℝ)) (g : ℝ → PhaseL2 0 w) (t : ℝ) (f : PhaseL2 0 w) : ℂ :=
  let F (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re;
  -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM w n φ f -
    (η t : ℂ) * (phaseMomentCLM w n (transportTest n φ) f +
      collisionMoment K n φ F (fun x v => (velocityRepresentative (f x) v).re))


local notation "Λ" => (Fin 3 → ℤ)

/-- The separated tests of the frozen inviscid equation, including the
Maxwellian source and the initial datum. -/
def FrozenWeakEquation (K : CollisionKernel 3) (T : ℝ) {k : ℝ} {m₀ : ℝ≥0}
    (g u : ℝ → PhaseSobolev 0 m₀ k) (u₀ : PhaseSobolev 0 m₀ k) : Prop :=
  ∀ (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
    (∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η (fun r => (g r).derivative none)
      t ((u t).derivative none)) =
      (η 0 : ℂ) * u₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
        collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)

end KineticTheory.Boltzmann.AMSY
