import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.TransportDerivatives

/-!
# The paper's weak form of the perturbation equation (1.3)

This file states the solution concept for the Cauchy problem (1.3),
`∂_t g + v·∇_x g + L g = Γ(g, g)`, `g(0) = g₀`, used by all existence theorems of the formalization.
For every smooth compactly supported test `φ(t, x, v)` that vanishes near the final time `T`,
`∫₀ᵀ [−(g, ∂_t φ + v·∇_x φ) + (L g, φ) − (Γ(g, g), φ)] dt = (g₀, φ(0))`, where the pairings are
integrated in position and use the common collision form of Section 3. The linearized pairing is
`(L g, h) = −(Γ(μ^{1/2}, g), h) − (Γ(g, μ^{1/2}), h)`.

## Main results

* `PhysicalPhaseTest`: the class of test functions.
* `physicalPhaseCollision`, `physicalLinearizedPairing`, `PhysicalPhaseTest.freeDerivative`: the
  three terms of the weak identity.
* `IsPhysicalWeakSolution`, `IsGlobalPhysicalWeakSolution`: the local and global solution
  predicates.
* `physicalWeakIdentity_of_pairing_agreement`: a criterion for the identity in terms of continuous
  pairings that agree with the physical ones almost everywhere in time.
-/

open MeasureTheory PDEResLib Set
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- A real smooth phase test with compact support and time support separated
from the right endpoint. Values at negative times provide a smooth extension
of a test on the closed left endpoint. -/
structure PhysicalPhaseTest (T : ℝ) where
  /-- Smooth extension of the test to the full real time axis. -/
  toFun : ℝ × Phase → ℝ
  /-- All time and phase derivatives are classical. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- The extended test has compact support. -/
  compact : HasCompactSupport toFun
  /-- The test vanishes on a left neighborhood of the final time and beyond. -/
  vanishesBeforeEnd : ∃ τ < T, ∀ t ≥ τ, ∀ z, toFun (t, z) = 0

/-- The velocity collision form tested on each spatial slice and integrated
in position. -/
def physicalPhaseCollision (K : CollisionKernel 3) (f g h : Phase → ℝ) : ℝ :=
  ∫ x : Vel 3, collisionForm K (fun v => f (x, v)) (fun v => g (x, v)) (fun v => h (x, v))

/-- The sum of the first and second linearized pairings in physical coordinates. -/
def physicalLinearizedPairing (K : CollisionKernel 3) (f h : Phase → ℝ) : ℝ :=
  let q (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
  (-(physicalPhaseCollision K q f h + physicalPhaseCollision K f q h))

/-- The time and free transport differential applied to a physical test. -/
def PhysicalPhaseTest.freeDerivative {T : ℝ} (φ : PhysicalPhaseTest T) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ φ.toFun (t, z) (1, 0) +
    ∑ j : Fin 3, z.2 j * fderiv ℝ φ.toFun (t, z) (0, phaseDirection (.inl j))

/-- One paper-form solution predicate for the local and global theorems.
The perturbation and its initial value are represented in physical phase
coordinates. The forms use the common collision pairing from Section 3. -/
def IsPhysicalWeakSolution (K : CollisionKernel 3) (T : ℝ)
    (g₀ : Phase → ℝ) (g : ℝ → Phase → ℝ) : Prop :=
  Measurable g₀ ∧ Measurable (fun y : ℝ × Phase => g y.1 y.2) ∧
    ∀ φ : PhysicalPhaseTest T,
      let μ := volume.restrict (Ioo 0 T)
      let h (t : ℝ) (z : Phase) := φ.toFun (t, z)
      let S (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
      let L (t : ℝ) := physicalLinearizedPairing K (g t) (h t)
      let Q (t : ℝ) := physicalPhaseCollision K (g t) (g t) (h t)
      Integrable S μ ∧ Integrable L μ ∧ Integrable Q μ ∧
        (∫ t, -S t + L t - Q t ∂μ) = ∫ z, g₀ z * h 0 z

/-- Global weak solutions obey the same identity on every finite interval
with the specified initial value. -/
def IsGlobalPhysicalWeakSolution (K : CollisionKernel 3)
    (g₀ : Phase → ℝ) (g : ℝ → Phase → ℝ) : Prop :=
  ∀ T > 0, IsPhysicalWeakSolution K T g₀ g

/-- The continuous adjoint and source pairings give the physical weak identity
when the free, linearized and collision terms agree almost everywhere. -/
theorem physicalWeakIdentity_of_pairing_agreement {μ : Measure ℝ}
    {free linear collision adjoint source first second : ℝ → ℝ} {initial : ℝ}
    (i₁ : Integrable first μ) (i₂ : Integrable second μ)
    (iA : Integrable adjoint μ) (iF : Integrable source μ)
    (hA : ∀ᵐ t ∂μ, adjoint t = -free t + first t)
    (hF : ∀ᵐ t ∂μ, source t = collision t - second t)
    (hL : ∀ᵐ t ∂μ, first t + second t = linear t)
    (he : (∫ t, adjoint t ∂μ) = initial + ∫ t, source t ∂μ) :
    Integrable free μ ∧ Integrable linear μ ∧ Integrable collision μ ∧
      (∫ t, -free t + linear t - collision t ∂μ) = initial := by
  have iS := (i₁.sub iA).congr <| hA.mono fun t ht => by
    change first t - adjoint t = free t
    rw [ht]
    ring
  have iL := (i₁.add i₂).congr hL
  have iQ := (iF.add i₂).congr <| hF.mono fun t ht => by
    change source t + second t = collision t
    rw [ht, sub_add_cancel]
  refine ⟨iS, iL, iQ, ?_⟩
  have e : ∀ᵐ t ∂μ, -free t + linear t - collision t = adjoint t - source t := by
    filter_upwards [hA, hF, hL] with t htA htF htL
    rw [htA, htF, ← htL]
    ring
  rw [integral_congr_ae e, integral_sub iA iF, he]
  exact add_sub_cancel_right _ _

end KineticTheory.Boltzmann.AMUXY.JFA
