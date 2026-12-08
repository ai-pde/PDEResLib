import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.VelocityRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.WeakForm
import PDEResearchLib.KineticTheory.Foundations.Maxwellian
import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

/-! # Fourier-mode tests for the periodic weak formulation in AMSY (1.4) -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The perturbation as a velocity function, taken from the zeroth entry of its phase Sobolev field.
-/
def PhaseSobolev.perturbation {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev 0 m₀ k)
    (x : Position) (v : Vel 3) : ℝ :=
  (velocityRepresentative (f.derivative none x) v).re

/-- The full density associated to a real perturbation. -/
def PhaseSobolev.density {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev 0 m₀ k)
    (x : Position) (v : Vel 3) : ℝ :=
  stdMaxwellian 3 v + f.perturbation x v

/-- Apply the transport operator to the spatial test of frequency `-n`
and retain its velocity factor. -/
def transportTest (n : Fin 3 → ℤ) (φ : S) : S :=
  ∑ i : Fin 3, (-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
    FourierSchwartz.coordMul i 0 φ

/-- Pair the perturbation against one periodic mode and a Schwartz test in velocity. -/
def PhaseSobolev.moment {m₀ : ℝ≥0} {k : ℝ} (f : PhaseSobolev 0 m₀ k)
    (n : Fin 3 → ℤ) (φ : S) : ℂ :=
  (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none)).toDistribution φ

/-- The separated tests of the weak formulation determine the entire
phase Sobolev field, including its spatial derivatives. -/
theorem PhaseSobolev.eq_of_moment_eq {m₀ : ℝ≥0} {k : ℝ}
    {f g : PhaseSobolev 0 m₀ k} (h : ∀ n φ, f.moment n φ = g.moment n φ) : f = g := by
  apply PhaseSobolev.derivative_none_injective 0 m₀ k
  apply phaseFourierCoeff_injective 0 (derivativeWeight m₀ k none)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  ext φ
  exact h n φ

/-- The spatial Fourier coefficient of the tested collision term, using the library's
cancellation form of (Q). -/
def collisionMoment (K : CollisionKernel 3) (n : Fin 3 → ℤ) (φ : S)
    (F G : Position → Vel 3 → ℝ) : ℂ :=
  ∫ x : Position, UnitAddTorus.mFourier (-n) x * weakCollision K (F x) (G x) φ

/-- Realness, time regularity, and the initial-value weak formulation of (1.4).
A single spatial Fourier mode is used at a time, with a Schwartz test in velocity
and a compactly supported smooth time test vanishing near the right endpoint. -/
def IsWeakSolution (K : CollisionKernel 3) (T : ℝ) {m₀ : ℝ≥0} {k : ℝ}
    (f₀ : PhaseSobolev 0 m₀ k) (f : ℝ → PhaseSobolev 0 m₀ k) : Prop :=
  MemLp f ⊤ (volume.restrict (Ioo 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) ∧
  ∀ (n : Fin 3 → ℤ) (φ : S),
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x : Position =>
        weakCollision K ((f t).density x) ((f t).density x) φ)) ∧
    IntegrableOn (fun t => collisionMoment K n φ (f t).density (f t).density) (Ioo 0 T) ∧
    ∀ (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T,
        Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n φ +
          (η t : ℂ) * ((f t).moment n (transportTest n φ) +
            collisionMoment K n φ (f t).density (f t).density)) +
        (η 0 : ℂ) * f₀.moment n φ = 0

end KineticTheory.Boltzmann.AMSY
