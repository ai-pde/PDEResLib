import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Space
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.VelocityRepresentative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection

/-! # Embedding the Gaussian component into the polynomial phase space -/

open MeasureTheory Set PDEResLib FourierMultiplierL2
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- `velocityRepresentative (gaussianEmbedding 3 w u)` agrees with the map `fun v => (Real.sqrt
(stdMaxwellian 3 v) : ℂ) * u v` almost everywhere with respect to `volume`. -/
theorem ae_velocityRepresentative_gaussianEmbedding (w : ℝ)
    (u : GaussianVelocitySpace 3) :
    velocityRepresentative (gaussianEmbedding 3 w u) =ᵐ[volume]
      fun v => (Real.sqrt (stdMaxwellian 3 v) : ℂ) * u v := by
  have he :
      BesselPotentialSpace.besselLp (gaussianEmbedding 3 w u).toBessel =
        mulL2 (gaussianWeightSymbol 3 w) u :=
    weightedL2Equiv_gaussianEmbedding w u
  filter_upwards [coeFn_mulL2 (gaussianWeightSymbol 3 w) u] with v hv
  rw [velocityRepresentative, he, hv, bracketWeight_eq, gaussianWeightSymbol]
  push_cast
  have h := (Real.rpow_add (bracket_pos v) (-w) w).symm
  rw [neg_add_cancel, Real.rpow_zero] at h
  exact calc
    _ = ((bracket v ^ (-w) * bracket v ^ w : ℝ) : ℂ) *
        ((Real.sqrt (stdMaxwellian 3 v) : ℂ) * u v) := by push_cast; ring
    _ = _ := by rw [h, Complex.ofReal_one, one_mul]

/-- `(gaussianEmbedding 3 w u).toDistribution` equals `(gaussianEmbedding 3 z u).toDistribution`.
-/
private theorem toDistribution_gaussianEmbedding_eq (w z : ℝ)
    (u : GaussianVelocitySpace 3) :
    (gaussianEmbedding 3 w u).toDistribution = (gaussianEmbedding 3 z u).toDistribution := by
  ext φ
  rw [toDistribution_apply_eq_integral_velocityRepresentative,
    toDistribution_apply_eq_integral_velocityRepresentative]
  exact integral_congr_ae (((ae_velocityRepresentative_gaussianEmbedding w u).trans
    (ae_velocityRepresentative_gaussianEmbedding z u).symm).mono fun _ h => congrArg (_ * ·) h)

/-- `phaseFourierCoeff 0 w n (gaussianPhaseEmbedding 3 w u)` equals `gaussianEmbedding 3 w
(torusModeCoeff (GaussianVelocitySpace 3) n u)`. -/
theorem phaseFourierCoeff_gaussianPhaseEmbedding (w : ℝ)
    (u : GaussianPhaseSpace 3) (n : Fin 3 → ℤ) :
    phaseFourierCoeff 0 w n (gaussianPhaseEmbedding 3 w u) =
      gaussianEmbedding 3 w (torusModeCoeff (GaussianVelocitySpace 3) n u) := by
  rw [phaseFourierCoeff_eq, ← torusModeCoeff_apply]
  exact torusModeCoeff_compLpL (gaussianEmbedding 3 w) n u

/-- `(gaussianEmbedding 3 w (c • u)).toDistribution` equals `c • (gaussianEmbedding 3 z
u).toDistribution`. -/
private theorem toDistribution_gaussianEmbedding_smul_eq (w z : ℝ)
    (c : ℂ) (u : GaussianVelocitySpace 3) :
    (gaussianEmbedding 3 w (c • u)).toDistribution =
      c • (gaussianEmbedding 3 z u).toDistribution := by
  rw [map_smul, WeightedBesselPotentialSpace.toDistribution_smul,
    toDistribution_gaussianEmbedding_eq w z]

/-- The Gaussian embedding on each spatial derivative, into the product of the derivative
spaces. -/
private def gaussianSpatialProduct (m₀ : ℝ≥0) (k : ℝ) :
    GaussianSpatialSpace →L[ℂ] PhaseDerivativeProduct 0 m₀ k :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a =>
      (gaussianPhaseEmbedding 3 (derivativeWeight m₀ k a)).comp
        (GaussianSpatialSpace.derivative a))

/-- A product of derivative fields whose Fourier coefficients satisfy the derivative relations
lies in the phase Sobolev space. -/
private theorem mem_phaseSobolevSubmodule_of_coeff {m₀ : ℝ≥0} {k : ℝ}
    (z : PhaseDerivativeProduct 0 m₀ k)
    (h : ∀ (a : SpatialDerivative) (n : Fin 3 → ℤ),
      (phaseFourierCoeff 0 (derivativeWeight m₀ k a) n (z a)).toDistribution =
        a.symbol n • (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (z none)).toDistribution) :
    z ∈ phaseSobolevSubmodule 0 m₀ k := by
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply (Submodule.mem_iInf _).mpr
  intro n
  apply sub_eq_zero.mpr
  change WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k a)
      (phaseFourierCoeff 0 _ n (z a)) =
    a.symbol n • WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
      (phaseFourierCoeff 0 _ n (z none))
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
    WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  exact h a n

/-- The Gaussian embedding on the spatial derivatives satisfies the compatibility conditions
of the phase Sobolev space. -/
private theorem gaussianSpatialProduct_mem (m₀ : ℝ≥0) (k : ℝ) (u : GaussianSpatialSpace) :
    gaussianSpatialProduct m₀ k u ∈ phaseSobolevSubmodule 0 m₀ k := by
  refine mem_phaseSobolevSubmodule_of_coeff _ fun a n => ?_
  exact (congrArg WeightedBesselPotentialSpace.toDistribution
      ((phaseFourierCoeff_gaussianPhaseEmbedding _ (u.derivative a) n).trans
        (congrArg (gaussianEmbedding 3 _) (GaussianSpatialSpace.coeff_derivative u a n)))).trans
    ((toDistribution_gaussianEmbedding_smul_eq _ _ (a.symbol n) _).trans
      (congrArg (fun x => a.symbol n • WeightedBesselPotentialSpace.toDistribution x)
        (phaseFourierCoeff_gaussianPhaseEmbedding _ (u.derivative none) n).symm))

/-- The Gaussian embedding on each of the spatial derivatives defining the
polynomial norm, as used in (S2). -/
def gaussianSpatialEmbedding (m₀ : ℝ≥0) (k : ℝ) :
    GaussianSpatialSpace →L[ℂ] PhaseSobolev 0 m₀ k :=
  (gaussianSpatialProduct m₀ k).codRestrict _ (gaussianSpatialProduct_mem m₀ k)

@[simp] theorem gaussianSpatialEmbedding_derivative (m₀ : ℝ≥0) (k : ℝ)
    (u : GaussianSpatialSpace) (a : SpatialDerivative) :
    (gaussianSpatialEmbedding m₀ k u).derivative a =
      gaussianPhaseEmbedding 3 (derivativeWeight m₀ k a) (u.derivative a) := rfl

end KineticTheory.Boltzmann.AMSY
