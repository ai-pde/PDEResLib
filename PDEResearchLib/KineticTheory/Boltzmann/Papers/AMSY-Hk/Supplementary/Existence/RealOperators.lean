import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealAdjointModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-! # Reality of the separated tests from the generic real structure

The conjugation facts used in the transposition argument of §7, recovered from
`Spaces/RealStructure.lean`:
* the reflected conjugate mode completes a single mode to a real field
  (`WeightedJet.isReal_add_conjugation` with `WeightedJet.conjugation_singleSpatialMode`);
* the separated moments of a real field are conjugate under reflection
  (`WeightedJet.phaseFourierCoeff_neg_of_isReal`);
* the transport and adjoint energy tests are conjugation-symmetric families, assembled from
  the closure rules of `IsConjSymmetricFamily`.
-/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- A single Schwartz mode plus its reflected conjugate is real. -/
theorem WeightedJet.isReal_singleSpatialMode_add_neg_conj {s k : ℝ} {m₀ : ℝ≥0} (n : Λ)
    (φ : S) :
    (WeightedJet.singleSpatialMode (s := s) (m₀ := m₀) (k := k) n
        (WeightedBesselPotentialSpace.ofSchwartz φ) +
      WeightedJet.singleSpatialMode (-n)
        (WeightedBesselPotentialSpace.ofSchwartz (SchwartzMap.conjCLM φ))).IsReal := by
  rw [← weightedConjugation_ofSchwartz, ← WeightedJet.conjugation_singleSpatialMode]
  exact WeightedJet.isReal_add_conjugation _

/-- Reflection of the frequency and conjugation of the test conjugate the separated moment
of a real field. -/
theorem WeightedJet.moment_neg_conj_of_isReal {k : ℝ} {m₀ : ℝ≥0} {f : WeightedJet 0 m₀ k}
    (hf : f.IsReal) (n : Λ) (φ : S) :
    f.moment (-n) (SchwartzMap.conjCLM φ) = conj (f.moment n φ) := by
  rw [WeightedJet.moment, WeightedJet.moment, f.phaseFourierCoeff_neg_of_isReal hf,
    toDistribution_weightedConjugation_apply, SchwartzMap.conjCLM_conjCLM]

/-- Multiplication by a real coordinate commutes with conjugation. -/
private theorem coordMul_conjCLM (i : Fin 3) (φ : S) :
    FourierSchwartz.coordMul i 0 (SchwartzMap.conjCLM φ) =
      SchwartzMap.conjCLM (FourierSchwartz.coordMul i 0 φ) := by
  ext v
  simp only [FourierSchwartz.coordMul_apply, SchwartzMap.conjCLM_apply, map_mul,
    Complex.conj_ofReal]

/-- The transport tests form a conjugation-symmetric family. -/
theorem isConjSymmetricFamily_transportTest :
    IsConjSymmetricFamily SchwartzMap.conjCLM SchwartzMap.conjCLM transportTest :=
  IsConjSymmetricFamily.sum (A := fun i (n : Λ) (φ : S) =>
      (-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) • FourierSchwartz.coordMul i 0 φ)
    Finset.univ fun i _ => (IsConjSymmetricFamily.const (coordMul_conjCLM i)).smul fun n => by
      simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_intCast]
      ring

/-- Multiplication by a real weight commutes with conjugation. -/
private theorem smulLeftCLM_bracketWeight_conjCLM (ℓ : ℝ) (φ : S) :
    SchwartzMap.smulLeftCLM ℂ (bracketWeight ℓ) (SchwartzMap.conjCLM φ) =
      SchwartzMap.conjCLM (SchwartzMap.smulLeftCLM ℂ (bracketWeight ℓ) φ) := by
  ext v
  simp only [smulLeftCLM_bracketWeight_apply, Complex.real_smul, SchwartzMap.conjCLM_apply,
    map_mul, Complex.conj_ofReal]

/-- The adjoint energy tests of §6 form a conjugation-symmetric family. -/
theorem isConjSymmetricFamily_weightedAdjointModeTest (m₀ : ℝ≥0) (k : ℝ) :
    IsConjSymmetricFamily SchwartzMap.conjCLM SchwartzMap.conjCLM
      (weightedAdjointModeTest m₀ k) := by
  have h (a : SpatialDerivative) :
      IsConjSymmetricFamily SchwartzMap.conjCLM SchwartzMap.conjCLM
        (adjointComponentTest m₀ k a) :=
    ((IsConjSymmetricFamily.const
      (smulLeftCLM_bracketWeight_conjCLM (2 * derivativeWeight m₀ k a))).comp
      ((IsConjSymmetricFamily.const (B := SchwartzMap.conjCLM) fun _ => rfl).comp
        (IsConjSymmetricFamily.id.smul
          (spatialDerivative_symbol_neg a)))).smul (spatialDerivative_symbol_neg a)
  exact (h none).add (IsConjSymmetricFamily.sum Finset.univ fun ij _ => h (some (.inr ij)))

end KineticTheory.Boltzmann.AMSY
