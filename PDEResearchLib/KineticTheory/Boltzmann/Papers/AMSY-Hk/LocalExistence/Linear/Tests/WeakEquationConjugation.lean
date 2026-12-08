import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealAdjointModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.LaplacianTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives

/-! # Conjugation of the separated weak equation -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev ComplexConjugate Laplacian

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- `fderiv ℝ (SchwartzMap.conjCLM φ : S) v h` equals the complex conjugate of `fderiv ℝ φ v h`.
-/
private theorem fderiv_conj_schwartz (φ : S) (v h : V) :
    fderiv ℝ (SchwartzMap.conjCLM φ : S) v h = conj (fderiv ℝ φ v h) := by
  have hc : ((SchwartzMap.conjCLM φ : S) : V → ℂ) = Complex.conjCLE ∘ φ := by
    funext x
    exact SchwartzMap.conjCLM_apply φ x
  rw [hc]
  exact congrArg (fun A : V →L[ℝ] ℂ => A h)
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp v (φ.hasFDerivAt v)).fderiv

/-- `weakCollision K F G (SchwartzMap.conjCLM φ)` equals the complex conjugate of `weakCollision K
F G φ`. -/
private theorem weakCollision_conj_test (K : CollisionKernel 3)
    (F G : V → ℝ) (φ : S) :
    weakCollision K F G (SchwartzMap.conjCLM φ) = conj (weakCollision K F G φ) := by
  unfold weakCollision
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun vs => ?_
  dsimp only
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, map_add,
    fderiv_conj_schwartz, ← integral_conj]
  congr 2
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun σ => ?_
  unfold angularRemainder
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, map_sub,
    SchwartzMap.conjCLM_apply, fderiv_conj_schwartz]
  split_ifs <;> simp

/-- Reflection of the spatial frequency and conjugation of the velocity
test conjugate the tested collision for real inputs. -/
theorem collisionMoment_neg_conj (K : CollisionKernel 3) (n : Λ) (φ : S)
    (F G : Position → V → ℝ) :
    collisionMoment K (-n) (SchwartzMap.conjCLM φ) F G = conj (collisionMoment K n φ F G) := by
  unfold collisionMoment
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [map_mul, ← UnitAddTorus.mFourier_neg, weakCollision_conj_test]

/-- The same conjugation relation for a real solution's separated moment. -/
theorem PhaseSobolev.moment_neg_conj {k : ℝ} {m₀ : ℝ≥0} {f : PhaseSobolev 0 m₀ k}
    (hf : f.IsReal) (n : Λ) (φ : S) :
    f.moment (-n) (SchwartzMap.conjCLM φ) = conj (f.moment n φ) := by
  rw [f.moment_eq_integral_velocityRepresentative, f.moment_eq_integral_velocityRepresentative,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hf none] with x hx
  rw [map_mul, ← UnitAddTorus.mFourier_neg, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_velocityRepresentative_im_eq_zero (f.derivative none x) hx] with v hv
  rw [SchwartzMap.conjCLM_apply, map_mul]
  congr 1
  apply Complex.ext <;> simp [hv]

/-- The transport test commutes with reflection and conjugation together. -/
theorem transportTest_neg_conj (n : Λ) (φ : S) :
    transportTest (-n) (SchwartzMap.conjCLM φ) = SchwartzMap.conjCLM (transportTest n φ) := by
  ext v
  simp only [transportTest, sum_apply, smul_apply, smul_eq_mul,
    FourierSchwartz.coordMul_apply, SchwartzMap.conjCLM_apply, map_sum, map_mul,
    Pi.neg_apply, Int.cast_neg, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_intCast]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Conjugating the separated test conjugates the viscous term in (7.4). -/
theorem viscosityTest_conj (m₀ lam : ℝ) (φ : S) :
    viscosityTest m₀ lam (SchwartzMap.conjCLM φ) =
      SchwartzMap.conjCLM (viscosityTest m₀ lam φ) := by
  let W : S →L[ℂ] S := SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀))
  have hW : W (SchwartzMap.conjCLM φ) = SchwartzMap.conjCLM (W φ) := by
    ext v
    simp only [W, smulLeftCLM_bracketWeight_apply, Complex.real_smul, SchwartzMap.conjCLM_apply,
      map_mul, Complex.conj_ofReal]
  have hΔ (ψ : S) : Δ (SchwartzMap.conjCLM ψ) = SchwartzMap.conjCLM (Δ ψ) :=
    laplacian_postcomp_real Complex.conjCLE.toContinuousLinearMap ψ
  change (lam : ℂ) • W (SchwartzMap.conjCLM φ) - Δ (W (SchwartzMap.conjCLM φ)) = _
  rw [hW, hΔ]
  ext v
  change (lam : ℂ) * conj (W φ v) - conj ((Δ (W φ) : S) v) =
    conj ((lam : ℂ) * W φ v - (Δ (W φ) : S) v)
  simp only [map_sub, map_mul, Complex.conj_ofReal]

/-- `adjointComponentTest m₀ k a (-n) (SchwartzMap.conjCLM φ)` equals `SchwartzMap.conjCLM
(adjointComponentTest m₀ k a n φ)`. -/
private theorem adjointComponentTest_neg_conj (m₀ : ℝ≥0) (k : ℝ) (a : SpatialDerivative)
    (n : Λ) (φ : S) :
    adjointComponentTest m₀ k a (-n) (SchwartzMap.conjCLM φ) =
      SchwartzMap.conjCLM (adjointComponentTest m₀ k a n φ) := by
  ext v
  simp only [adjointComponentTest, smul_apply, smul_eq_mul, smulLeftCLM_bracketWeight_apply,
    Complex.real_smul, SchwartzMap.conjCLM_apply, SpatialDerivative.symbol_neg,
    map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

/-- A reflected conjugate Fourier coefficient gives the reflected
conjugate physical test in the energy of §6. -/
theorem weightedAdjointModeTest_neg_conj (m₀ : ℝ≥0) (k : ℝ) (n : Λ) (φ : S) :
    weightedAdjointModeTest m₀ k (-n) (SchwartzMap.conjCLM φ) =
      SchwartzMap.conjCLM (weightedAdjointModeTest m₀ k n φ) := by
  simp only [weightedAdjointModeTest, adjointComponentTest_neg_conj, map_add, map_sum]


end KineticTheory.Boltzmann.AMSY
