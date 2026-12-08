import PDEResearchLib.Toolkit.FunctionalAnalysis.Operators.TrilinearExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.MixedSource
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.InitialTraceSourceData
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.CutoffForm
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeEnergyPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealFiniteFourierRange
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedWeakEquation
import PDEResearchLib.Toolkit.FunctionalAnalysis.Duality.DualityExistence

/-! # Extending the mixed force while retaining its two norm profiles -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Extend the smooth mixed pairing to the projected trial space. The sharper
bound in the two input profiles and in the post-inclusion test norm survives
the extension, which is what allows a viscosity-independent energy estimate. -/
theorem exists_projectedMixedForce_of_core
    {X V H E F E₀ F₀ : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (j : X →ₗ[ℝ] V) (hj : DenseRange j)
    (I : V →L[ℝ] H) (L : E →L[ℝ] E₀) (R : F →L[ℝ] F₀)
    (q : E →ₗ[ℝ] F →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b x, |q a b x| ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖R b‖) * ‖I (j x)‖) :
    ∃ Q : E →L[ℝ] F →L[ℝ] StrongDual ℝ V,
      (∀ a b x, Q a b (j x) = q a b x) ∧
      (∀ a b v, |Q a b v| ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖R b‖) * ‖I v‖) := by
  let D := C * (‖L‖ + ‖R‖) * ‖I‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbd (a : E) (b : F) (x : X) : ‖q a b x‖ ≤ D * ‖a‖ * ‖b‖ * ‖j x‖ := by
    rw [Real.norm_eq_abs]
    refine (h a b x).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg b)
    have h₂ := mul_le_mul_of_nonneg_left (R.le_opNorm b) (norm_nonneg a)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC)
      (I.le_opNorm (j x)) (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [D]
    ring
  let idE : E →ₗ[ℝ] E := LinearMap.id
  let idF : F →ₗ[ℝ] F := LinearMap.id
  have hdE : DenseRange idE := Function.Surjective.denseRange fun a => ⟨a, rfl⟩
  have hdF : DenseRange idF := Function.Surjective.denseRange fun b => ⟨b, rfl⟩
  obtain ⟨Q, _, hEq⟩ := exists_extend_trilinear_of_bound q idE idF j hdE hdF hj hD hbd
  have hEq' (a : E) (b : F) (x : X) : Q a b (j x) = q a b x := hEq a b x
  refine ⟨Q, hEq', fun a b => ?_⟩
  have hc : Continuous (fun v => |Q a b v|) := (Q a b).continuous.abs
  have hc' : Continuous (fun v => C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖R b‖) * ‖I v‖) :=
    continuous_const.mul I.continuous.norm
  exact hj.induction (fun _ ⟨x, hx⟩ => by rw [← hx, hEq']; exact h a b x)
    (isClosed_le hc hc')

end KineticTheory.Boltzmann.AMSY
