import PDEResearchLib.Toolkit.FunctionalAnalysis.TrilinearExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialMixedSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointData
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalCutoffForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedAdjointTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedViscousExistence

/-! # Extending the mixed force while retaining its two norm profiles -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 450000 in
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

set_option maxHeartbeats 350000 in
/-- Square-integrability of the sharper source profile gives a square-integrable
time-dependent projected dual. Its bound uses only the physical collision profiles. -/
theorem memLp_projectedMixedForce {E F V H E₀ F₀ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (Q : E →L[ℝ] F →L[ℝ] StrongDual ℝ V) (I : V →L[ℝ] H)
    (L : E →L[ℝ] E₀) (R : F →L[ℝ] F₀) {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ a b v, |Q a b v| ≤ C * (‖L a‖ * ‖b‖ + ‖a‖ * ‖R b‖) * ‖I v‖)
    {ν : Measure ℝ} {a : ℝ → E} {b : ℝ → F}
    (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    (hP : MemLp (fun t => ‖L (a t)‖ * ‖b t‖ + ‖a t‖ * ‖R (b t)‖) 2 ν) :
    MemLp (fun t => Q (a t) (b t)) 2 ν := by
  let p (t : ℝ) := ‖L (a t)‖ * ‖b t‖ + ‖a t‖ * ‖R (b t)‖
  have hp (t : ℝ) : 0 ≤ p t := by dsimp [p]; positivity
  have h := hP.const_mul (C * ‖I‖)
  refine h.mono' (Q.continuous₂.comp_aestronglyMeasurable (ha.prodMk hb)) ?_
  refine ae_of_all _ fun t => ?_
  change ‖Q (a t) (b t)‖ ≤ C * ‖I‖ * p t
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (mul_nonneg hC (norm_nonneg I)) (hp t)) fun v => ?_
  rw [Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left (I.le_opNorm v) (mul_nonneg hC (hp t))
  exact (hQ (a t) (b t) v).trans (h₁.trans_eq (by ring))

end KineticTheory.Boltzmann.AMSY
