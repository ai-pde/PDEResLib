import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.Viscosity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # The viscous frozen equation on separated smooth tests -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal PDEResLib.TorusSobolev SchwartzMap Laplacian

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The transpose of `⟨v⟩^(6*m₀) (λ - Δᵥ)` in the unweighted weak
form (7.4). Velocity differentiation acts on the weighted test. -/
def viscosityTest (m₀ lam : ℝ) (φ : S) : S :=
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)) φ
  (lam : ℂ) • ψ - Δ ψ

/-- The transpose of the viscosity as a continuous map on the smooth tests. -/
def viscosityTestCLM (m₀ lam : ℝ) : S →L[ℂ] S :=
  ((lam : ℂ) • ContinuousLinearMap.id ℂ S - LineDeriv.laplacianCLM ℂ V S).comp
    (SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)))

/-- `viscosityTestCLM m₀ lam φ` equals `viscosityTest m₀ lam φ`. -/
@[simp] theorem viscosityTestCLM_apply (m₀ lam : ℝ) (φ : S) :
    viscosityTestCLM m₀ lam φ = viscosityTest m₀ lam φ := by
  simp only [viscosityTestCLM, viscosityTest, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, SchwartzMap.laplacianCLM_eq]

/-- `viscosityTest m₀ lam φ v` equals `(lam : ℂ) * (bracketWeight (6 * m₀) v * φ v) - Δ (fun w : V
=> bracketWeight (6 * m₀) w * φ w) v`. -/
theorem viscosityTest_apply (m₀ lam : ℝ) (φ : S) (v : V) :
    viscosityTest m₀ lam φ v =
      (lam : ℂ) * (bracketWeight (6 * m₀) v * φ v) -
      Δ (fun w : V => bracketWeight (6 * m₀) w * φ w) v := by
  have hψ : ((SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)) φ : S) : V → ℂ) =
      fun w => bracketWeight (6 * m₀) w * φ w := by
    funext w
    rw [smulLeftCLM_bracketWeight_apply, Complex.real_smul, bracketWeight_eq]
  simp only [viscosityTest, sub_apply, smul_apply, smul_eq_mul,
    SchwartzMap.laplacian_apply, hψ]

/-- The appearance of `viscosityTest` in the weak equation agrees with
the forward viscosity on the smooth core. -/
theorem integral_mul_viscosityTest_eq (m₀ lam : ℝ) (f φ : S) :
    (∫ v, f v * viscosityTest m₀ lam φ v) =
      ∫ v, (bracketWeight (6 * m₀) v * ((lam : ℂ) * f v - Δ f v)) * φ v := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)) φ
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hi (a b : S) : Integrable (fun v => a v * b v) :=
    (SchwartzMap.pairing L a b).integrable
  have h₁ : Integrable (fun v => f v * ((lam : ℂ) * ψ v)) :=
    hi f ((lam : ℂ) • ψ)
  have h₂ : Integrable (fun v => ((lam : ℂ) * f v) * ψ v) :=
    hi ((lam : ℂ) • f) ψ
  simp only [viscosityTest, sub_apply, smul_apply, smul_eq_mul,
    mul_sub]
  change (∫ v, f v * ((lam : ℂ) * ψ v) - f v * (Δ ψ) v) = _
  have he : (∫ v, f v * ((lam : ℂ) * ψ v)) = ∫ v, ((lam : ℂ) * f v) * ψ v := by
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [integral_sub h₁ (hi f (Δ ψ)), SchwartzMap.integral_mul_laplacian_right_eq_left f ψ, he,
    ← integral_sub h₂ (hi (Δ f) ψ)]
  apply integral_congr_ae (ae_of_all _ fun v => ?_)
  rw [smulLeftCLM_bracketWeight_apply, Complex.real_smul, bracketWeight_eq]
  ring

/-- In the adjoint weak form, testing one derivative component against
its squared energy weight gives the viscous norm with the three extra
powers of the paper’s weight in (7.10). -/
theorem norm_sq_weighted_bessel_one_le_viscosityTest (m₀ w lam : ℝ) (f : S)
    (hLambda : 1 + (w + 3 * m₀) ^ 2 ≤ lam) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz f :
      WeightedBesselPotentialSpace V ℂ 1 (w + 3 * m₀) 2)‖ ^ 2 ≤
      (∫ v, f v * viscosityTest m₀ lam
        (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM f)) v).re := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (SchwartzMap.conjCLM f)
  let z := SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)) ((lam : ℂ) • f - Δ f)
  have hz (v : V) : z v = bracketWeight (6 * m₀) v * ((lam : ℂ) * f v - (Δ f) v) := by
    simp only [z, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      smul_eq_mul, sub_apply, smul_apply]
  have hψ (v : V) : ψ v = bracketWeight (2 * w) v * (starRingEnd ℂ) (f v) := by
    simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      smul_eq_mul, SchwartzMap.conjCLM_apply]
  change _ ≤ (∫ v, f v * viscosityTest m₀ lam ψ v).re
  rw [integral_mul_viscosityTest_eq]
  have hEq : (∫ v, (bracketWeight (6 * m₀) v * ((lam : ℂ) * f v - (Δ f) v)) *
      ψ v) = ∫ v, z v * ψ v :=
    integral_congr_ae (ae_of_all _ fun v => congrArg (· * ψ v) (hz v).symm)
  rw [hEq]
  have hi : Integrable (fun v => z v * ψ v) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) z ψ).integrable
  have he := integral_re hi
  change (∫ v, (z v * ψ v).re) = (∫ v, z v * ψ v).re at he
  rw [← he]
  refine (norm_sq_weighted_bessel_one_le_viscosity f hLambda).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [hz, hψ]
  have hweights := congrFun (bracketWeight_mul_bracketWeight (E := V) (6 * m₀) (2 * w)) v
  change bracketWeight (6 * m₀) v * bracketWeight (2 * w) v =
    bracketWeight (6 * m₀ + 2 * w) v at hweights
  have hpow : bracketWeight (6 * m₀ + 2 * w) v = ((bracket v ^ (w + 3 * m₀)) ^ 2 : ℝ) := by
    rw [bracketWeight_eq, pow_two, ← Real.rpow_add (bracket_pos v)]
    congr 2
    ring
  have hmul (a b c d : ℂ) : (a * b) * (c * d) = (a * c) * (d * b) := by ring
  rw [hmul, hweights, hpow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The weighted energy representative satisfies the regularized frozen
equation (7.4) when its Fourier moments obey the identity on separated
time and velocity tests. The Maxwellian source and the frozen collision
term both use the cancellation-form weak pairing. -/
def IsViscousFrozenWeakSolution (K : CollisionKernel 3) (T κ lam : ℝ)
    {m₀ : ℝ≥0} {k : ℝ} (g : ℝ → WeightedJet 0 m₀ k)
    (f₀ : WeightedJet 0 m₀ k) (f : ℝ → WeightedJet 0 m₀ k) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal) ∧
  ∀ (n : Fin 3 → ℤ) (φ : S),
    let F (t : ℝ) := collisionMoment K n φ (g t).density (f t).perturbation
    let G (t : ℝ) := collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x : Position => weakCollision K ((g t).density x)
        ((f t).perturbation x) φ) ∧
      Integrable (fun x : Position => weakCollision K ((g t).perturbation x)
        (stdMaxwellian 3) φ)) ∧
    IntegrableOn F (Ioo 0 T) ∧ IntegrableOn G (Ioo 0 T) ∧
    ∀ (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T,
        Complex.ofReal (deriv (η : ℝ → ℝ) t) * (f t).moment n φ +
          (η t : ℂ) * ((f t).moment n (transportTest n φ) + F t + G t -
            (2 * (κ : ℂ)) * (f t).moment n (viscosityTest m₀ lam φ))) +
        (η 0 : ℂ) * f₀.moment n φ = 0

end KineticTheory.Boltzmann.AMSY
