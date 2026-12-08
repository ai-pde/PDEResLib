import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.PolynomialBasis
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.SchwartzCutoffPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Perturbation

/-!
# Gaussian polynomial moments in the cutoff weak representation

The quadratic moment `H(f, g) = ∫∫∫ b |v − v_*|^γ (μ^{1/2} f)_* (μ^{1/2} g) (q(v') − q(v))` of the
proof of (6.7) (p. 992) is the weak (gain-minus-loss) form of the collision operator tested against
a Gaussian polynomial. This file proves the identity for the angular-truncated kernel on Schwartz
inputs, where both gain and loss terms are absolutely integrable.

## Main results

* `symmetricPairing_angularTruncation_eq_weakCollision`: the cutoff pairing is the weak form.
* `symmetricPairing_angularTruncation_macroMoment_eq`: for a Gaussian polynomial test, the pairing
  averages the polynomial increment in the angular variable.
-/

open MeasureTheory Metric PDEResLib
open scoped NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "P" => V × V
local notation "S" => sphere (0 : V) 1
local notation "Z" => P × S
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The perturbation test built from a Schwartz function is bounded. -/
private theorem exists_bound_perturbationTest_schwartz (h : 𝓢(V, ℝ)) :
    ∃ C : ℝ, ∀ p : P, ‖perturbationTest h p‖ ≤ C := by
  let c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨Real.sqrt c * SchwartzMap.seminorm ℝ 0 0 h, fun p => ?_⟩
  have hm : stdMaxwellian 3 p.2 ≤ c := by
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right hc
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖p.2‖]))
  change ‖q p.2 * h p.1‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt hm) (SchwartzMap.norm_le_seminorm ℝ h _)
    (norm_nonneg _) (Real.sqrt_nonneg _)

/-- On Schwartz inputs the cutoff perturbative pairing agrees with the
gain-minus-loss weak form. Both terms are absolutely integrable. -/
theorem symmetricPairing_angularTruncation_eq_weakCollision
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε : ℝ} (hε : 0 < ε) (f g u : 𝓢(V, ℝ)) :
    symmetricPerturbationPairing (K.angularTruncation ε) f g u =
      Cutoff.weakCollision (K.angularTruncation ε) (fun v => q v * f v)
        (fun v => q v * g v) (fun v => u v / q v) := by
  let J := K.angularTruncation ε
  have hb : Measurable J.ang := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hi := h.integrable_incoming_schwartz_angularTruncation (by decide)
    (by simpa using hγ) hk zero_le_one (fun r hr => by rw [one_mul, hkin r hr]) hε f g
  let F (p : P × P) := f p.1.2 * g p.1.1
  have hmF : Measurable F := by unfold F; fun_prop
  have hi' : Integrable (fun x => F (collisionPair x).swap) J.collisionMeasure :=
    (integrable_comp_collisionPair_iff J hk hb hmF.stronglyMeasurable).mp hi
  have hM : Continuous (stdMaxwellian 3 : V → ℝ) := continuous_maxwellian
  have hT : Measurable (perturbationTest u : P → ℝ) :=
    ((Real.continuous_sqrt.comp hM).measurable.comp measurable_snd).mul
      (u.continuous.measurable.comp measurable_fst)
  have hT' : Measurable (fun x : Z => perturbationTest u (collisionPair x).1) :=
    hT.comp (measurable_fst.comp (continuous_collisionPair (d := 3)).measurable)
  obtain ⟨A, hA⟩ := exists_bound_perturbationTest_schwartz u
  have hbound : ∀ᵐ x ∂J.collisionMeasure, ‖perturbationTest u (collisionPair x).1‖ ≤ A :=
    ae_of_all _ fun x => hA (collisionPair x).1
  exact symmetricPerturbationPairing_eq_cutoff_weakCollision J hk hb
    f.continuous.measurable g.continuous.measurable u.continuous.measurable
    (hi.mul_bdd hT'.aestronglyMeasurable hbound)
    (hi'.mul_bdd hT'.aestronglyMeasurable hbound)

/-- For a Gaussian polynomial test the cutoff pairing averages the
polynomial increment in the angular variable before integrating velocities. -/
theorem symmetricPairing_angularTruncation_macroMoment_eq
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε : ℝ} (hε : 0 < ε) (i : MacroMomentIdx) (f g : 𝓢(V, ℝ)) :
    symmetricPerturbationPairing (K.angularTruncation ε) f g (macroMomentSchwartz i) =
      ∫ v : V, ∫ w : V, (q w * f w) * (q v * g v) * ‖v - w‖ ^ γ *
        (∫ σ : S, (K.angularTruncation ε).ang (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
          (macroMomentPolynomial i (v - postVelStar (v - w) 0 σ) -
            macroMomentPolynomial i v) ∂sphereMeasure 3) := by
  rw [symmetricPairing_angularTruncation_eq_weakCollision h hγ hk hkin hε]
  have hQ (v : V) : macroMomentSchwartz i v / q v = macroMomentPolynomial i v := by
    rw [macroMomentSchwartz_apply, ← Real.sqrt_eq_rpow, mul_div_cancel_right₀ _
      (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne']
  simp only [Cutoff.weakCollision, hQ, smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w => ?_))
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  have hv : postVel v w σ = v - postVelStar (v - w) 0 σ := by
    simp only [postVel, postVelStar, add_zero, sub_zero, smul_sub, smul_add]
    module
  rw [hv, CollisionKernel.B, show (K.angularTruncation ε).kin = K.kin from rfl,
    hkin _ (norm_nonneg _)]
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
