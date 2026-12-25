import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy

import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CutoffIntegrability

/-! # Lifting Gaussian slice estimates to the collision measure -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

variable {d : ℕ}

local notation "V" => Vel d
local notation "S" => sphere (0 : V) 1
local notation "Z" => (V × V) × S

/-- A bound uniform in the partner velocity lifts to a weighted (L^2) bound. -/
theorem lintegral_mul_partner_sq_le_of_slice_le (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {a : Z → ℝ} (ha : Measurable a) (han : ∀ z, 0 ≤ a z)
    {M : ℝ≥0∞} {β : ℝ}
    (h : ∀ w : V, (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal (K.B (v - w) σ * a ((v, w), σ))
      ∂sphereMeasure d) ≤ M * ENNReal.ofReal (bracket w ^ β)) :
    ∀ {g : V → ℝ}, Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (a x * g x.1.2 ^ 2) ∂K.collisionMeasure) ≤
        M * weightedVelocityEnergy β g := by
  intro g hg
  let D (x : Z) := K.B (x.1.1 - x.1.2) x.2
  have hD : Measurable D := K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)
  have hg₂ : Measurable (fun x : Z => g x.1.2 ^ 2) :=
    (hg.comp measurable_fst.snd).pow_const _
  have hF : Measurable (fun x : Z => ENNReal.ofReal (a x * g x.1.2 ^ 2)) :=
    (ha.mul hg₂).ennreal_ofReal
  rw [CollisionKernel.collisionMeasure, lintegral_withDensity_eq_lintegral_mul
    _ hD.ennreal_ofReal hF]
  simp only [Pi.mul_apply]
  have hDF : Measurable (fun x : Z => ENNReal.ofReal (D x) * ENNReal.ofReal
      (a x * g x.1.2 ^ 2)) := hD.ennreal_ofReal.mul hF
  rw [lintegral_prod _ hDF.aemeasurable, lintegral_prod_symm' _ hDF.lintegral_prod_right']
  unfold weightedVelocityEnergy
  have hm : Measurable (fun w : V => ENNReal.ofReal (bracket w ^ β * g w ^ 2)) :=
    (((continuous_bracket_rpow _).measurable).mul (hg.pow_const _)).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun w => ?_
  let U (v : V) (σ : S) := ENNReal.ofReal (D ((v, w), σ) * a ((v, w), σ))
  have hU : Measurable (Function.uncurry U) := ((hD.mul ha).ennreal_ofReal).comp (by fun_prop)
  have he (v : V) (σ : S) :
      ENNReal.ofReal (D ((v, w), σ)) * ENNReal.ofReal (a ((v, w), σ) * g w ^ 2) =
        U v σ * ENNReal.ofReal (g w ^ 2) := by
    dsimp only [U]
    rw [← ENNReal.ofReal_mul (K.B_nonneg _ _),
      ← ENNReal.ofReal_mul (mul_nonneg (K.B_nonneg _ _) (han _)), mul_assoc]
  simp_rw [he, lintegral_mul_const _ hU.of_uncurry_left]
  rw [lintegral_mul_const _ hU.lintegral_prod_right,
    ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
  exact mul_le_mul_left (h w) _

end KineticTheory.Boltzmann.AMUXY.JFA
