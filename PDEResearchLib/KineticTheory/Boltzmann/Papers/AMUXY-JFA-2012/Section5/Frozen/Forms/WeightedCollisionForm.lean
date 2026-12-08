import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.ParticleFormExtension

/-!
# The diagonal collision form for the weighted frozen problem

The energy identity behind (5.3) tests (5.1) with `(−1)^{|α|+|β|} ∂^α_β W^{2ℓ−2|β|} ∂^α_β g` (p.
985), which pairs `W^{ℓ−|β|} ∂^α_β Γ(f, g)` with `W^{ℓ−|β|} ∂^α_β g` and sums over `|α| + |β| ≤ N`.
This file sums the weighted derivative forms of Proposition 4.6 over the coordinates of the
polynomial Sobolev norm, giving the collision form on the weighted energy graph.

## Main results

* `plainComponent_smoothGraphLinear`: the order-zero component of a smooth input is its weighted
  classical derivative.
* `phaseCollisionNorm_plainComponent_le`: each coordinate is controlled by the full graph norm.
* `IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm_of_terms`,
  `IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm`: Proposition 4.6 summed over the Sobolev
  norm.
-/

open MeasureTheory PDEResLib
open scoped ContDiff

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "D" => phaseCollisionNorm

/-- The order-zero graph component of a smooth input is its classical
derivative with the component's velocity weight. -/
theorem AMUXY.JFA.plainComponent_smoothGraphLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ : ℝ} (f : S) (a : Ix (derivativeOrders n n)) :
    let u := hK.smoothGraphLinear n ρ ℓ f
    u.plainComponent a = hK.smoothGraphLinear 0 0 0
      (smoothCollisionCoreWeight (ρ * polynomialWeightExponent ℓ a.val)
        (smoothCollisionCoreDerivative a.val f)) := by
  intro u
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  rw [← plainCollisionGraph_component_eq (u.plainComponent a) i]
  change ⇑(u.toEnergy.components a) =ᵐ[volume] _
  have he := (hK.smoothGraphLinear_spec n ρ ℓ f).2 a
    (ρ * polynomialWeightExponent ℓ a.val)
  rw [mixedWeightedComponent_eq_mul] at he
  simpa only [sub_self, Real.rpow_zero, one_mul] using he.trans
    (hK.smoothGraphLinear_spec 0 0 0
      (smoothCollisionCoreWeight (ρ * polynomialWeightExponent ℓ a.val)
        (smoothCollisionCoreDerivative a.val f))).1.symm

/-- The collision norm of each weighted coordinate is bounded by the
full collision norm of the mixed graph. -/
theorem AMUXY.JFA.phaseCollisionNorm_plainComponent_le {K : CollisionKernel 3} {n : ℕ}
    {ρ ℓ : ℝ} (u : MixedDerivativeGraph K n ρ ℓ) (a : Ix (derivativeOrders n n)) :
    D (u.plainComponent a) ≤ D u := by
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  have h : D (u.plainComponent a) ^ 2 = ‖u.coordinates.snd a‖ ^ 2 := by
    rw [phaseCollisionNorm, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_eq_single i
      (fun j _ hj => False.elim (hj (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders j.property))))
      (by simp)
  exact (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
    (h.trans_le (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u.coordinates.snd a) 2)))

/-- Sum the differentiated weighted pairings over the Sobolev norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm_of_terms
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (hTerms : WeightedTermFormFamily hK n ρ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * (ρ * polynomialWeightExponent ℓ a.val))
              (smoothPhaseDerivatives h a.val)) a.val) := by
  let W := MixedDerivativeGraph K n ρ ℓ
  let X := PlainCollisionGraph K
  choose C hC F hBound hCore using fun a : Ix (derivativeOrders n n) =>
    hK.exists_weightedCollisionDerivativeForm_of_terms hρ hℓ hTerms a
  let U (a : Ix (derivativeOrders n n)) : (X →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ W X ℝ).flip (PhaseDissipationSpace.plainComponentCLM a)
  let G (a : Ix (derivativeOrders n n)) : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ W (X →L[ℝ] ℝ) (W →L[ℝ] ℝ)) (U a)).comp (F a)
  have hG (a : Ix (derivativeOrders n n)) (u v w : W) :
      G a u v w = F a u v (w.plainComponent a) := rfl
  letI : SeminormedAddCommGroup (W →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  letI : SeminormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ => hC a), ∑ a, G a, ?_, ?_⟩
  · intro u v w
    simp only [sum_apply, hG, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (hBound a u v _).trans ?_)
    exact mul_le_mul_of_nonneg_left (phaseCollisionNorm_plainComponent_le w a) (by
      exact mul_nonneg (hC a)
        (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  · intro f g h
    simp only [sum_apply, hG, plainComponent_smoothGraphLinear, hCore]
    apply Finset.sum_congr rfl
    intro a _
    rw [show (smoothCollisionCoreWeight (ρ * polynomialWeightExponent ℓ a.val)
        (smoothCollisionCoreDerivative a.val h) : Phase → ℝ) =
          phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
            (smoothPhaseDerivatives h a.val) from rfl, phaseBracketMul_twice]

/-- Proposition 4.6 applied to the weighted derivative of the energy test
and summed over the Sobolev norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedEnergyCollisionForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hn : 6 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n),
          (-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative []) f g
            (smoothPhaseDerivatives (phaseBracketMul (2 * (ρ * polynomialWeightExponent ℓ a.val))
              (smoothPhaseDerivatives h a.val)) a.val) :=
  hK.exists_weightedEnergyCollisionForm_of_terms hρ hℓ
    (fun hab hp₀ hp E => hK.exists_weightedTermForm hsoft hn hρ hℓ hab hp₀ hp E)

end KineticTheory.Boltzmann
