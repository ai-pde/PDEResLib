import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.PhaseVelocityAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerMultipliers

/-! # Continuous velocity norms on individual collision components

Norms on the order-zero collision graph `B⁰` that the linearized estimates (6.15) and Lemma 6.6 use
for one component. The main one is the lower velocity norm `‖h‖²_{L²_{q/2}}` with `q ≤ 0` (in the
paper `q = γ`, i.e. `‖h‖_{L²_{γ/2}}`). On `B⁰` it is a continuous function, obtained by composing
with the bounded multiplier `⟨v⟩^{q/2}`. The file also records how collision norms decompose over
the components of a mixed graph.

## Main definitions and results

* `plainVelocityNormSq`: `‖⟨v⟩^{q/2} h‖²_{L²}` on `B⁰`.
* `plainCollisionNorm_sq_of_representative`: the collision norm on `B⁰` is the integrated slice
  dissipation `∫ₓ |||h(x, ·)|||²`.
* `phaseCollisionNorm_sq_eq_sum`, `phaseCollisionNorm_add_le`, `phaseCollisionNorm_sub_le`:
  additivity over components and the triangle inequality.

## Implementation notes

The lower velocity norm is defined through the bounded multiplier `plainGraphBracketMul` on `B⁰`.
This makes it continuous on the graph, so estimates proved on the smooth core extend by density. On
representatives it is the integral `∫ ⟨v⟩^q f²` (`plainVelocityNormSq_of_representative`).
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "P" => PlainCollisionGraph
local notation "J" => plainFieldL2
local notation "D" => phaseCollisionNorm

/-! ### The lower velocity norm -/

/-- The lower velocity norm `‖⟨v⟩^{q/2} h‖²_{L²(ℝ⁶)}` of an order-zero collision component, for
`q ≤ 0`. It is made continuous through the bounded bracket multiplier. -/
def plainVelocityNormSq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (q : ℝ) (hq : q ≤ 0) (u : P K) : ℝ :=
  ‖J K (plainGraphBracketMul hK (q / 2) (by linarith) u)‖ ^ 2

/-- The lower velocity norm is continuous on the order-zero collision graph. -/
theorem continuous_plainVelocityNormSq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (q : ℝ) (hq : q ≤ 0) :
    Continuous (plainVelocityNormSq hK q hq) :=
  ((J K).continuous.comp (plainGraphBracketMul hK (q / 2) (by linarith)).continuous).norm.pow 2

/-- On a measurable representative `f`, `plainVelocityNormSq` is `∫ ⟨v⟩^q f²`. -/
theorem plainVelocityNormSq_of_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (q : ℝ) (hq : q ≤ 0) (u : P K) {f : Phase → ℝ}
    (hf : Measurable f) (he : u.toEnergy.representative =ᵐ[volume] f) :
    plainVelocityNormSq hK q hq u = (phaseVelocityEnergy q f).toReal := by
  let M := plainGraphBracketMul hK (q / 2) (by linarith)
  have h := (plainFieldL2_representative (M u)).eventuallyEq.trans
    ((plainGraphBracketMul_representative hK _ _ u).trans
      (EventuallyEq.rfl.mul he))
  rw [plainVelocityNormSq, Lp.norm_def, phaseVelocityEnergy_eq_eLpNorm_sq q hf,
    ENNReal.toReal_pow]
  exact congrArg (fun x : ℝ≥0∞ => x.toReal ^ 2) (eLpNorm_congr_ae h)

/-- The square root of the lower velocity energy equals the `L²` norm of the bracket-weighted
representative `⟨v⟩^{q/2} f`. -/
theorem enorm_sqrt_plainVelocityNormSq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (q : ℝ) (hq : q ≤ 0) (u : P K) {f : Phase → ℝ}
    (he : u.toEnergy.representative =ᵐ[volume] f) :
    ‖Real.sqrt (plainVelocityNormSq hK q hq u)‖ₑ =
      eLpNorm (phaseBracketMul (q / 2) f) 2 volume := by
  let M := plainGraphBracketMul hK (q / 2) (by linarith)
  have h := (plainFieldL2_representative (M u)).eventuallyEq.trans
    ((plainGraphBracketMul_representative hK _ _ u).trans (EventuallyEq.rfl.mul he))
  change ‖Real.sqrt (‖J K (M u)‖ ^ 2)‖ₑ = _
  rw [Real.sqrt_sq (norm_nonneg _), enorm_norm, Lp.enorm_def, eLpNorm_congr_ae h]
  rfl

/-! ### Collision norms of components -/

/-- The squared collision norm on `B⁰` is the integrated slice dissipation `∫ₓ |||f(x, ·)|||²` of a
representative. -/
theorem plainCollisionNorm_sq_of_representative {K : CollisionKernel 3} (u : P K)
    {f : Phase → ℝ} (hf : Measurable f) (he : u.toEnergy.representative =ᵐ[volume] f) :
    D u ^ 2 = (sliceDissipation K f).toReal := by
  have h := congrArg (fun x : ℝ≥0∞ => x.toReal ^ 2) (plainCollisionGraph_norm_eq u hf he)
  calc
    _ = (sliceDissipation K f ^ (1 / 2 : ℝ)).toReal ^ 2 := by
      simpa only [toReal_enorm, phaseCollisionNorm] using h
    _ = _ := by
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- The plain component `a` of a graph element carries precisely one collision coordinate, the
`a`-th one. -/
theorem phaseCollisionNorm_plainComponent {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3}
    (u : PhaseDissipationSpace K I w) (a : PhaseDerivativeIndex I) :
    D (u.plainComponent a) = ‖u.coordinates.snd a‖ := by
  unfold phaseCollisionNorm
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ _ : PhaseDerivativeIndex (derivativeOrders 0 0), ‖u.coordinates.snd a‖ ^ 2) = _
  refine Finset.sum_eq_single plainZeroIndex (fun b _ hb => False.elim (hb ?_)) (by simp)
  exact Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders b.property)

/-- Squared collision norms add over the phase derivatives retained in the graph. -/
theorem phaseCollisionNorm_sq_eq_sum {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3} (u : PhaseDissipationSpace K I w) :
    D u ^ 2 = ∑ a : PhaseDerivativeIndex I, D (u.plainComponent a) ^ 2 := by
  simp only [phaseCollisionNorm_plainComponent]
  change ‖u.coordinates.snd‖ ^ 2 = _
  exact PiLp.norm_sq_eq_of_L2 _ u.coordinates.snd

/-- The collision seminorm satisfies the triangle inequality on the graph. -/
theorem phaseCollisionNorm_add_le {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3}
    (u v : PhaseDissipationSpace K I w) : D (u + v) ≤ D u + D v := by
  change ‖u.coordinates.snd + v.coordinates.snd‖ ≤ _
  exact norm_add_le _ _

/-- The collision seminorm of a difference is at most the sum of the seminorms. -/
theorem phaseCollisionNorm_sub_le {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3}
    (u v : PhaseDissipationSpace K I w) : D (u - v) ≤ D u + D v := by
  change ‖u.coordinates.snd - v.coordinates.snd‖ ≤ _
  exact norm_sub_le _ _

end KineticTheory.Boltzmann.AMUXY.JFA
