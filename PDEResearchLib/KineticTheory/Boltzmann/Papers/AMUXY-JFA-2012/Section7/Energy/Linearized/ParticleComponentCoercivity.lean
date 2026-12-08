import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ParticleLowerTerms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ParticlePrincipal

/-! # First-linearized coercivity with exactly the remainders of (6.15)

This file treats the dissipation term `D = (L₁(W̃^{ℓ-|β|} ∂^α_β g₂), W̃^{ℓ-|β|} ∂^α_β g₂)` of
(6.12), together with the commutator `K₄ = ([W̃^{ℓ-|β|} ∂_β, L₁] ∂^α g₂, W̃^{ℓ-|β|} ∂^α_β g₂)` (pp.
1001–1005). For the differentiated form `F` of `L₁` and a component `v = u_a`,
`(1/10) |||v|||² ≤ F(u, v) + C ‖v‖²_{L²_{γ/2}} + R l |||v|||`. Here `l` is the sum of the collision
norms of the components of lower velocity rank. These are exactly the two remainders that (6.15)
absorbs: the weight commutator `K₄₁` with the `L²_{γ/2}` loss, and the derivative commutator `K₄₂`
with lower `β`.

## Main definitions and results

* `lowerComponentCollisionNorm`: `∑_{|β_b| < rank} |||u_b|||`.
* `IsPowerLawNonCutoff.exists_particleComponent_coercive`.

## Proof outline

On the smooth core, `exists_particleDerivativeRemainder_le` splits the differentiated form into the
principal pairing of `⟨v⟩^p ∂^a f` with itself and a remainder bounded by the lower components. The
principal pairing is coercive up to the `L²_{γ/2}` remainder
(`exists_phaseParticlePrincipal_coercive`). The resulting inequality is continuous in the graph
element and extends by density.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex

/-- The sum of collision norms of the components whose velocity derivative order is below `rank`. -/
def lowerComponentCollisionNorm {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (rank : ℕ) (u : W K n ρ ℓ) : ℝ :=
  ∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < rank then D (u.plainComponent b) else 0

/-- The lower component collision norm is continuous on the graph. -/
theorem continuous_lowerComponentCollisionNorm {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (rank : ℕ) : Continuous (lowerComponentCollisionNorm (K := K) (n := n) (ρ := ρ) (ℓ := ℓ)
      rank) := by
  change Continuous (fun u : W K n ρ ℓ =>
    ∑ b : Ix (derivativeOrders n n),
      if velocityOrder b.val < rank then D (u.plainComponent b) else 0)
  refine continuous_finsetSum _ fun b _ => ?_
  by_cases hb : velocityOrder b.val < rank
  · simp only [if_pos hb]
    exact continuous_phaseCollisionNorm.comp (PhaseDissipationSpace.plainComponentCLM b).continuous
  · simp only [if_neg hb]
    exact continuous_const

/-- The weighted particle form has a positive component diagonal, with a lower velocity weight
remainder and a strictly lower derivative term:
`(1/10) |||v|||² ≤ F(u, v) + C ‖v‖²_{L²_{γ/2}} + R l |||v|||`. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_particleComponent_coercive
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (hγ : γ ≤ 0)
    (a : Ix (derivativeOrders n n)) (F : W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hF : ∀ f h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.first.derivativeComponentCore hK a.val
        (ρ * polynomialWeightExponent ℓ a.val) f h) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ u : W K n ρ ℓ,
      let v := u.plainComponent a
      (1 / 10 : ℝ) * D v ^ 2 ≤ F u v + C * plainVelocityNormSq hK γ hγ v +
        R * lowerComponentCollisionNorm (velocityOrder a.val) u * D v := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  obtain ⟨C, hC, hP⟩ := hK.exists_phaseParticlePrincipal_coercive p
  obtain ⟨R, hR, hLower⟩ := hK.exists_particleDerivativeRemainder_le hρ hℓ a
  refine ⟨C, R.toReal, hC, ENNReal.toReal_nonneg, fun u => ?_⟩
  intro v
  let Dₐ : W K n ρ ℓ →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  let A : W K n ρ ℓ → ℝ := fun u => (1 / 10 : ℝ) * D (Dₐ u) ^ 2
  let B : W K n ρ ℓ → ℝ := fun u =>
    F u (Dₐ u) + C * plainVelocityNormSq hK γ hγ (Dₐ u) +
      R.toReal * lowerComponentCollisionNorm (velocityOrder a.val) u * D (Dₐ u)
  have hD := continuous_phaseCollisionNorm.comp Dₐ.continuous
  have hA : Continuous A := continuous_const.mul (hD.pow 2)
  have hB : Continuous B :=
    ((F.continuous.clm_apply Dₐ.continuous).add (continuous_const.mul
      ((continuous_plainVelocityNormSq hK γ hγ).comp Dₐ.continuous))).add
      ((continuous_const.mul (continuous_lowerComponentCollisionNorm (velocityOrder a.val))).mul hD)
  refine (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ).induction_on
    (p := fun u => A u ≤ B u) u (isClosed_le hA hB) fun f => ?_
  let f' := smoothCollisionCoreDerivative a.val f
  let w := smoothCollisionCoreWeight p f'
  have hEq : Dₐ (L f) = L₀ w := plainComponent_smoothGraphLinear hK f a
  have hw : (L₀ w).toEnergy.representative =ᵐ[volume] phaseBracketMul p f' :=
    (hK.smoothGraphLinear_spec 0 0 0 w).1
  have hm : Measurable (phaseBracketMul p f') := w.property.1.continuous.measurable
  have hCore := hP f'.property.1 f'.property.2
  rw [← plainCollisionNorm_sq_of_representative (L₀ w) hm hw,
    ← plainVelocityNormSq_of_representative hK γ hγ (L₀ w) hm hw] at hCore
  have h₁ := hLower f w
  dsimp only at h₁
  have hFin : R * (∑ b : Ix (derivativeOrders n n),
      if velocityOrder b.val < velocityOrder a.val then
      ‖((L f).plainComponent b).coordinates.snd‖ₑ else 0) * ‖(L₀ w).coordinates.snd‖ₑ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hR (ENNReal.sum_ne_top.2 ?_)) enorm_ne_top
    intro b _
    split_ifs <;> finiteness
  have hR' := ENNReal.toReal_mono hFin h₁
  let F₀ := FixedCollisionInput.first.pairing K [] [] f' (phaseBracketMul (2 * p) f')
  change ‖FixedCollisionInput.first.derivativeComponentCore hK a.val p f w +
    FixedCollisionInput.first.pairing K [] [] f' (phaseBracketMul p w)‖ₑ.toReal ≤ _ at hR'
  rw [show phaseBracketMul p w = phaseBracketMul (2 * p) f' from phaseBracketMul_twice p f'] at hR'
  have hRem : ‖F (L f) (L₀ w) + F₀‖ ≤
      R.toReal * lowerComponentCollisionNorm (velocityOrder a.val) (L f) * D (L₀ w) := by
    rw [hF]
    let J (b : Ix (derivativeOrders n n)) :=
      if velocityOrder b.val < velocityOrder a.val then
        ‖((L f).plainComponent b).coordinates.snd‖ₑ else 0
    have hJ (b : Ix (derivativeOrders n n)) : J b ≠ ⊤ := by
      unfold J
      split_ifs <;> finiteness
    change _ ≤ (R * (∑ b, J b) * ‖(L₀ w).coordinates.snd‖ₑ).toReal at hR'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum (fun b _ => hJ b),
      toReal_enorm] at hR'
    have he (b : Ix (derivativeOrders n n)) : (J b).toReal =
        if velocityOrder b.val < velocityOrder a.val then D ((L f).plainComponent b) else 0 := by
      simp only [J, apply_ite ENNReal.toReal, toReal_enorm, ENNReal.toReal_zero, phaseCollisionNorm]
    simp_rw [he] at hR'
    exact hR'
  have hRem' := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hRem)).1
  change A (L f) ≤ B (L f)
  dsimp only [A, B]
  rw [hEq]
  change _ - _ ≤ -F₀ at hCore
  linarith only [hCore, hRem']

end KineticTheory.Boltzmann.AMUXY.JFA
