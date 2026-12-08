import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ParticleComponentCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.WeightedMacroMicro

/-! # The lower weight of each component is absorbed as in (6.15)

The coercivity of `L₁` on a weighted component `v = W̃^{ℓ-|β|} ∂^α_β g₂` leaves the remainder
`C ‖v‖²_{L²_{γ/2}}` (Proposition 4.8, p. 983). The paper absorbs it in two ways (p. 1004).

* If `|β| ≥ 1`: the interpolation (6.14) gives
  `‖v‖²_{L²_{γ/2}} ≤ C_δ ‖W̃^{ℓ-|β|} ∂^α_{β'} g₂‖² + δ |||v|||²`, with `|β'| = |β| - 1`. The first
  term is controlled by the collision norm of the predecessor component, whose weight `W̃^{ℓ-|β'|}`
  is larger by one power of `W̃`.
* If `β = 0`: split at a large velocity, as in the estimate of `K₄₁` with `β = 0`. The weighted norm
  is bounded by the unweighted spatial dissipation plus `δ |||v|||²`.

## Main results

* `exists_velocityPredecessor`: an index with `|β| > 0` has a predecessor `b` with `a = b + eᵢ`.
* `IsPowerLawNonCutoff.exists_componentVelocityNorm_absorb_predecessor`: the case `|β| ≥ 1`.
* `IsPowerLawNonCutoff.exists_componentVelocityNorm_absorb_spatialComponent` and
  `exists_componentVelocityNorm_absorb_spatial`: the case `β = 0`.

## Proof outline

Both estimates are first proved for graph elements coming from compact smooth tests. There the
components are explicit weighted derivatives (`smooth_plainComponent_norms`), and the phase
estimates `exists_phaseVelocityDerivativeEnergy_absorb` and `exists_phaseVelocityEnergy_absorb` of
`Energy/Velocity/PhaseVelocityAbsorption.lean` apply. Both sides are continuous on the graph, so the
inequalities extend by density.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "eᵥ" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)
local notation "w" => ContinuousWeight.bracketRpow V

/-! ### Positive velocity order -/

/-- A component with a positive velocity order has an admissible predecessor, obtained by removing
one velocity derivative. Remove one derivative in a velocity direction `i` with `βᵢ > 0`. The family
is downward closed, so the predecessor is admissible. -/
theorem AMUXY.JFA.exists_velocityPredecessor {n : ℕ} (a : Ix (derivativeOrders n n))
    (ha : 0 < velocityOrder a.val) :
    ∃ (b : Ix (derivativeOrders n n)) (i : Fin 3),
      a.val = b.val + eᵥ i ∧ velocityOrder b.val < velocityOrder a.val := by
  have hi : ∃ i : Fin 3, 0 < a.val (.inr i) := by
    by_contra! h
    have hz : ∀ i : Fin 3, a.val (.inr i) = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [velocityOrder, hz] at ha
  obtain ⟨i, hi⟩ := hi
  let b : Ix (derivativeOrders n n) :=
    ⟨a.val - eᵥ i, (derivativeOrders n n).downward_closed (fun j => Nat.sub_le _ _) a.property⟩
  have hEq : b.val + eᵥ i = a.val := by
    funext j
    by_cases hj : Sum.inr i = j
    · subst j
      change a.val (.inr i) - (eᵥ i) (.inr i) + (eᵥ i) (.inr i) = a.val (.inr i)
      simp only [Pi.single_eq_same]
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hi))
    · simp [b, Pi.add_apply, Pi.sub_apply, hj]
  have hOrder : velocityOrder (b.val + eᵥ i) = velocityOrder b.val + 1 := by
    simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Sum.inr.injEq]
    simp
  rw [hEq] at hOrder
  exact ⟨b, i, hEq.symm, Nat.lt_of_succ_le hOrder.symm.le⟩

/-- On the smooth core, the lower velocity norm and the collision norm of the plain component `a`
are those of the weighted derivative `⟨v⟩^{ρ(ℓ - |β|)} ∂^a f`. -/
private theorem AMUXY.JFA.smooth_plainComponent_norms
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hγ : γ ≤ 0) (a : Ix (derivativeOrders n n)) (f : S) :
    let u := hK.smoothGraphLinear n ρ ℓ f
    let G := phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
      (smoothPhaseDerivatives f a.val)
    plainVelocityNormSq hK γ hγ (u.plainComponent a) = (phaseVelocityEnergy γ G).toReal ∧
      D (u.plainComponent a) ^ 2 = (sliceDissipation K G).toReal := by
  intro u G
  have hG : Measurable G :=
    (contDiff_phaseBracketMul _ (contDiff_smoothPhaseDerivatives f.property.1 _)
      ).continuous.measurable
  have he : (u.plainComponent a).toEnergy.representative =ᵐ[volume] G := by
    rw [plainComponent_smoothGraphLinear hK f a]
    exact (hK.smoothGraphLinear_spec 0 0 0
      (smoothCollisionCoreWeight _ (smoothCollisionCoreDerivative a.val f))).1
  exact ⟨plainVelocityNormSq_of_representative hK γ hγ _ hG he,
    plainCollisionNorm_sq_of_representative _ hG he⟩

/-- Above velocity order zero, the lower velocity remainder is absorbed into the preceding weighted
component and a small part of the diagonal. This is (6.14) on the phase graph. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_componentVelocityNorm_absorb_predecessor
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ≤ 0)
    (a b : Ix (derivativeOrders n n)) (i : Fin 3) (ha : a.val = b.val + eᵥ i)
    (hba : velocityOrder b.val ≤ velocityOrder a.val) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ρ ℓ,
      plainVelocityNormSq hK γ hγ (u.plainComponent a) ≤
        C * D (u.plainComponent b) ^ 2 + δ * D (u.plainComponent a) ^ 2 := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  let q := ρ * polynomialWeightExponent ℓ b.val
  have hba' : (velocityOrder b.val : ℝ) ≤ velocityOrder a.val := by exact_mod_cast hba
  have hpq : p ≤ q := mul_le_mul_of_nonneg_left (sub_le_sub_left hba' ℓ) hρ
  obtain ⟨C, hC, hAbs⟩ := hK.exists_phaseVelocityDerivativeEnergy_absorb hpq
    (EuclideanSpace.single i 1) hδ
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
  let Da : W K n ρ ℓ →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  let Db : W K n ρ ℓ →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM b
  let F (u : W K n ρ ℓ) := plainVelocityNormSq hK γ hγ (Da u)
  let G (u : W K n ρ ℓ) := C.toReal * D (Db u) ^ 2 + δ * D (Da u) ^ 2
  have hF : Continuous F := (continuous_plainVelocityNormSq hK γ hγ).comp Da.continuous
  have hG : Continuous G := (continuous_const.mul
    ((continuous_phaseCollisionNorm.comp Db.continuous).pow 2)).add
      (continuous_const.mul ((continuous_phaseCollisionNorm.comp Da.continuous).pow 2))
  refine (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ).induction_on
    (p := fun u => F u ≤ G u) u (isClosed_le hF hG) fun f => ?_
  let f' := smoothCollisionCoreDerivative b.val f
  let L := hK.smoothGraphLinear n ρ ℓ
  have hd : phaseDirectionalDerivative (0, EuclideanSpace.single i 1) f' =
      smoothPhaseDerivatives f a.val := by
    funext z
    have he := fderiv_smoothPhaseDerivatives f.property.1 b.val (.inr i) z
    change _ = smoothPhaseDerivatives f (b.val + eᵥ i) z at he
    rw [← ha] at he
    exact he
  have h := hAbs f'.property.1 f'.property.2
  dsimp only at h
  rw [hd] at h
  have hDiff := contDiff_phaseBracketMul p (contDiff_smoothPhaseDerivatives f.property.1 a.val)
  have hA := (hK.exists_smoothSliceEnergy_le
    (hDiff.of_le (by simp)) (hasCompactSupport_phaseBracketMul p
        (hasCompactSupport_smoothPhaseDerivatives f.property.2 a.val))).1
  have hB := (hK.exists_smoothSliceEnergy_le
    ((contDiff_phaseBracketMul q f'.property.1).of_le (by simp))
    (hasCompactSupport_phaseBracketMul q f'.property.2)).1
  have hFin : C * sliceDissipation K (phaseBracketMul q f') + ENNReal.ofReal δ *
      sliceDissipation K (phaseBracketMul p (smoothPhaseDerivatives f a.val)) ≠ ⊤ := by
    finiteness
  have ha' := smooth_plainComponent_norms hK hγ a (ρ := ρ) (ℓ := ℓ) f
  have hb' := smooth_plainComponent_norms hK hγ b (ρ := ρ) (ℓ := ℓ) f
  change plainVelocityNormSq hK γ hγ ((L f).plainComponent a) ≤
    C.toReal * D ((L f).plainComponent b) ^ 2 + δ * D ((L f).plainComponent a) ^ 2
  rw [ha'.1, ha'.2, hb'.2]
  change (phaseVelocityEnergy γ (phaseBracketMul p (smoothPhaseDerivatives f a.val))).toReal ≤
    C.toReal * (sliceDissipation K (phaseBracketMul q f')).toReal +
      δ * (sliceDissipation K (phaseBracketMul p (smoothPhaseDerivatives f a.val))).toReal
  simpa only [ENNReal.toReal_add (by finiteness : C * sliceDissipation K (phaseBracketMul q f') ≠ ⊤)
    (by finiteness : ENNReal.ofReal δ *
      sliceDissipation K (phaseBracketMul p (smoothPhaseDerivatives f a.val)) ≠ ⊤),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono hFin h

/-! ### Zero velocity order -/

/-- At velocity order zero only the corresponding unweighted spatial component and a small part of
the weighted diagonal are needed. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_componentVelocityNorm_absorb_spatialComponent
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (hγ : γ ≤ 0)
    (hp : ∀ a ∈ (derivativeOrders n 0).indices, 0 ≤ ρ * polynomialWeightExponent ℓ a)
    (a : Ix (derivativeOrders n n)) (ha : velocityOrder a.val = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ρ ℓ,
      let b : Ix (derivativeOrders n 0) := ⟨a.val, ⟨a.property.1, ha.le⟩⟩
      plainVelocityNormSq hK γ hγ (u.plainComponent a) ≤
        C * D ((spatialDissipationRestriction hK hp u).plainComponent b) ^ 2 +
          δ * D (u.plainComponent a) ^ 2 := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  let b : Ix (derivativeOrders n 0) := ⟨a.val, ⟨a.property.1, ha.le⟩⟩
  obtain ⟨C, hC, hAbs⟩ := hK.exists_phaseVelocityEnergy_absorb (weightBudget_nonneg hρ hℓ a) hδ
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
  let L := hK.smoothGraphLinear n ρ ℓ
  let R := spatialDissipationRestriction hK hp (M := n)
  let Da : W K n ρ ℓ →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  let F (u : W K n ρ ℓ) := plainVelocityNormSq hK γ hγ (Da u)
  let Db := (PhaseDissipationSpace.plainComponentCLM b).comp R
  let G (u : W K n ρ ℓ) := C.toReal * D (Db u) ^ 2 + δ * D (Da u) ^ 2
  have hF : Continuous F := (continuous_plainVelocityNormSq hK γ hγ).comp Da.continuous
  have hG : Continuous G := (continuous_const.mul
    ((continuous_phaseCollisionNorm.comp Db.continuous).pow 2)).add
      (continuous_const.mul ((continuous_phaseCollisionNorm.comp Da.continuous).pow 2))
  refine (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ).induction_on
    (p := fun u => F u ≤ G u) u (isClosed_le hF hG) fun f => ?_
  let f' := smoothCollisionCoreDerivative a.val f
  let u := L f
  let v := R u
  have he : (v.toEnergy.components b : Phase → ℝ) =ᵐ[volume] f'.val := by
    change ((R u).toEnergy.components b : Phase → ℝ) =ᵐ[volume] _
    rw [spatialDissipationRestriction_toEnergy hK hp]
    have h₁ := energyRestriction_component (spatialDerivativeOrders_subset n n) hp u.toEnergy b
    have hb : (⟨b.val, spatialDerivativeOrders_subset n n b.property⟩ : Ix (derivativeOrders n n))
        = a := Subtype.ext rfl
    rw [hb] at h₁
    have h₂ := (hK.smoothGraphLinear_spec n ρ ℓ f).2 a 0
    rw [mixedWeightedComponent_eq_mul] at h₂
    have h₃ : phaseBracketMul 0 (smoothPhaseDerivatives f a.val) = f'.val := by
      funext z
      change bracket z.2 ^ (0 : ℝ) * f'.val z = f'.val z
      rw [Real.rpow_zero, one_mul]
    rw [h₃] at h₂
    exact h₁.trans h₂
  have hb : (v.plainComponent b).toEnergy.representative =ᵐ[volume] f' := by
    rw [← plainCollisionGraph_component_eq _ plainZeroIndex]
    exact he
  have h := hAbs f'.property.1 f'.property.2
  have hA := (hK.exists_smoothSliceEnergy_le
    ((contDiff_phaseBracketMul p f'.property.1).of_le (by simp))
    (hasCompactSupport_phaseBracketMul p f'.property.2)).1
  have hSq : sliceDissipation K f' = ‖(v.plainComponent b).coordinates.snd‖ₑ ^ 2 := by
    rw [plainCollisionGraph_norm_eq _ f'.property.1.continuous.measurable hb,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hSq] at h
  have hFin : C * ‖(v.plainComponent b).coordinates.snd‖ₑ ^ 2 + ENNReal.ofReal δ *
      sliceDissipation K (phaseBracketMul p f') ≠ ⊤ := by finiteness
  have ha' := smooth_plainComponent_norms hK hγ a (ρ := ρ) (ℓ := ℓ) f
  change plainVelocityNormSq hK γ hγ (u.plainComponent a) ≤
    C.toReal * D (v.plainComponent b) ^ 2 + δ * D (u.plainComponent a) ^ 2
  rw [ha'.1, ha'.2]
  change (phaseVelocityEnergy γ (phaseBracketMul p f')).toReal ≤
    C.toReal * D (v.plainComponent b) ^ 2 + δ * (sliceDissipation K (phaseBracketMul p f')).toReal
  simpa only [ENNReal.toReal_add
    (by finiteness : C * ‖(v.plainComponent b).coordinates.snd‖ₑ ^ 2 ≠ ⊤)
    (by finiteness : ENNReal.ofReal δ * sliceDissipation K (phaseBracketMul p f') ≠ ⊤),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le, toReal_enorm,
    phaseCollisionNorm] using ENNReal.toReal_mono hFin h


/-- At velocity order zero the remainder is absorbed by the unweighted spatial dissipation and a
small part of the weighted diagonal. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_componentVelocityNorm_absorb_spatial
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (hγ : γ ≤ 0)
    (hp : ∀ a ∈ (derivativeOrders n 0).indices, 0 ≤ ρ * polynomialWeightExponent ℓ a)
    (a : Ix (derivativeOrders n n)) (ha : velocityOrder a.val = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ρ ℓ,
      plainVelocityNormSq hK γ hγ (u.plainComponent a) ≤
        C * D (spatialDissipationRestriction hK hp u) ^ 2 + δ * D (u.plainComponent a) ^ 2 := by
  obtain ⟨C, hC, hBound⟩ :=
    hK.exists_componentVelocityNorm_absorb_spatialComponent hsoft hρ hℓ hγ hp a ha hδ
  refine ⟨C, hC, fun u => (hBound u).trans ?_⟩
  let b : Ix (derivativeOrders n 0) := ⟨a.val, ⟨a.property.1, ha.le⟩⟩
  let r := spatialDissipationRestriction hK hp u
  have he : D (r.plainComponent b) ≤ D r :=
    (phaseCollisionNorm_plainComponent r b).le.trans (PiLp.norm_apply_le r.coordinates.snd b)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) he 2) hC) le_rfl

end KineticTheory.Boltzmann
