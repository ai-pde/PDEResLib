import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.MixedSmoothing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ParticleComponentCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerCollision

/-! # The Gaussian remainder for the second linearized component K5

This file proves the estimate of `K₅ = -(W̃^{ℓ-|β|} ∂^α_β L₂ g₂, W̃^{ℓ-|β|} ∂^α_β g₂)` on p. 1006.
Lemma 6.6 (p. 1005) bounds the pairing by
`‖μ^{1/10} W̃^{ℓ-|β|} ∂^α_β g‖ ‖μ^{1/10} W̃^{ℓ-|β|} ∂^α_β h‖`. Here the Leibniz expansion is kept:
derivatives of `μ^{1/2}` produce lower velocity derivatives `∂^α_{β₁} g` with `β₁ < β`. So the bound
is the lower velocity norm of the leading component plus the collision norms of the components of
lower velocity rank, times the lower velocity norm of the test. The README records this step after
the printed Lemma 6.6.

## Main result

* `IsPowerLawNonCutoff.exists_mixedComponent_le_lowerVelocity`:
  `|F(u, v)| ≤ C (‖u_a‖_{L²_{γ/2}} + lower collision norms of u) ‖v‖_{L²_{γ/2}}`.

## Proof outline

On the smooth core, `exists_mixedDerivativePairing_le_gaussianComponents` bounds the pairing by
Gaussian norms of `∂^b f` for `b = a` or lower velocity order, times `‖μ^{1/104} h‖`.
`exists_core_gaussianComponentBounds` controls the input side, and
`exists_gaussianPhaseNorm_le_bracket` the test side, by `‖h‖_{L²_{γ/2}}`. Both sides of the
inequality are continuous on the product of graphs, so it extends from the dense image of the core.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "τ₁" => (1 / 103 : ℝ)
local notation "τ₂" => (1 / 104 : ℝ)

/-- On the smooth core, the Gaussian-weighted norms `‖μ^{1/103} ∂^b f‖` of the leading derivative
and of all derivatives of lower velocity rank are bounded by the lower velocity norm of the leading
component plus the collision norms of the lower components. -/
private theorem AMUXY.JFA.exists_core_gaussianComponentBounds
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : γ ≤ 0)
    {n : ℕ} {ρ ℓ : ℝ} (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S,
      let u := hK.smoothGraphLinear n ρ ℓ f
      ∑ b : Ix (derivativeOrders n n), (if b = a ∨ velocityOrder b.val < velocityOrder a.val then
        eLpNorm (gaussianPhaseMul τ₁ (smoothPhaseDerivatives f b.val)) 2 volume else 0) ≤
      C * (‖Real.sqrt (plainVelocityNormSq hK γ hγ (u.plainComponent a))‖ₑ +
        ∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < velocityOrder a.val then
          ‖(u.plainComponent b).coordinates.snd‖ₑ else 0) := by
  classical
  let p (b : Ix (derivativeOrders n n)) := ρ * polynomialWeightExponent ℓ b.val
  obtain ⟨A₀, hA₀, hA⟩ := exists_gaussianPhaseNorm_le_bracket (γ / 2 + p a) τ₁ (by norm_num)
  choose C hC h using fun b : Ix (derivativeOrders n n) =>
    hK.exists_gaussianPhaseNorm_le_collisionRoot (τ := τ₁) (by norm_num) (p b)
  refine ⟨∑ b, (A₀ + C b), ENNReal.sum_ne_top.2
    (fun b _ => ENNReal.add_ne_top.mpr ⟨hA₀, hC b⟩), fun f => ?_⟩
  intro u
  have hRep (b : Ix (derivativeOrders n n)) :
      (u.plainComponent b).toEnergy.representative =ᵐ[volume]
      phaseBracketMul (p b) (smoothPhaseDerivatives f b.val) := by
    rw [plainComponent_smoothGraphLinear hK f b]
    exact (hK.smoothGraphLinear_spec 0 0 0
      (smoothCollisionCoreWeight (p b) (smoothCollisionCoreDerivative b.val f))).1
  have hm (b : Ix (derivativeOrders n n)) :
      Measurable (phaseBracketMul (p b) (smoothPhaseDerivatives f b.val)) :=
    (contDiff_phaseBracketMul _ (contDiff_smoothPhaseDerivatives f.property.1 _)
      ).continuous.measurable
  let E := ‖Real.sqrt (plainVelocityNormSq hK γ hγ (u.plainComponent a))‖ₑ
  let F := ∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < velocityOrder a.val then
    ‖(u.plainComponent b).coordinates.snd‖ₑ else 0
  change _ ≤ (∑ b, (A₀ + C b)) * (E + F)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases he : b = a
  · subst b
    simp only [true_or, if_true]
    have hp : phaseBracketMul (γ / 2) (phaseBracketMul (p a) (smoothPhaseDerivatives f a.val)) =
        phaseBracketMul (γ / 2 + p a) (smoothPhaseDerivatives f a.val) := by
      funext z
      change bracket z.2 ^ (γ / 2) * (bracket z.2 ^ p a * _) =
        bracket z.2 ^ (γ / 2 + p a) * _
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos _)]
    have hN := hA (smoothPhaseDerivatives f a.val)
    rw [← hp, ← enorm_sqrt_plainVelocityNormSq hK γ hγ _ (hRep a)] at hN
    exact hN.trans (mul_le_mul' le_self_add le_self_add)
  by_cases hlt : velocityOrder b.val < velocityOrder a.val
  · rw [if_pos (Or.inr hlt)]
    have hN := h b ((contDiff_smoothPhaseDerivatives f.property.1 b.val).continuous.measurable)
    rw [← plainCollisionGraph_norm_eq (u.plainComponent b) (hm b) (hRep b)] at hN
    have hF : ‖(u.plainComponent b).coordinates.snd‖ₑ ≤ F := by
      have hSingle := Finset.single_le_sum (f := fun c : Ix (derivativeOrders n n) =>
        if velocityOrder c.val < velocityOrder a.val then ‖(u.plainComponent c).coordinates.snd‖ₑ
        else 0) (fun _ _ => bot_le) (Finset.mem_univ b)
      simpa only [F, if_pos hlt] using hSingle
    exact hN.trans (mul_le_mul' le_add_self (hF.trans le_add_self))
  · rw [if_neg (not_or.mpr ⟨he, hlt⟩)]
    exact bot_le

/-- The `L₂` pairing in (6.12) uses the lower velocity norm on its leading component and the
collision norms on lower velocity derivatives. This is Lemma 6.6 (p. 1005) in the form used for
`K₅`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_mixedComponent_le_lowerVelocity
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ≤ 0) (a : Ix (derivativeOrders n n))
    (F : W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hF : ∀ f h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.second.derivativeComponentCore hK a.val
        (ρ * polynomialWeightExponent ℓ a.val) f h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v,
      ‖F u v‖ ≤ C * (Real.sqrt (plainVelocityNormSq hK γ hγ (u.plainComponent a)) +
        lowerComponentCollisionNorm (velocityOrder a.val) u) *
        Real.sqrt (plainVelocityNormSq hK γ hγ v) := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  obtain ⟨C, hC, hBound⟩ := hK.exists_mixedDerivativePairing_le_gaussianComponents p a
  obtain ⟨B, hB, hInputs⟩ := exists_core_gaussianComponentBounds hK hγ (ρ := ρ) (ℓ := ℓ) a
  obtain ⟨R, hR, hTest⟩ := exists_gaussianPhaseNorm_le_bracket (γ / 2) τ₂ (by norm_num)
  refine ⟨(C * B * R).toReal, ENNReal.toReal_nonneg, fun u v => ?_⟩
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  let U := W K n ρ ℓ
  let G : U × P K → ℝ := fun q => ‖F q.1 q.2‖
  let s₀ (v : P K) := Real.sqrt (plainVelocityNormSq hK γ hγ v)
  let J : U × P K → ℝ := fun q => (C * B * R).toReal *
    (s₀ (q.1.plainComponent a) + lowerComponentCollisionNorm (velocityOrder a.val) q.1) * s₀ q.2
  let L' (q : S × S) : U × P K := (L q.1, L₀ q.2)
  have hL' : DenseRange L' := (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ).prodMap
    (hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0)
  have hs : Continuous s₀ := Real.continuous_sqrt.comp (continuous_plainVelocityNormSq hK γ hγ)
  let Cₐ : U →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  have hJ : Continuous J :=
    (continuous_const.mul ((hs.comp (Cₐ.continuous.comp continuous_fst)).add
      ((continuous_lowerComponentCollisionNorm _).comp continuous_fst))).mul
      (hs.comp continuous_snd)
  have hG : Continuous G := ((F.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  refine hL'.induction_on (p := fun q => G q ≤ J q) (u, v) (isClosed_le hG hJ)
    fun ⟨f, z⟩ => ?_
  have he := hBound f.property.1 z.property.1 f.property.2 z.property.2
  have hZ := hTest (z : Phase → ℝ)
  rw [← enorm_sqrt_plainVelocityNormSq hK γ hγ _ (hK.smoothGraphLinear_spec 0 0 0 z).1] at hZ
  have hI := hInputs f
  dsimp only at hI
  have hE := he.trans (mul_le_mul' (mul_le_mul' le_rfl hI) hZ)
  let j (b : Ix (derivativeOrders n n)) :=
    if velocityOrder b.val < velocityOrder a.val then ‖((L f).plainComponent b).coordinates.snd‖ₑ
    else 0
  let E := ‖s₀ ((L f).plainComponent a)‖ₑ + ∑ b, j b
  have h' : _ ≤ C * B * R * E * ‖s₀ (L₀ z)‖ₑ :=
    hE.trans_eq (by
      change C * (B * E) * (R * ‖s₀ (L₀ z)‖ₑ) = _
      ac_rfl)
  have hj (b : Ix (derivativeOrders n n)) : j b ≠ ⊤ := by
    unfold j
    split_ifs <;> finiteness
  have hSum : (∑ b, j b) ≠ ⊤ := ENNReal.sum_ne_top.2 (fun b _ => hj b)
  have hEfin : E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨enorm_ne_top, hSum⟩
  have hFin : C * B * R * E * ‖s₀ (L₀ z)‖ₑ ≠ ⊤ := by finiteness
  have ht := ENNReal.toReal_mono hFin h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add enorm_ne_top hSum,
    ENNReal.toReal_sum (fun b _ => hj b), toReal_enorm, toReal_enorm] at ht
  have hSum' (b : Ix (derivativeOrders n n)) :
      (j b).toReal = if velocityOrder b.val < velocityOrder a.val then
        D ((L f).plainComponent b) else 0 := by
    simp only [j, apply_ite ENNReal.toReal, toReal_enorm, ENNReal.toReal_zero, phaseCollisionNorm]
  simp_rw [hSum'] at ht
  have hs₀ (v : P K) : ‖s₀ v‖ = s₀ v := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  simp only [toReal_enorm, hs₀] at ht
  change ‖F (L f) (L₀ z)‖ ≤ J (L' (f, z))
  rw [hF]
  simp only [FixedCollisionInput.derivativeComponentCore_apply, norm_neg, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  exact ht

end KineticTheory.Boltzmann
