import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.VelocityRemainder
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.MixedSmoothing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerCollision
/-! # Gaussian localization of the second linearized term with hard potentials -/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "S" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => FixedDissipation
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "τ₁" => (1 / 103 : ℝ)
local notation "τ₂" => (1 / 104 : ℝ)
private theorem enorm_plainWeightedL2 {K : CollisionKernel 3} {γ : ℝ}
    {M : P K →L[ℝ] PhaseL2 3 3}
    (hM : ∀ u, ⇑(M u) =ᵐ[volume] phaseBracketMul (γ / 2) u.toEnergy.representative)
    (u : P K) {f : Phase → ℝ} (hu : u.toEnergy.representative =ᵐ[volume] f) :
    ‖‖M u‖‖ₑ = eLpNorm (phaseBracketMul (γ / 2) f) 2 volume := by
  rw [enorm_norm, Lp.enorm_def]
  exact eLpNorm_congr_ae ((hM u).trans (EventuallyEq.rfl.mul hu))
/-- On the smooth core, the Gaussian-weighted norms `‖μ^{1/103} ∂^b f‖` of the leading derivative
and of all derivatives of lower velocity rank are bounded by the lower velocity norm of the leading
component plus the collision norms of the lower components. -/
private theorem exists_fixedGaussianComponentBounds {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (a : Ix (derivativeOrders n n))
    (M : P K →L[ℝ] PhaseL2 3 3)
    (hM : ∀ u, ⇑(M u) =ᵐ[volume] phaseBracketMul (γ / 2) u.toEnergy.representative) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S,
      let u := fixedDissipationCore hK n ℓ f
      ∑ b : Ix (derivativeOrders n n), (if b = a ∨ velocityOrder b.val < velocityOrder a.val then
        eLpNorm (gaussianPhaseMul τ₁ (smoothPhaseDerivatives f b.val)) 2 volume else 0) ≤
      C * (‖‖M (u.plainComponent a)‖‖ₑ +
        ∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < velocityOrder a.val then
          ‖(u.plainComponent b).coordinates.snd‖ₑ else 0) := by
  classical
  obtain ⟨A₀, hA₀, hA⟩ := exists_gaussianPhaseNorm_le_bracket (γ / 2 + ℓ) τ₁ (by norm_num)
  obtain ⟨C, hC, h⟩ := hK.exists_gaussianPhaseNorm_le_collisionRoot (τ := τ₁) (by norm_num) ℓ
  refine ⟨∑ _ : Ix (derivativeOrders n n), (A₀ + C), ENNReal.sum_ne_top.2
    (fun _ _ => ENNReal.add_ne_top.mpr ⟨hA₀, hC⟩), fun f => ?_⟩
  intro u
  have hRep (b : Ix (derivativeOrders n n)) :
      (u.plainComponent b).toEnergy.representative =ᵐ[volume]
      phaseBracketMul (ℓ) (smoothPhaseDerivatives f b.val) := by
    rw [fixedCore_plainComponent hK ℓ b f]
    exact (hK.smoothGraphLinear_spec 0 0 0
      (smoothCollisionCoreWeight (ℓ) (smoothCollisionCoreDerivative b.val f))).1
  have hm (b : Ix (derivativeOrders n n)) :
      Measurable (phaseBracketMul (ℓ) (smoothPhaseDerivatives f b.val)) :=
    (contDiff_phaseBracketMul _ (contDiff_smoothPhaseDerivatives f.property.1 _)
      ).continuous.measurable
  let E := ‖‖M (u.plainComponent a)‖‖ₑ
  let F := ∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < velocityOrder a.val then
    ‖(u.plainComponent b).coordinates.snd‖ₑ else 0
  change _ ≤ (∑ _ : Ix (derivativeOrders n n), (A₀ + C)) * (E + F)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases he : b = a
  · subst b
    simp only [true_or, if_true]
    have hp : phaseBracketMul (γ / 2) (phaseBracketMul (ℓ) (smoothPhaseDerivatives f a.val)) =
        phaseBracketMul (γ / 2 + ℓ) (smoothPhaseDerivatives f a.val) := by
      funext z
      change bracket z.2 ^ (γ / 2) * (bracket z.2 ^ ℓ * _) =
        bracket z.2 ^ (γ / 2 + ℓ) * _
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos _)]
    have hN := hA (smoothPhaseDerivatives f a.val)
    rw [← hp, ← enorm_plainWeightedL2 hM _ (hRep a)] at hN
    exact hN.trans (mul_le_mul' le_self_add le_self_add)
  by_cases hlt : velocityOrder b.val < velocityOrder a.val
  · rw [if_pos (Or.inr hlt)]
    have hN := h ((contDiff_smoothPhaseDerivatives f.property.1 b.val).continuous.measurable)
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
theorem exists_fixedMixedComponent_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ℓ : ℝ} (a : Ix (derivativeOrders n n))
    (M : P K →L[ℝ] PhaseL2 3 3)
    (hM : ∀ u, ⇑(M u) =ᵐ[volume] phaseBracketMul (γ / 2) u.toEnergy.representative)
    (F : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hF : ∀ f h : S, F (fixedDissipationCore hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.second.derivativeComponentCore hK a.val
        ℓ f h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v,
      ‖F u v‖ ≤ C * (‖M (u.plainComponent a)‖ +
        fixedLowerCollisionNorm (velocityOrder a.val) u) *
        ‖M v‖ := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_mixedDerivativePairing_le_gaussianComponents ℓ a
  obtain ⟨B, hB, hInputs⟩ := exists_fixedGaussianComponentBounds hK (ℓ := ℓ) a M hM
  obtain ⟨R, hR, hTest⟩ := exists_gaussianPhaseNorm_le_bracket (γ / 2) τ₂ (by norm_num)
  refine ⟨(C * B * R).toReal, ENNReal.toReal_nonneg, fun u v => ?_⟩
  let L := fixedDissipationCore hK n ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  let U := W K n ℓ
  let G : U × P K → ℝ := fun q => ‖F q.1 q.2‖
  let s₀ (v : P K) := ‖M v‖
  let J : U × P K → ℝ := fun q => (C * B * R).toReal *
    (s₀ (q.1.plainComponent a) + fixedLowerCollisionNorm (velocityOrder a.val) q.1) * s₀ q.2
  let L' (q : S × S) : U × P K := (L q.1, L₀ q.2)
  have hL' : DenseRange L' := (denseRange_fixedDissipationCore hK n ℓ).prodMap
    (denseRange_plainCollisionCore hK)
  have hs : Continuous s₀ := M.continuous.norm
  let Cₐ : U →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  have hJ : Continuous J :=
    (continuous_const.mul ((hs.comp (Cₐ.continuous.comp continuous_fst)).add
      ((continuous_fixedLowerCollisionNorm _).comp continuous_fst))).mul
      (hs.comp continuous_snd)
  have hG : Continuous G := ((F.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  refine hL'.induction_on (p := fun q => G q ≤ J q) (u, v) (isClosed_le hG hJ)
    fun ⟨f, z⟩ => ?_
  have he := hBound f.property.1 z.property.1 f.property.2 z.property.2
  have hZ := hTest (z : Phase → ℝ)
  rw [← enorm_plainWeightedL2 hM _ (hK.smoothGraphLinear_spec 0 0 0 z).1] at hZ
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
  have hs₀ (v : P K) : ‖s₀ v‖ = s₀ v := Real.norm_of_nonneg (norm_nonneg _)
  simp only [toReal_enorm, hs₀] at ht
  change ‖F (L f) (L₀ z)‖ ≤ J (L' (f, z))
  rw [hF]
  simp only [FixedCollisionInput.derivativeComponentCore_apply, norm_neg, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  exact ht
end KineticTheory.Boltzmann.AMUXY.AA
