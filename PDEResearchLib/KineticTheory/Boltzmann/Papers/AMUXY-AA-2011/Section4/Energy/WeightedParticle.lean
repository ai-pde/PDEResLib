import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.HardCollisionNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ParticlePrincipal
/-! # The principal particle form and the lower velocity orders in (4.8) -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff FixedCollisionInput
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "D" => phaseCollisionNorm
local notation "G" => fixedDissipationCore
/-- The total collision norm of derivatives of strictly lower velocity order. -/
def fixedLowerCollisionNorm {K : CollisionKernel 3} {n : ℕ} {ℓ : ℝ}
    (k : ℕ) (u : W K n ℓ) : ℝ :=
  ∑ a : Ix (I n n), if velocityOrder a.val < k then D (u.plainComponent a) else 0
/-- The sum of collision norms over strictly lower velocity orders is continuous. -/
theorem continuous_fixedLowerCollisionNorm {K : CollisionKernel 3} {n : ℕ} {ℓ : ℝ} (k : ℕ) :
    Continuous (fixedLowerCollisionNorm (K := K) (n := n) (ℓ := ℓ) k) := by
  unfold fixedLowerCollisionNorm
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_phaseCollisionNorm.comp (PhaseDissipationSpace.plainComponentCLM a).continuous
  · exact continuous_const
/-- The plain coordinate of a fixed-weight smooth field is its weighted classical derivative. -/
theorem fixedCore_plainComponent {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (ℓ : ℝ) (a : Ix (I n n)) (f : X) :
    (G hK n ℓ f).plainComponent a =
      hK.smoothGraphLinear 0 0 0 (smoothCollisionCoreWeight ℓ
        (smoothCollisionCoreDerivative a.val f)) := by
  let u := G hK n ℓ f
  let g := smoothCollisionCoreWeight ℓ (smoothCollisionCoreDerivative a.val f)
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  change (u.plainComponent a).toEnergy.representative =ᵐ[volume] _
  rw [← plainCollisionGraph_component_eq (u.plainComponent a) plainZeroIndex]
  change ⇑(u.toEnergy.components a) =ᵐ[volume] _
  rw [show u.toEnergy = smoothEnergyLinear (I n n) (fun _ => ℓ) f from
    hK.smoothDissipationLinear_toEnergy _ _ _]
  exact ((smoothEnergyLinear_spec (I n n) (fun _ => ℓ) f).2 a).trans
    (hK.smoothGraphLinear_spec 0 0 0 g).1.symm
/-- On the fixed-weight graph, the differentiated particle form controls the collision norm
of its component, with the lower velocity weight and lower derivative errors from the paper. -/
theorem exists_hardParticleComponent_coercive {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n))
    (M : P K →L[ℝ] PhaseL2 3 3)
    (hM : ∀ u, ⇑(M u) =ᵐ[volume] phaseBracketMul (γ / 2) u.toEnergy.representative)
    (B : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ f h : X, B (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      first.derivativeComponentCore hK a.val ℓ f h) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ u : W K n ℓ,
      let z := u.plainComponent a
      (1 / 10 : ℝ) * D z ^ 2 ≤
        B u z + C * ‖M z‖ ^ 2 + R * fixedLowerCollisionNorm (velocityOrder a.val) u * D z := by
  obtain ⟨C, hC, hPrincipal⟩ := hK.exists_phaseParticlePrincipal_coercive ℓ
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  let t : Term := ⟨0, [], []⟩
  let q := lowerTerms w t
  have hLen : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  have hIndex (b : Term) (hb : b ∈ q) : ∃ i : Ix (I n n),
      i.val = b.field ∧ velocityOrder i.val < velocityOrder a.val := by
    have he := lowerTerms_order_lt w t hb
    simp only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, hw,
      show velocityOrder (0 : PhaseMultiIndex 3 3) = 0 by simp [velocityOrder]] at he
    exact ⟨⟨b.field, he.1.le.trans (hLen ▸ a.property.1), he.2.le.trans a.property.2⟩, rfl, he.2⟩
  obtain ⟨R, hR, hLower⟩ := exists_lowerParticleFixedSum_le hK hℓ a q hIndex
  refine ⟨C, R, hC, hR, fun u => ?_⟩
  let L := G hK n ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  let E : W K n ℓ →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  let d (u : W K n ℓ) := D (E u)
  let l (u : W K n ℓ) := fixedLowerCollisionNorm (velocityOrder a.val) u
  let F (u : W K n ℓ) := (1 / 10 : ℝ) * d u ^ 2
  let H (u : W K n ℓ) := B u (E u) + C * ‖M (E u)‖ ^ 2 + R * l u * d u
  have hd : Continuous d := continuous_phaseCollisionNorm.comp E.continuous
  have hl : Continuous l := continuous_fixedLowerCollisionNorm _
  have hF : Continuous F := (hd.pow 2).const_mul _
  have hH : Continuous H := ((B.continuous.clm_apply E.continuous).add
    (((M.continuous.comp E.continuous).norm.pow 2).const_mul C)).add
    ((hl.const_mul R).mul hd)
  change F u ≤ H u
  refine (denseRange_fixedDissipationCore hK n ℓ).induction_on
    (p := fun u => F u ≤ H u) u (isClosed_le hF hH) fun f => ?_
  let f' := smoothCollisionCoreDerivative a.val f
  let z := smoothCollisionCoreWeight ℓ f'
  have hZ : E (L f) = L₀ z := fixedCore_plainComponent hK ℓ a f
  have hZrep := (hK.smoothGraphLinear_spec 0 0 0 z).1
  have h₁ := hPrincipal f'.property.1 f'.property.2
  have h₂ := hLower f f
  have hDz : D (L₀ z) ^ 2 = (sliceDissipation K (phaseBracketMul ℓ f')).toReal :=
    plainCollisionNorm_sq_of_representative _ z.property.1.continuous.measurable hZrep
  have hNorm : ‖M (L₀ z)‖ ^ 2 = (phaseVelocityEnergy γ (phaseBracketMul ℓ f')).toReal := by
    change ‖M (L₀ z)‖ ^ 2 = (phaseVelocityEnergy γ (z : Phase → ℝ)).toReal
    rw [phaseVelocityEnergy_eq_eLpNorm_sq γ z.property.1.continuous.measurable,
      ENNReal.toReal_pow, Lp.norm_def]
    exact congrArg (fun x : ℝ≥0∞ => x.toReal ^ 2)
      (eLpNorm_congr_ae ((hM (L₀ z)).trans (EventuallyEq.rfl.mul hZrep)))
  have hCore : B (L f) (L₀ z) = first.energyComponentCore hK a.val ℓ f f := by
    rw [hB, derivativeComponentCore_apply, energyComponentCore_apply]
    change -(_ * first.pairing K [] [] f (smoothPhaseDerivatives
      (phaseBracketMul ℓ (phaseBracketMul ℓ f')) a.val)) = _
    rw [phaseBracketMul_twice ℓ]
    rfl
  rw [particleFixedComponent_eq_leibniz hK a.val ℓ w hw] at hCore
  have hDz' : D (L₀ z) = ‖(L f).coordinates.snd a‖ := by
    rw [← hZ]
    exact phaseCollisionNorm_plainComponent (L f) a
  have hLower' := (le_abs_self _).trans h₂
  change (1 / 10 : ℝ) * D (E (L f)) ^ 2 ≤
    B (L f) (E (L f)) + C * ‖M (E (L f))‖ ^ 2 + R * l (L f) * D (E (L f))
  rw [hZ, hNorm, hDz, hCore, show l (L f) = ∑ b : Ix (I n n),
      if velocityOrder b.val < velocityOrder a.val then ‖(L f).coordinates.snd b‖ else 0 from
        by simp only [l, fixedLowerCollisionNorm, phaseCollisionNorm_plainComponent], hDz']
  rw [show (f' : Phase → ℝ) = smoothPhaseDerivatives f a.val by rfl] at h₁ ⊢
  dsimp only [L, q, t] at hLower' ⊢
  linarith only [h₁, hLower']
end KineticTheory.Boltzmann.AMUXY.AA
