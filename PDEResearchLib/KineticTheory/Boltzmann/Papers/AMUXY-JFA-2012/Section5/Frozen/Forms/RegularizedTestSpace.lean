import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.SmoothEnergyCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.WeightedLowerDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.EnergyRestriction

/-! # The velocity-regularized transport test space for Section 5

The local solutions of Section 5 of [AMUXY12] are constructed for a linear equation with frozen
coefficients. In the Hilbert-space (Lions-type) framework used here, the weak formulation is
tested with functions from a space `V` that embeds continuously and densely into the energy space
`H` and into the energy-dissipation space `W`. This file takes for `V` the transport domain with one
extra velocity order, and proves the two embeddings. The embedding into `W` uses the estimate of
the dissipation `∫ |||⟨v⟩^{p(a)} ∂^a f(x, ·)|||² dx` by one more velocity derivative (soft range)
with the weight step `p(a) + (s + γ/2) ≤ p(a + e_{v_i}) + 1`.

## Main definitions

* `AMUXY.JFA.RegularizedTestSpace N M p`: `TransportSpace N (M + 1) p`.
* `AMUXY.JFA.regularizedToTransport`, `AMUXY.JFA.regularizedToEnergy`: the restriction maps.

## Main results

* `AMUXY.JFA.denseRange_regularizedToEnergy`: density in the energy space for antitone `p`.
* `IsPowerLawNonCutoff.exists_regularizedToDissipation_of_shift`,
  `IsPowerLawNonCutoff.exists_regularizedToDissipation`: the continuous embedding into the
  energy-dissipation space, compatible with the embedding into the energy space.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)

/-- During viscous approximation, the transport domain gains one
velocity order. The physical energy and solution spaces have the paper's orders. Concretely the
test space is `TransportSpace N (M + 1) p`. -/
abbrev AMUXY.JFA.RegularizedTestSpace (N M : ℕ) (p : A → ℝ) :=
  TransportSpace N (M + 1) p

/-- The derivative families are monotone in both orders. -/
private theorem AMUXY.JFA.derivativeOrders_subset {N M N' M' : ℕ} (hN : N ≤ N') (hM : M ≤ M') :
    (derivativeOrders N M).indices ⊆ (derivativeOrders N' M').indices :=
  fun _ ha => ⟨ha.1.trans hN, ha.2.trans hM⟩

/-- Forget the additional velocity order to evaluate transport. -/
def AMUXY.JFA.regularizedToTransport (N M : ℕ) (p : A → ℝ) :
    RegularizedTestSpace N M p →L[ℝ] TransportSpace N M p :=
  energyRestriction (derivativeOrders_subset le_rfl (Nat.le_succ _)) (fun _ _ => le_rfl)

/-- Inclusion of the regularized test space in the physical energy space. -/
def AMUXY.JFA.regularizedToEnergy (N M : ℕ) (p : A → ℝ) :
    RegularizedTestSpace N M p →L[ℝ] H N M p :=
  energyRestriction (derivativeOrders_subset (Nat.le_succ _) (Nat.le_succ _))
    (fun _ _ => le_add_of_nonneg_right zero_le_one)

/-- The inclusion into the energy space keeps the physical representative. -/
theorem AMUXY.JFA.regularizedToEnergy_representative {N M : ℕ} {p : A → ℝ}
    (u : RegularizedTestSpace N M p) :
    (regularizedToEnergy N M p u).representative =ᵐ[volume] u.representative :=
  energyRestriction_representative _ _ u

/-- The inclusion into the energy space is injective. -/
theorem AMUXY.JFA.regularizedToEnergy_injective (N M : ℕ) (p : A → ℝ) :
    Function.Injective (regularizedToEnergy N M p) :=
  energyRestriction_injective _ _

/-- The viscous test space is dense in the physical energy space: it contains the smooth
compactly supported core, which is dense for antitone weights. -/
theorem AMUXY.JFA.denseRange_regularizedToEnergy (N M : ℕ) {p : A → ℝ} (hp : Antitone p) :
    DenseRange (regularizedToEnergy N M p) := by
  apply (denseRange_smoothEnergyLinear (derivativeOrders N M) hp).mono
  rintro _ ⟨f, rfl⟩
  let u := smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1) f
  refine ⟨u, PhaseSobolevSpace.ext_ae ?_⟩
  exact ((regularizedToEnergy_representative u).trans (smoothEnergyLinear_spec _ _ _).1).trans
    (smoothEnergyLinear_spec _ _ _).1.symm

/-- A core component at a lower weight `r ≤ p(a)` is bounded by the energy norm of the lift. -/
private theorem AMUXY.JFA.eLpNorm_lowerCoreComponent_le {I : PhaseDerivativeSet 3 3}
    {p : A → ℝ} (a : Ix I) {r : ℝ} (hr : r ≤ p a.val) (f : smoothCollisionCore) :
    eLpNorm (phaseBracketMul r (smoothPhaseDerivatives f a.val)) 2 volume ≤
      ‖smoothEnergyLinear I p f‖ₑ := by
  let u := smoothEnergyLinear I p f
  calc
    _ ≤ eLpNorm (phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val)) 2 volume := by
      apply eLpNorm_mono_ae
      refine ae_of_all _ fun z => ?_
      simp only [phaseBracketMul, norm_mul, Real.norm_of_nonneg (bracket_rpow_pos z.2 _).le]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hr) (norm_nonneg _)
    _ = ‖u.components a‖ₑ := by
      rw [Lp.enorm_def, eLpNorm_congr_ae ((smoothEnergyLinear_spec I p f).2 a)]
    _ ≤ ‖u‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.components a)

/-- The dissipation of one weighted core component is bounded by the regularized energy (one more
total and velocity order, weights raised by one), using the velocity `H¹` bound of the
non-isotropic norm and the weight step condition. -/
private theorem AMUXY.JFA.exists_regularized_slice_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1)
    (a : Ix (derivativeOrders N M)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : smoothCollisionCore,
      sliceDissipation K (phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val)) ≤
        C * ‖smoothEnergyLinear (derivativeOrders (N + 1) (M + 1))
          (fun j => p j + 1) f‖ₑ ^ 2 := by
  obtain ⟨C, hC, hC'⟩ := hK.exists_sliceDissipation_le_weightedPhaseH1
  let q := p a.val + (s + γ / 2)
  let B := 1 + ENNReal.ofReal |q|
  refine ⟨C * (1 + 3 * B ^ 2), by unfold B; finiteness, fun f => ?_⟩
  let u := smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun j => p j + 1) f
  let a₀ : Ix (derivativeOrders (N + 1) (M + 1)) :=
    ⟨a.val, derivativeOrders_subset (Nat.le_succ _) (Nat.le_succ _) a.property⟩
  let a₁ (j : Fin 3) : Ix (derivativeOrders (N + 1) (M + 1)) :=
    ⟨a.val + Pi.single (Sum.inr j) 1, by
      constructor
      · simp only [phaseOrder_add, Finset.sum_pi_single', Finset.mem_univ, if_true]
        exact Nat.succ_le_succ a.property.1
      · simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]
        have he : (∑ i : Fin 3, (Pi.single (Sum.inr j) 1 : A) (Sum.inr i)) = 1 := by
          simp [Pi.single_apply]
        rw [he]
        exact Nat.succ_le_succ a.property.2⟩
  let F := smoothPhaseDerivatives f a.val
  let G := phaseBracketMul q F
  have hG : phaseBracketMul (s + γ / 2) (phaseBracketMul (p a.val) F) = G := by
    funext z
    simp only [G, q, phaseBracketMul, ← mul_assoc, ← Real.rpow_add (bracket_pos z.2)]
    rw [add_comm (s + γ / 2)]
  have hF := contDiff_smoothPhaseDerivatives f.property.1 a.val
  have hFc := hasCompactSupport_smoothPhaseDerivatives f.property.2 a.val
  have h₀ : eLpNorm G 2 volume ≤ ‖u‖ₑ :=
    eLpNorm_lowerCoreComponent_le (p := fun j => p j + 1) a₀
      (by dsimp only [a₀, q]; linarith [show γ + 2 * s ≤ 0 from hsoft]) f
  have h₁ (j : Fin 3) : eLpNorm (phaseDirectionalDerivative (0, b j) G) 2 volume ≤
      B * ‖u‖ₑ := by
    have hStep := phaseDirectionalDerivative_coordinate_eq f.property.1 a.val (Sum.inr j)
    rw [show (phaseDirection (Sum.inr j) : Phase) = (0, b j) by
      simp [phaseDirection, EuclideanSpace.basisFun_apply]] at hStep
    have hD := eLpNorm_phaseDirectionalDerivative_weight_le hF q (b j) (by simp)
    rw [hStep] at hD
    have hNorm := eLpNorm_lowerCoreComponent_le (p := fun i => p i + 1) (a₁ j) (hp a.val j) f
    exact hD.trans ((add_le_add hNorm (mul_le_mul' le_rfl h₀)).trans_eq
      (by simp only [B, add_mul, one_mul]; rfl))
  have hs := hC' (contDiff_phaseBracketMul (p a.val) hF) (hasCompactSupport_phaseBracketMul _ hFc)
  rw [hG] at hs
  refine hs.trans
    ((mul_le_mul' le_rfl (add_le_add (pow_le_pow_left' h₀ 2)
      (Finset.sum_le_sum fun j _ => pow_le_pow_left' (h₁ j) 2))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  simp only [Nat.cast_ofNat, add_mul, one_mul, mul_assoc, u]

/-- Summing `exists_regularized_slice_le` over the family: the dissipation of the core lift is
bounded by `C` times the squared regularized energy. -/
private theorem AMUXY.JFA.exists_regularizedCoreDissipation_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1) :
    ∃ C : ℝ, ∀ f : smoothCollisionCore,
      (phaseDissipation K (smoothEnergyLinear (derivativeOrders N M) p f)).toReal ≤
        C * ‖smoothEnergyLinear (derivativeOrders (N + 1) (M + 1))
          (fun i => p i + 1) f‖ ^ 2 := by
  choose C hC hBound using fun a : Ix (derivativeOrders N M) =>
    exists_regularized_slice_le hK hsoft hp a
  have hSum : (∑ a, C a) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => hC a
  refine ⟨(∑ a, C a).toReal, fun f => ?_⟩
  let u := smoothEnergyLinear (derivativeOrders N M) p f
  let v := smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun i => p i + 1) f
  have hEq (a : Ix (derivativeOrders N M)) :
      sliceDissipation K (u.components a) =
        sliceDissipation K (phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val)) := by
    let F := phaseBracketMul (p a.val) (smoothPhaseDerivatives f a.val)
    have hF := contDiff_phaseBracketMul (p a.val)
      (contDiff_smoothPhaseDerivatives f.property.1 a.val)
    rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
      sliceDissipation_eq_eLpNorm_sq K hF.continuous.measurable,
      eLpNorm_congr_ae (phaseCollisionVector_congr_ae K ((smoothEnergyLinear_spec _ _ _).2 a))]
  have hBound' : phaseDissipation K u ≤ (∑ a, C a) * ‖v‖ₑ ^ 2 := by
    rw [phaseDissipation, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => (le_of_eq (hEq a)).trans (hBound a f)
  have hfin : (∑ a, C a) * ‖v‖ₑ ^ 2 ≠ ⊤ := by finiteness
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] using
    ENNReal.toReal_mono hfin hBound'

/-- The velocity-regularized test inclusion keeps the gain in the soft
collision norm. Its two inclusions agree in the energy space. The weight step condition allows a
loss of `s + γ/2 ≤ 0` per velocity derivative. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_regularizedToDissipation_of_shift
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (hstep : ∀ a i, p a + (s + γ / 2) ≤ p (a + Pi.single (Sum.inr i) 1) + 1) :
    ∃ j : RegularizedTestSpace N M p →L[ℝ] W K N M p,
      PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N M p := by
  let L := smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1)
  let G := hK.smoothDissipationLinear (derivativeOrders N M) p
  let R := regularizedToEnergy N M p
  have hL : DenseRange L := denseRange_smoothEnergyLinear _ (fun _ _ ha => by
    linarith [hp ha])
  have he (f : smoothCollisionCore) : (G f).toEnergy = R (L f) := by
    rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
    apply PhaseSobolevSpace.ext_ae
    exact (smoothEnergyLinear_spec _ _ _).1.trans
      (((regularizedToEnergy_representative (L f)).trans (smoothEnergyLinear_spec _ _ _).1).symm)
  obtain ⟨C, hC⟩ := exists_regularizedCoreDissipation_le hK hsoft hstep
  have hBound (f : smoothCollisionCore) : ‖G f‖ ≤ Real.sqrt (‖R‖ ^ 2 + max C 0) * ‖L f‖ := by
    have h₁ : ‖(G f).toEnergy‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖L f‖ ^ 2 := by
      rw [he, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    have h₂ : (phaseDissipation K (G f).toEnergy).toReal ≤ max C 0 * ‖L f‖ ^ 2 := by
      rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
      exact (hC f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have h := (G f).norm_sq
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [h, mul_pow, Real.sq_sqrt (by positivity), add_mul]
    exact add_le_add h₁ h₂
  let j := G.extendOfNorm L
  have hj (f : smoothCollisionCore) : j (L f) = G f :=
    LinearMap.extendOfNorm_eq hL ⟨_, hBound⟩ f
  refine ⟨j, ContinuousLinearMap.ext fun v => congrFun (hL.equalizer
    (PhaseDissipationSpace.toEnergy ∘L j).continuous R.continuous (funext fun f => ?_)) v⟩
  change (j (L f)).toEnergy = R (L f)
  rw [hj, he]

/-- The velocity-regularized test domain embeds into the energy-dissipation
space. Its two inclusions agree in the energy space. This is the case of the shift version with the
step condition `p(a) ≤ p(a + e_{v_i}) + 1`, which implies the shifted one in the soft range. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_regularizedToDissipation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N M : ℕ} {p : A → ℝ}
    (hp : Antitone p) (hstep : ∀ a i, p a ≤ p (a + Pi.single (Sum.inr i) 1) + 1) :
    ∃ j : RegularizedTestSpace N M p →L[ℝ] W K N M p,
      PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N M p :=
  hK.exists_regularizedToDissipation_of_shift hsoft hp fun a i => by
    linarith [hstep a i, show γ + 2 * s ≤ 0 from hsoft]

end KineticTheory.Boltzmann
