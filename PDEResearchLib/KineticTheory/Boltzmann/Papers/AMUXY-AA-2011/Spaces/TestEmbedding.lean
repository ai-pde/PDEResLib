import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
/-! # Continuous embedding of the fixed-weight test domain into the collision graph -/
open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
/-- Bound a smooth weighted coordinate by the stronger full test norm. -/
private theorem eLpNorm_lowerCoreComponent_le {I : PhaseDerivativeSet 3 3}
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
/-- Proposition 2.2 bounds one collision component by the fixed test norm. -/
private theorem exists_fixedTest_slice_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (N : ℕ) (ℓ : ℝ)
    (a : Ix (derivativeOrders N N)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : smoothCollisionCore,
      sliceDissipation K (phaseBracketMul (ℓ) (smoothPhaseDerivatives f a.val)) ≤
        C * ‖smoothEnergyLinear (derivativeOrders (N + 1) (N + 1))
          (fun _ => ℓ + fixedTestShift s γ) f‖ₑ ^ 2 := by
  obtain ⟨C, hC, hC'⟩ := hK.exists_sliceDissipation_le_weightedPhaseH1
  let q := ℓ + (s + γ / 2)
  let B := 1 + ENNReal.ofReal |q|
  refine ⟨C * (1 + 3 * B ^ 2), by unfold B; finiteness, fun f => ?_⟩
  let u := smoothEnergyLinear (derivativeOrders (N + 1) (N + 1)) (fun _ => ℓ + fixedTestShift s γ) f
  let a₀ : Ix (derivativeOrders (N + 1) (N + 1)) :=
    ⟨a.val, ⟨a.property.1.trans (Nat.le_succ _), a.property.2.trans (Nat.le_succ _)⟩⟩
  let a₁ (j : Fin 3) : Ix (derivativeOrders (N + 1) (N + 1)) :=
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
  have hG : phaseBracketMul (s + γ / 2) (phaseBracketMul (ℓ) F) = G := by
    funext z
    simp only [G, q, phaseBracketMul, ← mul_assoc, ← Real.rpow_add (bracket_pos z.2)]
    rw [add_comm (s + γ / 2)]
  have hF := contDiff_smoothPhaseDerivatives f.property.1 a.val
  have hFc := hasCompactSupport_smoothPhaseDerivatives f.property.2 a.val
  have h₀ : eLpNorm G 2 volume ≤ ‖u‖ₑ :=
    eLpNorm_lowerCoreComponent_le (p := fun _ => ℓ + fixedTestShift s γ) a₀
      (add_le_add_right (le_max_right _ _) ℓ) f
  have h₁ (j : Fin 3) : eLpNorm (phaseDirectionalDerivative (0, b j) G) 2 volume ≤
      B * ‖u‖ₑ := by
    have hStep := phaseDirectionalDerivative_coordinate_eq f.property.1 a.val (Sum.inr j)
    rw [show (phaseDirection (Sum.inr j) : Phase) = (0, b j) by
      simp [phaseDirection, EuclideanSpace.basisFun_apply]] at hStep
    have hD := eLpNorm_phaseDirectionalDerivative_weight_le hF q (b j) (by simp)
    rw [hStep] at hD
    have hNorm := eLpNorm_lowerCoreComponent_le (p := fun _ => ℓ + fixedTestShift s γ) (a₁ j)
      (add_le_add_right (le_max_right _ _) ℓ) f
    exact hD.trans ((add_le_add hNorm (mul_le_mul' le_rfl h₀)).trans_eq
      (by simp only [B, add_mul, one_mul]; rfl))
  have hs := hC' (contDiff_phaseBracketMul (ℓ) hF) (hasCompactSupport_phaseBracketMul _ hFc)
  rw [hG] at hs
  refine hs.trans
    ((mul_le_mul' le_rfl (add_le_add (pow_le_pow_left' h₀ 2)
      (Finset.sum_le_sum fun j _ => pow_le_pow_left' (h₁ j) 2))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  simp only [Nat.cast_ofNat, add_mul, one_mul, mul_assoc, u]
/-- Sum the collision-component estimate over the fixed derivative family. -/
private theorem exists_fixedTestCoreDissipation_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (N : ℕ) (ℓ : ℝ) :
    ∃ C : ℝ, ∀ f : smoothCollisionCore,
      (phaseDissipation K (smoothEnergyLinear (derivativeOrders N N) (fun _ => ℓ) f)).toReal ≤
        C * ‖smoothEnergyLinear (derivativeOrders (N + 1) (N + 1))
          (fun _ => ℓ + fixedTestShift s γ) f‖ ^ 2 := by
  choose C hC hBound using fun a : Ix (derivativeOrders N N) =>
    exists_fixedTest_slice_le hK N ℓ a
  have hSum : (∑ a, C a) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => hC a
  refine ⟨(∑ a, C a).toReal, fun f => ?_⟩
  let u := smoothEnergyLinear (derivativeOrders N N) (fun _ => ℓ) f
  let v := smoothEnergyLinear (derivativeOrders (N + 1) (N + 1)) (fun _ => ℓ + fixedTestShift s γ) f
  have hEq (a : Ix (derivativeOrders N N)) :
      sliceDissipation K (u.components a) =
        sliceDissipation K (phaseBracketMul (ℓ) (smoothPhaseDerivatives f a.val)) := by
    let F := phaseBracketMul (ℓ) (smoothPhaseDerivatives f a.val)
    have hF := contDiff_phaseBracketMul (ℓ)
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
/-- The auxiliary test space embeds continuously into the fixed-weight
collision graph, with the same representative in the pivot space. -/
theorem exists_fixedTestToDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (N : ℕ) (ℓ : ℝ) :
    ∃ j : FixedTest N ℓ s γ →L[ℝ] FixedDissipation K N ℓ,
      PhaseDissipationSpace.toEnergy ∘L j = fixedTestToEnergy N ℓ s γ := by
  let L := smoothEnergyLinear (derivativeOrders (N + 1) (N + 1)) (fun _ => ℓ + fixedTestShift s γ)
  let G := hK.smoothDissipationLinear (derivativeOrders N N) (fun _ => ℓ)
  let R := fixedTestToEnergy N ℓ s γ
  have hL : DenseRange L := denseRange_smoothEnergyLinear _ antitone_const
  have he (f : smoothCollisionCore) : (G f).toEnergy = R (L f) := by
    rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
    apply PhaseSobolevSpace.ext_ae
    exact (smoothEnergyLinear_spec _ _ _).1.trans
      (((fixedTestToEnergy_representative N ℓ s γ (L f)).trans
        (smoothEnergyLinear_spec _ _ _).1).symm)
  obtain ⟨C, hC⟩ := exists_fixedTestCoreDissipation_le hK N ℓ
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
end KineticTheory.Boltzmann.AMUXY.AA
