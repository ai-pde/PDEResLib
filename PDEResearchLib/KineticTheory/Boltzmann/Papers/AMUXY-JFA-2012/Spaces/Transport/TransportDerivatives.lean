import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy

/-! # Weak derivatives of spatial transport in the whole space -/

open MeasureTheory PDEResLib
open scoped ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3
/-- Local notation for `fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)`. -/
local notation "X" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
/-- Local notation for `fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)`. -/
local notation "B" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)

/-- Increasing total order by one admits one more spatial derivative. -/
theorem add_spatial_mem_derivativeOrders {N M : ℕ} {a : A}
    (ha : a ∈ (derivativeOrders N M).indices) (i : Fin 3) :
    a + X i ∈ (derivativeOrders (N + 1) M).indices := by
  classical
  change _ ≤ N ∧ _ ≤ M at ha
  change _ ≤ N + 1 ∧ _ ≤ M
  refine ⟨?_, ?_⟩
  · simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using
      Nat.add_le_add_right ha.1 1
  · simpa [velocityOrder, Pi.add_apply, Pi.single_apply] using ha.2

/-- If `a (.inr i) ≠ 0`, then `a - B i + B i` equals `a`. -/
private theorem sub_velocity_add_cancel {a : A} {i : Fin 3} (hi : a (.inr i) ≠ 0) :
    a - B i + B i = a := by
  funext j
  by_cases h : Sum.inr i = j
  · subst j
    simp [Pi.add_apply, Pi.sub_apply, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  · simp [Pi.add_apply, Pi.sub_apply, Pi.single_apply, h]

/-- The transport commutator exchanges one velocity derivative for one spatial derivative. -/
theorem transport_commutator_mem_derivativeOrders {N M : ℕ} {a : A}
    (ha : a ∈ (derivativeOrders N M).indices) {i : Fin 3} (hi : a (.inr i) ≠ 0) :
    a - B i + X i ∈ (derivativeOrders N M).indices := by
  classical
  have h := sub_velocity_add_cancel hi
  have h₁ : (∑ j, (a - B i + X i) j) = ∑ j, a j := by
    conv_rhs => rw [← h]
    simp [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
  have h₂ : velocityOrder (a - B i + X i) ≤ velocityOrder a := by
    simp only [velocityOrder, Pi.add_apply, Pi.single_apply, Sum.inl_ne_inr, if_false, add_zero]
    exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
  exact ⟨h₁ ▸ ha.1, h₂.trans ha.2⟩

/-- The derivative of the coordinate velocity coefficient in a phase direction. -/
theorem fderiv_velocityCoordinate (i : Fin 3) (j : Fin 3 ⊕ Fin 3) (z : Phase) :
    fderiv ℝ (fun y : Phase => y.2 i) z (phaseDirection j) =
      if j = Sum.inr i then 1 else 0 := by
  let L : Phase →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  change fderiv ℝ L z (phaseDirection j) = _
  rw [L.fderiv]
  rcases j with j | j
  · simp [L, phaseDirection]
  · simp [L, phaseDirection, PiLp.single_apply, Pi.single_apply, eq_comm]

/-- The spatial transport differential and its mixed derivative commutators. -/
def transportDerivatives (D : A → Phase → ℝ) (a : A) (z : Phase) : ℝ :=
  ∑ i : Fin 3, (z.2 i * D (a + X i) z + (a (.inr i) : ℝ) * D (a - B i + X i) z)

/-- Transport differentiates the order-zero field once in position. -/
theorem transportDerivatives_zero (D : A → Phase → ℝ) (z : Phase) :
    transportDerivatives D 0 z = ∑ i : Fin 3, z.2 i * D (X i) z := by
  simp [transportDerivatives]

/-- If `j ≠ Sum.inr i`, then `a + Pi.single j 1 - B i` equals `a - B i + Pi.single j 1`. -/
private theorem sub_velocity_add_single_comm (a : A) (i : Fin 3) (j : Fin 3 ⊕ Fin 3)
    (h : j ≠ Sum.inr i) :
    a + Pi.single j 1 - B i = a - B i + Pi.single j 1 := by
  funext k
  by_cases hk : j = k
  · have hk' : Sum.inr i ≠ k := fun he => h (hk.trans he.symm)
    simp [Pi.sub_apply, Pi.add_apply, Pi.single_apply, hk, hk']
  · simp [Pi.sub_apply, Pi.add_apply, Pi.single_apply, hk]

/-- Weak mixed derivatives of transport require one extra spatial derivative.
The velocity commutator stays inside the original derivative family. -/
theorem hasPhaseWeakDerivatives_transport {N M : ℕ} {D : A → Phase → ℝ}
    (hD : HasPhaseWeakDerivatives (derivativeOrders (N + 1) M) D) :
    HasPhaseWeakDerivatives (derivativeOrders N M) (transportDerivatives D) := by
  classical
  intro a j ha
  let e : A := Pi.single j 1
  apply hasWeakLineDeriv_finset_sum Finset.univ
  intro i _
  have hx : a + X i + e ∈ (derivativeOrders (N + 1) M).indices :=
    (add_right_comm a e (X i)) ▸ add_spatial_mem_derivativeOrders ha i
  let L : Phase →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have smoothV : ContDiff ℝ ∞ (fun z : Phase => z.2 i) := L.contDiff
  have hmain := (hD (a + X i) j hx).contDiff_smul smoothV
  have hw : ∀ {b : A}, b ∈ (derivativeOrders N M).indices →
      b ∈ (derivativeOrders (N + 1) M).indices :=
    fun hb => ⟨hb.1.trans (Nat.le_succ _), hb.2⟩
  have ha₀ : a ∈ (derivativeOrders N M).indices :=
    (derivativeOrders N M).downward_closed (fun _ => Nat.le_add_right _ _) ha
  by_cases hj : j = Sum.inr i
  · subst j
    have he : e = B i := rfl
    have hs : (a + B i) (.inr i) = a (.inr i) + 1 := by simp [Pi.add_apply]
    have ht : a + B i - B i = a := by
      funext k
      simp [Pi.add_apply, Pi.sub_apply]
    by_cases hb : a (.inr i) = 0
    · simpa only [hb, hs, Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero,
        ht, fderiv_velocityCoordinate, if_true, smul_eq_mul, one_mul, add_right_comm] using hmain
    · have hstep : a - B i + X i + e = a + X i := by
        rw [he, add_right_comm, sub_velocity_add_cancel hb]
      have hcomm := (hD (a - B i + X i) (Sum.inr i)
        (hstep.symm ▸ add_spatial_mem_derivativeOrders ha₀ i)).const_smul (a (.inr i) : ℝ)
      rw [hstep] at hcomm
      convert hmain.add hcomm using 1
      · rfl
      · funext z
        simp only [hs, ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          fderiv_velocityCoordinate, if_true, one_mul, Nat.cast_add, Nat.cast_one, add_right_comm]
        ring
  · have hs : (a + Pi.single j 1 : A) (.inr i) = a (.inr i) := by
      simp [Pi.add_apply, hj]
    by_cases hb : a (.inr i) = 0
    · simpa only [hs, hb, Nat.cast_zero, zero_mul, add_zero, fderiv_velocityCoordinate,
        if_neg hj, smul_eq_mul, add_right_comm] using hmain
    · have hstep : a - B i + X i + e = (a + e) - B i + X i := by
        rw [sub_velocity_add_single_comm a i j hj, add_right_comm]
      have ht := hw (transport_commutator_mem_derivativeOrders ha (by rwa [hs]))
      have hcomm := (hD (a - B i + X i) j (hstep.symm ▸ ht)).const_smul (a (.inr i) : ℝ)
      rw [hstep] at hcomm
      convert hmain.add hcomm using 1
      · rfl
      · funext z
        simp only [hs, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fderiv_velocityCoordinate,
          if_neg hj, zero_mul, add_zero, add_right_comm]

end KineticTheory.Boltzmann.AMUXY.JFA
