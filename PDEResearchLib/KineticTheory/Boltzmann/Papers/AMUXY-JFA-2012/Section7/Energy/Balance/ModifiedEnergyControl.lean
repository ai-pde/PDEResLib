import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.SelectedComponentIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.SummedWeightedWork
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedEnergyComparison

/-! # The modified small-data energy inequality of (6.16)

This file proves the integrated form of Proposition 6.7 (p. 1006). A small modified weighted local
solution satisfies `E(u(t)) ≤ E(u₀)` for a combined energy `E` equivalent to `‖·‖²_{H̃^N_ℓ}`. This
is what the restart argument of `ModifiedRestart.lean` needs.

## Main result

* `IsPowerLawNonCutoff.exists_integrated_modifiedEnergy`.

## Proof outline

The energy is `E(v) = b E₀(R₀ v) + ∑_a ηₐ ‖selected component a of v‖²`. Here `E₀` is the unweighted
spatial energy of Section 6.1 (`SpatialEnergy.lean`), and `R₀` restricts to the spatial components.
The selected component is the full component at the top pure spatial order and the microscopic
component otherwise (`WeightedEnergyComponents.lean`). This is the paper's
`ℰ_{N,ℓ} = C₁ E_N + C₂ [g₂]²_N`.

1. Each selected component satisfies an integrated energy identity
   (`SelectedComponentIdentity.lean`).
2. The weighted sum of the work terms is bounded by `B` times the spatial macro–micro dissipation
   when the energy is small (`SummedWeightedWork.lean`). This is (6.16) combined over
   `|α| + |β| ≤ N`.
3. The spatial energy inequality pays for this dissipation once `b` is large.
4. `exists_weightedEnergy_compare` gives `m ‖v‖² ≤ E v ≤ M ‖v‖²`.

## Correspondence with the terms of (6.12)

The integrated energy identity of one selected component has the work
`Γ(u, u, v) - L₁(u, v) - L₂(u, v) - K₂(u, v) - (material source, v)`. Its parts are estimated in:

* `D` and `K₄` (the `L₁` part, with (6.14)–(6.15)): `Energy/Linearized/` and `Energy/Velocity/`.
* `K₅` (the `L₂` part, Lemma 6.6): `Energy/Linearized/MixedComponentBound.lean` and
  `Energy/Velocity/MixedSmoothing.lean`.
* `K₁` (nonlinear, (6.13)): `Energy/Nonlinear/` and `Background/MixedDerivativeBound.lean`.
* `K₂` (transport commutator): `Energy/Transport/Forms/ComponentTransportBound.lean` and
  `SelectedTransport.lean`.
* `K₃` (projection commutator): `Energy/Projection/`, where it appears as the material derivative of
  the macroscopic part.

The energy identity itself, which is formal in the paper, is justified in `Energy/Transport/` by
regularizing with a spatial mollifier and a velocity cutoff.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "X" => smoothCollisionCore
local notation "pw" => modifiedWeightExponent
local notation "W" => fun K n s γ ℓ => MixedDerivativeGraph K n |2 * s + γ| ℓ
local notation "H" => fun n s γ ℓ => PhaseSobolevSpace (derivativeOrders n n)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ pw s γ ℓ)
local notation "Data" => fun K n s γ ℓ => LinearEvolutionData (RegularizedTestSpace n n (pw s γ ℓ))
  (W K n s γ ℓ) (H n s γ ℓ)

/-- Sum the component energy identities with weights `η` and integrate the pointwise bound
`∑ ηₐ Fₐ ≤ B S` on their common open time interval. -/
private theorem weightedEnergySum_le {ι : Type*} [Fintype ι] {T : ℝ}
    (η : ι → ℝ) (E F : ι → ℝ → ℝ) (E₀ : ι → ℝ)
    (hF : ∀ a, IntegrableOn (F a) (Ioo 0 T))
    (hE : ∀ a, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      E a t = E₀ a + 2 * ∫ r in 0..t, F a r)
    (S : ℝ → ℝ) (hS : IntegrableOn S (Ioo 0 T)) (B : ℝ)
    (hT : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∑ a, η a * F a t ≤ B * S t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∑ a, η a * E a t) ≤
      (∑ a, η a * E₀ a) + 2 * B * ∫ r in 0..t, S r := by
  have hall := Filter.eventually_all.2 hE
  have hMem : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Ioo 0 T :=
    ae_restrict_mem measurableSet_Ioo
  refine (hall.and hMem).mono ?_
  intro t hpair
  obtain ⟨ht, hmem⟩ := hpair
  have hI (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 T)) : IntervalIntegrable f volume 0 t :=
    intervalIntegrable_of_integrableOn_prefix (T := T) (t := t) (f := f) hmem hf
  have hF' : ∀ a, IntervalIntegrable (fun r => η a * F a r) volume 0 t :=
    fun a => (hI _ (hF a)).const_mul _
  have hSum₀ : IntegrableOn (fun r => ∑ a, η a * F a r) (Ioo 0 T) :=
    integrable_finsetSum Finset.univ (fun i _ => (hF i).const_mul (η i))
  have hSum : IntervalIntegrable (fun r => ∑ a, η a * F a r) volume 0 t := hI _ hSum₀
  have hInt :
      (∫ r in 0..t, ∑ a, η a * F a r) ≤ B * ∫ r in 0..t, S r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict hmem.1.le hSum ((hI _ hS).const_mul B)
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hmem.2.le) hT
  have hEq : (∑ a, η a * E a t) = (∑ a, η a * E₀ a) +
      2 * ∫ r in 0..t, ∑ a, η a * F a r := by
    calc
      _ = ∑ a, η a * (E₀ a + 2 * ∫ r in 0..t, F a r) :=
        Finset.sum_congr rfl (fun a _ => congrArg (η a * ·) (ht a))
      _ = (∑ a, η a * E₀ a) + 2 * ∑ a, η a * ∫ r in 0..t, F a r := by
        simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (η _) 2, Finset.mul_sum]
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun a _ => hF' a)]
        simp only [intervalIntegral.integral_const_mul]
  rw [hEq, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hInt (by norm_num : (0 : ℝ) ≤ 2))

/-- A small weighted local solution has a combined energy, equivalent to the square of the modified
weighted Sobolev norm, that stays below its initial value for a.e. time. This is the integrated form
of Proposition 6.7 (p. 1006). The cap is the smaller of the caps of
`exists_summedWeightedComponentWork_le` and `exists_spatialEnergyControl_of_modified`. The spatial
energy is scaled by `b = 1 + 2B/c₀`, so that its dissipation `b c₀ D_N` pays for the weighted work
`2 B D_N`. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_integrated_modifiedEnergy
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 4 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ cap m M : ℝ, 0 < cap ∧ 0 < m ∧ 0 < M ∧ ∃ E : H n s γ ℓ → ℝ,
      (∀ v, m * ‖v‖ ^ 2 ≤ E v ∧ E v ≤ M * ‖v‖ ^ 2) ∧
      ∀ (Q : Data K n s γ ℓ) {T c R : ℝ}, 0 < T →
        ∀ (A B : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] ℝ)
          (Γ : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] ℝ),
        FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R A Γ 0 Q →
        (∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
          A (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
            FixedCollisionInput.first.energyComponentCore hK a.val (pw s γ ℓ a.val) f h) →
        (∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
          B (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
            FixedCollisionInput.second.energyComponentCore hK a.val (pw s γ ℓ a.val) f h) →
        (∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
          Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
            (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h)) →
        ∀ {u₀ : H n s γ ℓ} {u : ℝ → W K n s γ ℓ},
          MemLp u 2 Q.μ → MemLp (fun t => Γ (u t) (u t) - B (u t)) 2 Q.μ →
          Q.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - B (u t)) u →
          (∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ cap) →
          ∀ᵐ t ∂volume.restrict (Ioo 0 T), E (u t).toEnergy ≤ E u₀ := by
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  let R := spatialDissipationRestriction hK (M := n) hp
  let R₀ := spatialEnergyRestriction (M := n) hp
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by
    linarith [(le_max_right (-3 : ℝ) (-3 / 2 - 2 * s)).trans_lt hγ]
  have hn' : 3 ≤ n := by omega
  let F (a : Ix (derivativeOrders n n)) := Classical.choice
    (hK.nonempty_modifiedComponentForms hsoft hβ hn hℓ a)
  obtain ⟨η, r, B, hη, hr, hB, hWork⟩ :=
    hK.exists_summedWeightedComponentWork_le hsoft hγ hn hℓ F
  obtain ⟨r₀, c₀, hr₀, hc₀, E₀, hE₀, hSpace⟩ :=
    hK.exists_spatialEnergyControl_of_modified hsoft hγ hn' hℓ
  let b := 1 + 2 * B / c₀
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb' : 2 * B ≤ b * c₀ := by
    have h : b * c₀ = c₀ + 2 * B := by
      dsimp only [b]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hc₀.ne']
    linarith only [h, hc₀]
  let Eₛ := fun v => b * E₀ v
  have hCompare (v) : (b / 2) * ‖v‖ ^ 2 ≤ Eₛ v ∧ Eₛ v ≤ (3 * b / 2) * ‖v‖ ^ 2 := by
    obtain ⟨h₁, h₂⟩ := hE₀ v
    exact ⟨by dsimp only [Eₛ]; nlinarith only [mul_le_mul_of_nonneg_left h₁ hb.le],
      by dsimp only [Eₛ]; nlinarith only [mul_le_mul_of_nonneg_left h₂ hb.le]⟩
  obtain ⟨m, M, hm, hM, hComp⟩ :=
    exists_weightedEnergy_compare hK hp η hη Eₛ (by positivity : 0 < b / 2) hCompare
  let E (v : H n s γ ℓ) := Eₛ (R₀ v) + ∑ a, η a * ‖weightedEnergyComponent hK hp a v‖ ^ 2
  refine ⟨min r r₀, m, M, lt_min hr hr₀, hm, hM, E, hComp, ?_⟩
  intro Q T c R' hT A B' Γ hQ hA hB' hΓ u₀ u hu hf hSol hcap
  have hSmall : ∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ r :=
    hcap.mono fun t ht => ht.trans (min_le_left _ _)
  have hSmall₀ : ∀ᵐ t ∂Q.μ, ‖(u t).toEnergy‖ ≤ r₀ :=
    hcap.mono fun t ht => ht.trans (min_le_right _ _)
  obtain ⟨hMom, hE⟩ := hSpace Q hT A B' Γ hQ hA hB' hΓ hu hf hSol hSmall₀
  have hCompEq (a : Ix (derivativeOrders n n)) :=
    hK.modifiedSolution_selectedComponentEnergy hsoft hγ hn' hℓ Q
      A B' Γ hQ hA hB' hΓ hu hf hSol hr.le hSmall a (F a) hMom
  let S (t : ℝ) := spatialMacroMicroDissipation (R (u t))
  have hS : IntegrableOn S (Ioo 0 T) :=
    integrable_spatialMacroMicroDissipation hK (R.comp_memLp' (hQ.measure_eq ▸ hu))
  have hWork' : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∑ a, η a * (F a).work hℓ (u t) ≤ B * S t :=
    hQ.measure_eq ▸ hSmall.mono (fun t ht => hWork (u t) ht)
  have hW := weightedEnergySum_le η
    (fun a t => ‖weightedEnergyComponent hK hp a (u t).toEnergy‖ ^ 2)
    (fun a t => (F a).work hℓ (u t))
    (fun a => ‖weightedEnergyComponent hK hp a u₀‖ ^ 2)
    (fun a => (hCompEq a).1) (fun a => (hCompEq a).2) S hS B hWork'
  filter_upwards [hW, hQ.measure_eq ▸ hE,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hEt hMem
  have hS₀ : 0 ≤ ∫ r in 0..t, S r := intervalIntegral.integral_nonneg hMem.1.le fun _ _ => by
    unfold S spatialMacroMicroDissipation spatialMicroscopicDissipation
    positivity
  change E₀ (R₀ (u t).toEnergy) + c₀ * (∫ τ in 0..t, S τ) ≤ E₀ (R₀ u₀) at hEt
  have hET := mul_le_mul_of_nonneg_left hEt hb.le
  have hAbs := mul_le_mul_of_nonneg_right hb' hS₀
  change Eₛ (R₀ (u t).toEnergy) + _ ≤ Eₛ (R₀ u₀) + _
  dsimp only [Eₛ]
  linarith only [ht, hET, hAbs]

end KineticTheory.Boltzmann.AMUXY.JFA
