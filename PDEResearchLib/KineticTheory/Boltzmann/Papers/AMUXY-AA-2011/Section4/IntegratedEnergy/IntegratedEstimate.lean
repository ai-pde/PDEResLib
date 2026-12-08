import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.IntegratedWeights
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.EnergyComparison
/-!
# The integrated estimate of AA 2011, Proposition 4.1

The spatial work, the triangular weighted estimates and the macroscopic interaction
bound give a single energy comparable to the fixed-weight Sobolev norm squared.
A uniform bound over a finite horizon controls the nonlinear remainder. Absorption
at small energy gives the premise used in the continuation argument.
-/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
/-- The small-data consequence of AA 2011, Proposition 4.1 (p. 9).
An equivalent fixed-weight energy is nonincreasing for a bounded local solution in the
collision graph. The statement uses the same measurable representative as the physical equation. -/
def HasHardIntegratedEnergyEstimate (K : CollisionKernel 3) (n : ℕ) (ℓ : ℝ) : Prop :=
  ∃ cap m M : ℝ, 0 < cap ∧ 0 < m ∧ 0 < M ∧ ∃ E : FixedEnergy n ℓ → ℝ,
    (∀ v, m * ‖v‖ ^ 2 ≤ E v ∧ E v ≤ M * ‖v‖ ^ 2) ∧
    ∀ {T : ℝ}, 0 < T → ∀ (u₀ : FixedEnergy n ℓ) (u : ℝ → FixedDissipation K n ℓ)
      (g : ℝ × Phase → ℝ),
      MemLp u 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z)) →
      IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ cap) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), E (u t).toEnergy ≤ E u₀
local notation "W" => FixedDissipation
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
private theorem memLp_collisionNorm {K : CollisionKernel 3} {J : PhaseDerivativeSet 3 3}
    {w : PhaseWeight 3 3} {μ : Measure ℝ} {u : ℝ → PhaseDissipationSpace K J w}
    (hu : MemLp u 2 μ) : MemLp (fun t => D (u t)) 2 μ := by
  apply hu.of_le_mul (continuous_phaseCollisionNorm.comp_aestronglyMeasurable hu.1) (c := 1)
  exact ae_of_all _ fun t => by
    have h : 0 ≤ D (u t) := norm_nonneg _
    rw [Real.norm_of_nonneg h, one_mul]
    exact WithLp.norm_snd_le _ (u t).coordinates

private theorem integrable_selectedWork {K : CollisionKernel 3} {s γ ℓ T M : ℝ} {n : ℕ}
    {hK : IsPowerLawNonCutoff K s γ} (hℓ : 0 ≤ ℓ) (a : Ix (I n n))
    (B : FixedComponentForms hK ℓ ℓ a) {u : ℝ → W K n ℓ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M) :
    IntegrableOn (fun t => fixedSelectedWork hK hℓ a B (u t)) (Ioo 0 T) := by
  let V := weightedCollisionComponent hK (fun _ _ => hℓ) a
  have hv := V.comp_memLp' hu
  have h := integrable_dual_apply (B.source_memLp le_rfl hu hM) hv
  by_cases ha : (∑ i, spatialPartIndex a.val i) < n
  · let A := weightedMacroMaterialSource hK (fun _ _ => hℓ) a ha
    have hA := ((innerSL ℝ).comp A).comp_memLp' hu
    have he := integrable_dual_apply hA ((plainFieldL2 K).comp_memLp' hv)
    apply (h.sub he).congr
    exact ae_of_all _ fun t => by
      simp only [fixedSelectedWork_eq, dif_pos ha, Pi.sub_apply, Function.comp_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, V, A]
  · simpa only [IntegrableOn, fixedSelectedWork_eq, dif_neg ha, sub_zero,
      Function.comp_apply, V] using h
/-- The dissipation in the integrated estimate controls the macroscopic-gradient and weighted
microscopic terms appearing in Proposition 4.1. -/
theorem exists_hardMacroMicroDissipation_le_envelope {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W K n ℓ,
      hardMacroMicroDissipation hK hℓ u ≤ C * fixedEnergyEnvelope hK hℓ u := by
  obtain ⟨A, hA, hMicro⟩ := exists_fixedMicroCollisionNorm_sq_le hK hℓ hn
  refine ⟨3 + A, by positivity, fun u => ?_⟩
  let R := spatialDissipationRestriction hK (fun _ _ => hℓ) u
  let G := (spatialMacroCoefficientGradient R).toReal
  let H := spatialDissipationSum hK R
  let Z := ∑ a, fixedSelectedDissipation hK hℓ a u
  let m := weightedMicroPart hK (fun _ _ => hℓ) u
  have hG : G ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg
    (le_add_of_nonneg_right (norm_nonneg _)) _
  have hm : D m ^ 2 ≤ 2 * Z + A * H ^ 2 := hMicro u
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change G ^ 2 + D m ^ 2 ≤ (3 + A) * (H ^ 2 + Z)
  nlinarith only [hG, hm, hZ, mul_nonneg hA hZ, sq_nonneg H]

/-- The integrated energy inequality of Proposition 4.1 on a finite time horizon.
The right-hand side uses a uniform bound on the fixed-weight energy norm over that horizon. -/
theorem exists_hardIntegratedEnergyBound {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) :
    let hℓ₀ : 0 ≤ ℓ := by linarith [show 0 < γ + 2 * s from hhard]
    ∃ m M k C J : ℝ, 0 < m ∧ 0 < M ∧ 0 < k ∧ 0 ≤ C ∧ 0 ≤ J ∧
      ∃ E : FixedEnergy n ℓ → ℝ,
      (∀ v, m * ‖v‖ ^ 2 ≤ E v ∧ E v ≤ M * ‖v‖ ^ 2) ∧
      ∀ {T cap : ℝ}, 0 < T → ∀ (u₀ : FixedEnergy n ℓ) (u : ℝ → W K n ℓ)
        (g : ℝ × Phase → ℝ),
        MemLp u 2 (volume.restrict (Ioo 0 T)) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z)) →
        IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ cap) →
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          E (u t).toEnergy + k * (∫ r in 0..t, fixedEnergyEnvelope hK hℓ₀ (u r)) ≤
            E u₀ + (C * cap + J * cap ^ 2) * ∫ r in 0..t, fixedEnergyEnvelope hK hℓ₀ (u r) := by
  intro hℓ₀
  let hn₀ : 0 < n := by omega
  let hp : ∀ a ∈ (I n 0).indices, 0 ≤ (fun _ => ℓ) a := fun _ _ => hℓ₀
  let R := spatialDissipationRestriction hK hp (M := n)
  let S := spatialEnergyRestriction hp (M := n)
  let F (a : Ix (I n 0)) := Classical.choice
    (nonempty_fixedComponentForms hK hhard hn hℓ le_rfl hℓ₀ (spatialInclusion a))
  let B (a : Ix (I n n)) := Classical.choice
    (nonempty_fixedComponentForms hK hhard hn hℓ hℓ₀ le_rfl a)
  obtain ⟨b, C, hb, hC, hSpatial⟩ := exists_fixedSpatialWork_le hK hhard hℓ₀ hn₀ F
  obtain ⟨η, d, A, hη, hd, hA, hWeighted⟩ := exists_summedFixedWork_le hK hhard hℓ₀ hn₀ B
  obtain ⟨δ, a, J, _, ha, hJ, hMacro⟩ := exists_hardIntegratedMacroscopicEstimate hK hhard
    (show 3 ≤ n by omega)
  let L := ‖spatialMacroInteractionBilin hn₀ δ‖
  let r := min (1 / (2 * (L + 1))) (b / (2 * (J + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrL : |r| * L ≤ 1 / 2 := by
    rw [abs_of_pos hr]
    have hL : 0 ≤ L := norm_nonneg (spatialMacroInteractionBilin hn₀ δ)
    refine (mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * (L + 1))) _) hL).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [norm_nonneg (spatialMacroInteractionBilin hn₀ δ)]
  have hrJ : r * J ≤ b / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hJ).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hb]
  let ρ := min 1 (min b (r * a) / (8 * (A + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos (lt_min hb (mul_pos hr ha)) (by positivity))
  have hρA : 4 * ρ * A ≤ min b (r * a) / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (min b (r*a) / (8*(A+1)))) hA
    rw [div_mul_eq_mul_div] at h
    have hK' : (min b (r*a) * A) / (8 * (A+1)) ≤ min b (r*a) / 8 := by
      rw [div_le_iff₀ (by positivity)]
      ring_nf
      linarith only [(lt_min hb (mul_pos hr ha)).le]
    nlinarith only [h.trans hK']
  let k := min (b/2) (min (r*a/4) (ρ*d))
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (mul_pos hρ hd))
  let C' := 2 * C + 2 * ρ * A
  let J' := r * J * ‖S‖ ^ 2
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hJ' : 0 ≤ J' := by dsimp only [J']; positivity
  let E (u : FixedEnergy n ℓ) := ‖S u‖ ^ 2 + r * spatialMacroInteraction hn₀ δ (S u) +
    ∑ i, (ρ * η i) * ‖weightedEnergyComponent hK hp i u‖ ^ 2
  obtain ⟨m, M, hm, hM, hE⟩ := exists_hardEnergy_compare hK hn₀ hℓ₀ δ r hrL
    (fun i => ρ * η i) (fun i => mul_pos hρ (hη i))
  refine ⟨m, M, k, C', J', hm, hM, hk, hC', hJ', E, hE,
    fun {T cap} hT u₀ u g hu hrep hs hcapu => ?_⟩
  let c := C' * cap + J' * cap ^ 2
  let Jₜ := {τ : ℚ // 0 < (τ : ℝ) ∧ (τ : ℝ) < T}
  have hUnion : (⋃ τ : Jₜ, Ioo 0 (τ.val : ℝ)) = Ioo 0 T := by
    ext t
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨τ, ht, hτ⟩
      exact ⟨ht, hτ.trans τ.property.2⟩
    · rintro ⟨ht, hT'⟩
      obtain ⟨τ, hτ, hτT⟩ := exists_rat_btwn hT'
      exact ⟨⟨τ, ht.trans hτ, hτT⟩, ht, hτ⟩
  rw [← hUnion, ae_restrict_iUnion_iff]
  intro τ
  let t₁ : ℝ := τ.val
  have hsub : Ioo 0 t₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right τ.property.2.le
  have hu₁ := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hcap₁u := ae_restrict_of_ae_restrict_of_subset hsub hcapu
  obtain ⟨hMom, hx, hv⟩ := physicalSolution_energyIdentities hK hhard (by omega)
    hℓ₀ τ.property.1 τ.property.2 F B u₀ u (fun t z => g (t, z)) hs hrep hu₁ hcap₁u
  let U (t : ℝ) := spatialMicroscopicDissipation (R (u t))
  let G (t : ℝ) := (spatialMacroCoefficientGradient (R (u t))).toReal ^ 2
  let Z (t : ℝ) := ∑ a, fixedSelectedDissipation hK hℓ₀ a (u t)
  let Y (t : ℝ) := fixedEnergyEnvelope hK hℓ₀ (u t)
  let Fₓ (a : Ix (I n 0)) (t : ℝ) :=
    (F a).Q (u t) (u t) ((R (u t)).plainComponent a) -
    (F a).L .first (u t) ((R (u t)).plainComponent a) -
    (F a).L .second (u t) ((R (u t)).plainComponent a)
  let Fᵥ (a : Ix (I n n)) (t : ℝ) := fixedSelectedWork hK hℓ₀ a (B a) (u t)
  let μ : Measure ℝ := volume.restrict (Ioo 0 t₁)
  have hFₓ (a : Ix (I n 0)) : Integrable (Fₓ a) μ := by
    have h := integrable_dual_apply ((F a).source_memLp hℓ₀ hu₁ hcap₁u)
      (((PhaseDissipationSpace.plainComponentCLM a).comp R).comp_memLp' hu₁)
    have haz : velocityOrder (spatialInclusion a).val = 0 := Nat.eq_zero_of_le_zero a.property.2
    apply h.congr
    exact ae_of_all _ fun t => by
      simp only [Fₓ, FixedComponentForms.source, Function.comp_apply, sub_apply,
        ContinuousLinearMap.comp_apply, fixedTransportCommutator_of_velocityOrder_zero _ haz,
        zero_apply, sub_zero]
      rfl
  have hFᵥ (a : Ix (I n n)) : Integrable (Fᵥ a) μ := integrable_selectedWork hℓ₀ a (B a) hu₁ hcap₁u
  have huR := R.comp_memLp' hu₁
  have hSU : ∀ᵐ t ∂μ, ‖(R (u t)).toEnergy‖ ≤ ‖S‖ * cap := hcap₁u.mono fun t ht => by
    change ‖(spatialDissipationRestriction hK hp (u t)).toEnergy‖ ≤ _
    rw [spatialDissipationRestriction_toEnergy]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  -- Use the interaction estimate at the spatial energy cap, bounded by a fixed multiple of cap.
  have hMb := hMacro (S u₀) (fun t => R (u t)) huR hSU hMom
  have hx' := sum_component_energy_eq (fun _ : Ix (I n 0) => 1) hFₓ hx
  have hv' := sum_component_energy_eq (fun a => ρ * η a) hFᵥ hv
  have hU := integrable_spatialMicroscopicDissipation hK huR
  have hG := (memLp_spatialMacroCoefficientGradient_toReal huR).integrable_sq
  have hZ : Integrable Z μ := integrable_finsetSum _ fun a _ => by
    let V := weightedCollisionComponent hK hp a
    exact (memLp_collisionNorm (V.comp_memLp' hu₁)).integrable_sq
  let j t := J * (U t + (‖S‖ * cap) ^ 2 * (G t + U t)) - a * G t
  have hj : Integrable j μ := ((hU.add ((hG.add hU).const_mul _)).const_mul _).sub (hG.const_mul _)
  let f t := 2 * (∑ a, Fₓ a t) + 2 * (∑ a, (ρ * η a) * Fᵥ a t) + r * j t
  have hf : Integrable f μ := (((integrable_finsetSum _ fun a _ => hFₓ a).const_mul _).add
    ((integrable_finsetSum _ fun a _ => (hFᵥ a).const_mul _).const_mul _)).add (hj.const_mul _)
  have hTot : ∀ᵐ t ∂μ, f t ≤ (c - k) * Y t := by
    filter_upwards [hcap₁u] with t ht
    have hSp := hSpatial (u t)
    have hWt := hWeighted (u t)
    have hY := spatialDissipationSum_sq_le hK (R (u t))
    change spatialDissipationSum hK (R (u t)) ^ 2 ≤ 2 * (G t + U t) at hY
    have hG₀ : 0 ≤ G t := sq_nonneg _
    have hU₀ : 0 ≤ U t := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hD₀ : 0 ≤ G t + U t := add_nonneg (sq_nonneg _) hU₀
    have hZ₀ : 0 ≤ Z t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hY₀ : 0 ≤ Y t := add_nonneg (sq_nonneg _) hZ₀
    have hE' := mul_le_mul_of_nonneg_right ht hY₀
    have h1 := mul_le_mul_of_nonneg_right
      (hρA.trans (div_le_div_of_nonneg_right (min_le_left b (r * a)) zero_le_two)) hU₀
    have h2 := mul_le_mul_of_nonneg_right
      (hρA.trans (div_le_div_of_nonneg_right (min_le_right b (r * a)) zero_le_two)) hG₀
    have hkb : k ≤ b / 2 := min_le_left _ _
    have hka : k ≤ r * a / 4 := (min_le_right (b / 2) (min (r * a / 4) (ρ * d))).trans
      (min_le_left _ _)
    have hkd : k ≤ ρ * d := (min_le_right (b / 2) (min (r * a / 4) (ρ * d))).trans
      (min_le_right _ _)
    have hK₁ := mul_le_mul_of_nonneg_right hkb hU₀
    have hK₂ := mul_le_mul_of_nonneg_right hka hG₀
    have hK₃ := mul_le_mul_of_nonneg_right hkd hZ₀
    have hY₁ : G t + U t ≤ Y t := by
      have e := phaseCollisionNorm_spatialMicroPart_sq hK (R (u t))
      change G t + U t ≤
        ((spatialMacroCoefficientGradient (R (u t))).toReal +
          D (spatialMicroPart hK (R (u t)))) ^ 2 +
          Z t
      rw [show U t = D (spatialMicroPart hK (R (u t))) ^ 2 from e.symm]
      change (spatialMacroCoefficientGradient (R (u t))).toReal ^ 2 + _ ≤ _
      let x := (spatialMacroCoefficientGradient (R (u t))).toReal
      let y := D (spatialMicroPart hK (R (u t)))
      change x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 + Z t
      have hx : 0 ≤ x := ENNReal.toReal_nonneg
      have hy : 0 ≤ y := norm_nonneg _
      nlinarith only [mul_nonneg hx hy, hZ₀]
    have hY₂ : Y t ≤ 2 * (G t + U t + Z t) := by
      change spatialDissipationSum hK (R (u t)) ^ 2 + Z t ≤ _
      have e : 2 * (G t + U t) + Z t ≤ 2 * (G t + U t + Z t) := by linarith only [hZ₀]
      exact (add_le_add hY (le_refl (Z t))).trans e
    change (∑ a, Fₓ a t) + b * U t ≤ C * ‖(u t).toEnergy‖ * Y t at hSp
    change (∑ a, η a * Fᵥ a t) + d * Z t ≤ A *
      (spatialDissipationSum hK (R (u t)) ^ 2 + ‖(u t).toEnergy‖ * Y t) at hWt
    have eSp := mul_le_mul_of_nonneg_left hSp (by norm_num : (0 : ℝ) ≤ 2)
    have eWt := mul_le_mul_of_nonneg_left hWt (show 0 ≤ 2 * ρ by positivity)
    have eF := mul_le_mul_of_nonneg_left hE' (show 0 ≤ 2 * C + 2 * ρ * A by positivity)
    have eM := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hY₁ (sq_nonneg (‖S‖ * cap))) (show 0 ≤ r * J by positivity)
    have eS := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 * ρ * A by positivity)
    have eY := mul_le_mul_of_nonneg_left hY₂ (show 0 ≤ k by positivity)
    dsimp only [f, j] at ⊢
    rw [show (∑ a, (ρ * η a) * Fᵥ a t) = ρ * ∑ a, η a * Fᵥ a t by
      rw [Finset.mul_sum]; congr 1; ext a; ring]
    -- Scalar combination of (4.5), (4.7), and (4.10).
    have eJ := mul_le_mul_of_nonneg_right hrJ hU₀
    dsimp only [c, C', J']
    nlinarith only [eSp, eWt, eF, eM, eS, eY, h1, h2, hK₁, hK₂, hK₃, eJ]
  let M := ContinuousLinearMap.id ℝ _ - spatialMacroPartCLM hK n
  have hm : MemLp (fun t => D (spatialMicroPart hK (R (u t)))) 2 μ :=
    memLp_collisionNorm (M.comp_memLp' huR)
  have hY : Integrable Y μ :=
    ((memLp_spatialMacroCoefficientGradient_toReal huR).add hm).integrable_sq.add hZ
  filter_upwards [hMb, hx', hv', ae_restrict_mem measurableSet_Ioo] with t hMbt hxt hvt ht
  let ii {q : ℝ → ℝ} (hq : Integrable q μ) := intervalIntegrable_of_integrableOn_prefix ht hq
  have hI := intervalIntegral.integral_mono_ae_restrict ht.1.le (ii hf)
    ((ii hY).const_mul (c - k))
    (by rw [← restrict_Ioo_eq_restrict_Icc]
        exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hTot)
  rw [intervalIntegral.integral_const_mul] at hI
  have hj' : (∫ r in 0..t, j r) = J * ((∫ r in 0..t, U r) +
      (‖S‖ * cap) ^ 2 * (∫ r in 0..t, G r + U r)) - a * ∫ r in 0..t, G r := by
    have hUG : Integrable (fun r => G r + U r) μ := hG.add hU
    have hu' : Integrable (fun r => U r) μ := hU
    have hg' : Integrable (fun r => G r) μ := hG
    have hUG' := hUG.const_mul ((‖S‖ * cap) ^ 2)
    have hU' : Integrable (fun r => U r + (‖S‖ * cap) ^ 2 * (G r + U r)) μ :=
      hu'.add hUG'
    have hSub := intervalIntegral.integral_sub (ii (hU'.const_mul J)) (ii (hg'.const_mul a))
    have hAdd := intervalIntegral.integral_add (ii hu') (ii hUG')
    simpa only [j, Pi.sub_apply, intervalIntegral.integral_const_mul, hAdd] using hSub
  have hf' : (∫ r in 0..t, f r) = 2 * (∫ r in 0..t, ∑ a, Fₓ a r) +
      2 * (∫ r in 0..t, ∑ a, (ρ * η a) * Fᵥ a r) + r * ∫ s in 0..t, j s := by
    have hₓ : Integrable (fun t => ∑ a, Fₓ a t) μ :=
      integrable_finsetSum _ fun a _ => hFₓ a
    have hᵥ : Integrable (fun t => ∑ a, (ρ * η a) * Fᵥ a t) μ :=
      integrable_finsetSum _ fun a _ => (hFᵥ a).const_mul _
    have h1 : Integrable (fun t => 2 * (∑ a, Fₓ a t)) μ := hₓ.const_mul 2
    have h2 : Integrable (fun t => 2 * (∑ a, (ρ * η a) * Fᵥ a t)) μ := hᵥ.const_mul 2
    have h3 := intervalIntegral.integral_add (ii h1) (ii h2)
    have h4 := intervalIntegral.integral_add (ii (h1.add h2)) (ii (hj.const_mul r))
    simpa only [f, Pi.add_apply, h3, intervalIntegral.integral_const_mul] using h4
  rw [hf', hj'] at hI
  change E (u t).toEnergy + _ ≤ E u₀ + c * (∫ r in 0..t, Y r)
  dsimp only [E]
  rw [← spatialDissipationRestriction_toEnergy hK hp (u t)]
  have hS₁ := (R (u t)).toEnergy.norm_sq
  have hS₀ := (S u₀).norm_sq
  simp only [one_mul] at hxt
  rw [hS₁, hS₀, hxt, hvt]
  exact (by
    dsimp only [U, G, spatialMacroMicroDissipation] at hMbt
    nlinarith only [hI, mul_le_mul_of_nonneg_left hMbt hr.le])
/-- For a sufficiently small fixed-weight graph solution, the right-hand side of the integrated
energy inequality is absorbed by the dissipation. -/
theorem exists_hardIntegratedEnergy {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) :
    let hℓ₀ : 0 ≤ ℓ := by linarith [show 0 < γ + 2 * s from hhard]
    ∃ cap m M k : ℝ, 0 < cap ∧ 0 < m ∧ 0 < M ∧ 0 < k ∧ ∃ E : FixedEnergy n ℓ → ℝ,
      (∀ v, m * ‖v‖ ^ 2 ≤ E v ∧ E v ≤ M * ‖v‖ ^ 2) ∧
      ∀ {T : ℝ}, 0 < T → ∀ (u₀ : FixedEnergy n ℓ) (u : ℝ → W K n ℓ) (g : ℝ × Phase → ℝ),
        MemLp u 2 (volume.restrict (Ioo 0 T)) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z)) →
        IsPhysicalWeakSolution K T u₀.representative (fun t z => g (t, z)) →
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ cap) →
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          E (u t).toEnergy + k * (∫ r in 0..t, fixedEnergyEnvelope hK hℓ₀ (u r)) ≤ E u₀ := by
  intro hℓ₀
  obtain ⟨m, M, k, C, J, hm, hM, hk, hC, hJ, E, hE, hBound⟩ :=
    exists_hardIntegratedEnergyBound hK hhard hn hℓ
  let cap := min 1 (k / (2 * (C + J + 1)))
  have hc : 0 < cap := lt_min zero_lt_one (by positivity)
  have hcap₁ : cap ≤ 1 := min_le_left _ _
  have hc₂ : cap ^ 2 ≤ cap := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hcap₁ hc.le
  have hCJ : C * cap + J * cap ^ 2 ≤ k / 2 := by
    have e := mul_le_mul_of_nonneg_left hc₂ hJ
    have e' := mul_le_mul_of_nonneg_left
      (min_le_right (1 : ℝ) (k / (2 * (C + J + 1)))) (add_nonneg hC hJ)
    have eh : (C + J) * (k / (2 * (C + J + 1))) ≤ k / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hk]
    nlinarith only [e, e'.trans eh]
  refine ⟨cap, m, M, k / 2, hc, hm, hM, by positivity, E, hE,
    fun hT u₀ u g hu hr hs hcapu => ?_⟩
  filter_upwards [hBound hT u₀ u g hu hr hs hcapu, ae_restrict_mem measurableSet_Ioo]
    with t ht htI
  let Y := ∫ s in 0..t, fixedEnergyEnvelope hK hℓ₀ (u s)
  have hY : 0 ≤ Y := intervalIntegral.integral_nonneg htI.1.le fun _ _ =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change E (u t).toEnergy + k * Y ≤ E u₀ + (C * cap + J * cap ^ 2) * Y at ht
  change E (u t).toEnergy + k / 2 * Y ≤ E u₀
  linarith only [ht, mul_le_mul_of_nonneg_right hCJ hY]

/-- The small-data energy on the physical solution domain is nonincreasing. -/
theorem hasHardIntegratedEnergyEstimate {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) : HasHardIntegratedEnergyEstimate K n ℓ := by
  obtain ⟨cap, m, M, k, hcap, hm, hM, hk, E, hE, hBound⟩ :=
    exists_hardIntegratedEnergy hK hhard hn hℓ
  refine ⟨cap, m, M, hcap, hm, hM, E, hE, fun hT u₀ u g hu hr hs hc => ?_⟩
  filter_upwards [hBound hT u₀ u g hu hr hs hc, ae_restrict_mem measurableSet_Ioo] with t ht htI
  exact (le_add_of_nonneg_right (mul_nonneg hk.le
    (intervalIntegral.integral_nonneg htI.1.le fun _ _ =>
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).trans ht
end KineticTheory.Boltzmann.AMUXY.AA
