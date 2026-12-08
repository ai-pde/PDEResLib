import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.ParticleHierarchy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ScaledTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.TestEmbedding
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit
/-! # Linearized evolution in the energy from the velocity hierarchy -/
open Filter MeasureTheory PDEResLib Set
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "Aidx" => PhaseMultiIndex 3 3
local notation "Wbr" => ContinuousWeight.bracketRpow (Vel 3)
local notation "S" => smoothCollisionCore
/-- The linearized equation in the equivalent energy norm furnished by the
velocity hierarchy. Both collision forms retain their fixed-weight tested action. -/
theorem exists_scaledLinearEvolutionData {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ (c : Aidx → ℝ) (hc : ∀ a, 0 < c a),
      let wt := scalePhaseWeight c hc (fun _ => Wbr ℓ)
      let H := PhaseSobolevSpace (I n n) wt
      let W := PhaseDissipationSpace K (I n n) wt
      let F (f : S) := scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
      ∃ L₁ L₂ : W →L[ℝ] W →L[ℝ] ℝ,
        (∀ f h : S, L₁ (F f) (F h) =
          ∑ a : Ix (I n n), c a.val ^ 2 *
            FixedCollisionInput.first.energyComponentCore hK a.val ℓ f h) ∧
        (∀ f h : S, L₂ (F f) (F h) =
          ∑ a : Ix (I n n), c a.val ^ 2 *
            FixedCollisionInput.second.energyComponentCore hK a.val ℓ f h) ∧
        ∃ A : ℝ, 0 ≤ A ∧ ∀ {T : ℝ}, 0 < T →
          ∃ P : LinearEvolutionData (FixedTest n ℓ s γ) W H,
            P.T = T ∧ P.incWH = PhaseDissipationSpace.toEnergy ∧
            P.incVW = (scaleDissipation c hc).comp
              (Classical.choose (exists_fixedTestToDissipation hK n ℓ)) ∧
            P.ι = (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ) ∧
            P.gardingConst = 1 / 80 ∧ P.gardingCoeff = (fun _ => A) ∧
            (∀ u v, -P.skewForm v (P.ι u) =
              ⟪scaleEnergy c hc (fixedTransport n ℓ s γ u), P.ι v⟫) ∧
            ∀ t u v, P.gardingForm t u v = (L₁ + L₂) u (P.incVW v) := by
  obtain ⟨c, hc, B, hB, L₁, hCore, hDiag⟩ := exists_scaledParticleForm hK (n := n) hℓ
  let wt := scalePhaseWeight c hc (fun _ => Wbr ℓ)
  let H := PhaseSobolevSpace (I n n) wt
  let W := PhaseDissipationSpace K (I n n) wt
  let V := FixedTest n ℓ s γ
  let E := scaleEnergyEquiv («I» := I n n) (w := fun _ => Wbr ℓ) c hc
  let j₀ := Classical.choose (exists_fixedTestToDissipation hK n ℓ)
  let j := (scaleDissipation c hc).comp j₀
  let i := E.toContinuousLinearMap.comp (fixedTestToEnergy n ℓ s γ)
  have hj := Classical.choose_spec (exists_fixedTestToDissipation hK n ℓ)
  have hji : PhaseDissipationSpace.toEnergy ∘L j = i := by
    apply ContinuousLinearMap.ext
    intro v
    change (scaleDissipation c hc (j₀ v)).toEnergy = scaleEnergy c hc (fixedTestToEnergy n ℓ s γ v)
    rw [scaleDissipation_toEnergy]
    exact congrArg (scaleEnergy c hc : FixedEnergy n ℓ → H)
      (congrArg (fun t : V →L[ℝ] FixedEnergy n ℓ => t v) hj)
  have hInjective : Function.Injective i :=
    E.injective.comp (fixedTestToEnergy_injective n ℓ s γ)
  have hDense : DenseRange i :=
    E.surjective.denseRange.comp (denseRange_fixedTestToEnergy n ℓ s γ) E.continuous
  obtain ⟨M, hM, σ, hσ, hSkew⟩ := exists_scaledFixedTransportForm n ℓ s γ c hc
  obtain ⟨F₂, h₂⟩ := exists_mixedFixedEnergyCombination hK hℓ
    (fun a : Ix (I n n) => c a.val ^ 2)
  let U : W →L[ℝ] FixedEnergy n ℓ :=
    E.symm.toContinuousLinearMap.comp PhaseDissipationSpace.toEnergy
  let Q : (FixedEnergy n ℓ →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ W (FixedEnergy n ℓ) ℝ).flip U
  let L₂ := Q.comp (F₂.comp U)
  let L := L₁ + L₂
  let C := ‖F₂‖ * ‖E.symm.toContinuousLinearMap‖ ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  let A := B + C + 1 / 80
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨c, hc, L₁, L₂, hCore, ?_, A, hA, fun {T} hT => ?_⟩
  · intro f h
    have hU (f : S) : U (scaleDissipation c hc (fixedDissipationCore hK n ℓ f)) =
        smoothEnergyLinear (I n n) (fun _ => ℓ) f := by
      change E.symm ((scaleDissipation c hc (fixedDissipationCore hK n ℓ f)).toEnergy) = _
      rw [scaleDissipation_toEnergy]
      change E.symm (E (fixedDissipationCore hK n ℓ f).toEnergy) = _
      rw [E.symm_apply_apply, IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
    change F₂ (U (scaleDissipation c hc (fixedDissipationCore hK n ℓ f)))
        (U (scaleDissipation c hc (fixedDissipationCore hK n ℓ h))) = _
    rw [hU, hU, h₂]
  · let μ := volume.restrict (Ioo 0 T)
    haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; finiteness)
    have h₂Bound (u : W) : ‖L₂ u u‖ ≤ C * ‖u.toEnergy‖ ^ 2 := by
      change ‖F₂ (U u) (U u)‖ ≤ _
      have hu : ‖U u‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖u.toEnergy‖ :=
        E.symm.toContinuousLinearMap.le_opNorm _
      have h := ((F₂ (U u)).le_opNorm (U u)).trans
        (mul_le_mul_of_nonneg_right (F₂.le_opNorm (U u)) (norm_nonneg _))
      refine h.trans ?_
      calc
        _ = ‖F₂‖ * (‖U u‖ * ‖U u‖) := by ring
        _ ≤ ‖F₂‖ * ((‖E.symm.toContinuousLinearMap‖ * ‖u.toEnergy‖) *
            (‖E.symm.toContinuousLinearMap‖ * ‖u.toEnergy‖)) := by gcongr
        _ = _ := by unfold C; ring
    have hG (u : W) : (1 / 80 : ℝ) * ‖u‖ ^ 2 - A * ‖u.toEnergy‖ ^ 2 ≤ L u u := by
      have hu : ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + phaseCollisionNorm u ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 u.coordinates
      have h₂ := (neg_abs_le (L₂ u u)).trans' (neg_le_neg (h₂Bound u))
      rw [hu]
      change _ ≤ L₁ u u + L₂ u u
      unfold A
      linarith only [h₂, hDiag u]
    let b : W →L[ℝ] V →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ V W ℝ).flip j).comp L
    have hj' (v : V) : (j v).toEnergy = i v :=
      congrArg (fun F : V →L[ℝ] H => F v) hji
    let P : LinearEvolutionData V W H :=
      { T := T
        T_pos := hT
        incVW := j
        incWH := PhaseDissipationSpace.toEnergy
        injective := hji ▸ hInjective
        denseRange := hji ▸ hDense
        skewForm := σ
        skewConst := M
        skewConst_nonneg := hM
        abs_skewForm_self_le := fun v => by rw [hj']; exact hσ v
        gardingForm := fun _ => b
        memLp_gardingForm := memLp_const b
        gardingConst := 1 / 80
        gardingConst_pos := by norm_num
        gardingCoeff := fun _ => A
        integrableOn_gardingCoeff := integrable_const A
        gardingCoeff_nonneg := ae_of_all _ fun _ => hA
        garding := ae_of_all _ fun _ v => hG (j v) }
    refine ⟨P, rfl, rfl, rfl, hji, rfl, rfl, ?_, fun _ _ _ => rfl⟩
    intro u v
    change -σ v ((j u).toEnergy) = ⟪scaleEnergy c hc (fixedTransport n ℓ s γ u), (j v).toEnergy⟫
    rw [hj', hj']
    exact hSkew v u
end KineticTheory.Boltzmann.AMUXY.AA
