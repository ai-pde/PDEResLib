import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.MicroscopicGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentCollisionNorm
/-! # The linearized diagonal in the unweighted spatial estimate (4.7) -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff FixedCollisionInput
local notation "P" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => FixedDissipation
/-- Zero-weight differentiation in the spatial variables commutes with both linearized slots. -/
theorem spatialDerivativeComponentCore_eq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (a : Ix (I n n))
    (ha : velocityOrder a.val = 0) (side : FixedCollisionInput) (f h : X) :
    side.derivativeComponentCore hK a.val 0 f h =
      -side.pairing K [] [] (smoothPhaseDerivatives f a.val) h := by
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  let t : Term := ⟨0, [], []⟩
  have hLen : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  have hLower : lowerTerms w t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    have he := (lowerTerms_order_lt w t hb).2
    simp only [t, hw, show velocityOrder (0 : PhaseMultiIndex 3 3) = 0 by simp [velocityOrder],
      zero_add, ha] at he
    exact (Nat.not_lt_zero _ he)
  have he := leibnizPairing_eq_tested hK side w t f.property.1 h.property.1
    f.property.2 h.property.2
  rw [← hLen, hw] at he
  simp only [t, smoothPhaseDerivatives_zero] at he
  rw [derivativeComponentCore_apply, show phaseBracketMul 0 h = (h : Phase → ℝ) by
    funext z
    simp only [phaseBracketMul, Real.rpow_zero, one_mul]]
  rw [← he]
  simp only [leibnizPairing, terms_eq_cons_lowerTerms,
    show lowerTerms w ⟨0, [], []⟩ = [] from hLower,
    zero_add, hw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
/-- The zero-weight spatial component of a fixed-graph core element is the classical derivative
in the plain graph. -/
theorem restrictFixedDissipation_plainComponent_core {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) (f : X) :
    (restrictFixedDissipation hK hℓ (fixedDissipationCore hK n ℓ f)).plainComponent a =
      hK.smoothGraphLinear 0 0 0 (smoothCollisionCoreDerivative a.val f) := by
  let u := fixedDissipationCore hK n ℓ f
  let v := restrictFixedDissipation hK hℓ u
  let d := smoothCollisionCoreDerivative a.val f
  have he : v.toEnergy = smoothEnergyLinear (I n n) (fun _ => 0) f := by
    apply PhaseSobolevSpace.ext_ae
    refine (dissipationRestriction_representative hK (fun _ hx => hx)
      (fun _ _ => hℓ) u).trans ?_
    rw [show u.toEnergy = smoothEnergyLinear (I n n) (fun _ => ℓ) f from
      hK.smoothDissipationLinear_toEnergy _ _ _]
    exact (smoothEnergyLinear_spec _ _ f).1.trans (smoothEnergyLinear_spec _ _ f).1.symm
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  rw [← plainCollisionGraph_component_eq (v.plainComponent a) plainZeroIndex]
  change ⇑(v.toEnergy.components a) =ᵐ[volume] _
  rw [he]
  have h := (smoothEnergyLinear_spec (I n n) (fun _ => 0) f).2 a
  rw [show phaseBracketMul 0 (smoothPhaseDerivatives f a.val) = (d : Phase → ℝ) by
    funext z
    change bracket z.2 ^ (0 : ℝ) * smoothPhaseDerivatives f a.val z = _
    rw [Real.rpow_zero, one_mul]
    rfl] at h
  exact h.trans (hK.smoothGraphLinear_spec 0 0 0 d).1.symm
/-- The differentiated linearized forms in the component equation agree with the order-zero
linearized forms of the unweighted derivatives. -/
theorem fixedSpatialDerivative_eq_plain {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) (ha : velocityOrder a.val = 0)
    (side : FixedCollisionInput) (B : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ f h : X, B (fixedDissipationCore hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      side.derivativeComponentCore hK a.val 0 f h)
    (u : W K n ℓ) (v : P K) :
    B u v = spatialFixedInputCLM hK hγ side
      ((restrictFixedDissipation hK hℓ u).plainComponent a) v := by
  let A := spatialFixedInputCLM hK hγ side
  let R := (PhaseDissipationSpace.plainComponentCLM a).comp (restrictFixedDissipation hK hℓ)
  let L := fixedDissipationCore hK n ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  have hCore (f h : X) : B (L f) (L₀ h) = A (R (L f)) (L₀ h) := by
    rw [hB, spatialDerivativeComponentCore_eq hK a ha side]
    let d := smoothCollisionCoreDerivative a.val f
    have eR : R (L f) = L₀ d := restrictFixedDissipation_plainComponent_core hK hℓ a f
    rw [eR]
    change _ = spatialFixedInputCLM hK hγ side (L₀ d) (L₀ h)
    rw [spatialFixedInputCLM_apply, spatialFixedInputForm_eq_physical hK hγ side (L₀ d) (L₀ h)
      d.property.1.continuous.measurable h.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec 0 0 0 d).1 (hK.smoothGraphLinear_spec 0 0 0 h).1]
    exact congrArg Neg.neg (hK.physicalFixedPairing_eq_core side d h).symm
  have hd (f : X) : B (L f) v = A (R (L f)) v :=
    congrFun ((denseRange_plainCollisionCore hK).equalizer (B (L f)).continuous
      (A (R (L f))).continuous (funext (hCore f))) v
  exact congrFun ((denseRange_fixedDissipationCore hK n ℓ).equalizer
    (B.flip v).continuous ((A.flip v).continuous.comp R.continuous) (funext hd)) u
/-- Microscopic coercivity on the hard order-zero graph. The physical linearized pairings
agree with the Dirichlet diagonal by density of compact fields. -/
theorem exists_hardMicroscopicCoercivity {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    let A := spatialFixedInputCLM hK (hhard.trilinear_range hK)
    ∃ c : ℝ, 0 < c ∧ ∀ u : P K,
      let f := u.toEnergy.representative
      c * (sliceDissipation K (f - phaseMacroProjection f)).toReal ≤
        A .first u u + A .second u u := by
  intro A
  have hγ := hhard.trilinear_range hK
  let L₀ := hK.smoothGraphLinear 0 0 0
  have hDiag (u : P K) : (phaseLinearizedEnergy K u.toEnergy.representative).toReal =
      A .first u u + A .second u u := by
    have hCont : Continuous (fun v : P K =>
        (phaseLinearizedEnergy K v.toEnergy.representative).toReal) := by
      simp_rw [phaseLinearizedEnergy_toReal_eq_norm_sq hK]
      exact ((phaseLinearizedEnergyMap hK).continuous.norm.pow 2).const_mul _
    refine congrFun ((denseRange_plainCollisionCore hK).equalizer hCont
      (((A .first).continuous.clm_apply continuous_id).add
        ((A .second).continuous.clm_apply continuous_id)) (funext ?_)) u
    intro f
    have hf := f.property.1.continuous.measurable
    have hf₀ := (hK.smoothGraphLinear_spec 0 0 0 f).1
    have hCore (side : FixedCollisionInput) :
        A side (L₀ f) (L₀ f) = -side.pairing K [] [] f f := by
      change spatialFixedInputCLM hK hγ side (L₀ f) (L₀ f) = _
      rw [spatialFixedInputCLM_apply, spatialFixedInputForm_eq_physical hK hγ side (L₀ f) (L₀ f)
        hf hf hf₀ hf₀]
      exact congrArg Neg.neg (hK.physicalFixedPairing_eq_core side f f)
    change (phaseLinearizedEnergy K (L₀ f).toEnergy.representative).toReal =
      A .first (L₀ f) (L₀ f) + A .second (L₀ f) (L₀ f)
    rw [hK.phaseLinearizedEnergy_congr_ae (measurable_plainRepresentative _) hf hf₀,
      hK.phaseLinearizedEnergy_toReal_eq_fixedPairings, hCore, hCore]
    ring
  obtain ⟨C, hC, hCfin, hBound⟩ := hK.exists_phaseMicroscopicEnergy_le
  have hc := ENNReal.toReal_pos hC.ne' hCfin
  refine ⟨C.toReal⁻¹, inv_pos.mpr hc, fun u => ?_⟩
  let f := u.toEnergy.representative
  have hf := measurable_plainRepresentative u
  have hf₂ : MemLp f 2 volume := by
    change MemLp u.toEnergy.representative 2 volume
    rw [← plainCollisionGraph_component_eq u plainZeroIndex]
    exact Lp.memLp _
  have hfD : sliceDissipation K f ≠ ⊤ := by
    change sliceDissipation K u.toEnergy.representative ≠ ⊤
    rw [sliceDissipation_plainRepresentative]
    finiteness
  obtain ⟨hLin, hParticle⟩ := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy hf
  have hFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top hfD hParticle)) hLin
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hCfin hFin) (hBound hf hf₂ hfD)
  rw [ENNReal.toReal_mul, hDiag] at h
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h'
end KineticTheory.Boltzmann.AMUXY.AA
