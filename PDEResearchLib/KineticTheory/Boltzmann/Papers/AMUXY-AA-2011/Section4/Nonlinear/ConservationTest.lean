import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.ComponentForms
/-! # The undifferentiated quadratic work on collision invariants -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "P" => PlainCollisionGraph
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => FixedDissipation
private theorem fixedZeroCollision_invariantTensor {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ)
    (F : FixedComponentForms hK ℓ 0 (⟨0, (derivativeOrders n n).zero_mem⟩ : Ix _))
    (u : W K n ℓ) (i : HydroIdx 3) (c : Z) (v : P K)
    (hv : v.toEnergy.representative =ᵐ[volume] fun z : Phase => c z.1 * macroBasisSchwartz i z.2) :
    F.Q u u v = 0 := by
  let ψ := macroBasisSchwartz i
  choose L hL using fun c : Z => exists_plainCollisionGraph_tensor hK c ψ
  have hSame : L c = v := PhaseDissipationSpace.toEnergy_injective
    (PhaseSobolevSpace.ext_ae ((hL c).trans hv.symm))
  have hCont : Continuous L := by
    apply continuous_iff_seqContinuous.2
    intro cs c hc
    apply tendsto_graph_of_coordinates
    · intro a
      have h (d : Z) := (plainCollisionGraph_tensor_coordinates hK d (L d) a ψ (hL d)).1
      simp only [Function.comp_apply, h]
      exact ((continuous_macroTensorLp.comp
        (continuous_id.prodMk (continuous_const (y := ψ.toLp 2 volume)))).tendsto c).comp hc
    · intro a
      have h (d : Z) := (plainCollisionGraph_tensor_coordinates hK d (L d) a ψ (hL d)).2
      simp only [Function.comp_apply, h]
      exact ((continuous_macroTensorLp.comp
        (continuous_id.prodMk
          (continuous_const (y := (hK.schwartzToVelocityDissipation ψ).val.snd)))
        ).tendsto c).comp hc
  rw [← hSame]
  let A := {φ : V → ℝ // HasCompactSupport φ ∧ ContDiff ℝ ∞ φ}
  let j (d : A) : Z := (d.2.2.continuous.memLp_of_hasCompactSupport d.2.1).toLp d.val
  have hD : DenseRange j := dense_range_toLp_of_hasCompactSupport (by norm_num)
  refine hD.induction_on (p := fun c => F.Q u u (L c) = 0) c
    (isClosed_eq ((F.Q u u).continuous.comp hCont) continuous_const) ?_
  intro d
  let ρ : S := d.2.1.toSchwartzMap d.2.2
  let x := fixedToPlain hK hℓ u
  let f := x.toEnergy.representative
  have hf : Measurable f := measurable_plainRepresentative x
  have hfin : MemLp f 2 volume ∧ sliceDissipation K f ≠ ⊤ := by
    change MemLp x.toEnergy.representative 2 volume ∧
      sliceDissipation K x.toEnergy.representative ≠ ⊤
    rw [sliceDissipation_plainRepresentative, ← plainCollisionGraph_component_eq x plainZeroIndex]
    exact ⟨Lp.memLp _, ENNReal.pow_ne_top enorm_ne_top⟩
  have hv' : (fun z : Phase => (j d) z.1) =ᵐ[volume] fun z => ρ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq (MemLp.coeFn_toLp _)
  have hv := (hL (j d)).trans (hv'.mul (EventuallyEq.rfl (f := fun z : Phase => ψ z.2)))
  have hψ : (ψ : V → ℝ) = macroProj 0 1 (macroBasis 0 1 i) := by
    funext v
    rw [macroProj_macroBasis one_pos (by decide : 0 < 3), macroBasisSchwartz_apply]
  exact (fixedZeroCollision_tensor hK (hhard.trilinear_range hK) hℓ F.Q F.nonlinear_core u u
    ρ ψ d.2.1 _ hv hf hf (fixedToPlain_representative hK hℓ u).symm
    (fixedToPlain_representative hK hℓ u).symm).trans
    (hK.physicalCollisionMoments_eq_zero (hhard.trilinear_range hK)
      hf hfin.1 hfin.2 ρ ψ hψ).2
/-- The zero-order nonlinear collision contributes only the microscopic part of the test. -/
theorem fixedZeroCollision_macro_eq_zero {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ)
    (F : FixedComponentForms hK ℓ 0 (⟨0, (derivativeOrders n n).zero_mem⟩ : Ix _))
    (u : W K n ℓ) :
    let R := spatialDissipationRestriction hK (fun _ _ => hℓ)
    let y := spatialMacroPart hK (R u)
    F.Q u u (spatialOrderZeroCLM n y) = 0 := by
  intro R y
  let r := R u
  let c (i : HydroIdx 3) := spatialEnergyMomentCLM (macroBasisSchwartz i)
    ⟨0, (derivativeOrders n 0).zero_mem⟩ r.toEnergy
  choose L hL using fun i : HydroIdx 3 =>
    exists_plainCollisionGraph_tensor hK (c i) (macroBasisSchwartz i)
  have hRep : (spatialOrderZeroCLM n y).toEnergy.representative =ᵐ[volume]
      fun z => ∑ i, c i z.1 * macroBasisSchwartz i z.2 := by
    rw [spatialOrderZeroCLM_representative]
    refine (hK.exists_spatialMacroProjection_graph r).choose_spec.1.trans ?_
    have he (i : HydroIdx 3) : (fun z : Phase => c i z.1) =ᵐ[volume]
        fun z => velocityMoment volume r.toEnergy.representative (macroBasisSchwartz i) z.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq
        (spatialEnergyMomentCLM_zero_apply_ae r.toEnergy (macroBasisSchwartz i))
    filter_upwards [ae_all_iff.2 he] with z hz
    simp only [phaseMacroProjection, macroProj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz i, macroBasisSchwartz_apply]
    simp only [velocityMoment, macroBasisSchwartz_apply]
  have hSum : spatialOrderZeroCLM n y = ∑ i, L i := by
    apply PhaseDissipationSpace.toEnergy_injective
    apply PhaseSobolevSpace.ext_ae
    have he (v : P K) := plainCollisionGraph_component_eq v plainZeroIndex
    simp_rw [← he]
    change ⇑(phaseComponentCLM plainZeroIndex (spatialOrderZeroCLM n y).toEnergy) =ᵐ[volume]
      ⇑(phaseComponentCLM plainZeroIndex (∑ i, L i).toEnergy)
    rw [map_sum, map_sum]
    have he' (i : HydroIdx 3) := (EventuallyEq.of_eq (he (L i))).trans (hL i)
    refine ((EventuallyEq.of_eq (he _)).trans hRep).trans ?_
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i => (L i).toEnergy.components plainZeroIndex),
      ae_all_iff.2 he'] with z hz hzi
    change _ = (∑ i, (L i).toEnergy.components plainZeroIndex) z
    rw [hz, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hzi i).symm
  rw [hSum, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    fixedZeroCollision_invariantTensor hK hhard hℓ F u i _ _ (hL i)
end KineticTheory.Boltzmann.AMUXY.AA
