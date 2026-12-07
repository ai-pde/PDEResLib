import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalIterationLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEnergySpace

/-! # Lifting the strong iteration limit to the local solution class -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option maxHeartbeats 720000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A square-integrable path in the real dissipative space gives velocity dissipation for its
image in the energy space. -/
private theorem hasVelocityDissipation_of_real_timeL2 {s γ k T A : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) (hγ : k ≤ k + γ / 2)
    (U : Lp Y[s, m₀, k + γ / 2] 2 (volume.restrict (Ioo 0 T))) (hU : ‖U‖ ^ 2 < A) :
    let ν := volume.restrict (Ioo 0 T)
    let I := realPhaseInclusion m₀ hs₀ hγ
    let Z := I.compLpL 2 ν U
    HasVelocityDissipation s γ T (fun t => (Z t).val) A := by
  intro ν I Z
  let F (t : ℝ) := (U t).val
  have hF : MemLp F 2 ν :=
    (Submodule.subtypeL (WeightedJet.realSubmodule s m₀ (k + γ / 2))).comp_memLp' (Lp.memLp U)
  refine ⟨F, hF, ?_, ?_⟩
  · filter_upwards [I.coeFn_compLpL U] with t ht a
    have hZ : Z t = I (U t) := ht
    change ∀ᵐ x : Position ∂volume, ((U t).val.component a x).toDistribution =
      ((Z t).val.component a x).toDistribution
    rw [hZ]
    exact ((U t).val.toDistribution_component_inclusion hs₀ hγ a).mono fun _ hx => hx.symm
  · change (∫ t, ‖U t‖ ^ 2 ∂ν) < A
    exact (L2NormSq.norm_sq_eq_integral U).symm.trans_lt hU

set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The contraction only needs strong convergence of the zeroth spatial
component at the lower weight. Weak compactness retains the full
solution and dissipation spaces at the original weight. -/
theorem exists_localSolution_of_frozen_cauchy {K : CollisionKernel 3}
    {s γ k l T δ M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hl : 9 / 2 < derivativeWeight m₀ l none) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hlk : l ≤ k) (hM : 0 ≤ M) (hMδ : M ^ 2 < δ ^ 2)
    (f₀ : WeightedJet 0 m₀ k) (f : ℕ → ℝ → WeightedJet 0 m₀ k) :
    let ν := volume.restrict (Ioo 0 T)
    let hγ' : k ≤ k + γ / 2 := by linarith
    let L := realPhaseInclusion m₀ hs₀ (hlk.trans hγ')
    let I := realPhaseInclusion m₀ hs₀ hγ'
    let P := ((realTopComponent m₀ l).comp L).compLpL 2 ν
    ∀ u : ℕ → Lp Y[s, m₀, k + γ / 2] 2 ν,
      (∀ n, FrozenWeakEquation K T (f n) (f (n + 1)) f₀) →
      (∀ n, ∀ᵐ t ∂ν, (f n t).SameTopCoeffs (timeL2Value (u n) t).val) →
      (∀ n, ∀ᵐ t ∂ν, (f n t).HasNonnegativeDensity) →
      (∀ n, ‖u n‖ ≤ M) →
      (∀ n, ∀ᵐ t ∂ν, ‖I.compLpL 2 ν (u n) t‖ ≤ δ) →
      CauchySeq (fun n => P (u n)) →
      ∃ F : ℝ → WeightedJet 0 m₀ k, IsLocalSolution K s γ T δ f₀ F := by
  intro ν hγ' L I P u hEq hRep hPos hB hδ hU
  let V := Y[s, m₀, k + γ / 2]
  letI : InnerProductSpace ℝ V := WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)
  letI : CompleteSpace V := WeightedJet.realSubmoduleCompleteSpace s m₀ (k + γ / 2)
  obtain ⟨U, ht, hUM, hUδ⟩ := exists_iteration_lift_of_cauchy P I hU hB hδ
  let g₀ := WeightedJet.inclusion le_rfl hlk f₀
  let g (n : ℕ) (t : ℝ) := (L (u n t)).val
  let z (t : ℝ) := (L (U t)).val
  let Z := I.compLpL 2 ν U
  let F (t : ℝ) := (Z t).val
  have hg (n : ℕ) : MemLp (g n) 2 ν := ((Submodule.subtypeL _).comp L).comp_memLp' (Lp.memLp (u n))
  have hz : MemLp z 2 ν := ((Submodule.subtypeL _).comp L).comp_memLp' (Lp.memLp U)
  have hF₂ : MemLp F 2 ν :=
    (Submodule.subtypeL (WeightedJet.realSubmodule 0 m₀ k)).comp_memLp' (Lp.memLp Z)
  have hUp : ∀ᵐ t ∂ν, ‖F t‖ ≤ δ := hUδ
  have hF : MemLp F ⊤ ν := memLp_top_of_bound hF₂.1 δ hUp
  have hFn : eLpNorm F ⊤ ν ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound hUp
  have hFrep : ∀ᵐ t ∂ν, (z t).SameTopCoeffs (F t) := by
    filter_upwards [I.coeFn_compLpL U] with t ht'
    have htI : F t = (I (U t)).val := congrArg Subtype.val ht'
    rw [htI]
    intro n
    exact ((U t).val.toDistribution_coeff_inclusion hs₀ (hlk.trans hγ') none n).trans
      ((U t).val.toDistribution_coeff_inclusion hs₀ hγ' none n).symm
  have hgRep (n : ℕ) : ∀ᵐ t ∂ν, (g n t).SameTopCoeffs (f n t) := by
    filter_upwards [hRep n] with t ht' i
    exact ((u n t).val.toDistribution_coeff_inclusion hs₀ (hlk.trans hγ') none i).trans (ht' i).symm
  have hg₀ : g₀.SameTopCoeffs f₀ := fun n => f₀.toDistribution_coeff_inclusion le_rfl hlk none n
  have hgEq (n : ℕ) : FrozenWeakEquation K T (g n) (g (n + 1)) g₀ :=
    (frozenWeakEquation_iff_of_sameTopCoeffs hK hk hs hγ.le hγ₁ hkin hl
      (hgRep n) (hgRep (n + 1)) hg₀).mpr (hEq n)
  have hgPos (n : ℕ) : ∀ᵐ t ∂ν, (g n t).HasNonnegativeDensity := by
    filter_upwards [hgRep n, hPos n] with t hr hp
    exact (WeightedJet.hasNonnegativeDensity_iff_of_sameTopCoeffs hr).mpr hp
  have hLp (v : Lp V 2 ν) (hv : MemLp (fun t => (L (v t)).val) 2 ν) :
      P v = (WeightedJet.memLp_top_component hv).toLp _ := by
    apply Lp.ext
    exact (((realTopComponent m₀ l).comp L).coeFn_compLpL v).trans
      (WeightedJet.memLp_top_component hv).coeFn_toLp.symm
  have hLim : Tendsto (fun n => (WeightedJet.memLp_top_component (hg n)).toLp _) atTop
      (𝓝 ((WeightedJet.memLp_top_component hz).toLp _)) := by
    simpa only [hLp U hz, show ∀ n, P (u n) = (WeightedJet.memLp_top_component (hg n)).toLp _
      from fun n => hLp (u n) (hg n)] using ht
  have hDiss : HasVelocityDissipation s γ T F (δ ^ 2) :=
    hasVelocityDissipation_of_real_timeL2 hs₀ hγ' U
      ((pow_le_pow_left₀ (norm_nonneg _) hUM 2).trans_lt hMδ)
  exact ⟨F, isLocalSolution_of_strong_iteration_limit hK hfwd hk hkin hs₀ hs hγ hγ₁ hl hw
    g₀ f₀ hg₀ g z F hg hz hgEq hgPos hLim hFrep hF (ae_of_all _ fun t => (Z t).property)
    hFn hDiss⟩

end KineticTheory.Boltzmann.AMSY
