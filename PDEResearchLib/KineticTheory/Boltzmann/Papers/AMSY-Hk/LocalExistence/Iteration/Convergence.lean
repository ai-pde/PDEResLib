import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.Profiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.PhaseEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.Solution

/-! # Real representatives and the strong zeroth-component limit -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped ProjectedSpace

local notation "Y[" s "," m "," k "]" => PhaseSobolev.realSubmodule s m k
local notation "μ" => (volume : Measure Position)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

theorem exists_real_timeL2 {s k : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    {F : ℝ → PhaseSobolev s m₀ k} (hF : MemLp F 2 ν) (hR : ∀ᵐ t ∂ν, (F t).IsReal) :
    ∃ u : Lp Y[s, m₀, k] 2 ν, (fun t => (timeL2Value u t).val) =ᵐ[ν] F := by
  letI : InnerProductSpace ℝ (PhaseSobolev s m₀ k) :=
    InnerProductSpace.rclikeToReal ℂ (PhaseSobolev s m₀ k)
  let Y := PhaseSobolev.realSubmodule s m₀ k
  let P := Y.orthogonalProjectionOnto
  have hP := P.comp_memLp' hF
  refine ⟨hP.toLp _, ?_⟩
  filter_upwards [hP.coeFn_toLp, hR] with t ht hr
  exact (congrArg Subtype.val ht).trans (Y.starProjection_eq_self_iff.mpr hr)

/-- If `∀ z, P z = S (J z)` and the map `fun n => J.compLpL 2 ν (u n)` is a Cauchy sequence, then
the map `fun n => P.compLpL 2 ν (u n)` is a Cauchy sequence. -/
private theorem cauchySeq_compLpL_of_factorization {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure ℝ} (P : E →L[ℝ] G) (J : E →L[ℝ] F) (S : F →L[ℝ] G)
    (h : ∀ z, P z = S (J z)) {u : ℕ → Lp E 2 ν}
    (hc : CauchySeq (fun n => J.compLpL 2 ν (u n))) :
    CauchySeq (fun n => P.compLpL 2 ν (u n)) := by
  have hP (v : Lp E 2 ν) : P.compLpL 2 ν v = S.compLpL 2 ν (J.compLpL 2 ν v) := by
    apply Lp.ext
    filter_upwards [P.coeFn_compLpL v, J.coeFn_compLpL v,
      S.coeFn_compLpL (J.compLpL 2 ν v)] with t hp hj hs
    exact hp.trans ((h (v t)).trans ((congrArg S hj.symm).trans hs.symm))
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have ht := (S.compLpL 2 ν).continuous.continuousAt.tendsto.comp hv
  change Tendsto (fun n => S.compLpL 2 ν (J.compLpL 2 ν (u n))) atTop
    (𝓝 (S.compLpL 2 ν v)) at ht
  have ht' : Tendsto (fun n => P.compLpL 2 ν (u n)) atTop (𝓝 (S.compLpL 2 ν v)) := by
    simpa only [hP] using ht
  exact ht'.cauchySeq

set_option maxHeartbeats 1600000 in
/-- Strong convergence of the lower test field yields strong convergence
of the Fourier coefficients used in the separated weak equation. -/
theorem cauchySeq_topComponent_of_lower {s k l d e : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    (hs : 0 ≤ s) (hl : l ≤ k) (hde : d ≤ e) (he : e ≤ derivativeWeight m₀ k none)
    (hld : derivativeWeight m₀ l none ≤ d) (u : ℕ → Lp Y[s, m₀, k] 2 ν) :
    let L := realPhaseInclusion m₀ hs hl
    let P := ((realTopComponent m₀ l).comp L).compLpL 2 ν
    let J := ((realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ).comp
      ((lowerPhaseEnergyComponent he).comp (Submodule.subtypeL (PhaseSobolev.realSubmodule s m₀ k)))
    CauchySeq (fun n => J.compLpL 2 ν (u n)) → CauchySeq (fun n => P (u n)) := by
  intro L P J hc
  let R : Hᵣ s d →L[ℝ] H 0 (derivativeWeight m₀ l none) 2 :=
    ((spatialCollisionWeakInclusion hs hld).restrictScalars ℝ).comp (Submodule.subtypeL _)
  let S := R.compLpL 2 μ
  have hEq (z : Y[s, m₀, k]) : S (J z) = realTopComponent m₀ l (L z) := by
    have hcomp : J z = lowerPhaseEnergyComponent (hde.trans he) z.val :=
      lowerPhaseEnergyComponent_weight_comp hde he z.val z.property
    apply Lp.ext
    rw [hcomp]
    let a := lowerPhaseEnergyComponent (hde.trans he) z.val
    filter_upwards [R.coeFn_compLpL a,
      ae_lowerRealPhaseComponent none (hde.trans he) z.property,
      z.val.toDistribution_derivative_inclusion hs hl none] with x hx ha hi
    change S a x = ((L z).val.derivative none) x
    rw [hx]
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change (spatialCollisionWeakInclusion hs hld (a x).val).toDistribution =
      ((L z).val.derivative none x).toDistribution
    rw [toDistribution_spatialCollisionWeakInclusion]
    exact ha.trans hi.symm
  exact cauchySeq_compLpL_of_factorization ((realTopComponent m₀ l).comp L) J S
    (fun z => (hEq z).symm) hc

end KineticTheory.Boltzmann.AMSY
