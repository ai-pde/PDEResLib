import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalSpatialAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalCutoffForm

/-! # Localization absorbs the constant background term in the forward Gårding inequality -/

open PDEResLib MeasureTheory
open scoped NNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule 0 m k`. -/
local notation "Y[" m "," k "]" => WeightedJet.realSubmodule 0 m k
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "E[" m "," k "]" => forwardEnergySubmodule 0 m k

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Gaussian spatial cutoff followed by embedding back into the forward phase space. -/
private def forwardLocalizationInPhase {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) : Y[m₀, k] →L[ℝ] Y[m₀, k] :=
  let A := (gaussianSpatialEmbedding m₀ k).comp (gaussianSpatialCutoff R hk)
  let L : Y[m₀, k] →L[ℝ] WeightedJet 0 m₀ k :=
    { toFun := fun u => A u.val
      map_add' := fun u v => A.map_add u.val v.val
      map_smul' := fun r u => A.map_smul (r : ℂ) u.val
      cont := A.continuous.comp continuous_subtype_val }
  L.codRestrict (WeightedJet.realSubmodule 0 m₀ k) fun u =>
    gaussianEmbeddedCutoff_isReal R hk u.property

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Multiplication by the velocity cutoff in the real energy pivot. -/
def forwardLocalization {m₀ : ℝ≥0} {k : ℝ} (R : ℕ) (hk : 0 ≤ k - 2 * m₀) :
    E[m₀, k] →L[ℝ] E[m₀, k] :=
  let I := (realForwardEnergyEquiv 0 m₀ k).toContinuousLinearMap
  let J := (realForwardEnergyEquiv 0 m₀ k).symm.toContinuousLinearMap
  I.comp ((forwardLocalizationInPhase R hk).comp J)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Realize the cutoff output in the phase space before taking a physical moment. -/
theorem forwardLocalization_apply_energy {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : Y[m₀, k]) :
    let E := realForwardEnergyEquiv 0 m₀ k
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk u.val)
    forwardLocalization R hk (E u) = E ⟨z, gaussianEmbeddedCutoff_isReal R hk u.property⟩ := by
  intro E z
  let C := forwardLocalizationInPhase R hk
  exact congrArg (fun x => E (C x)) (E.symm_apply_apply u)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The localization is the same weighted pairing used by cutoff absorption in (E1). -/
theorem forwardLocalization_inner_eq {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (u : Y[m₀, k]) :
    let E := realForwardEnergyEquiv 0 m₀ k
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk u.val)
    ⟪forwardLocalization R hk (E u), E u⟫_ℝ =
      (⟪u.val.component none, z.component none⟫_ℂ +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪u.val.component (some (.inr ij)), z.component (some (.inr ij))⟫_ℂ).re := by
  intro E z
  let C := forwardLocalizationInPhase R hk
  have h : forwardLocalization R hk (E u) = E (C u) :=
    congrArg (fun x => E (C x)) (E.symm_apply_apply u)
  have hp : ⟪forwardLocalization R hk (E u), E u⟫_ℝ = ⟪E u, E (C u)⟫_ℝ :=
    (congrArg (fun x : E[m₀, k] => ⟪x, E u⟫_ℝ) h).trans (real_inner_comm _ _)
  exact hp.trans (inner_realForwardEnergyEquiv u (C u))

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The cutoff absorbs a fixed multiple of the pivot energy from the forward
linearization, including the positive rate of the exponential time weight. -/
theorem exists_forwardLocalization_absorption {s γ k c C : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 ≤ k - 2 * m₀) :
    let I := forwardDissipationToEnergy m₀ k hs hγ.le
    let J := WeightedJet.inclusion (s := 0) (t := s) (k := k + γ / 2)
      (l := k + γ / 2) hs le_rfl
    ∃ R : ℕ, ∃ M > (0 : ℝ),
      ∀ u : WeightedJet.realSubmodule s m₀ (k + γ / 2),
        C * ‖I u‖ ^ 2 ≤ c * (J u.val).energy + M * ⟪forwardLocalization R hk (I u), I u⟫_ℝ := by
  intro I J
  have h := exists_weightedSpatialCutoff_absorption (γ := γ) (c := c) (C := C) hγ hc hk
  dsimp only at h
  obtain ⟨R, M, hM, hCut⟩ := h
  refine ⟨R, M, hM, fun u => ?_⟩
  let v := forwardRealInclusion hs (show k ≤ k + γ / 2 by linarith) u
  have hv : WeightedJet.inclusion (s := 0) (t := 0) le_rfl
      (show k ≤ k + γ / 2 by linarith) (J u.val) = v.val :=
    WeightedJet.inclusion_comp_apply le_rfl hs
      (show k ≤ k + γ / 2 by linarith) le_rfl u.val
  let S (v : WeightedJet 0 m₀ k) : ℝ :=
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk v)
    (⟪v.component none, z.component none⟫_ℂ +
      ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ⟪v.component (some (.inr ij)), z.component (some (.inr ij))⟫_ℂ).re
  let B (x : WeightedJet 0 m₀ k) : Prop := C * x.energy ≤ c * (J u.val).energy + M * S x
  have hCutU : B v.val := (congrArg B hv).mp (hCut (J u.val))
  have hl : ‖I u‖ ^ 2 = v.val.energy := norm_sq_realForwardEnergyEquiv v
  have hr : ⟪forwardLocalization R hk (I u), I u⟫_ℝ = S v.val := forwardLocalization_inner_eq R hk v
  exact (congrArg (C * ·) hl).le.trans (hCutU.trans_eq
    (congrArg (fun x => c * (J u.val).energy + M * x) hr.symm))

end KineticTheory.Boltzmann.AMSY
