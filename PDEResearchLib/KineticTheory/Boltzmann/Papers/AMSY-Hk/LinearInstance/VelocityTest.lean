import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionUpper

/-! # Moving the velocity weight to the forward collision test -/

open PDEResLib MeasureTheory
open scoped NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ s w 2`. -/
local notation "H[" s "," w "]" => WeightedBesselPotentialSpace V ℂ s w 2
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w

open scoped PhaseReal

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The complex-linear change of velocity weight between the specified weighted Sobolev spaces. -/
private def forwardVelocityReweightComplex {s t p r : ℝ} (hst : s ≤ t) :
    H[t, p] →L[ℂ] H[s, r] :=
  let A := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ t p 2).toContinuousLinearEquiv
  let B := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s r 2).symm.toContinuousLinearEquiv
  B.toContinuousLinearMap.comp ((BesselPotentialSpace.inclusion ℂ hst).comp A.toContinuousLinearMap)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t`, then `(forwardVelocityReweightComplex (r := r) hst u).toDistribution` equals
`TemperedDistribution.smulLeftCLM ℂ (bracketWeight (p - r)) u.toDistribution`. -/
private theorem forwardVelocityReweightComplex_distribution {s t p r : ℝ} (hst : s ≤ t)
    (u : H[t, p]) :
    (forwardVelocityReweightComplex (r := r) hst u).toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (bracketWeight (p - r)) u.toDistribution := by
  change (WeightedBesselPotentialSpace.ofBessel
    (BesselPotentialSpace.inclusion ℂ hst (WeightedBesselPotentialSpace.toBessel u)) :
      H[s, r]).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_ofBessel,
    BesselPotentialSpace.toDistribution_inclusion,
    WeightedBesselPotentialSpace.toDistribution_toBessel,
    smulLeftCLM_bracketWeight_smulLeftCLM_bracketWeight, ← sub_eq_add_neg]

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Reweight the real velocity test by `⟨v⟩^(p-r)` while lowering its Sobolev order.
For the forward collision this puts the surplus polynomial weight in the test slot. -/
def forwardVelocityReweight {s t p r : ℝ} (hst : s ≤ t) : R[t, p] →L[ℝ] R[s, r] :=
  let A := forwardVelocityReweightComplex (p := p) (r := r) hst
  let L : R[t, p] →L[ℝ] H[s, r] :=
    { toFun := fun f => A f.val
      map_add' := fun f g => A.map_add f.val g.val
      map_smul' := fun c f => A.map_smul (c : ℂ) f.val
      cont := A.continuous.comp continuous_subtype_val }
  (projectRealVelocity s r).comp L

set_option maxHeartbeats 725000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t`, then `(forwardVelocityReweight (r := r) hst u).val.toDistribution` equals
`TemperedDistribution.smulLeftCLM ℂ (bracketWeight (p - r)) u.val.toDistribution`. -/
theorem forwardVelocityReweight_distribution {s t p r : ℝ} (hst : s ≤ t) (u : R[t, p]) :
    (forwardVelocityReweight (r := r) hst u).val.toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (bracketWeight (p - r)) u.val.toDistribution := by
  let A := forwardVelocityReweightComplex (p := p) (r := r) hst
  have h := forwardVelocityReweightComplex_distribution (r := r) hst u.val
  have hReal : (A u.val).toDistribution.IsReal := by
    rw [h]
    rw [← temperedConjugation_eq_self_iff]
    have hbr (v : V) : star (bracketWeight (p - r) v) = bracketWeight (p - r) v :=
      Complex.conj_ofReal _
    rw [temperedConjugation_smulLeftCLM (hasTemperateGrowth_bracketWeight _) hbr,
      temperedConjugation_eq_self_iff.mpr u.property]
  change (projectRealVelocity s r (A u.val)).val.toDistribution = _
  rw [projectRealVelocity_val_of_isReal hReal]
  exact h

/-- The collision form pulled back in its argument slots by continuous linear maps. -/
private def forwardPrecomposeCollisionSlots {F G H X Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : F →L[ℝ] G →L[ℝ] H →L[ℝ] ℂ) (I : X →L[ℝ] G) (J : Y →L[ℝ] H) :
    F →L[ℝ] X →L[ℝ] Y →L[ℝ] ℂ :=
  let S := (ContinuousLinearMap.compL ℝ Y H ℂ).flip J
  let T := (ContinuousLinearMap.compL ℝ X G (Y →L[ℝ] ℂ)).flip I
  (T.comp (S.postcomp G)).comp Q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Proposition 2.2 with the velocity-weight shift placed in the test.
The solution input uses order `s`, and the higher velocity weight is in
the viscous test input. -/
theorem exists_forwardTestVelocity_pairing {K : CollisionKernel 3} {s γ w p m : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hm : 0 ≤ m)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hp : γ / 2 - m + 2 * w ≤ p) :
    let d := γ / 2 + 2 * s + m
    let a := max (m - γ / 2) 0 + γ + 2 * s
    ∃ Q : weightedLpIntersection V volume a 0 →L[ℝ] R[s, d] →L[ℝ] R[1, p] →L[ℝ] ℂ,
      ∀ f g φ : 𝓢(V, ℝ),
        Q (weightedSchwartzToIntersection a 0 f)
          (WeightedBesselPotentialSpace.ofRealSchwartzₗ s d g)
          (WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 p φ) =
          weakCollision K f g (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w))
            (SchwartzMap.postcompCLM Complex.ofRealCLM φ)) := by
  intro d a
  have h := exists_weakCollision_weighted_extension (m := m) (σ := 0)
    hK hfwd hs hs₁ hγ hm (by linarith) hs.le hkin
  dsimp only at h
  obtain ⟨_, _, Q, _, hQ⟩ := h
  let v := γ / 2 - m
  let A := realVelocityInclusion (s := 1) le_rfl hp
  let hs₂ : s - 0 ≤ 1 := by linarith
  let hss : s + 0 ≤ s := by linarith
  let R := forwardVelocityReweight (p := v + 2 * w) (r := v) hs₂
  let I := realVelocityInclusion (w := d) hss le_rfl
  let J := R.comp A
  refine ⟨forwardPrecomposeCollisionSlots Q I J, fun f g φ => ?_⟩
  let ψ := weightedSchwartzCLM (2 * w) φ
  let φc := SchwartzMap.postcompCLM Complex.ofRealCLM φ
  let ψc := SchwartzMap.postcompCLM Complex.ofRealCLM ψ
  have hψ : ψc = SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) φc := by
    ext x
    simp only [ψc, ψ, φc, SchwartzMap.postcompCLM_apply, weightedSchwartzCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      bracketWeight, bracket_rpow_eq, smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  have hJ : J (WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 p φ) =
      WeightedBesselPotentialSpace.ofRealSchwartzₗ (s - 0) v ψ := by
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.toDistribution_injective
    have ha : A (WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 p φ) =
        WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 (v + 2 * w) φ :=
      realVelocityInclusion_of_schwartz le_rfl hp φ
    change (R (A (WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 p φ))).val.toDistribution =
      (WeightedBesselPotentialSpace.ofSchwartz ψc : H[s - 0, v]).toDistribution
    rw [ha, forwardVelocityReweight_distribution]
    change TemperedDistribution.smulLeftCLM ℂ (bracketWeight (v + 2 * w - v))
      (WeightedBesselPotentialSpace.ofSchwartz φc : H[1, v + 2 * w]).toDistribution = _
    rw [WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz,
      show v + 2 * w - v = 2 * w by ring, hψ,
      smulLeftCLM_coe_schwartz (hasTemperateGrowth_bracketWeight _)]
  have hI : I (WeightedBesselPotentialSpace.ofRealSchwartzₗ s d g) =
      WeightedBesselPotentialSpace.ofRealSchwartzₗ (s + 0) d g :=
    realVelocityInclusion_of_schwartz hss le_rfl g
  change Q _ (I (WeightedBesselPotentialSpace.ofRealSchwartzₗ s d g))
    (J (WeightedBesselPotentialSpace.ofRealSchwartzₗ 1 p φ)) = _
  rw [hI, hJ, hQ]
  exact congrArg (fun η : 𝓢(V, ℂ) => weakCollision K f g η) hψ

/-- Weight allocation in Proposition 2.2 for the zeroth and second spatial energy tests.
On the zeroth test put the undifferentiated partner in the common spatial weight.
On the second test both inputs can use the common weight after spatial integration by parts. -/
theorem forward_collision_weight_allocation {s γ k m : ℝ}
    (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hm₁ : 1 < m) (hmₛ : 4 * s < m)
    (hk : 5 ≤ k - 2 * m) (j : ℝ) (hj : j = 0 ∨ j = 2) :
    let w := k - j * m
    let b := max (w - 3 * m + γ / 2) 0
    0 ≤ b ∧
      γ / 2 - b + 2 * w ≤ w + 3 * m ∧
      γ / 2 + 2 * s + b ≤ k + γ / 2 - 2 * m ∧
      max (b - γ / 2) 0 + γ + 2 * s + 3 / 2 < k + γ / 2 - j * m := by
  intro w b
  have hj₀ : 0 ≤ j := hj.elim (fun h => h.ge) (fun h => by linarith)
  have hj₂ : j ≤ 2 := hj.elim (fun h => by linarith) (fun h => h.le)
  have hw₀ : w ≤ k := sub_le_self _ (mul_nonneg hj₀ (by linarith))
  have hw₂ : k - 2 * m ≤ w := sub_le_sub_left (mul_le_mul_of_nonneg_right hj₂ (by linarith)) _
  have hγs : γ / 2 + 2 * s ≤ m := by linarith
  have hmarg : γ / 2 + 2 * s + 3 / 2 < 3 * m := by linarith
  refine ⟨le_max_right _ _, ?_, ?_, ?_⟩
  · linarith [le_max_left (w - 3 * m + γ / 2) 0]
  · have h : b ≤ k - 2 * m - 2 * s := max_le
      (by linarith) (by linarith : (0 : ℝ) ≤ k - 2 * m - 2 * s)
    linarith
  · have h : b - γ / 2 ≤ max (w - 3 * m) 0 := by
      dsimp only [b]
      rcases le_total (w - 3 * m + γ / 2) 0 with h | h
      · rw [max_eq_right h]
        exact (by linarith : 0 - γ / 2 ≤ (0 : ℝ)).trans (le_max_right _ _)
      · rw [max_eq_left h]
        linarith [le_max_left (w - 3 * m) 0]
    have h' : max (b - γ / 2) 0 ≤ max (w - 3 * m) 0 := max_le h (le_max_right _ _)
    have h'' : max (w - 3 * m) 0 < w - (γ / 2 + 2 * s + 3 / 2) := by
      apply max_lt
      · linarith
      · linarith
    have he : w = k - j * m := rfl
    linarith

end KineticTheory.Boltzmann.AMSY
