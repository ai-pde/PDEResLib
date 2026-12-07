import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedCollision

/-! # Identifying the velocity profiles in the difference estimate -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Passing from the top Fourier coefficient to its velocity distribution commutes with
subtraction. -/
private theorem toDistribution_topCoeff_sub {m₀ : ℝ≥0} {s k : ℝ}
    (f g : WeightedJet s m₀ k) (n : Fin 3 → ℤ) :
    let A := (phaseFourierCoeff s (derivativeWeight m₀ k none) n).comp
      (WeightedJet.component (s := s) (m₀ := m₀) (k := k) none)
    (A (f - g)).toDistribution = (A f).toDistribution - (A g).toDistribution := by
  intro A
  exact (congrArg WeightedBesselPotentialSpace.toDistribution (A.map_sub f g)).trans
    (WeightedBesselPotentialSpace.toDistribution_sub _ _)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtraction preserves agreement of the top Fourier coefficients of two pairs of jets. -/
theorem WeightedJet.SameTopCoeffs.sub {m₀ : ℝ≥0} {s t k l : ℝ}
    {f f' : WeightedJet s m₀ k} {g g' : WeightedJet t m₀ l}
    (h : f.SameTopCoeffs g) (h' : f'.SameTopCoeffs g') :
    (f - f').SameTopCoeffs (g - g') := by
  intro n
  exact (toDistribution_topCoeff_sub f f' n).trans
    ((congrArg₂ (· - ·) (h n) (h' n)).trans (toDistribution_topCoeff_sub g g' n).symm)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The phase test and the bounded background preserve the same velocity
distribution when the fields share their Fourier coefficients. -/
theorem ae_lowerBackgroundComponent_eq_inclusion {m₀ : ℝ≥0} {s k l d : ℝ}
    (hs : 0 ≤ s) (hd : d ≤ k - 2 * (m₀ : ℝ)) (hl : d ≤ derivativeWeight m₀ l none)
    {f : WeightedJet 0 m₀ k} {F : WeightedJet s m₀ l}
    (hf : f.IsReal) (hF : F.IsReal) (h : f.SameTopCoeffs F) :
    ∀ᵐ x ∂μ, lowerBackgroundComponent hd f x =
      realVelocityInclusion hs le_rfl (lowerPhaseEnergyComponent hl F x) := by
  filter_upwards [ae_lowerBackgroundComponent hd hf, ae_lowerRealPhaseComponent none hl hF,
    h.ae_component_toDistribution_eq none] with x h₁ h₂ he
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change (lowerBackgroundComponent hd f x).val.toDistribution =
    (spatialCollisionWeakInclusion hs le_rfl (lowerPhaseEnergyComponent hl F x).val).toDistribution
  rw [toDistribution_spatialCollisionWeakInclusion, h₁, h₂, he]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `t ≤ s`, `w ≤ r`, `w ≤ k - 2 * (m₀ : ℝ)`, `r ≤ derivativeWeight m₀ l none`, `f.IsReal`,
`F.IsReal`, and `f.SameTopCoeffs F`. Then for almost every `x` with respect to `μ`, the norm of
`spatialCollisionWeakInclusion hst hwr (lowerPhaseEnergyComponent hj F x).val` is bounded above by
`lowerBackgroundBound t hb * ‖f‖`. -/
theorem ae_norm_lowerPhaseEnergyComponent_le {m₀ : ℝ≥0} {s t k l w r : ℝ}
    (hst : t ≤ s) (hwr : w ≤ r) (hb : w ≤ k - 2 * (m₀ : ℝ))
    (hj : r ≤ derivativeWeight m₀ l none)
    {f : WeightedJet t m₀ k} {F : WeightedJet s m₀ l}
    (hf : f.IsReal) (hF : F.IsReal) (h : f.SameTopCoeffs F) :
    ∀ᵐ x ∂μ, ‖spatialCollisionWeakInclusion hst hwr (lowerPhaseEnergyComponent hj F x).val‖ ≤
      lowerBackgroundBound t hb * ‖f‖ := by
  let G := lowerBackgroundComponent hb f
  have hBound : ∀ᵐ x ∂μ, ‖G x‖ₑ ≤ eLpNormEssSup (⇑G) μ := ae_le_eLpNormEssSup
  filter_upwards [ae_lowerBackgroundComponent hb hf, ae_lowerRealPhaseComponent none hj hF,
    h.ae_component_toDistribution_eq none, hBound] with x h₁ h₂ he hb'
  have hx : spatialCollisionWeakInclusion hst hwr (lowerPhaseEnergyComponent hj F x).val =
      (G x).val := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [toDistribution_spatialCollisionWeakInclusion, h₂, h₁, he]
  rw [hx]
  have hN : ‖G x‖ ≤ ‖G‖ := by
    have h := ENNReal.toReal_mono (Lp.memLp G).eLpNorm_ne_top hb'
    simpa only [Lp.norm_def, eLpNorm_exponent_top, toReal_enorm] using h
  exact hN.trans (lowerBackgroundComponent_norm_le hb f)

set_option maxHeartbeats 760000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ derivativeWeight m₀ k none`, then for almost every `x` with respect to `μ`,
`lowerPhaseEnergyComponent hw (maxwellianState s m₀ k) x` equals
`WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) s w (stdMaxwellianPowerRealSchwartz 3 1
one_pos)`. -/
theorem ae_lowerPhaseEnergyComponent_maxwellian {m₀ : ℝ≥0} {s k w : ℝ}
    (hw : w ≤ derivativeWeight m₀ k none) :
    ∀ᵐ x ∂μ, lowerPhaseEnergyComponent hw (maxwellianState s m₀ k) x =
      WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) s w
        (stdMaxwellianPowerRealSchwartz 3 1 one_pos) := by
  let d := derivativeWeight m₀ k none
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let F := maxwellianState s m₀ k
  let B : H s d 2 := WeightedBesselPotentialSpace.ofSchwartz
    (M.postcompCLM Complex.ofRealCLM)
  have hm : ∀ᵐ x ∂μ, maxwellianPhaseAt s d x = B := (memLp_const B).coeFn_toLp
  filter_upwards [ae_lowerRealPhaseComponent none hw (maxwellianState_isReal s m₀ k), hm]
    with x h₁ hx
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change ((lowerPhaseEnergyComponent hw F x).val).toDistribution =
    (WeightedBesselPotentialSpace.ofSchwartz
      (M.postcompCLM Complex.ofRealCLM) : H s w 2).toDistribution
  rw [h₁, maxwellianState_component_none, hx,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  exact WeightedBesselPotentialSpace.toDistribution_ofSchwartz (m := s) (ℓ := d) (p := 2) _

set_option maxHeartbeats 650000 in
/-- Assume `r ≤ s`, `s ≤ t`, `a ≤ b`, and `b ≤ c`. Then `(realVelocityInclusion hrs hab).compLpL 2
μ ((realVelocityInclusion hst hbc).compLpL 2 μ u)` equals `(realVelocityInclusion (hrs.trans hst)
(hab.trans hbc)).compLpL 2 μ u`. -/
theorem realVelocityInclusion_compLpL_comp {r s t a b c : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) (hab : a ≤ b) (hbc : b ≤ c) (u : Lp (Hᵣ t c) 2 μ) :
    (realVelocityInclusion hrs hab).compLpL 2 μ ((realVelocityInclusion hst hbc).compLpL 2 μ u) =
      (realVelocityInclusion (hrs.trans hst) (hab.trans hbc)).compLpL 2 μ u := by
  let A := realVelocityInclusion hrs hab
  let B := realVelocityInclusion hst hbc
  let C := realVelocityInclusion (hrs.trans hst) (hab.trans hbc)
  let v := B.compLpL 2 μ u
  change A.compLpL 2 μ v = C.compLpL 2 μ u
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL v, B.coeFn_compLpL u, C.coeFn_compLpL u] with x ha hb hc
  change v x = B (u x) at hb
  rw [ha, hb, hc]
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change (spatialCollisionWeakInclusion hrs hab (B (u x)).val).toDistribution =
    (spatialCollisionWeakInclusion (hrs.trans hst) (hab.trans hbc) (u x).val).toDistribution
  rw [toDistribution_spatialCollisionWeakInclusion, toDistribution_spatialCollisionWeakInclusion]
  exact toDistribution_spatialCollisionWeakInclusion hst hbc (u x).val

end KineticTheory.Boltzmann.AMSY
