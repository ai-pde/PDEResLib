import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointProfileNorms

/-! # The real phase-space pivot represents the weighted density -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The space of square-integrable functions `Lp L 2 (volume : Measure Position)`. -/
local notation "P" => Lp L 2 (volume : Measure Position)

open scoped PhaseReal

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The lower-weight energy pivot on the original order-zero solution field. -/
def lowerRealPhasePivot {m₀ : ℝ≥0} {k w : ℝ} (hw : w ≤ derivativeWeight m₀ k none) :
    WeightedJet 0 m₀ k →L[ℝ] P :=
  ((velocitySignPivot 0 w le_rfl).compLpL 2 volume).comp (lowerPhaseEnergyComponent hw)

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ derivativeWeight m₀ k none` and `f.IsReal`, then for almost every `x : Position` with
respect to `volume`, for almost every `v : V` with respect to `volume`, `lowerRealPhasePivot hw f
x v` equals `bracket v ^ w * f.perturbation x v`. -/
theorem ae_lowerRealPhasePivot {m₀ : ℝ≥0} {k w : ℝ} (hw : w ≤ derivativeWeight m₀ k none)
    (f : WeightedJet 0 m₀ k) (hf : f.IsReal) :
    ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      lowerRealPhasePivot hw f x v = bracket v ^ w * f.perturbation x v := by
  let C := lowerPhaseEnergyComponent hw f
  let A := velocitySignPivot 0 w le_rfl
  filter_upwards [A.coeFn_compLpL C, ae_lowerRealPhaseComponent none hw hf] with x hx hC
  let E : WeightedBesselPotentialSpace V ℂ 0 w 2 →L[ℂ] WeightedBesselPotentialSpace V ℂ 0 w 2 :=
    WeightedBesselPotentialSpace.inclusion ℂ le_rfl
  have he : (E (C x).val).toDistribution = (f.component none x).toDistribution := by
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
    exact hC
  have hrep := velocityRepresentative_congr _ _ he
  change ∀ᵐ v ∂volume, (A.compLpL 2 volume C x) v = _
  rw [hx]
  filter_upwards [ae_velocitySignPivot_eq_weighted_velocityRepresentative le_rfl (C x), hrep]
    with v hv hv'
  rw [hv, hv']
  rfl

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `0 ≤ s`, `w ≤ r`, `w ≤ derivativeWeight m₀ k none`, `r ≤ derivativeWeight m₀ l none`,
`f.IsReal`, `u.IsReal`, and `f.SameTopCoeffs u`. Then `(phaseSignGelfandBetween (volume : Measure
Position) hs hw).ι (lowerPhaseEnergyComponent hl u)` equals `lowerRealPhasePivot hk f`. -/
theorem phaseSignGelfand_lowerPhaseEnergyComponent {m₀ : ℝ≥0} {s k l w r : ℝ}
    (hs : 0 ≤ s) (hw : w ≤ r)
    (hk : w ≤ derivativeWeight m₀ k none) (hl : r ≤ derivativeWeight m₀ l none)
    {f : WeightedJet 0 m₀ k} {u : WeightedJet s m₀ l} (hf : f.IsReal) (hu : u.IsReal)
    (hfu : f.SameTopCoeffs u) :
    (phaseSignGelfandBetween (volume : Measure Position) hs hw).ι
      (lowerPhaseEnergyComponent hl u) = lowerRealPhasePivot hk f := by
  let C := lowerPhaseEnergyComponent hl u
  let I := realVelocityInclusion (s := s) le_rfl hw
  let A := (velocitySignPivot s w hs).comp I
  change A.compLpL 2 volume C = _
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL C, ae_lowerRealPhaseComponent none hl hu,
    ae_lowerRealPhasePivot hk f hf, hfu.ae_component_toDistribution_eq none] with x hx hC hf' he
  rw [hx]
  apply Lp.ext
  have he' : (WeightedBesselPotentialSpace.inclusion ℂ hs (I (C x)).val).toDistribution =
      (f.component none x).toDistribution := by
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
    change (spatialCollisionWeakInclusion le_rfl hw (C x).val).toDistribution = _
    rw [toDistribution_spatialCollisionWeakInclusion]
    exact hC.trans he.symm
  filter_upwards [ae_velocitySignPivot_eq_weighted_velocityRepresentative hs (I (C x)),
    velocityRepresentative_congr _ _ he', hf'] with v hv hv' hh
  change velocitySignPivot s w hs (I (C x)) v = _
  rw [hv, hv', hh]
  rfl

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `d ≤ e`, `e ≤ derivativeWeight m₀ l none`, and `u.IsReal`. Then `(realVelocityInclusion
(s := s) le_rfl hde).compLpL 2 (volume : Measure Position) (lowerPhaseEnergyComponent he u)`
equals `lowerPhaseEnergyComponent (hde.trans he) u`. -/
theorem lowerPhaseEnergyComponent_weight_comp {m₀ : ℝ≥0} {s l d e : ℝ}
    (hde : d ≤ e) (he : e ≤ derivativeWeight m₀ l none)
    (u : WeightedJet s m₀ l) (hu : u.IsReal) :
    (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 (volume : Measure Position)
      (lowerPhaseEnergyComponent he u) = lowerPhaseEnergyComponent (hde.trans he) u := by
  let I := realVelocityInclusion (s := s) le_rfl hde
  let U := lowerPhaseEnergyComponent he u
  let L₀ := lowerPhaseEnergyComponent (hde.trans he) u
  change I.compLpL 2 volume U = L₀
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL U, ae_lowerRealPhaseComponent none he hu,
    ae_lowerRealPhaseComponent none (hde.trans he) hu] with x hx hu' hl'
  rw [hx]
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change (spatialCollisionWeakInclusion le_rfl hde (U x).val).toDistribution =
    (L₀ x).val.toDistribution
  rw [toDistribution_spatialCollisionWeakInclusion]
  exact hu'.trans hl'.symm

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The lower-weight pivot still determines a real solution field. -/
theorem eq_of_lowerRealPhasePivot_eq {m₀ : ℝ≥0} {k w : ℝ}
    (hw : w ≤ derivativeWeight m₀ k none) {f g : WeightedJet 0 m₀ k}
    (hf : f.IsReal) (hg : g.IsReal) (h : lowerRealPhasePivot hw f = lowerRealPhasePivot hw g) :
    f = g := by
  let P₀ := velocitySignPivot 0 w le_rfl
  let F := lowerPhaseEnergyComponent hw f
  let G := lowerPhaseEnergyComponent hw g
  apply WeightedJet.component_none_injective
  apply Lp.ext
  have hFG : P₀.compLpL 2 volume F = P₀.compLpL 2 volume G := h
  filter_upwards [P₀.coeFn_compLpL F, P₀.coeFn_compLpL G, ae_lowerRealPhaseComponent none hw hf,
    ae_lowerRealPhaseComponent none hw hg] with x hx hy hf' hg'
  have hFGx : P₀ (F x) = P₀ (G x) := hx.symm.trans
    ((congrArg (fun u : P => u x) hFG).trans hy)
  have he := congrArg (fun u : Hᵣ 0 w => u.val.toDistribution)
    (velocitySignPivot_injective le_rfl hFGx)
  apply WeightedBesselPotentialSpace.toDistribution_injective
  exact hf'.symm.trans (he.trans hg')

set_option maxHeartbeats 680000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `0 ≤ s` and `w ≤ r`, then the norm of `(phaseSignGelfandBetween (volume : Measure Position)
hs hw).ι u` equals the norm of `(realVelocityInclusion (t := s) (v := r) (w := w) hs hw).compLpL 2
volume u`. -/
theorem norm_phaseSignGelfandBetween_ι {s w r : ℝ} (hs : 0 ≤ s) (hw : w ≤ r)
    (u : Lp (Hᵣ s r) 2 (volume : Measure Position)) :
    ‖(phaseSignGelfandBetween (volume : Measure Position) hs hw).ι u‖ =
      ‖(realVelocityInclusion (t := s) (v := r) (w := w) hs hw).compLpL 2 volume u‖ := by
  let F := (velocitySignPivot s w hs).comp (realVelocityInclusion (s := s) le_rfl hw)
  let G := realVelocityInclusion (t := s) (v := r) (w := w) hs hw
  let A := F.compLpL 2 (volume : Measure Position) u
  let B := G.compLpL 2 (volume : Measure Position) u
  change ‖A‖ = ‖B‖
  rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_norm, ← eLpNorm_norm (f := ⇑B)]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [F.coeFn_compLpL u, G.coeFn_compLpL u] with x hx hy
  change ‖A x‖ = ‖B x‖
  rw [hx, hy]
  exact norm_velocitySignPivot_weight_inclusion hs hw (u x)

end KineticTheory.Boltzmann.AMSY
