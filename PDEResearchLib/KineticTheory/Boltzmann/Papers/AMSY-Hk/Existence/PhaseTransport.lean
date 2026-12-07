import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedVelocityForms

/-! # Transport in the lower-weight real phase-space pivot -/

open Filter MeasureTheory PDEResLib FourierMultiplierL2
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The space of square-integrable functions `Lp L 2 (volume : Measure Position)`. -/
local notation "P" => Lp L 2 (volume : Measure Position)
/-- Local notation for `(some (Sum.inl i) : SpatialDerivative)`. -/
local notation "a[" i "]" => (some (Sum.inl i) : SpatialDerivative)

open scoped PhaseReal

/-- Multiplying one velocity coordinate by the trial weight removal costs
one bracket in the energy pivot. -/
def realVelocityCoordinateL2 (w : ℝ) (i : Fin 3) : Hᵣ 0 (w + 1) →L[ℝ] L :=
  LpComplexification.reLp.comp
    (((mulL2CLM (dividedVelocityCoordinate (r := 1) le_rfl i)).restrictScalars ℝ).comp
      (LpComplexification.ofRealLp.comp (velocitySignPivot 0 (w + 1) le_rfl)))

/-- `(realVelocityCoordinateL2 w i u : V → ℝ)` agrees with the map `fun v => bracket v ^ w * (v i
* (velocityRepresentative u.val v).re)` almost everywhere with respect to `volume`. -/
theorem ae_realVelocityCoordinateL2 (w : ℝ) (i : Fin 3) (u : Hᵣ 0 (w + 1)) :
    (realVelocityCoordinateL2 w i u : V → ℝ) =ᵐ[volume] fun v =>
      bracket v ^ w * (v i * (velocityRepresentative u.val v).re) := by
  let q := velocitySignPivot 0 (w + 1) le_rfl u
  let R := LpComplexification.ofRealLp q
  let M := dividedVelocityCoordinate (r := 1) le_rfl i
  have hq : (q : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ (w + 1) * (velocityRepresentative u.val v).re := by
    have h := ae_velocitySignPivot_eq_weighted_velocityRepresentative le_rfl u
    have he : WeightedBesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 0 from le_rfl) u.val =
        u.val := WeightedBesselPotentialSpace.toDistribution_injective
      (WeightedBesselPotentialSpace.toDistribution_inclusion _ _)
    simpa only [q, he] using h
  filter_upwards [LpComplexification.coeFn_reLp (mulL2 M R), coeFn_mulL2 M R,
    LpComplexification.coeFn_ofRealLp q, hq] with v hv hmv hr hqv
  change LpComplexification.reLp (mulL2 M R) v = _
  rw [hv, hmv, show R v = (q v : ℂ) from hr, hqv]
  simp only [M, dividedVelocityCoordinate, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Real.rpow_add (bracket_pos v), Real.rpow_one]
  field_simp [(bracket_pos v).ne']

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weighted spatial transport of a solution field. Its construction
uses the first spatial derivatives already present in (1.6). -/
def phaseTransport (m₀ : ℝ≥0) (k w : ℝ)
    (h : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k a[i]) :
    WeightedJet 0 m₀ k →L[ℝ] P :=
  ∑ i : Fin 3, ((realVelocityCoordinateL2 w i).compLpL 2 volume).comp
    (lowerRealPhaseComponent a[i] (h i))

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The lower-order phase transport coordinate is represented almost everywhere in position and
velocity by the real velocity representative times the coordinate and bracket weight. -/
theorem ae_phaseTransport_coordinate {m₀ : ℝ≥0} {k w : ℝ} {f : WeightedJet 0 m₀ k}
    (hf : f.IsReal) (i : Fin 3) (h : w + 1 ≤ derivativeWeight m₀ k a[i]) :
    ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      ((realVelocityCoordinateL2 w i).compLpL 2 volume (lowerRealPhaseComponent a[i] h f) x) v =
        bracket v ^ w * (v i * (velocityRepresentative (f.component a[i] x) v).re) := by
  let U := lowerRealPhaseComponent a[i] h f
  let R := realVelocityCoordinateL2 w i
  filter_upwards [R.coeFn_compLpL U, ae_lowerRealPhaseComponent a[i] h hf] with x hx hr
  change ∀ᵐ v ∂volume, (R.compLpL 2 volume U x) v = _
  rw [hx]
  filter_upwards [ae_realVelocityCoordinateL2 w i (U x),
    velocityRepresentative_congr _ _ hr] with v hv hv'
  rw [hv, hv']

end KineticTheory.Boltzmann.AMSY
