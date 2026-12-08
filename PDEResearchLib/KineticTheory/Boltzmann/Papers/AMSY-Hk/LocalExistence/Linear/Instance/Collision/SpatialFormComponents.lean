import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Inclusions
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.CollisionForms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.EnergyMaps

/-! # Spatial components of the forward collision form -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY


/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
local notation "Y[" s "," m "," k "]" => RealPhaseSobolev s m k
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}

/-- A velocity realization of the spatially bounded input. -/
def forwardBoundedComponent {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (hb : b ≤ k - 2 * (m₀ : ℝ)) : Y[s, m₀, k] →L[ℝ] Lp R[t, b] ⊤ μ :=
  let I := (realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl).compLpL ⊤ μ
  I.comp ((lowerBackgroundComponent hb).comp ((RealPhaseSobolev.toComplexL s m₀ k)))

/-- The selected spatial derivative as an (L^2_x) velocity input. -/
def forwardSquareComponent {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (a : SpatialDerivative) (hb : b ≤ derivativeWeight m₀ k a) :
    Y[s, m₀, k] →L[ℝ] Lp R[t, b] 2 μ :=
  let I := (realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl).compLpL 2 μ
  I.comp ((lowerRealPhaseComponent a hb).comp ((RealPhaseSobolev.toComplexL s m₀ k)))

theorem ae_forwardSquareComponent_distribution {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (a : SpatialDerivative) (hb : b ≤ derivativeWeight m₀ k a) (u : Y[s, m₀, k]) :
    ∀ᵐ x ∂μ, (forwardSquareComponent hst a hb u x).val.toDistribution =
      (u.toComplex.derivative a x).toDistribution := by
  let I := realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl
  let f := lowerRealPhaseComponent a hb u.toComplex
  filter_upwards [I.coeFn_compLpL f, ae_lowerRealPhaseComponent a hb u.isReal_toComplex] with x hx
      hy
  change ((I.compLpL 2 μ f) x).val.toDistribution = _
  rw [hx]
  change (spatialCollisionWeakInclusion hst le_rfl (f x).val).toDistribution = _
  exact (toDistribution_spatialCollisionWeakInclusion hst le_rfl _).trans hy

theorem ae_forwardBoundedComponent_distribution {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (hb : b ≤ k - 2 * (m₀ : ℝ)) (u : Y[s, m₀, k]) :
    ∀ᵐ x ∂μ, (forwardBoundedComponent hst hb u x).val.toDistribution =
      (u.toComplex.derivative none x).toDistribution := by
  let I := realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl
  let f := lowerBackgroundComponent hb u.toComplex
  filter_upwards [I.coeFn_compLpL f, ae_lowerBackgroundComponent hb u.isReal_toComplex] with x hx hy
  change ((I.compLpL ⊤ μ f) x).val.toDistribution = _
  rw [hx]
  change (spatialCollisionWeakInclusion hst le_rfl (f x).val).toDistribution = _
  exact (toDistribution_spatialCollisionWeakInclusion hst le_rfl _).trans hy

/-- The zeroth spatial test in (V). -/
def forwardTopCollisionTest (m₀ : ℝ≥0) (k : ℝ) :
    ForwardTrialSpace m₀ k →L[ℝ] Lp R[1, derivativeWeight m₀ (k + 3 * m₀) none] 2 μ :=
  (forwardSquareComponent le_rfl none le_rfl).comp (forwardTrialToViscous m₀ k)

set_option synthInstance.maxHeartbeats 160000 in
/-- The third derivative used after moving one spatial derivative onto the test. -/
def forwardThirdCollisionTest {m₀ : ℝ≥0} {k : ℝ} (a : SecondIndex) (i : Fin 3) :
    ForwardTrialSpace m₀ k →L[ℝ] Lp R[1, k + 3 * m₀ - m₀ * 2] 2 μ :=
  let w := k + 3 * m₀ - m₀ * 2
  let D : ForwardTrialAmbient m₀ k →L[ℂ] ForwardSpatialDerivatives m₀ k :=
    WithLp.sndL 2 ℂ (PhaseSobolev 1 m₀ (k + 3 * m₀)) (ForwardSpatialDerivatives m₀ k)
  let P : ForwardSpatialDerivatives m₀ k →L[ℂ] PhaseL2 1 w :=
    PiLp.proj 2 (𝕜 := ℂ) (fun _ : SecondIndex × Fin 3 => PhaseL2 1 w) (a, i)
  let PD : ForwardTrialAmbient m₀ k →L[ℝ] PhaseL2 1 w := (P.comp D).restrictScalars ℝ
  let ι : ForwardTrialSpace m₀ k →L[ℝ] ForwardTrialAmbient m₀ k :=
    (forwardTrialSubmodule m₀ k).subtypeL
  let C : PhaseL2 1 w →L[ℝ] Lp R[1, w] 2 μ := (projectRealVelocity 1 w).compLpL 2 μ
  C.comp (PD.comp ι)

section

variable {F G J E U X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compose the integrated velocity form with the three collision components. -/
def pullbackForwardSpatialForm (Q : F →L[ℝ] G →L[ℝ] J →L[ℝ] ℂ)
    (A : E →L[ℝ] Lp F ⊤ μ) (B : U →L[ℝ] Lp G 2 μ) (C : X →L[ℝ] Lp J 2 μ) :
    E →L[ℝ] U →L[ℝ] X →L[ℝ] ℝ :=
  let R := (ContinuousLinearMap.compL ℝ X (Lp J 2 μ) ℝ).flip C
  let S := (ContinuousLinearMap.compL ℝ U (Lp G 2 μ) (StrongDual ℝ (Lp J 2 μ))).flip B
  let Q' := S.comp ((integrateVelocityForm μ Q).comp A)
  ((ContinuousLinearMap.compL ℝ U (StrongDual ℝ (Lp J 2 μ)) (StrongDual ℝ X)) R).comp Q'

end

end KineticTheory.Boltzmann.AMSY
