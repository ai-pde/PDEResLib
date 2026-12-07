import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Inclusions
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LowerWeightCollisionForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyComponents

/-! # Spatial components of the forward collision form -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "Y[" s "," m "," k "]" => WeightedJet.realSubmodule s m k
/-- Ordered coordinate pairs indexing distinct second-order partial derivatives in dimension
three. -/
private abbrev SecondIndex := {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A velocity realization of the spatially bounded input. -/
def forwardBoundedComponent {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (hb : b ≤ k - 2 * (m₀ : ℝ)) : Y[s, m₀, k] →L[ℝ] Lp R[t, b] ⊤ μ :=
  let I := (realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl).compLpL ⊤ μ
  I.comp ((lowerBackgroundComponent hb).comp ((WeightedJet.realSubmodule s m₀ k).subtypeL))

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The selected spatial derivative as an (L^2_x) velocity input. -/
def forwardSquareComponent {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (a : SpatialDerivative) (hb : b ≤ derivativeWeight m₀ k a) :
    Y[s, m₀, k] →L[ℝ] Lp R[t, b] 2 μ :=
  let I := (realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl).compLpL 2 μ
  I.comp ((lowerRealPhaseComponent a hb).comp ((WeightedJet.realSubmodule s m₀ k).subtypeL))

set_option maxHeartbeats 625000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `t ≤ s` and `b ≤ derivativeWeight m₀ k a`, then for almost every `x` with respect to `μ`,
`(forwardSquareComponent hst a hb u x).val.toDistribution` equals `(u.val.component a
x).toDistribution`. -/
theorem ae_forwardSquareComponent_distribution {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (a : SpatialDerivative) (hb : b ≤ derivativeWeight m₀ k a) (u : Y[s, m₀, k]) :
    ∀ᵐ x ∂μ, (forwardSquareComponent hst a hb u x).val.toDistribution =
      (u.val.component a x).toDistribution := by
  let I := realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl
  let f := lowerRealPhaseComponent a hb u.val
  filter_upwards [I.coeFn_compLpL f, ae_lowerRealPhaseComponent a hb u.property] with x hx hy
  change ((I.compLpL 2 μ f) x).val.toDistribution = _
  rw [hx]
  change (spatialCollisionWeakInclusion hst le_rfl (f x).val).toDistribution = _
  exact (toDistribution_spatialCollisionWeakInclusion hst le_rfl _).trans hy

set_option maxHeartbeats 625000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `t ≤ s` and `b ≤ k - 2 * (m₀ : ℝ)`, then for almost every `x` with respect to `μ`,
`(forwardBoundedComponent hst hb u x).val.toDistribution` equals `(u.val.component none
x).toDistribution`. -/
theorem ae_forwardBoundedComponent_distribution {s t k b : ℝ} {m₀ : ℝ≥0} (hst : t ≤ s)
    (hb : b ≤ k - 2 * (m₀ : ℝ)) (u : Y[s, m₀, k]) :
    ∀ᵐ x ∂μ, (forwardBoundedComponent hst hb u x).val.toDistribution =
      (u.val.component none x).toDistribution := by
  let I := realVelocityInclusion (s := t) (t := s) (w := b) (v := b) hst le_rfl
  let f := lowerBackgroundComponent hb u.val
  filter_upwards [I.coeFn_compLpL f, ae_lowerBackgroundComponent hb u.property] with x hx hy
  change ((I.compLpL ⊤ μ f) x).val.toDistribution = _
  rw [hx]
  change (spatialCollisionWeakInclusion hst le_rfl (f x).val).toDistribution = _
  exact (toDistribution_spatialCollisionWeakInclusion hst le_rfl _).trans hy

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The zeroth spatial test in (V). -/
def forwardTopCollisionTest (m₀ : ℝ≥0) (k : ℝ) :
    ForwardTrialSpace m₀ k →L[ℝ] Lp R[1, derivativeWeight m₀ (k + 3 * m₀) none] 2 μ :=
  (forwardSquareComponent le_rfl none le_rfl).comp (forwardTrialToViscous m₀ k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The third derivative used after moving one spatial derivative onto the test. -/
def forwardThirdCollisionTest {m₀ : ℝ≥0} {k : ℝ} (a : SecondIndex) (i : Fin 3) :
    ForwardTrialSpace m₀ k →L[ℝ] Lp R[1, k + 3 * m₀ - m₀ * 2] 2 μ :=
  let w := k + 3 * m₀ - m₀ * 2
  let D := WithLp.sndL 2 ℂ (WeightedJet 1 m₀ (k + 3 * m₀)) (ForwardSpatialDerivatives m₀ k)
  let P := PiLp.proj 2 (𝕜 := ℂ) (fun _ : SecondIndex × Fin 3 => PhaseL2 1 w) (a, i)
  let C := (projectRealVelocity 1 w).compLpL 2 μ
  C.comp (((P.comp D).restrictScalars ℝ).comp (forwardTrialSubmodule m₀ k).subtypeL)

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

/-- `pullbackForwardSpatialForm Q A B C g u v` equals `(∫ x, Q (A g x) (B u x) (C v x) ∂μ).re`. -/
theorem pullbackForwardSpatialForm_apply (Q : F →L[ℝ] G →L[ℝ] J →L[ℝ] ℂ)
    (A : E →L[ℝ] Lp F ⊤ μ) (B : U →L[ℝ] Lp G 2 μ) (C : X →L[ℝ] Lp J 2 μ)
    (g : E) (u : U) (v : X) :
    pullbackForwardSpatialForm Q A B C g u v = (∫ x, Q (A g x) (B u x) (C v x) ∂μ).re :=
  integrateVelocityForm_apply μ Q (A g) (B u) (C v)

end

end KineticTheory.Boltzmann.AMSY
