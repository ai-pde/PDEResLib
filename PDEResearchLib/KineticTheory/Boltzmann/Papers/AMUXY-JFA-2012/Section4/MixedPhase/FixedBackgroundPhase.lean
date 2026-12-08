import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseCollisionLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.WeightedMixedPhase

/-! # Phase pairings with a fixed Maxwellian input

The linearized operator of [AMUXY12] is `L g = -Γ(μ^{1/2}, g) - Γ(g, μ^{1/2}) = L₁ g + L₂ g`. After
the Leibniz rule (4.4), its derivatives produce phase pairings in which one input of `T` is a
Maxwellian derivative `∂^{E₁} μ^{1/2}` (constant in `x`), the other is the phase field `f`, and the
background is `∂^{E₂} μ^{1/2}`. This file defines these pairings uniformly for the two positions of
the fixed Maxwellian and proves their tested Leibniz rules on smooth compactly supported fields:
a spatial derivative only falls on `f`, while a velocity derivative may fall on `f` or on either
Maxwellian.

## Main definitions

* `velocityOnly g`: the phase field `(x, v) ↦ g(v)`.
* `FixedCollisionInput`: which input of `T` holds the Maxwellian (`first` for `L₂`-type terms,
  `second` for `L₁`-type terms).
* `FixedCollisionInput.pairing side K E₁ E₂ f h`: the corresponding phase pairing.

## Main results

* `IsPowerLawNonCutoff.integrable_phaseMixedBackground`,
  `IsPowerLawNonCutoff.integrable_phaseParticleBackground`: phase integrability although the
  Maxwellian input is not compactly supported in `x`.
* `FixedCollisionInput.pairing_spatial_lineDeriv`: `-P(f, ∂_{(e, 0)} h) = P(∂_{(e, 0)} f, h)`.
* `FixedCollisionInput.pairing_velocity_lineDeriv`: the velocity rule with the three terms.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal NNReal SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- Lift a velocity profile to a field constant in the space variable: `(x, v) ↦ g(v)`. -/
def velocityOnly (g : V → ℝ) (z : Phase) : ℝ := g z.2

/-- The lift of a Schwartz profile is smooth on phase space. -/
private theorem contDiff_velocityOnly (g : S) : ContDiff ℝ ∞ (velocityOnly g) :=
  (g.smooth _).comp contDiff_snd

/-- A field constant in `x` has zero spatial derivatives. -/
private theorem spatialDirection_velocityOnly (e : V) (g : S) :
    phaseDirectionalDerivative (e, 0) (velocityOnly g) = 0 := by
  funext z
  let P : Phase →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  have h := (g.differentiable.differentiableAt.hasFDerivAt).comp z P.hasFDerivAt
  change HasFDerivAt (velocityOnly g) _ z at h
  change fderiv ℝ (velocityOnly g) z (e, 0) = 0
  rw [h.fderiv, ContinuousLinearMap.comp_apply, show P (e, 0) = 0 from rfl, map_zero]

/-- Phase integrability for the noncompact Maxwellian in the second input. The compact support of
`f` and `h` in `x` and the Gaussian decay of the Maxwellian derivatives make the symmetric
integrand integrable on `ℝ³_x × (collision variables)`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.integrable_phaseMixedBackground
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E₁ E₂ : List V) {f h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    Integrable (phaseBackgroundIntegrand (maxwellianDerivative E₂)
      f (velocityOnly (maxwellianDerivative E₁)) h) ((volume : Measure V).prod K.collisionMeasure)
        := by
  let G := maxwellianDerivative E₁
  obtain ⟨a, ha, L, hx, hL⟩ := exists_phaseSlice_lipschitz (hf.of_le (by simp)) hfc
  obtain ⟨_, H, hH, hH'⟩ := hK.exists_smoothSliceEnergy_le (hh.of_le (by simp)) hhc
  obtain ⟨B, hB, hB'⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  exact hK.integrable_phaseBackgroundIntegrand_of_sliceBounds E₂ hf.continuous.measurable
    (contDiff_velocityOnly G).continuous.measurable hh.continuous.measurable hhc ha hx hL
    (ne_top_of_le_ne_top (by finiteness) (hB' G)) hH (fun _ => le_rfl) hH'

/-- Phase integrability for the noncompact Maxwellian in the first input, under the same
assumptions as `integrable_phaseMixedBackground`. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.integrable_phaseParticleBackground
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E₁ E₂ : List V) {f h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    Integrable (phaseBackgroundIntegrand (maxwellianDerivative E₂)
      (velocityOnly (maxwellianDerivative E₁)) f h) ((volume : Measure V).prod K.collisionMeasure)
        := by
  let G := maxwellianDerivative E₁
  let A := SchwartzMap.seminorm ℝ 0 0 G
  let L := SchwartzMap.seminorm ℝ 0 1 G
  let L₀ : ℝ≥0 := ⟨L, apply_nonneg _ _⟩
  have hL : LipschitzWith L₀ G := by
    apply lipschitzWith_of_nnnorm_fderiv_le G.differentiable
    intro v
    change ‖fderiv ℝ G v‖ ≤ L
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ G 1 v
  obtain ⟨_, B, hB, hB'⟩ := hK.exists_smoothSliceEnergy_le (hf.of_le (by simp)) hfc
  obtain ⟨_, H, hH, hH'⟩ := hK.exists_smoothSliceEnergy_le (hh.of_le (by simp)) hhc
  exact hK.integrable_phaseBackgroundIntegrand_of_sliceBounds E₂
    (contDiff_velocityOnly G).continuous.measurable hf.continuous.measurable
    hh.continuous.measurable hhc (apply_nonneg _ _)
    (fun z => SchwartzMap.norm_le_seminorm ℝ G z.2)
    (fun _ => hL) hB hH hB' hH'

/-- The two linearized collision pairings share their derivative
expansion with the fixed Maxwellian in its respective input. `first` puts the Maxwellian in the
first input of `T` (the `L₂` pattern `T(μ, f, ·)`), `second` in the second input (the `L₁` pattern
`T(f, μ, ·)`). -/
inductive FixedCollisionInput
  | first
  | second
  deriving DecidableEq

namespace FixedCollisionInput

/-- First perturbation slot with one Maxwellian held fixed. -/
def left (side : FixedCollisionInput) (g : V → ℝ) (f : Phase → ℝ) : Phase → ℝ :=
  match side with
  | .first => velocityOnly g
  | .second => f

/-- Second perturbation slot with one Maxwellian held fixed. -/
def right (side : FixedCollisionInput) (g : V → ℝ) (f : Phase → ℝ) : Phase → ℝ :=
  match side with
  | .first => f
  | .second => velocityOnly g

/-- A symmetric phase collision pairing with one input Maxwellian:
`∫_x (T(left, right, ∂^{E₂} μ^{1/2}), h(x, ·)) dx`, where one of `left, right` is `∂^{E₁} μ^{1/2}`
and the other is the slice `f(x, ·)`. -/
def pairing (side : FixedCollisionInput) (K : CollisionKernel 3) (E₁ E₂ : List V)
    (f h : Phase → ℝ) : ℝ :=
  phaseBackgroundPairing K (maxwellianDerivative E₂) (side.left (maxwellianDerivative E₁) f)
    (side.right (maxwellianDerivative E₁) f) h

/-- The phase integrand of either fixed-Maxwellian pairing is integrable on the smooth compactly
supported core. -/
theorem integrable_fixedPairing {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (E₁ E₂ : List V) {f h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    Integrable (phaseBackgroundIntegrand (maxwellianDerivative E₂)
      (side.left (maxwellianDerivative E₁) f) (side.right (maxwellianDerivative E₁) f) h)
      ((volume : Measure V).prod K.collisionMeasure) := by
  cases side
  · exact hK.integrable_phaseParticleBackground E₁ E₂ hf hh hfc hhc
  · exact hK.integrable_phaseMixedBackground E₁ E₂ hf hh hfc hhc

/-- The phase pairing vanishes when either input is zero. -/
private theorem phaseBackgroundPairing_zero {K : CollisionKernel 3} (m : V → ℝ)
    (f g h : Phase → ℝ) :
    phaseBackgroundPairing K m 0 g h = 0 ∧ phaseBackgroundPairing K m f 0 h = 0 := by
  simp [phaseBackgroundPairing, backgroundCollisionPairing, backgroundCollisionIntegrand,
    perturbationInputDifference]

/-- A spatial derivative can act only on the variable input: the term with the derivative on the
Maxwellian vanishes since it does not depend on `x`. -/
theorem pairing_spatial_lineDeriv {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (E₁ E₂ : List V) (e : V) {f h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    -side.pairing K E₁ E₂ f (phaseDirectionalDerivative (e, 0) h) =
      side.pairing K E₁ E₂ (phaseDirectionalDerivative (e, 0) f) h := by
  let G := maxwellianDerivative E₁
  let M := maxwellianDerivative E₂
  let d := phaseDirectionalDerivative (e, 0)
  have hd₀ : d (velocityOnly G) = 0 := spatialDirection_velocityOnly e G
  have h₁ := side.integrable_fixedPairing hK E₁ E₂
    (contDiff_phaseDirectionalDerivative hf (e, 0)) hh
    (hasCompactSupport_phaseDirectionalDerivative hfc _) hhc
  have h₂ := side.integrable_fixedPairing hK E₁ E₂ hf
    (contDiff_phaseDirectionalDerivative hh (e, 0)) hfc
    (hasCompactSupport_phaseDirectionalDerivative hhc _)
  have h₀ {F H : Phase → ℝ} :
      Integrable (phaseBackgroundIntegrand M 0 F H)
        ((volume : Measure V).prod K.collisionMeasure) ∧
      Integrable (phaseBackgroundIntegrand M F 0 H)
        ((volume : Measure V).prod K.collisionMeasure) := by
    have hz := integrable_zero (V × ((V × V) × Metric.sphere (0 : V) 1)) ℝ
      ((volume : Measure V).prod K.collisionMeasure)
    exact ⟨hz.congr (Eventually.of_forall fun z => by
      simp [phaseBackgroundIntegrand, backgroundCollisionIntegrand, perturbationInputDifference]),
      hz.congr (Eventually.of_forall fun z => by
        simp [phaseBackgroundIntegrand, backgroundCollisionIntegrand, perturbationInputDifference])⟩
  cases side
  · have hI : Integrable (phaseBackgroundIntegrand M (d (velocityOnly G)) f h)
        ((volume : Measure V).prod K.collisionMeasure) := by
      rw [hd₀]
      exact h₀.1
    have hP := phaseBackgroundPairing_spatial_lineDeriv_of_integrable M e
      (contDiff_velocityOnly G) hf hh hhc hI h₁ h₂
    rw [spatialDirection_velocityOnly, (phaseBackgroundPairing_zero M f f h).1, zero_add] at hP
    exact hP
  · have hI : Integrable (phaseBackgroundIntegrand M f (d (velocityOnly G)) h)
        ((volume : Measure V).prod K.collisionMeasure) := by
      rw [hd₀]
      exact h₀.2
    have hP := phaseBackgroundPairing_spatial_lineDeriv_of_integrable M e
      hf (contDiff_velocityOnly G) hh hhc h₁ hI h₂
    rw [spatialDirection_velocityOnly, (phaseBackgroundPairing_zero M f f h).2, add_zero] at hP
    exact hP

/-- Absolute integrability in position of the fixed-Maxwellian pairing: the velocity pairing of
the slices at `x` is an integrable function of `x`. -/
theorem integrable_fixedPairingSlice {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (E₁ E₂ : List V)
    {f h : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    Integrable (fun x : V => backgroundCollisionPairing K (maxwellianDerivative E₂)
      (fun v => side.left (maxwellianDerivative E₁) f (x, v))
      (fun v => side.right (maxwellianDerivative E₁) f (x, v))
      (fun v => h (x, v))) volume := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  exact (side.integrable_fixedPairing hK E₁ E₂ hf hh hfc hhc).integral_prod_left.const_mul _

/-- The velocity derivative can act on the field or either Maxwellian:
`-P_{E₁, E₂}(f, ∂_{(0, e)} h)` equals
`P_{E₁, E₂}(∂_{(0, e)} f, h) + P_{e :: E₁, E₂}(f, h) + P_{E₁, e :: E₂}(f, h)`.
-/
theorem pairing_velocity_lineDeriv
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (E₁ E₂ : List V) (e : V) {f h : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    -side.pairing K E₁ E₂ f (phaseDirectionalDerivative (0, e) h) =
      side.pairing K E₁ E₂ (phaseDirectionalDerivative (0, e) f) h +
        side.pairing K (e :: E₁) E₂ f h + side.pairing K E₁ (e :: E₂) f h := by
  let d := phaseDirectionalDerivative (0, e)
  have h₁ := integrable_fixedPairingSlice hK side E₁ E₂
    (contDiff_phaseDirectionalDerivative hf (0, e)) hh
    (hasCompactSupport_phaseDirectionalDerivative hfc _) hhc
  have h₂ := integrable_fixedPairingSlice hK side (e :: E₁) E₂ hf hh hfc hhc
  have h₃ := integrable_fixedPairingSlice hK side E₁ (e :: E₂) hf hh hfc hhc
  unfold pairing phaseBackgroundPairing
  rw [← integral_add' h₁ h₂, ← integral_add' (h₁.add h₂) h₃, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    let f₀ := smoothVelocitySlice f hf hfc x
    let h₀ := smoothVelocitySlice h hh hhc x
    cases side with
    | first =>
      have h := hK.maxwellianDerivative_pairing_lineDeriv_test E₂ e
        (maxwellianDerivative E₁) f₀ h₀
      rw [show (∂_{e} (maxwellianDerivative E₁)) = maxwellianDerivative (e :: E₁) from rfl,
        lineDeriv_smoothVelocitySlice hf hfc, lineDeriv_smoothVelocitySlice hh hhc] at h
      simp only [left, right, velocityOnly, Pi.add_apply]
      exact h.trans (by
        rw [add_comm (backgroundCollisionPairing K (maxwellianDerivative E₂)
          (maxwellianDerivative (e :: E₁)) f₀ h₀)]
        rfl)
    | second =>
      have h := hK.maxwellianDerivative_pairing_lineDeriv_test E₂ e f₀
        (maxwellianDerivative E₁) h₀
      rw [show (∂_{e} (maxwellianDerivative E₁)) = maxwellianDerivative (e :: E₁) from rfl,
        lineDeriv_smoothVelocitySlice hf hfc, lineDeriv_smoothVelocitySlice hh hhc] at h
      exact h

end FixedCollisionInput

end KineticTheory.Boltzmann.AMUXY.JFA
