import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffPairing

/-! # Testing the finite cutoff on a weighted Riesz representative

At angular cutoff `ε > 0` and relative speed `< R`, the collision output `T(f, g, M)` of smooth
inputs (one of them compact) is a genuine element `u` of any weighted energy graph with nonnegative
exponents. Pairing `u` with `φ` in `L²` gives the cutoff collision pairing with `φ`. Pairing `u`
with the energy image of `φ` gives the cutoff collision pairing with the energy-test adjoint of `φ`.

## Main result

* `IsPowerLawNonCutoff.exists_cutoffCollision_pivot`.

Consequently, for the Riesz lift `v` of `φ` (`⟨v, ·⟩_H = (φ, ·)`), the energy pairing of the cutoff
output with `v` equals its physical pairing with `φ`. This is the finite-cutoff identity that
`CollisionRieszAgreement.lean` passes to the limit.

## Implementation notes

The relative-speed bound `R` makes the set of shifts `{|y| < R}` precompact, as
`exists_shiftedPhaseProduct_energyIntegral` requires. The angular cutoff makes the kernel integrable
there.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "V" => Vel 3
local notation "Y" => V × sphere (0 : V) 1
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-- The gain or the loss term alone, as an element of the energy pivot. It is the integral over
`|y| < R` of `shiftedPhaseProduct`, by `exists_shiftedPhaseProduct_energyIntegral`. -/
private theorem exists_shiftedPhasePairing_pivot
    {J : CollisionKernel 3} {R : ℝ}
    (hk : IntegrableOn (fun y : Y => J.B y.1 y.2) {y | ‖y.1‖ < R} ν)
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (hp : ∀ a ∈ I.indices, 0 ≤ p a)
    {f g m : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport f ∨ HasCompactSupport g) (b : Bool) :
    ∃ u : PhaseSobolevSpace I (w ∘ p), ∀ φ : S,
      phasePhysicalTestDual φ u = shiftedPhasePairing J R b f g m φ ∧
      ⟪u, smoothEnergyLinear I p φ⟫ = shiftedPhasePairing J R b f g m
        (phaseEnergyTestAdjointCore I p φ) := by
  let E := {y : Y | ‖y.1‖ < R}
  let K := closedBall (0 : V) R ×ˢ (univ : Set (sphere (0 : V) 1))
  have hE : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have hEK : E ⊆ K := fun y hy => ⟨mem_closedBall_zero_iff.mpr (show ‖y.1‖ < R from hy).le, trivial⟩
  let d := cutoffCollisionShifts b
  have hd := continuous_cutoffCollisionShifts b
  rcases hc with hfc | hgc
  · obtain ⟨u, hu⟩ := exists_shiftedPhaseProduct_energyIntegral hE hK hEK
      I p hp ⟨f, hf, hfc⟩ hg hm d hd (fun y => J.B y.1 y.2) hk
    refine ⟨u, fun φ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hu φ
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩ <;>
      unfold shiftedPhasePairing <;> apply integral_congr_ae <;>
      refine ae_of_all _ fun y => ?_ <;> dsimp only <;> congr 1 <;>
      apply integral_congr_ae <;> exact ae_of_all _ fun z => by
        dsimp only
        rw [shiftedPhaseProduct_apply, mul_comm]
  · let d' (y : Y) := ((d y).2.1, (d y).1, (d y).2.2)
    have hd' : Continuous d' := hd.snd.fst.prodMk (hd.fst.prodMk hd.snd.snd)
    obtain ⟨u, hu⟩ := exists_shiftedPhaseProduct_energyIntegral hE hK hEK
      I p hp ⟨g, hg, hgc⟩ hf hm d' hd' (fun y => J.B y.1 y.2) hk
    refine ⟨u, fun φ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hu φ
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩ <;>
      unfold shiftedPhasePairing <;> apply integral_congr_ae <;>
      refine ae_of_all _ fun y => ?_ <;> dsimp only <;> congr 1 <;> apply integral_congr_ae <;>
      exact ae_of_all _ fun z => by
        simp only [shiftedPhaseProduct_apply, d', d]
        ring

/-- Both the physical and the energy pairing of a truncated collision are represented by a single
element of the energy pivot: the difference of the gain and loss elements. The gain and loss
elements come from `exists_shiftedPhasePairing_pivot` with the kernel restricted to `|y| < R`, which
is integrable at positive angular cutoff (`integrableOn_cutoff_relativeKernel`).
`shiftedPhasePairing_sub_eq_phaseBackground` identifies their difference with the restricted
collision pairing. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_cutoffCollision_pivot
    {K : CollisionKernel 3} {s γ ε R : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε)
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (hp : ∀ a ∈ I.indices, 0 ≤ p a)
    {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g)
    (F G : V → SV) (hF : ∀ x v, F x v = f (x, v)) (hG : ∀ x v, G x v = g (x, v))
    (M : SV) :
    let J := relativeSpeedRestriction (K.angularTruncation ε) R
    ∃ u : PhaseSobolevSpace I (w ∘ p), ∀ φ : S,
      phasePhysicalTestDual φ u = phaseBackgroundPairing J M f g φ ∧
      ⟪u, smoothEnergyLinear I p φ⟫ =
        phaseBackgroundPairing J M f g (phaseEnergyTestAdjointCore I p φ) := by
  intro J
  let B := K.angularTruncation ε
  have hInt : IntegrableOn (fun y : Y => B.B y.1 y.2) {y | ‖y.1‖ < R} ν :=
    (hK.integrableOn_cutoff_relativeKernel hk hkin hε R).mono_set fun _ hy =>
      mem_ball_zero_iff.mpr hy
  have hm : ContDiff ℝ ∞ (fun z : Phase => M z.2) := M.smooth'.comp contDiff_snd
  obtain ⟨u₁, hu₁⟩ := exists_shiftedPhasePairing_pivot hInt I p hp hf hg hm hc true
  obtain ⟨u₂, hu₂⟩ := exists_shiftedPhasePairing_pivot hInt I p hp hf hg hm hc false
  refine ⟨u₁ - u₂, fun φ => ⟨?_, ?_⟩⟩
  · rw [map_sub, (hu₁ φ).1, (hu₂ φ).1]
    exact hK.shiftedPhasePairing_sub_eq_phaseBackground hk hkin hε hf.continuous hg.continuous
      F G hF hG M φ
  · rw [inner_sub_left, (hu₁ φ).2, (hu₂ φ).2]
    exact hK.shiftedPhasePairing_sub_eq_phaseBackground hk hkin hε hf.continuous hg.continuous
      F G hF hG M (phaseEnergyTestAdjointCore I p φ)

end KineticTheory.Boltzmann.AMUXY.JFA
