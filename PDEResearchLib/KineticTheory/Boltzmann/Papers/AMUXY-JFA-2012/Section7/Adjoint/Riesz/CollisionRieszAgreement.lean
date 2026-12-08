import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.CutoffRiesz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffPhaseLimits
import PDEResearchLib.Toolkit.FunctionalAnalysis.Operators.StrongConvergence

/-! # Identification of a continuous energy form on a physical test lift

The weighted collision forms of the energy method are defined on the smooth core by moving all
weights and derivatives onto the test. This gives the pairing with the energy-test adjoint
`∑_a (-1)^{|a|} ∂^a(⟨v⟩^{2p(a)} ∂^a φ)`. They are then extended by continuity. This file shows that
such an extension `T`, evaluated at the weighted Riesz lift `v` of a compact test `φ`, is the plain
physical pairing `(Γ(f, g), φ)`.

## Main result

* `IsPowerLawNonCutoff.collisionRieszAgreement_of_uniformBound`.

## Proof outline

At finite cutoffs `(ε, R)`, `CutoffRiesz.lean` gives an element `u_{ε,R}` with
`⟨u_{ε,R}, v⟩ = (Γ_{ε,R}(f, g), φ)`. On the core it also agrees with the cutoff version of `T`. A
uniform bound in the regularized test norm passes the core identity to `v` by density. The two
cutoffs are then removed by `tendsto_phaseBackgroundPairing_cutoffs`.

## The `Adjoint/` folder

The identification proved here is the end point of the `Adjoint/` folder.

* `Adjoint/Riesz/WeightedRieszLift.lean`, with `Adjoint/Weights/` and `Adjoint/Regularity/`:
  existence and regularity of the weighted Riesz lift, by a conjugated variational problem and
  Nirenberg's difference quotients.
* `Adjoint/Cutoff/`: the collision operator with angular cutoff and bounded relative speed, as an
  integral of translated smooth products, with its Leibniz rule and the two cutoff limits.
* `Adjoint/Riesz/CutoffRiesz.lean`: the cutoff output as an element of the energy pivot.
* `Adjoint/Weights/CutoffEnergyTestBound.lean`: the uniform bound in the cutoffs.
* `Adjoint/Riesz/FixedRieszAgreement.lean`: the application to the three pairings of (1.3).
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "ν" => (volume : Measure V)

/-- A full collision form `T` that agrees on the compact core with the energy-test adjoint also
agrees on the Riesz lift: `T v = (Γ(f, g), φ)`. This needs the cutoff forms to have a bound uniform
in both cutoffs in the regularized test norm. For each pair of cutoffs `z = (ε, R)` let `u_z` be the
element of `CutoffRiesz.lean` and `Q_z` the functional `v ↦ ⟨u_z, v⟩`. By the uniform bound,
`‖Q_z‖ ≤ C` on the regularized test space. On the dense core `Q_z → T` along the iterated cutoff
filter, so `Q_z v → T v`. On the other hand `Q_z v = (Γ_z(f, g), φ)`, which tends to `(Γ(f, g), φ)`
by `tendsto_phaseBackgroundPairing_cutoffs`. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionRieszAgreement_of_uniformBound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {N M : ℕ} {p : A → ℝ} (hp : Antitone p) (hp₀ : ∀ a ∈ (derivativeOrders N M).indices, 0 ≤ p a)
    {f g : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g)
    (F G : V → SV) (hF : ∀ x v, F x v = f (x, v)) (hG : ∀ x v, G x v = g (x, v))
    (m : SV) (T : StrongDual ℝ (RegularizedTestSpace N M p))
    (hInt : ∀ φ : S, Integrable (phaseBackgroundIntegrand m f g φ) ((ν).prod K.collisionMeasure))
    (hCore : ∀ φ : S, T (smoothEnergyLinear (derivativeOrders (N + 1) (M + 1))
      (fun a => p a + 1) φ) = phaseBackgroundPairing K m f g
        (phaseEnergyTestAdjointCore (derivativeOrders N M) p φ))
    {C : ℝ} (hC : 0 ≤ C)
    (hUniform : ∀ ε > 0, ∀ R : ℝ, ∀ φ : S,
      ‖phaseBackgroundPairing (relativeSpeedRestriction (K.angularTruncation ε) R) m f g
        (phaseEnergyTestAdjointCore (derivativeOrders N M) p φ)‖ ≤
          C * ‖smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1) φ‖)
    (φ : S) (v : RegularizedTestSpace N M p)
    (hv : ∀ u, ⟪regularizedToEnergy N M p v, u⟫ = phasePhysicalTestDual φ u) :
    T v = phaseBackgroundPairing K m f g φ := by
  let I := derivativeOrders N M
  let I' := derivativeOrders (N + 1) (M + 1)
  let X := PhaseSobolevSpace I (w ∘ p)
  let j := regularizedToEnergy N M p
  let F₀ := smoothEnergyLinear I' (fun a => p a + 1)
  let Eφ := phaseEnergyTestAdjointCore I p
  let l := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℝ)
  have hP (z : ℝ × ℝ) (hz : 0 < z.1) :=
    hK.exists_cutoffCollision_pivot (R := z.2) hk hkin hz I p hp₀ hf hg hc F G hF hG m
  let u (z : ℝ × ℝ) : X := if hz : 0 < z.1 then (hP z hz).choose else 0
  let Q (z : ℝ × ℝ) : StrongDual ℝ (RegularizedTestSpace N M p) := (innerSL ℝ (u z)).comp j
  have hU (z : ℝ × ℝ) (hz : 0 < z.1) (ψ : S) :
      phasePhysicalTestDual ψ (u z) =
        phaseBackgroundPairing (relativeSpeedRestriction (K.angularTruncation z.1) z.2) m f g ψ ∧
      ⟪u z, smoothEnergyLinear I p ψ⟫ =
        phaseBackgroundPairing (relativeSpeedRestriction (K.angularTruncation z.1) z.2) m f g (Eφ
          ψ) := by
    simpa only [u, dif_pos hz] using (hP z hz).choose_spec ψ
  have hj (ψ : S) : j (F₀ ψ) = smoothEnergyLinear I p ψ := by
    apply PhaseSobolevSpace.ext_ae
    exact ((regularizedToEnergy_representative (F₀ ψ)).trans (smoothEnergyLinear_spec _ _
      ψ).1).trans
      (smoothEnergyLinear_spec _ _ ψ).1.symm
  have hQ (z : ℝ × ℝ) (hz : 0 < z.1) (ψ : S) :
      Q z (F₀ ψ) = phaseBackgroundPairing (relativeSpeedRestriction
        (K.angularTruncation z.1) z.2) m f g (Eφ ψ) := by
    change ⟪u z, j (F₀ ψ)⟫ = _
    rw [hj, (hU z hz ψ).2]
  have hd := denseRange_smoothEnergyLinear I' (show Antitone (fun a => p a + 1) from
    fun _ _ hab => add_le_add_left (hp hab) 1)
  have hNorm (z : ℝ × ℝ) : ‖Q z‖ ≤ C := by
    by_cases hz : 0 < z.1
    · apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro ψ
      refine hd.induction_on ψ
        (isClosed_le (Q z).continuous.norm (continuous_const.mul continuous_norm)) fun ψ => ?_
      rw [hQ z hz]
      exact hUniform z.1 hz z.2 ψ
    · have hzero : Q z = 0 := by ext ψ; simp [Q, u, hz]
      simpa only [hzero, norm_zero] using hC
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε : ∀ᶠ z in l, 0 < z.1 :=
    eventually_curry_iff.2 (hPos.mono fun _ hx => Eventually.of_forall fun _ => hx)
  haveI : NeBot l := ⟨fun h => by
    have he : ∀ᶠ _ in l, False := eventually_false_iff_eq_bot.2 h
    have ha := eventually_curry_iff.mp he
    simp only [eventually_const] at ha⟩
  have hTest (ψ : S) : Tendsto (fun z => Q z (F₀ ψ)) l (𝓝 (T (F₀ ψ))) := by
    rw [hCore]
    exact (tendsto_phaseBackgroundPairing_cutoffs hk hK.measurable_angular (hInt (Eφ ψ))).congr'
      (hε.mono fun z hz => (hQ z hz ψ).symm)
  have hLim : Tendsto (fun z => Q z v) l (𝓝 (T v)) :=
    ContinuousLinearMap.tendsto_apply_of_dense hNorm hd (by rintro _ ⟨ψ, rfl⟩; exact hTest ψ) v
  have hPhys : Tendsto (fun z => Q z v) l (𝓝 (phaseBackgroundPairing K m f g φ)) := by
    refine (tendsto_phaseBackgroundPairing_cutoffs hk hK.measurable_angular (hInt φ)).congr' ?_
    filter_upwards [hε] with z hz
    change _ = ⟪u z, j v⟫
    rw [real_inner_comm, hv, (hU z hz φ).1]
  exact tendsto_nhds_unique hLim hPhys

end KineticTheory.Boltzmann
