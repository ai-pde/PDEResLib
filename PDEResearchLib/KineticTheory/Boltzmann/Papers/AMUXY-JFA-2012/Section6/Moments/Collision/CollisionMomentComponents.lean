import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.DifferentiatedCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.QuadraticMomentBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.VelocityGraphSections

/-!
# Identifying the graph collision moments with physical spatial sections

The nonlinear source `h = (Γ(g, g), e*)` of the macroscopic system (6.3)–(6.4) is a collision moment
against a fixed Gaussian test. On the spatial dissipation graph it is computed from the velocity
sections of the stored spatial derivatives through the continuous bilinear form
`fixedTestCollisionBilin`. This file identifies that graph moment, almost everywhere in `x`, with
the moment of the physical fields, and bounds it in spatial `L²`.

## Main results

* `IsPowerLawNonCutoff.fixedTestCollisionBilin_velocitySlice_ae`,
  `IsPowerLawNonCutoff.fixedTestCollisionBilin_spatialVelocitySection_ae`: identification with the
  physical collision moment.
* `IsPowerLawNonCutoff.differentiatedCollisionMoment_zero_ae`: the zeroth Leibniz sum.
* `IsPowerLawNonCutoff.exists_fixedTestCollisionBilin_spatialComponents_le`: the spatial `L²` bound.
* `spatialVelocitySectionCLM`: the velocity sections of a spatial component as a bounded map.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- For phase fields with finite `L²` norm and collision energy, the graph collision moment of the
velocity sections at a fixed Schwartz test is the physical collision form
`collisionForm K f(x, ·) g(x, ·) ψ`, for almost every `x`. -/
theorem NonCutoff.IsPowerLawNonCutoff.fixedTestCollisionBilin_velocitySlice_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (ψ : 𝓢(V, ℝ)) {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤) :
    (fun x => hK.fixedTestCollisionBilin hγ ψ (velocitySlice K f x) (velocitySlice K g x))
      =ᵐ[volume]
      fun x => collisionForm K (fun v => f (x, v)) (fun v => g (x, v)) ψ := by
  let w := hK.schwartzToVelocityDissipation ψ
  filter_upwards [ae_finite_velocity_section hf hf₂ hfD, ae_finite_velocity_section hg hg₂ hgD]
    with x hx hy
  rw [hK.fixedTestCollisionBilin_apply]
  exact hK.globalCollisionForm_eq_of_ae hγ ![velocitySlice K f x, velocitySlice K g x, w]
    (f := ![(fun v => f (x, v)), (fun v => g (x, v)), (ψ : V → ℝ)])
    (fun i => by
      fin_cases i
      · exact hf.comp (by fun_prop)
      · exact hg.comp (by fun_prop)
      · exact ψ.continuous.measurable)
    (fun i => by
      fin_cases i
      · exact hx.2.2
      · exact hy.2.2
      · exact ψ.coeFn_toLp 2 volume)

/-- The stored spatial derivatives can be tested by the same continuous
collision moment as the original phase fields. -/
theorem NonCutoff.IsPowerLawNonCutoff.fixedTestCollisionBilin_spatialVelocitySection_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (ψ : 𝓢(V, ℝ)) {N : ℕ}
    (u v : W K N) (a b : Ix (derivativeOrders N 0)) :
    (fun x => hK.fixedTestCollisionBilin hγ ψ (spatialVelocitySection u (macroSpatialIndex a) x)
      (spatialVelocitySection v (macroSpatialIndex b) x)) =ᵐ[volume]
      fun x => collisionForm K (fun w => (u.toEnergy.components a) (x, w))
        (fun w => (v.toEnergy.components b) (x, w)) ψ := by
  rw [spatialVelocitySection_eq_component, spatialVelocitySection_eq_component]
  have hu := finite_spatialGraphComponent u a
  have hv := finite_spatialGraphComponent v b
  exact hK.fixedTestCollisionBilin_velocitySlice_ae hγ ψ hu.1 hv.1 hu.2.1 hv.2.1 hu.2.2 hv.2.2

/-- The zeroth Leibniz sum equals the collision moment of the physical
representatives used in the spatial weak equation. -/
theorem NonCutoff.IsPowerLawNonCutoff.differentiatedCollisionMoment_zero_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (ψ : 𝓢(V, ℝ)) {N : ℕ} (u v : W K N) :
    hK.differentiatedCollisionMoment hγ ψ u v 0 =ᵐ[volume]
      fun x => collisionForm K (fun w => u.toEnergy.representative (x, w))
        (fun w => v.toEnergy.representative (x, w)) ψ := by
  have hz : Finset.Iic (0 : A) = {0} := Finset.Iic_bot
  unfold IsPowerLawNonCutoff.differentiatedCollisionMoment
  simp only [hz, Finset.sum_singleton, phaseLeibnizCoefficient, Pi.zero_apply,
    Nat.choose_zero_right, Finset.prod_const_one, Nat.cast_one, one_mul, tsub_zero]
  let z : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  have he (w : W K N) : w.toEnergy.representative = w.toEnergy.components z :=
    spatialDerivativeRepresentative_component w z
  have hU := finite_spatialGraphComponent u z
  have hV := finite_spatialGraphComponent v z
  change (fun x => hK.fixedTestCollisionBilin hγ ψ (spatialVelocitySection u 0 x)
    (spatialVelocitySection v 0 x)) =ᵐ[volume] _
  simp only [spatialVelocitySection, momentSpatialIndex_zero]
  change (fun x => hK.fixedTestCollisionBilin hγ ψ (velocitySlice K u.toEnergy.representative x)
    (velocitySlice K v.toEnergy.representative x)) =ᵐ[volume] _
  rw [he u, he v]
  exact hK.fixedTestCollisionBilin_velocitySlice_ae hγ ψ hU.1 hV.1 hU.2.1 hV.2.1 hU.2.2 hV.2.2

/-- A bounded bilinear form applied to two time-independent `L²` fields of velocity sections is
measurable in `x`. -/
private theorem AMUXY.JFA.aestronglyMeasurable_testedSections {K : CollisionKernel 3}
    (B : D K →L[ℝ] D K →L[ℝ] ℝ) {f g : V → D K}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    AEStronglyMeasurable (fun x => B (f x) (g x)) volume := by
  have hB : Continuous (fun w : D K × D K => B w.1 w.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  exact hB.comp_aestronglyMeasurable (hf.1.prodMk hg.1)

/-- The Gaussian polynomial moment is in spatial L² with either
allocation of the collision norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_fixedTestCollisionBilin_spatialComponents_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : W K N) (a b : Ix (derivativeOrders N 0)),
      (∑ j, (a.val + b.val) j) ≤ N → ∀ i : MacroMomentIdx,
      let B := hK.fixedTestCollisionBilin hγ (macroMomentSchwartz i)
      let Q := fun x => B (spatialVelocitySection u (macroSpatialIndex a) x)
        (spatialVelocitySection v (macroSpatialIndex b) x)
      MemLp Q 2 volume ∧
        eLpNorm Q 2 volume ≤ C * (‖u.toEnergy‖ₑ * ‖v.coordinates.snd‖ₑ) ∧
        eLpNorm Q 2 volume ≤ C * (‖u.coordinates.snd‖ₑ * ‖v.toEnergy‖ₑ) := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_phaseQuadraticMoment_component_allocations_le hsoft hγ
  refine ⟨C, hC, fun u v a b hab i => ?_⟩
  intro B Q
  have h := hBound hN (spatialUnitGraph u) (spatialUnitGraph v) a b hab i
  dsimp only at h
  rw [spatialComponents_spatialUnitGraph, spatialComponents_spatialUnitGraph,
    phaseDissipation_root_eq_coordinates, phaseDissipation_root_eq_coordinates] at h
  have hE (w : W K N) : ‖(spatialUnitGraph w).toEnergy‖ₑ = ‖w.toEnergy‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, (spatialUnitGraph_invariant w).2.1]
  have hD (w : W K N) : ‖(spatialUnitGraph w).coordinates.snd‖ₑ = ‖w.coordinates.snd‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (spatialUnitGraph_invariant w).2.2
  rw [hE u, hE v, hD u, hD v] at h
  have he := hK.fixedTestCollisionBilin_spatialVelocitySection_ae hγ (macroMomentSchwartz i) u v a b
  change Q =ᵐ[volume] phaseQuadraticMoment K i (u.toEnergy.components a) (v.toEnergy.components
    b) at he
  rw [← eLpNorm_congr_ae he] at h
  have hU := memLp_spatialVelocitySection u (a := macroSpatialIndex a)
    ((order_macroSpatialIndex a).trans_le a.property.1)
  have hV := memLp_spatialVelocitySection v (a := macroSpatialIndex b)
    ((order_macroSpatialIndex b).trans_le b.property.1)
  exact ⟨⟨aestronglyMeasurable_testedSections B hU hV,
    lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (by finiteness) h.1)⟩, h⟩

/-- Taking velocity graph sections of a fixed spatial component is a
bounded linear map into spatial L² of the velocity graph. -/
def AMUXY.JFA.spatialVelocitySectionCLM
    {K : CollisionKernel 3} {N : ℕ} (a : Ix (derivativeOrders N 0)) :
    W K N →L[ℝ] Lp (D K) 2 (volume : Measure V) :=
  (plainGraphSections K).toContinuousLinearMap.comp (PhaseDissipationSpace.plainComponentCLM a)

/-- The bounded section map agrees almost everywhere with the velocity sections of the component. -/
theorem AMUXY.JFA.spatialVelocitySectionCLM_ae {K : CollisionKernel 3} {N : ℕ} (u : W K N)
    (a : Ix (derivativeOrders N 0)) :
    ⇑(spatialVelocitySectionCLM a u) =ᵐ[volume] spatialVelocitySection u (macroSpatialIndex a) := by
  change ⇑(plainGraphSections K (u.plainComponent a)) =ᵐ[volume] _
  have he : (u.plainComponent a).toEnergy.representative = u.toEnergy.components a :=
    (plainCollisionGraph_component_eq (u.plainComponent a) plainZeroIndex).symm
  have h : velocitySlice K (u.plainComponent a).toEnergy.representative =
      spatialVelocitySection u (macroSpatialIndex a) :=
    (congrArg (velocitySlice K) he).trans (spatialVelocitySection_eq_component u a).symm
  exact (plainGraphSections_ae _).trans (EventuallyEq.of_eq h)

end KineticTheory.Boltzmann
