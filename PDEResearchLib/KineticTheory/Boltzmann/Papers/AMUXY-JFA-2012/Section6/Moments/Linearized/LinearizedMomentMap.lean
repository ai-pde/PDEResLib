import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.CollisionMomentComponents

/-!
# Spatial L² maps for the linear collision moments in (6.4)

The term `(L g₂, e*)` of `l` in (6.4) is a spatial function. This file defines it as a bounded
linear map from the spatial dissipation graph into `L²(ℝ³_x)`, evaluated on the microscopic part,
proves the bound by the microscopic dissipation at the same order (part of (6.5)), and the weak
Leibniz rule: spatial derivatives act only on `g₂`.

## Main results

* `IsPowerLawNonCutoff.linearizedVelocityMomentCLM`: the velocity linearized moment.
* `IsPowerLawNonCutoff.linearizedSpatialMomentCLM`: its spatial version on the graph.
* `IsPowerLawNonCutoff.exists_enorm_linearizedSpatialMomentCLM_le`: the bound.
* `IsPowerLawNonCutoff.linearizedSpatialMomentCLM_zero_ae`: agreement with the physical moment.
* `IsPowerLawNonCutoff.hasWeakLineDeriv_linearizedSpatialMomentCLM`: the derivative rule.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The sum of the two linearized collision terms against a velocity test,
with the sign of the source in the moment equation. -/
def NonCutoff.IsPowerLawNonCutoff.linearizedVelocityMomentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) : D K →L[ℝ] ℝ :=
  let B := hK.fixedTestCollisionBilin hγ ψ
  let q := hK.schwartzToVelocityDissipation maxwellianHalf
  B q + B.flip q

/-- On a velocity graph element, the linearized moment is `(Γ(μ^{1/2}, f), ψ) + (Γ(f, μ^{1/2}), ψ)`
for any representative `f`. -/
private theorem AMUXY.JFA.linearizedVelocityMoment_eq_of_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) (u : D K) {f : V → ℝ} (hf : Measurable f)
    (hu : (u.toL2 : V → ℝ) =ᵐ[volume] f) :
    hK.linearizedVelocityMomentCLM hγ ψ u =
      collisionForm K maxwellianHalf f ψ + collisionForm K f maxwellianHalf ψ := by
  let q := hK.schwartzToVelocityDissipation maxwellianHalf
  let w := hK.schwartzToVelocityDissipation ψ
  have hq : (q.toL2 : V → ℝ) =ᵐ[volume] maxwellianHalf := maxwellianHalf.coeFn_toLp 2 volume
  have hw : (w.toL2 : V → ℝ) =ᵐ[volume] ψ := ψ.coeFn_toLp 2 volume
  have h₁ := hK.globalCollisionForm_eq_of_ae hγ ![q, u, w]
    (f := ![(maxwellianHalf : V → ℝ), f, (ψ : V → ℝ)])
    (fun j => by fin_cases j; exacts [maxwellianHalf.continuous.measurable, hf,
      ψ.continuous.measurable])
    (fun j => by fin_cases j; exacts [hq, hu, hw])
  have h₂ := hK.globalCollisionForm_eq_of_ae hγ ![u, q, w]
    (f := ![f, (maxwellianHalf : V → ℝ), (ψ : V → ℝ)])
    (fun j => by fin_cases j; exacts [hf, maxwellianHalf.continuous.measurable,
      ψ.continuous.measurable])
    (fun j => by fin_cases j; exacts [hu, hq, hw])
  change hK.fixedTestCollisionBilin hγ ψ q u + hK.fixedTestCollisionBilin hγ ψ u q = _
  rw [hK.fixedTestCollisionBilin_apply, hK.fixedTestCollisionBilin_apply]
  exact congrArg₂ (· + ·) h₁ h₂

/-- The spatial linearized moment, evaluated on the microscopic graph. -/
def NonCutoff.IsPowerLawNonCutoff.linearizedSpatialMomentCLM
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} (a : Ix (derivativeOrders N 0)) : W K N →L[ℝ] Z :=
  ((hK.linearizedVelocityMomentCLM hγ ψ).compLpL 2 volume).comp
    ((spatialVelocitySectionCLM a).comp (ContinuousLinearMap.id ℝ _ - spatialMacroPartCLM hK N))

/-- The spatial linearized moment is, at almost every `x`, the velocity moment of the section of the
microscopic component. -/
theorem NonCutoff.IsPowerLawNonCutoff.linearizedSpatialMomentCLM_section_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} (a : Ix (derivativeOrders N 0)) (u : W K N) :
    ⇑(hK.linearizedSpatialMomentCLM hγ ψ a u) =ᵐ[volume]
      fun x => hK.linearizedVelocityMomentCLM hγ ψ
        (spatialVelocitySection (spatialMicroPart hK u) (macroSpatialIndex a) x) := by
  let m := spatialMicroPart hK u
  let B := hK.linearizedVelocityMomentCLM hγ ψ
  change ⇑(B.compLp (spatialVelocitySectionCLM a m)) =ᵐ[volume] _
  exact (B.coeFn_compLp' _).trans ((spatialVelocitySectionCLM_ae m a).fun_comp B)

/-- The spatial linearized moment agrees almost everywhere with the microscopic linearized moment of
the stored component. -/
theorem NonCutoff.IsPowerLawNonCutoff.linearizedSpatialMomentCLM_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} (a : Ix (derivativeOrders N 0)) (u : W K N) :
    ⇑(hK.linearizedSpatialMomentCLM hγ ψ a u) =ᵐ[volume]
      microscopicLinearizedMoment K ((spatialMicroPart hK u).toEnergy.components a) ψ := by
  let m := spatialMicroPart hK u
  let f := (m.toEnergy.components a : Phase → ℝ)
  have h := finite_spatialGraphComponent m a
  refine (hK.linearizedSpatialMomentCLM_section_ae hγ ψ a u).trans ?_
  rw [spatialVelocitySection_eq_component]
  filter_upwards [ae_finite_velocity_section h.1 h.2.1 h.2.2] with x hx
  have he := linearizedVelocityMoment_eq_of_ae hK hγ ψ (velocitySlice K f x)
    (h.1.comp (by fun_prop)) hx.2.2
  simpa only [maxwellianHalf_apply, microscopicLinearizedMoment, Function.comp_def, f, m] using he

/-- The linearized part of (6.5) (p. 991): the moment `(L ∂^α g₂, ψ)` of the microscopic part
against a fixed Schwartz test is bounded in `L²_x` by `C ‖∂^α g₂‖_{X⁰}`, with `C` independent of
`α`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_linearizedSpatialMomentCLM_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : Ix (derivativeOrders N 0)) (u : W K N),
      ‖hK.linearizedSpatialMomentCLM hγ ψ a u‖ₑ ≤
        C * ‖(spatialMicroPart hK u).coordinates.snd‖ₑ := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_eLpNorm_microscopicLinearizedMoment_le hγ ψ
  refine ⟨C, hC, fun a u => ?_⟩
  let m := spatialMicroPart hK u
  have hf := finite_spatialGraphComponent m a
  rw [Lp.enorm_def, eLpNorm_congr_ae (hK.linearizedSpatialMomentCLM_ae hγ ψ a u),
    ← phaseDissipation_root_eq_coordinates]
  refine (hBound hf.1 hf.2.1 hf.2.2).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by
    norm_num)))
  exact Finset.single_le_sum (f := fun b => sliceDissipation K (m.toEnergy.components b))
    (fun _ _ => bot_le) (Finset.mem_univ a)

/-- At order zero the linearized source agrees with the microscopic
moment in the physical weak equation. -/
theorem NonCutoff.IsPowerLawNonCutoff.linearizedSpatialMomentCLM_zero_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} (u : W K N) :
    let a : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    let g := u.toEnergy.representative
    ⇑(hK.linearizedSpatialMomentCLM hγ ψ a u) =ᵐ[volume]
      microscopicLinearizedMoment K (g - phaseMacroProjection g) ψ := by
  intro a g
  let m := spatialMicroPart hK u
  let f := (m.toEnergy.components a : Phase → ℝ)
  have hU : g = u.toEnergy.components a := spatialDerivativeRepresentative_component u a
  have hF : f =ᵐ[volume] g - phaseMacroProjection g := by
    rw [hU]
    exact spatialMicroPart_component hK u a
  have hf := finite_spatialGraphComponent m a
  have hg : Measurable (g - phaseMacroProjection g) := by
    rw [hU]
    exact (Lp.stronglyMeasurable _).measurable.sub
      (measurable_phaseMacroProjection (Lp.stronglyMeasurable _).measurable)
  refine (hK.linearizedSpatialMomentCLM_section_ae hγ ψ a u).trans ?_
  rw [spatialVelocitySection_eq_component]
  filter_upwards [ae_finite_velocity_section hf.1 hf.2.1 hf.2.2, Measure.ae_ae_of_ae_prod hF]
    with x hx hx'
  have he := linearizedVelocityMoment_eq_of_ae hK hγ ψ (velocitySlice K f x)
    (hg.comp (by fun_prop)) (hx.2.2.trans hx')
  simpa only [microscopicLinearizedMoment, maxwellianHalf_apply, f, m, Function.comp_def] using he

/-- A spatial derivative of the linearized moment acts on the microscopic
input. The Maxwellian and the velocity test stay fixed. -/
theorem NonCutoff.IsPowerLawNonCutoff.hasWeakLineDeriv_linearizedSpatialMomentCLM
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} (u : W K N) {a : Fin 3 → ℕ}
    (ha : (∑ j, a j) < N) (j : Fin 3)
    (hb : (∑ k, (a + Pi.single j 1 : Fin 3 → ℕ) k) ≤ N) :
    let i : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let k : Ix (derivativeOrders N 0) :=
      ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem hb⟩
    HasWeakLineDeriv volume ⊤ (hK.linearizedSpatialMomentCLM hγ ψ i u : V → ℝ)
      (EuclideanSpace.single j 1) (hK.linearizedSpatialMomentCLM hγ ψ k u : V → ℝ) := by
  intro i k
  let m := spatialMicroPart hK u
  let B := hK.linearizedVelocityMomentCLM hγ ψ
  have hI := hK.linearizedSpatialMomentCLM_section_ae hγ ψ i u
  have hK' := hK.linearizedSpatialMomentCLM_section_ae hγ ψ k u
  have h := (hasWeakLineDeriv_spatialVelocitySection m ha j).continuousLinearMap_comp B
  exact h.congr_ae (ae_restrict_of_ae hI.symm) (ae_restrict_of_ae hK'.symm)

end KineticTheory.Boltzmann
