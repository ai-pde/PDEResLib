import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.DualCollisionMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroCoreDerivative

/-! # Velocity profiles converge in the norms in the weighted tensor bound

The velocity factors `macroVelocityPairFactor` are continuous in the Schwartz topology of the two
profiles. Hence they stay bounded along an approximation of the Gaussian basis profiles (6.2) by
compactly supported ones. Continuity of the collision coordinate comes from the upper bound
`|||ψ||| ≲ ‖ψ‖_{H^s_{s+γ/2}}` of Proposition 2.2 (p. 925).

## Main results

* `IsPowerLawNonCutoff.continuous_schwartzVelocityCollisionCoordinate`.
* `IsPowerLawNonCutoff.continuous_macroVelocityPairFactor`.

## Implementation notes

Continuity is all that is needed: along a Schwartz-convergent sequence of profiles the velocity
factors converge, hence are eventually bounded (`eventually_macroVelocityFactors_le` in
`MacroTrilinear.lean`).
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "J" => fun (K : CollisionKernel 3) =>
  Lp (WithLp 2 (ℝ × ℝ)) 2 (CollisionKernel.collisionMeasure K)

/-- The collision coordinate of a Schwartz profile depends continuously on the profile, by the upper
bound in Proposition 2.2. The map is linear, and `|||ψ||| ≤ B ‖ψ‖_{H^s_{s+γ/2}}` with the right side
a continuous seminorm on the Schwartz space. -/
theorem NonCutoff.IsPowerLawNonCutoff.continuous_schwartzVelocityCollisionCoordinate
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    Continuous (fun ψ : S => (hK.schwartzToVelocityDissipation ψ).val.snd) := by
  let C : S →ₗ[ℝ] J K :=
    { toFun := fun ψ => (hK.schwartzToVelocityDissipation ψ).val.snd
      map_add' := fun ψ φ => congrArg (fun q : VelocityDissipationSpace K => q.val.snd)
        (map_add (schwartzVelocityGraphLinear hK) ψ φ)
      map_smul' := fun c ψ => congrArg (fun q : VelocityDissipationSpace K => q.val.snd)
        (map_smul (schwartzVelocityGraphLinear hK) c ψ) }
  apply continuous_of_continuousAt_zero C.toAddMonoidHom
  have h0 : C 0 = 0 := map_zero C
  change Tendsto C (𝓝 0) (𝓝 (C 0))
  rw [h0]
  obtain ⟨B, hB, hUpper⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let A := (((BesselPotentialSpace.ofSchwartzCLM V ℂ s 2).comp
    (SchwartzMap.smulLeftCLM ℂ (bracketWeight (s + γ / 2)))).restrictScalars ℝ).comp
      (SchwartzMap.postcompCLM Complex.ofRealCLM)
  have h (ψ : S) : ‖C ψ‖ ≤ (B ^ (1 / 2 : ℝ)).toReal * ‖A ψ‖ := by
    have hψ := hUpper ψ
    have e : ‖(WeightedBesselPotentialSpace.ofSchwartz (ψ.postcompCLM Complex.ofRealCLM) :
          WeightedBesselPotentialSpace V ℂ s (s + γ / 2) 2)‖ₑ = ‖A ψ‖ₑ := by
      let v : WeightedBesselPotentialSpace V ℂ s (s + γ / 2) 2 :=
        WeightedBesselPotentialSpace.ofSchwartz (ψ.postcompCLM Complex.ofRealCLM)
      change ‖v‖ₑ = _
      rw [← (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s (s + γ / 2) 2).enorm_map v]
      change ‖WeightedBesselPotentialSpace.toBessel v‖ₑ = _
      dsimp only [v]
      rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz]
      simp [A, BesselPotentialSpace.ofSchwartzCLM_apply]
    rw [e] at hψ
    have hx := ENNReal.rpow_le_rpow hψ (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hx
    norm_num at hx
    change ‖(hK.schwartzToVelocityDissipation ψ).val.snd‖ ≤ _
    rw [← toReal_enorm ((hK.schwartzToVelocityDissipation ψ).val.snd),
      hK.enorm_schwartzToVelocityDissipation_snd, ← toReal_enorm (A ψ),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB) enorm_ne_top) hx
  refine (tendsto_zero_iff_norm_tendsto_zero).2 ?_
  have hA : Tendsto (fun ψ : S => (B ^ (1 / 2 : ℝ)).toReal * ‖A ψ‖) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero, norm_zero, mul_zero] using
      ((A.continuous.tendsto 0).norm.const_mul (B ^ (1 / 2 : ℝ)).toReal)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
    (fun _ => norm_nonneg _) h

/-- The tested velocity factor of a Leibniz term is continuous in both Schwartz profiles, and its
values are finite on the whole Schwartz space. Derivatives and weight multiplication are continuous
on the Schwartz space, and so are the `L²` norm and the collision coordinate. -/
theorem NonCutoff.IsPowerLawNonCutoff.continuous_macroVelocityPairFactor
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (p : ℝ) (q : PhaseLeibnizTerm) :
    Continuous (fun r : S × S => macroVelocityPairFactor K p q r.1 r.2) := by
  have hD : Continuous (fun ψ : S => nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ)) := by
    simpa only [hK.enorm_schwartzToVelocityDissipation_snd] using
      hK.continuous_schwartzVelocityCollisionCoordinate.enorm
  have hL : Continuous (fun ψ : S => eLpNorm ψ 2 volume) := by
    have h := (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)).continuous.enorm
    simpa only [SchwartzMap.toLpCLM_apply, Lp.enorm_def, eLpNorm_congr_ae
      (SchwartzMap.coeFn_toLp _ _ _)] using h
  let f (r : S × S) := schwartzVelocityDerivative (velocityPartIndex q.first) r.1
  let g (r : S × S) := weightedSchwartzCLM p
    (schwartzVelocityDerivative (velocityPartIndex q.second) r.2)
  have hf : Continuous f := (continuous_schwartzVelocityDerivative _).comp continuous_fst
  have hg : Continuous g := (weightedSchwartzCLM p).continuous.comp
    ((continuous_schwartzVelocityDerivative _).comp continuous_snd)
  change Continuous (fun r => eLpNorm (f r) 2 volume * nonIsotropicEnergy K (g r) ^ (1 / 2 : ℝ) +
    nonIsotropicEnergy K (f r) ^ (1 / 2 : ℝ) * eLpNorm (g r) 2 volume)
  have hD' (ψ : S) : nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ) ≠ ⊤ := by
    rw [← hK.enorm_schwartzToVelocityDissipation_snd]
    exact enorm_ne_top
  exact ((hL.comp hf).ennreal_mul (hD.comp hg)
    (fun r => Or.inr (hD' (g r))) (fun r => Or.inr ((f r).memLp 2 volume).eLpNorm_ne_top)).add
      ((hD.comp hf).ennreal_mul (hL.comp hg)
        (fun r => Or.inr ((g r).memLp 2 volume).eLpNorm_ne_top) (fun r => Or.inr (hD' (f r))))

end KineticTheory.Boltzmann
