import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedMomentSplit

/-!
# Factorized tests in the weak collision moments

For a separated test `η(x) ψ(v)`, the integrated collision pairing
`∫ (Γ(f(x, ·), g(x, ·)), η(x) ψ) dx` equals `∫ η(x) (Γ(f(x, ·), g(x, ·)), ψ) dx`: the spatial factor
can be taken out of the velocity collision form at each position. This file proves that and the
measurability of the resulting moment.

## Main results

* `IsPowerLawNonCutoff.physicalPhaseCollision_eq_integral_moment`: the factorization.
* `IsPowerLawNonCutoff.aestronglyMeasurable_collisionMoment`: measurability.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- At each position the velocity test can be multiplied by the value
of the spatial test after taking the collision pairing. -/
theorem NonCutoff.IsPowerLawNonCutoff.physicalPhaseCollision_eq_integral_moment
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤)
    (a : V → ℝ) (ψ : S) :
    physicalPhaseCollision K f g (fun z => a z.1 * ψ z.2) =
      ∫ x, a x * collisionForm K (fun v => f (x, v)) (fun v => g (x, v)) ψ := by
  obtain ⟨C, hC, hD⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hψD : nonIsotropicEnergy K ψ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hD ψ)
  apply integral_congr_ae
  filter_upwards [ae_finite_velocity_section hf hf₂ hfD, ae_finite_velocity_section hg hg₂ hgD]
    with x hx hy
  exact (hK.collisionForm_smul hγ (a x) (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
    ψ.continuous.measurable hx.1 hy.1 (ψ.memLp 2 volume) hx.2.1 hy.2.1 hψD).2.2

/-- Measurability of the velocity collision moment for phase form-domain inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.aestronglyMeasurable_collisionMoment
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfD : sliceDissipation K f ≠ ⊤) (hgD : sliceDissipation K g ≠ ⊤) (ψ : S) :
    AEStronglyMeasurable
      (fun x : V => collisionForm K (fun v => f (x, v)) (fun v => g (x, v)) ψ) volume := by
  let u (x : V) := velocitySlice K f x
  let v (x : V) := velocitySlice K g x
  let w := hK.schwartzToVelocityDissipation ψ
  have hu := aestronglyMeasurable_phaseVelocitySlice hf hf₂ hfD
  have hv := aestronglyMeasurable_phaseVelocitySlice hg hg₂ hgD
  let F (p : VelocityDissipationSpace K × VelocityDissipationSpace K) :=
    hK.globalCollisionForm hγ ![p.1, p.2, w]
  have hF : Continuous F := by
    have hΓ : Continuous (hK.globalCollisionForm hγ :
        (Fin 3 → VelocityDissipationSpace K) → ℝ) := map_continuous _
    apply hΓ.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  refine (hF.comp_aestronglyMeasurable (hu.prodMk hv)).congr ?_
  filter_upwards [ae_finite_velocity_section hf hf₂ hfD, ae_finite_velocity_section hg hg₂ hgD]
    with x hx hy
  exact hK.globalCollisionForm_eq_of_ae hγ ![u x, v x, w]
    (f := ![(fun p => f (x, p)), (fun p => g (x, p)), (ψ : V → ℝ)])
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

end KineticTheory.Boltzmann
