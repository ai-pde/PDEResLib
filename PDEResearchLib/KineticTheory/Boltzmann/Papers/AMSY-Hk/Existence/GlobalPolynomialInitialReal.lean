import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalMomentTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointConjugation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure

/-! # Reality of the initial datum recovered from the weak equation -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap Interval ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `IsWeakSolution K T f₀ f` and `0 < T`, then there exists `u : ℝ → ℂ` such that `u` is
continuous on `Icc 0 T` and `u 0` equals `f₀.moment n φ` and the map `fun t => (f t).moment n φ`
agrees with `u` almost everywhere with respect to `volume.restrict (Ioo 0 T)`. -/
private theorem weakSolution_continuous_moment {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k T : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K T f₀ f) (hT : 0 < T) (n : Modes) (φ : S) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 T) ∧ u 0 = f₀.moment n φ ∧
      (fun t => (f t).moment n φ) =ᵐ[volume.restrict (Ioo 0 T)] u := by
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let ψ := transportTest n φ
  let P := (phaseMomentCLM (derivativeWeight m₀ k none) n ψ).comp (WeightedJet.component none)
  let S₀ (t : ℝ) := (f t).moment n ψ + collisionMoment K n φ (f t).density (f t).density
  have hP : Integrable (fun t => (f t).moment n ψ) ν := P.integrable_comp (hf.1.integrable le_top)
  have hi : IntegrableOn S₀ (Ioo 0 T) := hP.add (hf.2.2 n φ).2.1
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hi
  let u (t : ℝ) := f₀.moment n φ + ∫ r in (0 : ℝ)..t, S₀ r
  have hc : ContinuousOn u (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp hi')
    exact continuousOn_const.add ((uIcc_of_le hT.le) ▸ h)
  exact ⟨u, hc, by simp [u], hf.moment_primitive hT n φ⟩

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `(WeightedJet.conjugation 0 m₀ k f).moment n φ` equals the complex conjugate of `f.moment (-n)
(SchwartzMap.conjCLM φ)`. -/
private theorem moment_conjugate_field {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet 0 m₀ k) (n : Modes) (φ : S) :
    (WeightedJet.conjugation 0 m₀ k f).moment n φ =
      conj (f.moment (-n) (SchwartzMap.conjCLM φ)) := by
  unfold WeightedJet.moment
  rw [WeightedJet.component_conjugation, phaseFourierCoeff_phaseConjugation,
    toDistribution_weightedConjugation_apply]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The datum in the weak formulation is real if the solution is real.
This supplies the datum condition for transposition from the local solution
class used by the splitting estimate. -/
theorem IsWeakSolution.initial_isReal_of_positive_time {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k T : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (hf : IsWeakSolution K T f₀ f) (hT : 0 < T) : f₀.IsReal := by
  apply WeightedJet.conjugation_eq_self_iff.1
  apply WeightedJet.eq_of_moment_eq
  intro n φ
  let ψ := SchwartzMap.conjCLM φ
  obtain ⟨u, hu, h₀, he⟩ := weakSolution_continuous_moment hf hT n φ
  obtain ⟨v, hv, h₁, hd⟩ := weakSolution_continuous_moment hf hT (-n) ψ
  have hAE : v =ᵐ[volume.restrict (Ioo 0 T)] fun t => conj (u t) := by
    filter_upwards [he, hd, hf.2.1] with t ht ht' hr
    exact ht'.symm.trans (((f t).moment_neg_conj hr n φ).trans (congrArg conj ht))
  have hAE' : v =ᵐ[volume.restrict (Icc 0 T)] fun t => conj (u t) := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  have hvu := Measure.eqOn_Icc_of_ae_eq volume hT.ne hAE' hv
    (Complex.continuous_conj.comp_continuousOn hu)
  have heq : f₀.moment (-n) ψ = conj (f₀.moment n φ) :=
    h₁.symm.trans ((hvu ⟨le_rfl, hT.le⟩).trans (congrArg conj h₀))
  rw [moment_conjugate_field, heq]
  exact star_star _

end KineticTheory.Boltzmann.AMSY
