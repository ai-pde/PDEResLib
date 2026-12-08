import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.MaxwellKernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianBackground

/-! # The Maxwell-molecule background estimate on its velocity form domain -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Corollary 2.18 on the finite-energy domain, with a measurable background
of finite weighted velocity norm. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_background_energy_le
    {K : CollisionKernel 3} {s : ℝ} (hK : IsPowerLawNonCutoff K s 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      weightedVelocityEnergy (2 * s) f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      collisionDifferenceEnergyWith K (fun v => f v ^ 2) g ≤
        C * weightedVelocityEnergy (2 * s) f * nonIsotropicEnergy K g := by
  let R := K.regularizedPower 0
  have hkin (r : ℝ) : R.kin r = 1 := by simp [R, CollisionKernel.regularizedPower]
  have he := collisionMeasure_congr_kin_of_pos (K := K) (J := R)
    (fun r hr => by rw [hK.kinetic_power r hr, hkin, Real.rpow_zero]) rfl
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, a, ha, _, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hK.s_pos hb hK.measurable_angular
      hK.angular_mass_finite hb'
  let t := min a (Real.pi / 2)
  have ht : 0 < t := lt_min ha (by positivity)
  have htr : t ≤ Real.pi / 2 := min_le_right _ _
  have hlow (θ : ℝ) (hθ : θ ∈ Ioc 0 t) :
      c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (3 - 2 : ℕ) * R.ang (Real.cos θ) :=
    hlo θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩
  have hR : HasAngularTailBound R s A := ⟨hA.measurable_ang, hA.lintegral_Ioc_le⟩
  obtain ⟨C, hC, h⟩ := hR.exists_collisionDifferenceEnergyWith_sq_le_nonIsotropicEnergy
    (by decide) hK.s_pos hK.s_lt_one hK.forward_supported hkin ht htr hc hlow
  refine ⟨C, hC, fun {f g} hf hg hW hE => ?_⟩
  have hf₂ : Integrable (fun v => f v ^ 2) := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : (∫⁻ v, ‖f v ^ 2‖ₑ) ≤ weightedVelocityEnergy (2 * s) f := by
      apply lintegral_mono
      intro v
      dsimp only
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _)
        (Real.one_le_rpow (one_le_bracket _) (by linarith [hK.s_pos])))
    exact hle.trans_lt hW.lt_top
  obtain ⟨U, hU, hlim, hpt⟩ := hK.exists_velocityFormCore hg hE
  have hUm (n : ℕ) : Measurable (U n : V → ℝ) := (U n).continuous.measurable
  have hcore (n : ℕ) :
      collisionDifferenceEnergyWith K (fun v => f v ^ 2) (U n) ≤
        C * weightedVelocityEnergy (2 * s) f * nonIsotropicEnergy K (U n) := by
    let u := U n
    have hu₂ : Integrable (fun v => u v ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (u.memLp 2 volume).integrable_norm_pow two_ne_zero
    have huF : Integrable (𝓕 (fun v => (u v : ℂ))) := by
      let Uc := u.postcompCLM Complex.ofRealCLM
      change Integrable (𝓕 (Uc : V → ℂ))
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 Uc : 𝓢(V, ℂ)).integrable
    simpa only [collisionDifferenceEnergyWith, nonIsotropicEnergy, ← he, weightedVelocityEnergy]
      using h hf hf₂ u.continuous u.integrable hu₂ huF
  refine (collisionDifferenceEnergyWith_le_liminf K (hf.pow_const 2) hUm hpt).trans ?_
  have ht' := ENNReal.Tendsto.const_mul (a := C * weightedVelocityEnergy (2 * s) f)
    (tendsto_nonIsotropicEnergy_of_formCore K hUm hg hU hE hlim)
    (Or.inr (ENNReal.mul_ne_top hC hW))
  rw [← ht'.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hcore)
    (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))

end KineticTheory.Boltzmann.AMUXY.JFA
