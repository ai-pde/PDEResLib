import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Sobolev

/-! # Weighted Sobolev control on the finite velocity form domain -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ s (γ / 2) 2`.
-/
local notation "H" "[" s "," γ "]" => WeightedBesselPotentialSpace V ℂ s (γ / 2) 2

/-- The weighted velocity representative of a positive-order weighted Bessel field. -/
def AMUXY.JFA.weightedSobolevToL2 {s ℓ : ℝ} (hs : 0 ≤ s) :
    WeightedBesselPotentialSpace V ℂ s ℓ 2 →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (BesselPotentialSpace.toL2 ℂ hs).comp
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s ℓ 2).toLinearIsometry.toContinuousLinearMap

/-- On Schwartz fields the weighted Sobolev representative is the
Schwartz function multiplied by the velocity weight. -/
theorem AMUXY.JFA.weightedSobolevToL2_ofSchwartz_ae {s ℓ : ℝ} (hs : 0 ≤ s)
    (f : 𝓢(V, ℝ)) :
    ⇑(weightedSobolevToL2 (ℓ := ℓ) hs
      (WeightedBesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM))) =ᵐ[volume]
        fun v => ((bracket v ^ ℓ * f v : ℝ) : ℂ) := by
  unfold weightedSobolevToL2
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, WeightedBesselPotentialSpace.toBesselₗᵢ_apply,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz, BesselPotentialSpace.toL2_ofSchwartz]
  filter_upwards [SchwartzMap.coeFn_toLp
    (SchwartzMap.smulLeftCLM ℂ (bracketWeight ℓ)
      (f.postcompCLM Complex.ofRealCLM)) 2 (volume : Measure V)] with v hv
  rw [hv, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
    SchwartzMap.postcompCLM_apply]
  simp only [bracketWeight_eq, smul_eq_mul, Complex.ofReal_mul, Complex.ofRealCLM_apply]

private theorem AMUXY.JFA.cauchySeq_weightedSobolev_of_formCore {s γ : ℝ}
    {K : CollisionKernel 3} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hSob : ∀ f : 𝓢(V, ℝ),
      ‖(WeightedBesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) : H[s, γ])‖ₑ ^ 2 ≤
        C * nonIsotropicEnergy K f)
    {F : ℕ → 𝓢(V, ℝ)} {g : V → ℝ} (hg : Measurable g)
    (hlim : Tendsto (fun n => (nonIsotropicEnergy K ((F n : V → ℝ) - g)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0)) :
    CauchySeq (fun n =>
      (WeightedBesselPotentialSpace.ofSchwartz
        ((F n).postcompCLM Complex.ofRealCLM) : H[s, γ])) := by
  let Φ (f : 𝓢(V, ℝ)) : H[s, γ] :=
    WeightedBesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM)
  let E (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
  let c := C ^ (1 / 2 : ℝ)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have hB (f : 𝓢(V, ℝ)) : ‖Φ f‖ₑ ≤ c * E f := by
    have h := ENNReal.rpow_le_rpow (hSob f) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [Φ, c, E, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using h
  have hsub (f h : 𝓢(V, ℝ)) : Φ (f - h) = Φ f - Φ h := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    simp [Φ]
  have hpair (m n : ℕ) : edist (Φ (F m)) (Φ (F n)) ≤
      c * (E ((F m : V → ℝ) - g) + E ((F n : V → ℝ) - g)) := by
    rw [edist_eq_enorm_sub, ← hsub]
    refine (hB (F m - F n)).trans (mul_le_mul_right ?_ c)
    change E ((F m : V → ℝ) - (F n : V → ℝ)) ≤ _
    let u := (F m : V → ℝ) - g
    let v := (F n : V → ℝ) - g
    have hu : Measurable u := (F m).continuous.measurable.sub hg
    have hv : Measurable v := (F n).continuous.measurable.sub hg
    rw [show (F m : V → ℝ) - (F n : V → ℝ) = u + -v by dsimp [u, v]; abel]
    have ht := nonIsotropicEnergy_rpow_half_add_le K hu hv.neg
    simpa only [E, nonIsotropicEnergy_rpow_half_neg K hv] using ht
  rw [EMetric.cauchySeq_iff]
  intro ε hε
  have ht := ENNReal.Tendsto.const_mul (a := c) hlim (Or.inr hc)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (ENNReal.half_pos hε.ne')))
  refine ⟨N, fun m hm n hn => (hpair m n).trans_lt ?_⟩
  rw [mul_add, ← ENNReal.add_halves ε]
  exact ENNReal.add_lt_add (hN m hm) (hN n hn)

/-- Proposition 2.2, lower bound on the measurable finite-energy domain.
 The representative equality means that the weight is applied before the Bessel norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedSobolev_of_nonIsotropicEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g → nonIsotropicEnergy K g ≠ ⊤ →
      ∃ U : H[s, γ], ⇑(weightedSobolevToL2 hK.s_pos.le U) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2) * g v : ℝ) : ℂ)) ∧
        ‖U‖ₑ ^ 2 + weightedVelocityEnergy (γ + 2 * s) g ≤ C * nonIsotropicEnergy K g := by
  obtain ⟨b, hb, hb'⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, h⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb'
  obtain ⟨D, hD, hW⟩ := hK.exists_weightedVelocityEnergy_le
  have hSob (f : 𝓢(V, ℝ)) := (le_self_add : _ ≤ _ + weightedVelocityEnergy (γ + 2 * s) f)
    |>.trans (h f)
  refine ⟨C + D, ENNReal.add_ne_top.mpr ⟨hC, hD⟩, fun {g} hg hgE => ?_⟩
  obtain ⟨F, hF, hlim, hf⟩ := hK.exists_velocityFormCore hg hgE
  let Φ (n : ℕ) : H[s, γ] := WeightedBesselPotentialSpace.ofSchwartz
    ((F n).postcompCLM Complex.ofRealCLM)
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_weightedSobolev_of_formCore hC hSob hg hlim)
  have hUL := ((weightedSobolevToL2 (ℓ := γ / 2) hK.s_pos.le).continuous.tendsto U).comp hU
  obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_Lp hUL).exists_seq_tendsto_ae
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hm', hf, ae_all_iff.mpr fun n =>
      weightedSobolevToL2_ofSchwartz_ae (ℓ := γ / 2) hK.s_pos.le (F (m n))] with v hv hv' he
    have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hv'.const_mul (bracket v ^ (γ / 2)))).comp hm.tendsto_atTop
    exact tendsto_nhds_unique (hv.congr he) ht
  · have hEt := tendsto_nonIsotropicEnergy_of_formCore K
      (fun n => (F n).continuous.measurable) hg hF hgE hlim
    have hNorm := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hU.enorm
    have hSq : ‖U‖ₑ ^ 2 ≤ C * nonIsotropicEnergy K g :=
      le_of_tendsto_of_tendsto hNorm
        (ENNReal.Tendsto.const_mul (a := C) hEt (Or.inr hC))
        (Eventually.of_forall fun n => hSob (F n))
    rw [add_mul]
    exact add_le_add hSq (hW hg)

end KineticTheory.Boltzmann
