import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.MaxwellSobolevUpper
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # The weighted Sobolev upper bound in Proposition 2.2 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ s ℓ 2`. -/
local notation "H" "[" s "," ℓ "]" => WeightedBesselPotentialSpace V ℂ s ℓ 2
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s ℓ`. -/
local notation "HR" "[" s "," ℓ "]" => WeightedBesselPotentialSpace.realSubmodule V s ℓ

/-- Shifting the bracket weight of a Schwartz function is equivalent to adding that exponent to
its weighted Sobolev index. -/
private theorem weighted_schwartz_norm_shift (s ℓ w : ℝ) (g : 𝓢(V, ℝ)) :
    let G := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ w) g
    ‖(WeightedBesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM) : H[s, ℓ])‖ₑ =
      ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) : H[s, ℓ + w])‖ₑ
    := by
  intro G
  let U : H[s, ℓ] := WeightedBesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM)
  let W : H[s, ℓ + w] := WeightedBesselPotentialSpace.ofSchwartz
    (g.postcompCLM Complex.ofRealCLM)
  change ‖U‖ₑ = ‖W‖ₑ
  have hU : ‖WeightedBesselPotentialSpace.toBessel U‖ₑ = ‖U‖ₑ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s ℓ 2).enorm_map U
  have hW : ‖WeightedBesselPotentialSpace.toBessel W‖ₑ = ‖W‖ₑ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s (ℓ + w) 2).enorm_map W
  rw [← hU, ← hW]
  dsimp only [U, W]
  rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 2
  have hw : (fun v : V => bracket v ^ w).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  ext v
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
  change bracketWeight ℓ v • (G v : ℂ) = bracketWeight (ℓ + w) v • (g v : ℂ)
  dsimp only [G]
  rw [SchwartzMap.smulLeftCLM_apply_apply hw]
  simp only [bracketWeight_eq, smul_eq_mul, ← Complex.ofReal_mul, ← mul_assoc,
    ← Real.rpow_add (bracket_pos v)]

/-- The upper bound of Proposition 2.2 on real Schwartz functions. -/
theorem JFAKernel.exists_schwartz_energy_le_weightedSobolev
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      nonIsotropicEnergy K g ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
          H[s, s + γ / 2])‖ₑ ^ 2 := by
  let J := K.regularizedPower 0
  have hk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  obtain ⟨B, hB, hMax⟩ := hK.regularized_zero.exists_maxwellSchwartz_energy_le hk
  obtain ⟨D, hD, hTransfer⟩ := hK.exists_bracket_weight_energy_comparison hK.regularized_zero rfl
  refine ⟨D * B, ENNReal.mul_ne_top hD hB, fun g => ?_⟩
  let G := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (γ / 2)) g
  have hw : (fun v : V => bracket v ^ (γ / 2)).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have hG : (G : V → ℝ) = fun v => bracket v ^ (γ / 2) * g v :=
    funext (SchwartzMap.smulLeftCLM_apply_apply hw g)
  have h₁ := (hTransfer g.continuous.measurable).2
  simp only [sub_zero, ← hG] at h₁
  have h₂ := (hMax G)
  change nonIsotropicEnergy J G ≤ _ at h₂
  rw [weighted_schwartz_norm_shift s s (γ / 2) g] at h₂
  exact h₁.trans ((mul_le_mul_right h₂ D).trans_eq (mul_assoc _ _ _).symm)

/-- Proposition 2.2, upper bound on the full weighted Sobolev domain.
The representative of a real Sobolev distribution is the input multiplied
by the weight, as in the lower-bound statement. -/
theorem JFAKernel.exists_nonIsotropicEnergy_le_weightedSobolev
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      ∀ U : HR[s, s + γ / 2],
        (⇑(weightedSobolevToL2 (ℓ := s + γ / 2) hK.s_pos.le U) =ᵐ[volume]
          fun v => ((bracket v ^ (s + γ / 2) * g v : ℝ) : ℂ)) →
        nonIsotropicEnergy K g ≤ C * ‖U‖ₑ ^ 2 := by
  obtain ⟨C, hC, hCore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨C, hC, fun {g} hg U hU => ?_⟩
  let ℓ := s + γ / 2
  let Φ := WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) s ℓ
  have hD : DenseRange Φ := WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ s ℓ
  obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.mp (hD U)
  choose F hF using hx
  have hlim : Tendsto (fun n => Φ (F n)) atTop (𝓝 U) := hxlim.congr (fun n => (hF n).symm)
  let m := weightedSobolevToL2 (ℓ := ℓ) hK.s_pos.le
  have hm (n : ℕ) : ⇑(m (Φ (F n))) =ᵐ[volume] fun v =>
      ((bracket v ^ ℓ * F n v : ℝ) : ℂ) := by
    exact weightedSobolevToL2_ofSchwartz_ae (ℓ := ℓ) hK.s_pos.le (F n)
  have hc : Continuous (fun u : HR[s, ℓ] => m (u : H[s, ℓ])) :=
    m.continuous.comp continuous_subtype_val
  have hLp : Tendsto (fun n => m (Φ (F n))) atTop (𝓝 (m U)) :=
    hc.continuousAt.tendsto.comp hlim
  obtain ⟨j, hj, hj'⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hpt : ∀ᵐ v ∂(volume : Measure V),
      Tendsto (fun n => F (j n) v) atTop (𝓝 (g v)) := by
    filter_upwards [hj', hU, ae_all_iff.mpr fun n => hm (j n)] with v hv hu hf
    change Tendsto (fun n => m (Φ (F (j n))) v) atTop (𝓝 (m U v)) at hv
    change m U v = ((bracket v ^ ℓ * g v : ℝ) : ℂ) at hu
    rw [hu] at hv
    have hz := (Complex.continuous_re.continuousAt.tendsto.comp (hv.congr hf))
      |>.const_mul (bracket v ^ ℓ)⁻¹
    simpa only [Function.comp_apply, Complex.ofReal_re, ← mul_assoc,
      inv_mul_cancel₀ (bracket_rpow_pos v ℓ).ne', one_mul] using hz
  refine (nonIsotropicEnergy_le_liminf K hg
    (fun n => (F (j n)).continuous.measurable) hpt).trans ?_
  have hconv := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
    (hlim.comp hj.tendsto_atTop).enorm
  rw [← (ENNReal.Tendsto.const_mul (a := C) hconv (Or.inr hC)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => hCore (F (j n)))
    (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_le atTop (fun _ => le_top))

end KineticTheory.Boltzmann.AMUXY.JFA
