import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.MaxwellSobolevUpper
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.SobolevCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Background
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real

/-! # The weighted Sobolev upper bound in Proposition 2.2 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ s ℓ 2`. -/
local notation "H" "[" s "," ℓ "]" => WeightedBesselPotentialSpace V ℂ s ℓ 2
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s ℓ`. -/
local notation "HR" "[" s "," ℓ "]" => WeightedBesselPotentialSpace.realSubmodule V s ℓ

/-- Proposition 2.2, upper bound on the full weighted Sobolev domain.
The representative of a real Sobolev distribution is the input multiplied
by the weight, as in the lower-bound statement. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_nonIsotropicEnergy_le_weightedSobolev
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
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

end KineticTheory.Boltzmann
