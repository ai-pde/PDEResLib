import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalHardy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp

/-! # AMUXY ARMA 2011, Lemma 2.7, and the local JFA commutator test -/

open MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- The fractional Sobolev embedding for real Schwartz functions, with the `H^t` norm. -/
private theorem fractionalEmbedding_schwartz {t : ℝ} (ht : 0 < t) (ht' : t < 1) (h : S) :
    let H := h.postcompCLM Complex.ofRealCLM
    eLpNorm H (fracSobolevConjugate 3 t 2) volume ^ 2 ≤
      (fracSobolevConst (volume : Measure V) t 2 : ℝ≥0∞) ^ 2 * fracFourierConst 3 t *
        ‖(BesselPotentialSpace.ofSchwartz H : PDEResLib.BesselPotentialSpace V ℂ t 2)‖ₑ ^ 2 := by
  intro H
  have hn : Module.finrank ℝ V = 3 := by simp [finrank_euclideanSpace]
  have ht3 : t * (2 : ℝ) < Module.finrank ℝ V := by rw [hn]; norm_num; linarith
  have hSob := eLpNorm_le_fracSobolevConst_mul_fracDiffENorm
    (μ := (volume : Measure V)) (p := 2) (by norm_num) ht ht3 (H.memLp 2 two_ne_zero volume)
  rw [hn] at hSob
  refine (pow_le_pow_left hSob 2).trans ?_
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [mul_pow, fracDiffENorm_two_sq_eq (H.memLp 2 two_ne_zero volume), hn, mul_assoc]
  have hL : (H.memLp 2 two_ne_zero volume).toLp H = H.toLp 2 volume :=
    (SchwartzMap.toLp_of_ne_zero H two_ne_zero).symm
  rw [hL, Lp.toTemperedDistribution_toLp_eq, ← BesselPotentialSpace.toDistribution_ofSchwartz
    (s := t) (p := 2)]
  have h := BesselPotentialSpace.homogeneousSobolevENorm_le_enorm ht.le le_rfl
    (BesselPotentialSpace.ofSchwartz H : PDEResLib.BesselPotentialSpace V ℂ t 2)
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left h 2))

/-- AMUXY ARMA 2011, Lemma 2.6, for the cancellation term of Lemma 2.7.
The order is the fractional Sobolev order dictated by the Riesz kernel. -/
theorem exists_lintegral_relative_power_test_sq_le {γ : ℝ}
    (hγ : -3 < γ) (hγ' : γ < -(3 / 2 : ℝ)) :
    let t := -γ / 2 - 3 / 4
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f → ∀ h : S,
      (∫⁻ v : V, ‖h v‖ₑ ^ 2 * ∫⁻ u : V, ‖v - u‖ₑ ^ γ * ‖f u‖ₑ) ≤
        D * eLpNorm f 2 volume *
          ‖(BesselPotentialSpace.ofSchwartz (h.postcompCLM Complex.ofRealCLM) :
            PDEResLib.BesselPotentialSpace V ℂ t 2)‖ₑ ^ 2 := by
  intro t
  let α := γ + 3
  let r := (1 / 2 + α / 3 : ℝ)⁻¹
  have hα : 0 < α := by unfold α; linarith
  have hα' : α < 3 / 2 := by unfold α; linarith
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hn : Module.finrank ℝ V = 3 := by simp [finrank_euclideanSpace]
  have hr : 1 < r := by
    unfold r
    exact (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hr' : 0 < r := zero_lt_one.trans hr
  let V₀ := (volume : Measure V)
  let C := rieszPotentialConst V₀ α 2
  let A := (fracSobolevConst V₀ t 2 : ℝ≥0∞) ^ 2 * fracFourierConst 3 t
  have hC : C ≠ ⊤ := (rieszPotentialConst_lt_top (μ := V₀) hα
    (by norm_num) (by rw [hn]; norm_num; linarith)).ne
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) (fracFourierConst_ne_top 3 ht ht')
  refine ⟨C * A, ENNReal.mul_ne_top hC hA, fun {f} hf h ↦ ?_⟩
  let H := h.postcompCLM Complex.ofRealCLM
  have hpr : (2 : ℝ)⁻¹ + r⁻¹ + (Module.finrank ℝ V - α) / Module.finrank ℝ V = 2 := by
    rw [hn]
    simp only [r, inv_inv, Nat.cast_ofNat]
    ring_nf
  have hα3 : α < Module.finrank ℝ V := by rw [hn]; norm_num; linarith
  have hb := lintegral_mul_rieszPotential_le (μ := V₀) hα hα3 (by norm_num : (1 : ℝ) < 2)
    hr hpr hf.eNorm.aemeasurable (h.continuous.measurable.eNorm.pow_const 2).aemeasurable
  have he : α - Module.finrank ℝ V = γ := by rw [hn]; unfold α; ring
  simp only [rieszPotential, he, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul] at hb
  have hF : (∫⁻ v, ‖f v‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    norm_num
  have hN : (fracSobolevConjugate 3 t 2 : ℝ≥0∞) = ENNReal.ofReal (2 * r) := by
    rw [coe_fracSobolevConjugate_eq_ofReal]
    congr 1
    norm_num only [Nat.cast_ofNat, NNReal.coe_ofNat]
    unfold r α t
    ring_nf
    rw [show 9 / 2 + γ = 3 * (3 / 2 + γ * (1 / 3)) by ring, mul_inv]
    calc
      _ = (3 / 2 + γ * (1 / 3))⁻¹ * ((3 : ℝ)⁻¹ * 6) := by ac_rfl
      _ = _ := by norm_num
  have hH : (∫⁻ v, ‖h v‖ₑ ^ (2 * r)) ^ (1 / r) =
      eLpNorm H (fracSobolevConjugate 3 t 2) volume ^ 2 := by
    rw [hN, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by positivity) ENNReal.ofReal_ne_top H.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
    have hexp : 1 / (2 * r) * 2 = 1 / r := by field_simp
    rw [hexp]
    simp only [H, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      ← ofReal_norm, Complex.norm_real]
  rw [hF, hH] at hb
  have hb' := hb.trans (mul_le_mul' (le_refl (C * eLpNorm f 2 volume))
    (fractionalEmbedding_schwartz ht ht' h))
  rw [show C * A * eLpNorm f 2 volume = C * eLpNorm f 2 volume * A by ac_rfl, mul_assoc]
  simpa only [ENNReal.rpow_ofNat] using hb'

end KineticTheory.Boltzmann.AMUXY.JFA
