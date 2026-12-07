import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.Dissipation

/-! # Gaussian fractional regularity from the collision form on its closed domain -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal InnerProductSpace Topology FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff KineticTheory.AveragingLemma

/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3

set_option maxHeartbeats 850000 in
/-- The collision form controls the unweighted Gaussian fractional energy up
to a bounded order-zero error under the angular bounds of AMSY. This form-domain
version uses Theorem 4.1 and graph-norm approximation. -/
theorem exists_frequencyEnergy_le_form_norm {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ C > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ g : (coreCollisionDifferenceOp K).domain,
      velocityFrequencyEnergy s ⇑(𝓕 (g : V) : V) ≤ ENNReal.ofReal
        ((‖coreCollisionDifferenceOp K g‖ ^ 2 + D * ‖(g : V)‖ ^ 2) / C) := by
  obtain ⟨ε, δ, C, hε, _, _, _, hC, hS⟩ :=
    exists_dissipation_schwartz hK hs₀ hs hγ hγ₁ ha haπ hc hkin hang
  let χ := windowCutoff δ
  let A := gaussianBoundedPart K χ ε
  let T := coreCollisionDifferenceOp K
  have hχ (r : ℝ) (h₁ : δ ≤ r) (h₂ : r ≤ δ⁻¹) : χ r = 1 := by
    rw [show χ r = _ from windowCutoff_apply δ r,
      indicator_of_mem (show r ∈ Icc δ δ⁻¹ from ⟨h₁, h₂⟩)]
    rfl
  have hR (r : ℝ) (hr : δ⁻¹ < r) : χ r = 0 := by
    rw [show χ r = _ from windowCutoff_apply δ r,
      indicator_of_notMem (show r ∉ Icc δ δ⁻¹ from fun hm => hr.not_ge hm.2)]
  refine ⟨C, hC, ‖A‖, norm_nonneg _, fun g => ?_⟩
  obtain ⟨u, huS, hu, hTu⟩ := exists_seq_schwartz_tendsto K g
  let b (g : T.domain) := (‖T g‖ ^ 2 + ‖A‖ * ‖(g : V)‖ ^ 2) / C
  have hlim : Tendsto (fun n => b (u n)) atTop (𝓝 (b g)) :=
    ((hTu.norm.pow 2).add ((hu.norm.pow 2).const_mul ‖A‖)).div_const C
  apply velocityFrequencyEnergy_le_of_tendsto hs₀.le hu _ (ENNReal.tendsto_ofReal hlim)
  intro n
  obtain ⟨hfin, hform⟩ :=
    dissipation_schwartzCore hkm hK hγ.le hkin hε hR hC (hS hχ) (u n) (huS n)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hC).2
  have hAb (x : V) : RCLike.re ⟪A x, x⟫_ℂ ≤ ‖A‖ * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖⟪A x, x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have h' := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg ‖(u n : V)‖)) hC.le).trans hform
  exact (mul_comm _ _).le.trans (h'.trans (add_le_add_right (hAb (u n)) _))

end KineticTheory.Boltzmann.AMSY
