import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Dissipation.FormNorm
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Inclusion

/-! # Sobolev membership for the Gaussian collision form -/

open MeasureTheory Set PDEResLib TemperedDistribution
open scoped ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "L" => GaussianVelocitySpace 3

/-- Assume `0 ≤ s`, `s ≤ 1`, and `0 ≤ r`. Then `(1 + r ^ 2) ^ s` is bounded above by `2 * (1 + r ^
(2 * s))`. -/
private theorem one_add_sq_rpow_le {s r : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ s ≤ 2 * (1 + r ^ (2 * s)) := by
  by_cases h : r ≤ 1
  · have h₁ : 1 + r ^ 2 ≤ 2 := by
      linarith [pow_le_pow_left₀ hr h 2]
    exact ((Real.rpow_le_rpow (by positivity) h₁ hs₀).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs)).trans
        (by linarith [Real.rpow_nonneg hr (2 * s)])
  · have h₁ : 1 ≤ r ^ 2 := one_le_pow₀ (le_of_not_ge h)
    calc
      _ ≤ (2 * r ^ 2) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs₀
      _ = 2 ^ s * r ^ (2 * s) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul hr]
        norm_num
      _ ≤ 2 * (1 + r ^ (2 * s)) := by
        have h₂ : (2 : ℝ) ^ s ≤ 2 := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
        exact (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr _)).trans (by linarith)

/-- If `0 ≤ s` and `s ≤ 1`, then `(∫⁻ ξ : V, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(𝓕 u : L) ξ‖ₑ ^
2)` is bounded above by `2 * (‖u‖ₑ ^ 2 + velocityFrequencyEnergy s ⇑(𝓕 u : L))`. -/
private theorem lintegral_bessel_le_frequency {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1) (u : L) :
    (∫⁻ ξ : V, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(𝓕 u : L) ξ‖ₑ ^ 2) ≤
      2 * (‖u‖ₑ ^ 2 + velocityFrequencyEnergy s ⇑(𝓕 u : L)) := by
  have hξ (ξ : V) : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) ≤ 2 * (1 + ‖ξ‖ₑ ^ (2 * s)) := by
    refine (ENNReal.ofReal_le_ofReal (one_add_sq_rpow_le hs₀ hs (norm_nonneg ξ))).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one
      (Real.rpow_nonneg (norm_nonneg ξ) _), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ)
      (by positivity), ofReal_norm]
    norm_num
  let f : V → ℝ≥0∞ := fun ξ => ‖(𝓕 u : L) ξ‖ₑ ^ 2
  let g : V → ℝ≥0∞ := fun ξ => ‖ξ‖ₑ ^ (2 * s) * f ξ
  have hU : AEMeasurable f volume :=
    (Lp.aestronglyMeasurable (𝓕 u : L)).aemeasurable.enorm.pow_const 2
  have hE : AEMeasurable g volume := (measurable_enorm.pow_const _).aemeasurable.mul hU
  have hf : ∫⁻ ξ, f ξ = ‖u‖ₑ ^ 2 := by
    dsimp only [f]
    rw [lintegral_enorm_sq_eq_enorm_sq]
    exact congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℕ)) ((Lp.fourierTransformₗᵢ V ℂ).enorm_map u)
  calc
    _ ≤ ∫⁻ ξ, 2 * (f + g) ξ := by
      apply lintegral_mono
      intro ξ
      have he : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * f ξ ≤
          (2 * (1 + ‖ξ‖ₑ ^ (2 * s))) * f ξ := mul_le_mul_left (hξ ξ) _
      exact he.trans_eq (by simp only [Pi.add_apply, g]; ring)
    _ = _ := by
      rw [lintegral_const_mul'' _ (hU.add hE)]
      have he := lintegral_add_left' hU g
      change ∫⁻ ξ, (f + g) ξ = _ at he
      rw [he, hf]
      rfl

/-- A square-integrable Gaussian profile with finite homogeneous frequency
energy belongs to the ordinary Bessel-potential space. -/
theorem memSobolev_of_frequencyEnergy_ne_top {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1)
    (u : L) (hu : velocityFrequencyEnergy s ⇑(𝓕 u : L) ≠ ⊤) :
    MemSobolev s 2 (u : 𝓢'(V, ℂ)) :=
  (memSobolev_two_iff_lintegral_lt_top u).2 ((lintegral_bessel_le_frequency hs₀ hs u).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ((ENNReal.add_ne_top.2
      ⟨ENNReal.pow_ne_top enorm_ne_top, hu⟩).lt_top)))

/-- Frequency control from the collision form gives a quantitative bound in
the ordinary Gaussian velocity Sobolev norm. -/
theorem exists_gaussianSobolev_norm_sq_le_form_norm
    {K : CollisionKernel 3} {s γ a c : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ A > (0 : ℝ), ∀ u : (coreCollisionDifferenceOp K).domain,
      ∃ h : MemSobolev s 2 ((u : L) : 𝓢'(V, ℂ)),
        ‖(BesselPotentialSpace.ofMemSobolev h : BesselPotentialSpace V ℂ s 2)‖ ^ 2 ≤
          A * (‖coreCollisionDifferenceOp K u‖ ^ 2 + ‖(u : L)‖ ^ 2) := by
  obtain ⟨C, hC, D, hD, hfreq⟩ :=
    exists_frequencyEnergy_le_form_norm hK hs₀ hs hγ hγ₁ ha haπ hc hkm hkin hang
  refine ⟨2 * (1 + max 1 D / C), by positivity, fun u => ?_⟩
  have hE := hfreq u
  have hFin : velocityFrequencyEnergy s ⇑(𝓕 (u : L) : L) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  let h := memSobolev_of_frequencyEnergy_ne_top hs₀.le hs.le (u : L) hFin
  refine ⟨h, ?_⟩
  have hb := lintegral_bessel_le_frequency hs₀.le hs.le (u : L)
  rw [← BesselPotentialSpace.enorm_sq_ofMemSobolev_lp h] at hb
  have hB := hb.trans (mul_le_mul_right (add_le_add_right hE _) 2)
  have hTop : 2 * (‖(u : L)‖ₑ ^ 2 + ENNReal.ofReal
      ((‖coreCollisionDifferenceOp K u‖ ^ 2 + D * ‖(u : L)‖ ^ 2) / C)) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono hTop hB
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add
    (ENNReal.pow_ne_top enorm_ne_top) ENNReal.ofReal_ne_top, ENNReal.toReal_pow,
    ENNReal.toReal_pow, toReal_enorm, toReal_enorm,
    ENNReal.toReal_ofReal (by positivity)] at hr
  refine hr.trans ?_
  have hBound : ‖coreCollisionDifferenceOp K u‖ ^ 2 + D * ‖(u : L)‖ ^ 2 ≤
      max 1 D * (‖coreCollisionDifferenceOp K u‖ ^ 2 + ‖(u : L)‖ ^ 2) := by
    rw [mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hDiv := div_le_div_of_nonneg_right hBound hC.le
  rw [mul_div_right_comm] at hDiv
  nlinarith [sq_nonneg ‖coreCollisionDifferenceOp K u‖]

end KineticTheory.Boltzmann.AMSY
