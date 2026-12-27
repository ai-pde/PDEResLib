import PDEResLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing

/-!
# Bounds for the Fourier symbol of the signed cancellation kernel
-/

open MeasureTheory Set
open scoped Convolution ENNReal NNReal FourierTransform SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The exact cutoff cancellation symbol is bounded by the second angular
moment and the coefficient in the Fourier contraction estimate. -/
theorem HasAngularTailBound.enorm_fourier_cancellationKernel_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs : s < 1) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    (ξ : Vel d) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 →
      ‖𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) (c • ξ) -
        𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ‖ ≤ A * (1 - c)) :
    ‖𝓕 (fun z : Vel d => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)) ξ‖ₑ ≤
      ENNReal.ofReal (A / 8) * (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
        (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s)))) := by
  let Φ : Vel d → ℂ := fun z => (φ ‖z‖ : ℂ)
  let b (θ : ℝ) := Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)
  let B (θ : ℝ) := b θ • (𝓕 Φ (Real.cos (θ / 2) • ξ) - 𝓕 Φ ξ)
  let S := UnitSphereArea.unitSphereArea (d - 1)
  have hS : 0 ≤ S := UnitSphereArea.unitSphereArea_nonneg _
  rw [h.fourier_cancellationKernel_apply hε hεπ φ hφ hΦ ξ]
  change ‖(S : ℂ) * (∫ θ in Ioc ε (Real.pi / 2), B θ)‖ₑ ≤ _
  rw [enorm_mul, ← ofReal_norm (S : ℂ), Complex.norm_real, Real.norm_of_nonneg hS]
  have hθ (θ : ℝ) (ht : θ ∈ Ioc ε (Real.pi / 2)) :
      ‖B θ‖ₑ ≤ ENNReal.ofReal (A / 8) *
        (ENNReal.ofReal (θ ^ (2 : ℝ)) * ENNReal.ofReal (b θ)) := by
    have hθ₀ := hε.trans ht.1
    have hb : 0 ≤ b θ := mul_nonneg
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀.le
        (by linarith [ht.2, Real.pi_pos])) _) (K.ang_nonneg _)
    have hc : 1 / 2 ≤ Real.cos (θ / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
    dsimp only [B]
    rw [enorm_smul, Real.enorm_eq_ofReal hb, ← ofReal_norm,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (Real.rpow_nonneg hθ₀.le _),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ b θ * (A * (1 - Real.cos (θ / 2))) :=
        mul_le_mul_of_nonneg_left (hF _ hc (Real.cos_le_one _)) hb
      _ ≤ b θ * (A * (θ ^ 2 / 8)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  have hI := (enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc ε (Real.pi / 2))) B
    ).trans (setLIntegral_mono' measurableSet_Ioc hθ)
  have hsub : Ioc ε (Real.pi / 2) ⊆ Ioc 0 (Real.pi / 2) := Ioc_subset_Ioc_left hε.le
  rw [lintegral_const_mul' (ENNReal.ofReal (A / 8)) _ ENNReal.ofReal_ne_top] at hI
  have hM := (lintegral_mono_set (μ := (volume : Measure ℝ))
    (f := fun θ => ENNReal.ofReal (θ ^ (2 : ℝ)) * ENNReal.ofReal (b θ)) hsub).trans
      (h.lintegral_Ioc_rpow_mul_le (by norm_num : 0 < (2 : ℝ)) (by linarith)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  refine (mul_le_mul_right (hI.trans (mul_le_mul_right hM _)) _).trans_eq ?_
  rw [show ENNReal.ofReal S *
      (ENNReal.ofReal (A / 8) * (C * ENNReal.ofReal
        (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s)))) =
      ENNReal.ofReal (A / 8) * (C * (ENNReal.ofReal S * ENNReal.ofReal
        (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s)))) by ac_rfl,
    ← ENNReal.ofReal_mul hS]

/-- A contraction bound on the incoming Fourier support controls the actual
cutoff cancellation convolution paired with a Schwartz test. -/
theorem HasAngularTailBound.enorm_integral_cancellationKernel_convolution_mul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs : s < 1) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    {g : Vel d → ℂ} (hg : Integrable g) (f : 𝓢(Vel d, ℂ))
    {A : Vel d → ℝ} (hA : ∀ ξ, 0 ≤ A ξ) (hAm : Measurable A)
    (hF : ∀ ξ, 𝓕 g ξ ≠ 0 → ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 →
      ‖𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) (c • ξ) -
        𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)) ξ‖ ≤ A ξ * (1 - c)) :
    let S : Vel d → ℂ := fun z => (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
    ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] g) v * f v‖ₑ ≤
      (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
        (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s)))) *
        (eLpNorm (fun ξ => (A ξ / 8) • 𝓕 g ξ) 2 volume * eLpNorm f 2 volume) := by
  intro S
  let D : ℝ≥0∞ := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
    (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s)))
  let F : 𝓢(Vel d, ℂ) := 𝓕⁻ f
  let M (ξ : Vel d) := (A ξ / 8) • 𝓕 g ξ
  have hS : Integrable S := h.integrable_cancellationKernel hε hεπ φ hφ hΦ
  have hM : Measurable M := (hAm.div_const _).smul
    (FourierL2.continuous_fourier_of_integrable hg).measurable
  have hMF : AEStronglyMeasurable (M • (F : Vel d → ℂ)) volume :=
    hM.aestronglyMeasurable.smul F.continuous.aestronglyMeasurable
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  rw [integral_cancellation_convolution_mul_eq hS hg f, ← SchwartzMap.fourierInv_coe]
  change ‖∫ ξ, (𝓕 S ξ * 𝓕 g ξ) * F ξ‖ₑ ≤ D * (eLpNorm M 2 volume * eLpNorm f 2 volume)
  calc
    _ ≤ ∫⁻ ξ, ‖(𝓕 S ξ * 𝓕 g ξ) * F ξ‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ ξ, D * ‖M ξ * F ξ‖ₑ := by
      apply lintegral_mono
      intro ξ
      change ‖(𝓕 S ξ * 𝓕 g ξ) * F ξ‖ₑ ≤ D * ‖M ξ * F ξ‖ₑ
      by_cases hzero : 𝓕 g ξ = 0
      · simp [M, hzero]
      · have hpoint := h.enorm_fourier_cancellationKernel_le hs hε hεπ φ hφ hΦ ξ
          (hA ξ) (hF ξ hzero)
        have hpoint' := mul_le_mul_left hpoint (‖𝓕 g ξ‖ₑ * ‖F ξ‖ₑ)
        simp only [enorm_mul, M, enorm_smul,
          Real.enorm_eq_ofReal (div_nonneg (hA ξ) (by norm_num : (0 : ℝ) ≤ 8))] at *
        exact (le_of_eq (by ac_rfl)).trans (hpoint'.trans_eq (by unfold D; ac_rfl))
    _ = D * eLpNorm (M • (F : Vel d → ℂ)) 1 volume := by
      rw [lintegral_const_mul' D _ hD, eLpNorm_one_eq_lintegral_eNorm hMF]
      rfl
    _ ≤ _ := by
      have hF : eLpNorm F 2 volume = eLpNorm f 2 volume := by
        rw [SchwartzMap.fourierInv_coe,
          ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable f.integrable]
      rw [← hF]
      have hprod : eLpNorm (M • (F : Vel d → ℂ)) 1 volume ≤
          eLpNorm M 2 volume * eLpNorm F 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
          hM.aestronglyMeasurable F.continuous.aestronglyMeasurable
      exact mul_le_mul_right hprod D

end KineticTheory.Boltzmann.NonCutoff
