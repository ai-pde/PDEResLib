import PDEResLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Blocks
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.ScaledPowerCommutator

/-!
# Dyadic kinetic-factor estimates

The near and far terms in He, Proposition 2.2(ii), use the weighted norms
of the three-block window and the ball or annulus mass of the radial factor.
-/

open MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The near term of He, Proposition 2.2(ii), for the three-block window
centered at `j + 2`. The displacement power is `a` and the radial power is `γ`. -/
theorem eLpNorm_window_convolution_near_kineticPower_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (j : ℕ) {γ a M : ℝ} (hγ : -(d : ℝ) < γ)
    {φ : Vel d → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    let N := (2 : ℝ) ^ j
    let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
    let K₀ : 𝓢(Vel d, ℂ) := 𝓕⁻ (χ.lowSchwartz 3 - χ.lowSchwartz 0)
    eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (ball (0 : Vel d) N⁻¹).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
      ENNReal.ofReal (N ^ (-a - γ - d / 2)) *
        (eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 2 volume * (ENNReal.ofReal M *
          (ENNReal.ofReal (d / (d + γ)) * volume (ball (0 : Vel d) 1)))) := by
  dsimp only
  rw [χ.fourierInv_sum_window_blockSchwartz j]
  simpa only [finrank_euclideanSpace_fin] using
    PDEResLib.eLpNorm_scaledKernel_convolution_ball_norm_rpow_le
      (χ.lowSchwartz 3 - χ.lowSchwartz 0) (pow_pos two_pos j) (a := a)
      (by simpa only [finrank_euclideanSpace_fin] using hγ) hφ hM

/-- The far term of He, Proposition 2.2(ii), for the window centered at
`j + 2`, including the critical logarithm from the annular (L^2) mass. -/
theorem eLpNorm_window_convolution_annulus_kineticPower_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (j : ℕ) {γ a R M : ℝ} (hR : ((2 : ℝ) ^ j)⁻¹ ≤ R)
    {φ : Vel d → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    let N := (2 : ℝ) ^ j
    let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
    let K₀ : 𝓢(Vel d, ℂ) := 𝓕⁻ (χ.lowSchwartz 3 - χ.lowSchwartz 0)
    let q : ℝ := d + γ * 2
    eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc N⁻¹ R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
      ENNReal.ofReal (N ^ (-a)) * eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
        ((ENNReal.ofReal M ^ (2 : ℝ) * (d * volume (ball (0 : Vel d) 1) *
          ENNReal.ofReal (if q = 0 then Real.log (R / N⁻¹)
            else (R ^ q - (N⁻¹) ^ q) / q))) ^ (1 / 2 : ℝ)) := by
  dsimp only
  rw [χ.fourierInv_sum_window_blockSchwartz j]
  simpa only [finrank_euclideanSpace_fin] using
    PDEResLib.eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le
      (χ.lowSchwartz 3 - χ.lowSchwartz 0) (pow_pos two_pos j) (a := a) hR hφ hM

/-- The low-block commutator for a window centered at `j + 2`, with the
dyadic near term and the annular far term explicit. -/
theorem eLpNorm_window_localizedPower_sub_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (j : ℕ) {γ p R M : ℝ} (hR : ((2 : ℝ) ^ j)⁻¹ ≤ R)
    {φ : Vel d → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    (hp : 0 < p) (hp2 : p ≤ 2) (hγ : -(d : ℝ) < γ) (hγp : -(d : ℝ) < γ + p - 1) :
    let N := (2 : ℝ) ^ j
    let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
    let K₀ : 𝓢(Vel d, ℂ) := 𝓕⁻ (χ.lowSchwartz 3 - χ.lowSchwartz 0)
    let B := fun (a q : ℝ) =>
      ENNReal.ofReal (N ^ (-a - q - d / 2)) *
        (eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 2 volume * (ENNReal.ofReal M *
          (ENNReal.ofReal (d / (d + q)) * volume (ball (0 : Vel d) 1)))) +
      ENNReal.ofReal (N ^ (-a)) * eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
        ((ENNReal.ofReal M ^ (2 : ℝ) * (d * volume (ball (0 : Vel d) 1) *
          ENNReal.ofReal (if d + q * 2 = 0 then Real.log (R / N⁻¹)
            else (R ^ (d + q * 2) - (N⁻¹) ^ (d + q * 2)) / (d + q * 2)))) ^ (1 / 2 : ℝ))
    eLpNorm (fun v => ∫ y, K (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
      ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)) 2 volume ≤
        if p ≤ 1 then B 1 (γ + p - 1)
        else ENNReal.ofReal p * (B 1 (γ + p - 1) + B p γ) := by
  dsimp only
  have hg : -(Module.finrank ℝ (Vel d) : ℝ) < γ := by
    simpa only [finrank_euclideanSpace_fin] using hγ
  have hgp : -(Module.finrank ℝ (Vel d) : ℝ) < γ + p - 1 := by
    simpa only [finrank_euclideanSpace_fin] using hγp
  refine (PDEResLib.eLpNorm_integral_localizedPower_sub_le _
    (inv_pos.mpr (pow_pos two_pos j)) hR hφ hM hs hp hp2 hg hgp).trans ?_
  dsimp only
  by_cases hp₁ : p ≤ 1
  · simp only [if_pos hp₁]
    exact add_le_add (eLpNorm_window_convolution_near_kineticPower_le χ j hγp hφ hM)
      (eLpNorm_window_convolution_annulus_kineticPower_le χ j hR hφ hM)
  · simp only [if_neg hp₁]
    have h₁ := add_le_add
      (eLpNorm_window_convolution_near_kineticPower_le χ j (a := 1) hγp hφ hM)
      (eLpNorm_window_convolution_annulus_kineticPower_le χ j (γ := γ + p - 1) (a := 1) hR hφ hM)
    have h₂ := add_le_add
      (eLpNorm_window_convolution_near_kineticPower_le χ j (a := p) hγ hφ hM)
      (eLpNorm_window_convolution_annulus_kineticPower_le χ j (γ := γ) (a := p) hR hφ hM)
    exact mul_le_mul' le_rfl (add_le_add h₁ h₂)

/-- The far (L^infty) convolution estimate for the dyadic window.
The endpoint maximum captures both signs of the radial power. -/
theorem eLpNorm_window_convolution_annulus_kineticPower_le_top {d : ℕ}
    (χ : Besov.Cutoff (Vel d)) (j : ℕ) (γ a : ℝ) {R M : ℝ}
    {φ : Vel d → ℂ} (hM : ∀ v, ‖φ v‖ ≤ M) :
    let N := (2 : ℝ) ^ j
    let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
    let K₀ : 𝓢(Vel d, ℂ) := 𝓕⁻ (χ.lowSchwartz 3 - χ.lowSchwartz 0)
    PDEResLib.eLpNormWithoutMeasurability ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc N⁻¹ R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) ∞ volume ≤
      ENNReal.ofReal (N ^ (-a)) * PDEResLib.eLpNormWithoutMeasurability (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
        ENNReal.ofReal (M * max (N ^ (-γ)) (R ^ γ)) := by
  dsimp only
  rw [χ.fourierInv_sum_window_blockSchwartz j]
  exact PDEResLib.eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le_top
    (χ.lowSchwartz 3 - χ.lowSchwartz 0) (pow_pos two_pos j) γ a hM

/-- The far convolution in the three (L²) regimes of He, Proposition 2.2(ii),
for a moment of order at least one. The critical estimate uses the square root
of the logarithmic factor. -/
theorem exists_eLpNorm_window_convolution_annulus_kineticPower_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ a R M : ℝ} (ha : 1 ≤ a) (hR : 1 ≤ R)
    {φ : Vel d → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ j
      let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
      let b : ℝ := a + γ + d / 2
      eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (norm ⁻¹' Ioc N⁻¹ R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
          C * ENNReal.ofReal (if b < 1 then N ^ (-b)
            else if b = 1 then N⁻¹ * Real.sqrt (1 + Real.log N) else N⁻¹) := by
  obtain ⟨C, hC, H⟩ := PDEResLib.exists_eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le
    (χ.lowSchwartz 3 - χ.lowSchwartz 0) (γ := γ) ha hR hφ hM
  refine ⟨C, hC, fun j => ?_⟩
  dsimp only
  rw [χ.fourierInv_sum_window_blockSchwartz j]
  simpa only [finrank_euclideanSpace_fin] using H ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))

/-- The first displacement moment in the far (L^infty) term gives the
rate `N ^ (-min β 1)`, where `β = γ + 2ϖ > 0` in Proposition 2.2(ii). -/
theorem inv_mul_max_rpow_le {N R β : ℝ} (hN : 1 ≤ N) :
    N⁻¹ * max (N ^ (1 - β)) (R ^ (β - 1)) ≤
      max 1 (R ^ (β - 1)) * N ^ (-min β 1) := by
  have h := PDEResLib.rpow_neg_mul_max_rpow_le (R := R) (q := β - 1) hN (le_refl (1 : ℝ))
  simpa only [Real.rpow_neg_one, neg_sub, show 1 + (β - 1) = β by ring] using h

/-- **He (2.10)** for the singular low kinetic block. The norm of the
Fréchet derivative also bounds every coordinate derivative of that order. -/
theorem norm_iteratedFDeriv_fourier_low_kineticPower_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ : ℝ} (hγ : -(d : ℝ) < γ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Vel d,
      ‖iteratedFDeriv ℝ k
        (𝓕 (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v)) ξ‖ ≤
          C * (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ (-((d : ℝ) + γ + k)) := by
  let φ : 𝓢(Vel d, ℂ) := χ.lowSchwartz 0
  obtain ⟨m, hm⟩ := exists_nat_gt ((d : ℝ) + γ + k)
  have hs : Function.support (φ : Vel d → ℂ) ⊆ ball 0 2 := by
    intro v hv
    rw [mem_ball_zero_iff]
    by_contra! h
    apply hv
    have hzero : χ.low 0 v = 0 := χ.low_eq_zero (by simpa using h)
    simp [φ, hzero]
  have hflat : (φ : Vel d → ℂ) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [ball_mem_nhds (0 : Vel d) zero_lt_one] with v hv
    have hv' : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
    have h : χ.low 0 v = 1 := χ.low_eq_one (by simpa using hv')
    simp [φ, h]
  simpa only [φ, finrank_euclideanSpace_fin] using
    PDEResLib.norm_iteratedFDeriv_fourier_norm_rpow_mul_le (k := k) (m := m)
      (by simpa only [finrank_euclideanSpace_fin] using hγ)
      (by simpa only [finrank_euclideanSpace_fin] using hm) (by norm_num)
      (φ.smooth m) (SchwartzMap.norm_le_seminorm ℝ φ) hs hflat

/-- The frequency-window commutator in He, Proposition 2.2(ii), equals
the physical-space integral to which the power-difference estimate applies.
This identity holds for every window, including those containing the low block. -/
theorem window_low_kineticPower_sub_eq_integral {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (j : ℕ) {γ p : ℝ} (hγ : -(d : ℝ) < γ) (hp : 0 < p)
    (v : Vel d) :
    let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window j, χ.blockSchwartz i
    let K : 𝓢(Vel d, ℂ) := 𝓕⁻ m
    let Φ := fun (q : ℝ) (y : Vel d) => ((‖y‖ ^ q : ℝ) : ℂ) * χ.lowSchwartz 0 y
    let W : ℝ → Vel d → ℂ := fun q => 𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 (Φ q) ξ)
    W γ v * ((‖v‖ ^ p : ℝ) : ℂ) - W (γ + p) v =
      ∫ y, K (v - y) * Φ γ y * ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ) := by
  dsimp only
  let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window j, χ.blockSchwartz i
  let K : 𝓢(Vel d, ℂ) := 𝓕⁻ m
  let φ : 𝓢(Vel d, ℂ) := χ.lowSchwartz 0
  let Φ (q : ℝ) (y : Vel d) : ℂ := ((‖y‖ ^ q : ℝ) : ℂ) * φ y
  have hs : Function.support (φ : Vel d → ℂ) ⊆ ball 0 2 := by
    intro y hy
    rw [mem_ball_zero_iff]
    by_contra! h
    apply hy
    have hz : χ.low 0 y = 0 := χ.low_eq_zero (by simpa using h)
    simp [φ, hz]
  have hΦ (q : ℝ) (hq : -(d : ℝ) < q) : Integrable (Φ q) :=
    PDEResLib.integrable_norm_rpow_mul_of_support_subset_ball
      (by simpa only [finrank_euclideanSpace_fin] using hq) φ.continuous.measurable
      (SchwartzMap.norm_le_seminorm ℝ φ) hs
  have hΦ₁ := hΦ γ hγ
  have hΦ₂ := hΦ (γ + p) (by linarith)
  have hmul : (fun y => K (v - y) * Φ γ y * ((‖y‖ ^ p : ℝ) : ℂ)) =ᵐ[volume]
      fun y => K (v - y) * Φ (γ + p) y := by
    filter_upwards [Measure.ae_ne volume (0 : Vel d)] with y hy
    dsimp only [Φ]
    rw [Real.rpow_add (norm_pos_iff.mpr hy), Complex.ofReal_mul]
    ring
  have hK (q : ℝ) (hq : Integrable (Φ q)) : Integrable (fun y => K (v - y) * Φ q y) :=
    CZKernel.integrable_conv_integrand K.continuous.aestronglyMeasurable
      (SchwartzMap.norm_le_seminorm ℝ K) hq v
  change 𝓕⁻ (fun ξ => m ξ * 𝓕 (Φ γ) ξ) v * _ -
    𝓕⁻ (fun ξ => m ξ * 𝓕 (Φ (γ + p)) ξ) v = _
  rw [← CZKernel.conv_fourierInv_eq m.integrable hΦ₁,
    ← CZKernel.conv_fourierInv_eq m.integrable hΦ₂]
  simp only [← SchwartzMap.fourierInv_coe, ConvolutionL2.conv]
  change (∫ y, K (v - y) * Φ γ y) * _ - (∫ y, K (v - y) * Φ (γ + p) y) = _
  rw [← integral_congr_ae hmul]
  exact PDEResLib.integral_mul_norm_rpow_sub_integral_eq K (Φ γ) v p
    (hK γ hΦ₁) ((hK (γ + p) hΦ₂).congr hmul.symm)

/-- The common rate in the low kinetic block commutator, with the sharper
square-root logarithm at the borderline exponent. -/
def commutatorL2Rate (b N : ℝ) : ℝ :=
  if b < 1 then N ^ (-b)
  else if b = 1 then N⁻¹ * Real.sqrt (1 + Real.log N) else N⁻¹

/-- The piecewise (L²) estimate of He, Proposition 2.2(ii), for windows
centered at index `j + 2`. The radial input only needs to be bounded and measurable. -/
theorem exists_eLpNorm_window_localizedPower_sub_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ p R M : ℝ} (hR : 1 ≤ R)
    {φ : Vel d → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    (hp : 0 < p) (hp2 : p ≤ 2) (hγ : -(d : ℝ) < γ) (hγp : -(d : ℝ) < γ + p - 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ j
      let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
      eLpNorm (fun v => ∫ y, K (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
        ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)) 2 volume ≤
          C * ENNReal.ofReal (commutatorL2Rate (γ + p + d / 2) N) := by
  have hg : -(Module.finrank ℝ (Vel d) : ℝ) < γ := by
    simpa only [finrank_euclideanSpace_fin] using hγ
  have hgp : -(Module.finrank ℝ (Vel d) : ℝ) < γ + p - 1 := by
    simpa only [finrank_euclideanSpace_fin] using hγp
  obtain ⟨C, hC, H⟩ := PDEResLib.exists_eLpNorm_scaledKernel_localizedPower_sub_le
    (χ.lowSchwartz 3 - χ.lowSchwartz 0) hR hφ hM hs hp hp2 hg hgp
  refine ⟨C, hC, fun j => ?_⟩
  dsimp only
  rw [χ.fourierInv_sum_window_blockSchwartz j]
  simpa only [finrank_euclideanSpace_fin, commutatorL2Rate]
    using H ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))

/-- The positive-range split of Proposition 2.2(ii) for windows centered
at index `j + 2`. The near part is in (L²) and the far part is in (L∞). -/
theorem exists_norm_window_localizedPower_sub_le_near_add_far {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ p R M : ℝ} (hR : 1 ≤ R)
    {φ : Vel d → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    (hp : 0 < p) (hp2 : p ≤ 2) (hγ : -(d : ℝ) < γ) (hβ : 0 < γ + p) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ j
      let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window (j + 2), χ.blockSchwartz i)
      let b := min (γ + p) 1
      ∃ B₁ B₂ : Vel d → ℝ,
        eLpNorm B₁ 2 volume ≤ C * ENNReal.ofReal (N ^ (-b - d / 2)) ∧
        eLpNorm B₂ ∞ volume ≤ D * ENNReal.ofReal (N ^ (-b)) ∧
        ∀ᵐ v ∂volume, ‖∫ y, K (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
          ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
  obtain ⟨C, D, hC, hD, H⟩ := PDEResLib.exists_norm_scaledKernel_localizedPower_sub_le_near_add_far
    (χ.lowSchwartz 3 - χ.lowSchwartz 0) hR hφ hM hs hp hp2
    (by simpa only [finrank_euclideanSpace_fin] using hγ) hβ
  refine ⟨C, D, hC, hD, fun j => ?_⟩
  dsimp only
  rw [χ.fourierInv_sum_window_blockSchwartz j]
  simpa only [finrank_euclideanSpace_fin] using H ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))

/-- The difference between applying the frequency window and multiplying
the low kinetic block by the power `‖v‖ ^ p`. -/
def windowLowKineticCommutator {d : ℕ} (χ : Besov.Cutoff (Vel d)) (j : ℕ)
    (γ p : ℝ) (v : Vel d) : ℂ :=
  let m : 𝓢(Vel d, ℂ) := ∑ i ∈ Besov.Cutoff.window j, χ.blockSchwartz i
  let Φ := fun (q : ℝ) (y : Vel d) => ((‖y‖ ^ q : ℝ) : ℂ) * χ.lowSchwartz 0 y
  let W : ℝ → Vel d → ℂ := fun q => 𝓕⁻ (fun ξ : Vel d => m ξ * 𝓕 (Φ q) ξ)
  W γ v * ((‖v‖ ^ p : ℝ) : ℂ) - W (γ + p) v

/-- The support of `(χ.lowSchwartz 0 : Vel d → ℂ)` is contained in `closedBall 0 2`. -/
private theorem lowSchwartz_support_subset_closedBall_two {d : ℕ} (χ : Besov.Cutoff (Vel d)) :
    Function.support (χ.lowSchwartz 0 : Vel d → ℂ) ⊆ closedBall 0 2 := by
  intro v hv
  rw [mem_closedBall_zero_iff]
  by_contra! h
  apply hv
  have hz : χ.low 0 v = 0 := χ.low_eq_zero (by simpa using h.le)
  simp [hz]

/-- The (L²) norm of the actual low kinetic block commutator is finite at
each window index, including the two windows that contain the low block. -/
theorem eLpNorm_windowLowKineticCommutator_ne_top {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (j : ℕ) {γ p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(d : ℝ) < γ) (hγp : -(d : ℝ) < γ + p - 1) :
    eLpNorm (windowLowKineticCommutator χ j γ p) 2 volume ≠ ⊤ := by
  let K : 𝓢(Vel d, ℂ) := 𝓕⁻ (∑ i ∈ Besov.Cutoff.window j, χ.blockSchwartz i)
  have he := funext (window_low_kineticPower_sub_eq_integral χ j hγ hp)
  change windowLowKineticCommutator χ j γ p = _ at he
  rw [he]
  exact PDEResLib.eLpNorm_integral_localizedPower_sub_ne_top K (by norm_num)
    (χ.lowSchwartz 0).continuous.measurable (SchwartzMap.norm_le_seminorm ℝ (χ.lowSchwartz 0))
    (lowSchwartz_support_subset_closedBall_two χ) hp hp2
    (by simpa only [finrank_euclideanSpace_fin] using hγ)
    (by simpa only [finrank_euclideanSpace_fin] using hγp)

/-- **He, Proposition 2.2(ii), (L²) regimes.** Every window is included.
The annular window scale is `2 ^ (j - 2)`, with unit scale at the boundary. -/
theorem exists_eLpNorm_windowLowKineticCommutator_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(d : ℝ) < γ) (hγp : -(d : ℝ) < γ + p - 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      eLpNorm (windowLowKineticCommutator χ j γ p) 2 volume ≤
        C * ENNReal.ofReal (commutatorL2Rate (γ + p + d / 2) ((2 : ℝ) ^ (j - 2))) := by
  let φ := χ.lowSchwartz 0
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_window_localizedPower_sub_le χ (by norm_num)
    φ.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ φ)
    (lowSchwartz_support_subset_closedBall_two χ) hp hp2 hγ hγp
  let A (j : ℕ) := eLpNorm (windowLowKineticCommutator χ j γ p) 2 volume
  have hA (j : ℕ) : A j ≠ ⊤ := eLpNorm_windowLowKineticCommutator_ne_top χ j hp hp2 hγ hγp
  let D := max C (max (A 0) (A 1))
  refine ⟨D, ne_top_of_le_ne_top (max_lt (lt_top_iff_ne_top.mpr hC)
    (max_lt (lt_top_iff_ne_top.mpr (hA 0)) (lt_top_iff_ne_top.mpr (hA 1)))).ne le_rfl, ?_⟩
  have hzero : commutatorL2Rate (γ + p + d / 2) 1 = 1 := by
    unfold commutatorL2Rate
    split_ifs <;> simp
  intro j
  cases j with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, hzero, ENNReal.ofReal_one, mul_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  | succ j =>
    cases j with
    | zero =>
      norm_num only [Nat.succ_eq_add_one, zero_add, Nat.reduceSub, pow_zero, hzero,
        ENNReal.ofReal_one, mul_one]
      exact (le_max_right _ _).trans (le_max_right _ _)
    | succ j =>
      have he := funext (window_low_kineticPower_sub_eq_integral χ (j + 2) hγ hp)
      change windowLowKineticCommutator χ (j + 2) γ p = _ at he
      rw [show j + 1 + 1 = j + 2 by omega, Nat.add_sub_cancel, he]
      exact (h j).trans (mul_le_mul' (le_max_left _ _) le_rfl)

/-- **He, Proposition 2.2(ii), positive regime.** The low kinetic commutator
has pointwise majorants with separate (L²) and (L∞) norm bounds. The
representatives of the majorants can be chosen for the inequality to hold everywhere. -/
theorem exists_norm_windowLowKineticCommutator_le_add {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hγ : -(d : ℝ) < γ) (hβ : 0 < γ + p) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ (j - 2)
      let b := min (γ + p) 1
      ∃ B₁ B₂ : Vel d → ℝ,
        eLpNorm B₁ 2 volume ≤ C * ENNReal.ofReal (N ^ (-b - d / 2)) ∧
        eLpNorm B₂ ∞ volume ≤ D * ENNReal.ofReal (N ^ (-b)) ∧
        ∀ v, ‖windowLowKineticCommutator χ j γ p v‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
  classical
  let φ := χ.lowSchwartz 0
  obtain ⟨C, D, hC, hD, h⟩ := exists_norm_window_localizedPower_sub_le_near_add_far χ
    (by norm_num) φ.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ φ)
    (lowSchwartz_support_subset_closedBall_two χ) hp hp2 hγ hβ
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hγp : -(d : ℝ) < γ + p - 1 := by linarith
  let A (j : ℕ) := eLpNorm (windowLowKineticCommutator χ j γ p) 2 volume
  have hA (j : ℕ) : A j ≠ ⊤ := eLpNorm_windowLowKineticCommutator_ne_top χ j hp hp2 hγ hγp
  let C' := max C (max (A 0) (A 1))
  have hC' : C' ≠ ⊤ := (max_lt (lt_top_iff_ne_top.mpr hC)
    (max_lt (lt_top_iff_ne_top.mpr (hA 0)) (lt_top_iff_ne_top.mpr (hA 1)))).ne
  refine ⟨C', D, hC', hD, ?_⟩
  have hboundary (j : ℕ) (hj : j < 2) :
      ∃ B₁ B₂ : Vel d → ℝ, eLpNorm B₁ 2 volume ≤ C' ∧ eLpNorm B₂ ∞ volume ≤ D ∧
        ∀ v, ‖windowLowKineticCommutator χ j γ p v‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
    refine ⟨fun v => ‖windowLowKineticCommutator χ j γ p v‖, 0, ?_, by simp, by simp⟩
    rw [eLpNorm_norm _ (aestronglyMeasurable_of_eLpNorm_ne_top (hA j))]
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  intro j
  by_cases hj : j < 2
  · simpa only [Nat.sub_eq_zero_of_le hj.le, pow_zero, Real.one_rpow,
      ENNReal.ofReal_one, mul_one] using hboundary j hj
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 2 := ⟨j - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    obtain ⟨B₁, B₂, h₁, h₂, hB⟩ := h i
    have he := funext (window_low_kineticPower_sub_eq_integral χ (i + 2) hγ hp)
    change windowLowKineticCommutator χ (i + 2) γ p = _ at he
    let T := windowLowKineticCommutator χ (i + 2) γ p
    have hB' : ∀ᵐ v ∂volume, ‖T v‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
      filter_upwards [hB] with v hv
      exact (le_of_eq (congrArg (fun f : Vel d → ℂ => ‖f v‖) he)).trans hv
    let B₁' (v : Vel d) := if ‖T v‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ then B₁ v else ‖T v‖
    have hB₁ : B₁' =ᵐ[volume] B₁ := by
      filter_upwards [hB'] with v hv
      exact if_pos hv
    refine ⟨B₁', B₂, ?_, h₂, fun v => ?_⟩
    · rw [eLpNorm_congr_ae hB₁]
      exact h₁.trans (mul_le_mul' (le_max_left _ _) le_rfl)
    · change ‖T v‖ ≤ ‖B₁' v‖ + ‖B₂ v‖
      unfold B₁'
      split_ifs with hv
      · exact hv
      · simp

end KineticTheory.Boltzmann.NonCutoff
