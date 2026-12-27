import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.DyadicKineticFactor
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.AnnularMultipliers
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.ScaledPowerLocalization
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.RadialMultiplierProfile
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier

/-!
# Independent annular localization of the low kinetic block

The annulus on the kinetic symbol is independent of the test window.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The support of `((χ.lowSchwartz 0 : 𝓢(Vel d, ℂ)) : Vel d → ℂ)` is contained in `ball 0 2`. -/
private theorem support_lowSchwartz_zero_subset_ball {d : ℕ} (χ : Besov.Cutoff (Vel d)) :
    Function.support ((χ.lowSchwartz 0 : 𝓢(Vel d, ℂ)) : Vel d → ℂ) ⊆ ball 0 2 := by
  intro y hy
  rw [mem_ball_zero_iff]
  by_contra! h
  apply hy
  have hz : χ.low 0 y = 0 := χ.low_eq_zero (by simpa using h)
  simpa using congrArg (fun t : ℝ => (t : ℂ)) hz

/-- If `-(d : ℝ) < γ`, then `(fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v)` is
integrable. -/
private theorem integrable_low_kineticPower {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d))
    {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    Integrable (fun v : Vel d => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) :=
  PDEResLib.integrable_norm_rpow_mul_of_support_subset_ball
    (by simpa only [finrank_euclideanSpace_fin] using hγ)
    (χ.lowSchwartz 0).continuous.measurable
    (SchwartzMap.norm_le_seminorm ℝ (χ.lowSchwartz 0))
    (support_lowSchwartz_zero_subset_ball χ)

/-- Every nonnegative integer moment of an integrable low kinetic power is finite,
since the cutoff is compactly supported. -/
theorem integrable_norm_pow_mul_low_kineticPower {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ : ℝ} (hγ : -(d : ℝ) < γ) (n : ℕ) :
    Integrable (fun v : Vel d =>
      (‖v‖ ^ n : ℝ) • (((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v)) := by
  let F (v : Vel d) : ℂ := ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
  have hF : Integrable F := integrable_low_kineticPower χ hγ
  refine (hF.norm.const_mul ((2 : ℝ) ^ n)).mono'
    ((measurable_norm.pow_const n).aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)]
  by_cases hz : χ.lowSchwartz 0 z = 0
  · have hzero : F z = 0 := mul_eq_zero_of_right _ hz
    change ‖z‖ ^ n * ‖F z‖ ≤ (2 : ℝ) ^ n * ‖F z‖
    rw [hzero]
    simp
  · have hball := support_lowSchwartz_zero_subset_ball χ hz
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z)
      (mem_ball_zero_iff.mp hball).le _) (norm_nonneg _)

/-- The Fourier transform of the low-frequency cutoff times the kinetic power has decay of order
$d+γ$ on the dilated region. -/
private theorem exists_norm_fourier_low_kineticPower_le_on_dilate
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) (m : 𝓢(Vel d, ℂ))
    {r : ℝ} (hr : 0 < r) (hm : ∀ ξ, m ξ ≠ 0 → r ≤ ‖ξ‖)
    {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℝ, 0 < N → ∀ ξ, m (N⁻¹ • ξ) ≠ 0 →
      ‖𝓕 (fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) ξ‖ ≤
        B * N ^ (-(d + γ)) := by
  let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
  let β : ℝ := (d : ℝ) + γ
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨A, hA, hb⟩ := norm_iteratedFDeriv_fourier_low_kineticPower_le χ hγ 0
  let B := A * r ^ (-β)
  have hB : 0 ≤ B := mul_nonneg hA (Real.rpow_nonneg hr.le _)
  refine ⟨B, hB, fun N hN₀ ξ hx => ?_⟩
  have hξ := hm _ hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₀.le), ← div_eq_inv_mul] at hξ
  have hs := (le_div_iff₀ hN₀).mp hξ
  have hJ : ‖ξ‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by
    have hh := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)
    nlinarith [Real.sqrt_nonneg (1 + ‖ξ‖ ^ 2)]
  have H := hb ξ
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] at H
  change ‖𝓕 Φ ξ‖ ≤ A * (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ (-β) at H
  refine H.trans ?_
  calc
    _ ≤ A * (r * N) ^ (-β) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos hr hN₀) (hs.trans hJ) (neg_nonpos.mpr hβ.le)) hA
    _ = _ := by rw [Real.mul_rpow hr.le hN₀.le, ← mul_assoc]

/-- Pointwise inverse transform estimate for a low physical kinetic block
localized to a frequency annulus. -/
theorem exists_norm_fourierInv_dilate_mul_fourier_low_kineticPower_le
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) (m : 𝓢(Vel d, ℂ))
    {r : ℝ} (hr : 0 < r) (hm : ∀ ξ, m ξ ≠ 0 → r ≤ ‖ξ‖)
    {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 < N → ∀ v : Vel d,
      let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
      ‖𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 Φ ξ) v‖ ≤ C * N ^ (-γ) := by
  obtain ⟨B, hB, H⟩ := exists_norm_fourier_low_kineticPower_le_on_dilate χ m hr hm hγ
  refine ⟨B * (∫ x, ‖m x‖), mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _), ?_⟩
  intro N hN v Φ
  have hΦ : Integrable Φ := integrable_low_kineticPower χ hγ
  let Q := B * N ^ (-(d + γ))
  let M (ξ : Vel d) := ‖m (N⁻¹ • ξ)‖
  have hM : Integrable M (volume : Measure (Vel d)) :=
    m.integrable.norm.comp_smul (inv_ne_zero hN.ne')
  have hpoint (ξ : Vel d) : ‖m (N⁻¹ • ξ) * 𝓕 Φ ξ‖ ≤ Q * M ξ := by
    rw [norm_mul, mul_comm Q (M ξ)]
    by_cases hx : m (N⁻¹ • ξ) = 0
    · simp [M, hx]
    · exact mul_le_mul_of_nonneg_left (H N hN ξ hx) (norm_nonneg _)
  have hi : Integrable (fun ξ : Vel d => m (N⁻¹ • ξ) * 𝓕 Φ ξ) volume :=
    (m.integrable.comp_smul (inv_ne_zero hN.ne')).mul_bdd
      (FourierL2.continuous_fourier_of_integrable hΦ).aestronglyMeasurable
      (ae_of_all _ (FourierL2.norm_fourier_le _))
  have hvol : (∫ ξ : Vel d, M ξ) = N ^ d * ∫ ξ : Vel d, ‖m ξ‖ := by
    change (∫ ξ : Vel d, (fun x : Vel d => ‖m x‖) (N⁻¹ • ξ)) = _
    rw [Measure.integral_comp_smul volume (fun x : Vel d => ‖m x‖) N⁻¹,
      smul_eq_mul, finrank_euclideanSpace_fin, inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg hN.le _)]
  refine (FourierL2.norm_fourierInv_le (fun ξ : Vel d => m (N⁻¹ • ξ) * 𝓕 Φ ξ) v).trans
    ((integral_mono hi.norm (hM.const_mul Q) hpoint).trans_eq ?_)
  rw [integral_const_mul, hvol, ← Real.rpow_natCast N d]
  dsimp only [Q]
  calc
    _ = B * (∫ x, ‖m x‖) * (N ^ (-(d + γ)) * N ^ (d : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hN, show -(d + γ) + (d : ℝ) = -γ by ring]

/-- The annular low physical block has the L² decay from He (2.10)
and Plancherel. The base multiplier vanishes near zero. -/
theorem exists_eLpNorm_fourierInv_dilate_mul_fourier_low_kineticPower_le
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) (m : 𝓢(Vel d, ℂ))
    {r : ℝ} (hr : 0 < r) (hm : ∀ ξ, m ξ ≠ 0 → r ≤ ‖ξ‖)
    {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℝ, 1 ≤ N →
      let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
      eLpNorm (𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 Φ ξ)) 2 volume ≤
        C * ENNReal.ofReal (N ^ (-(γ + (d : ℝ) / 2))) := by
  let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
  let β : ℝ := (d : ℝ) + γ
  have hΦ : Integrable Φ := integrable_low_kineticPower χ hγ
  obtain ⟨B, hB, H⟩ := exists_norm_fourier_low_kineticPower_le_on_dilate χ m hr hm hγ
  refine ⟨ENNReal.ofReal B * eLpNorm m 2 volume,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (m.memLp 2 volume).eLpNorm_ne_top, fun N hN => ?_⟩
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  dsimp only
  have h := PDEResLib.eLpNorm_fourierInv_dilate_mul_le m hN₀
    (FourierL2.continuous_fourier_of_integrable hΦ).measurable
    (mul_nonneg hB (Real.rpow_nonneg hN₀.le _)) (H N hN₀)
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans_eq ?_
  rw [mul_assoc B, ← Real.rpow_add hN₀,
    show -β + (d : ℝ) / 2 = -(γ + (d : ℝ) / 2) by dsimp [β]; ring,
    ENNReal.ofReal_mul hB]
  ac_rfl

/-- The weighted low kinetic block satisfies the three L² regimes of
He, Proposition 2.2(ii), for an independently scaled annular multiplier. -/
theorem exists_eLpNorm_norm_rpow_mul_fourierInv_annular_low_kineticPower_le
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) (m : 𝓢(Vel d, ℂ))
    {r : ℝ} (hr : 0 < r) (hm : ∀ ξ, m ξ ≠ 0 → r ≤ ‖ξ‖) {γ p : ℝ}
    (hγ : -(d : ℝ) < γ) (hp : 0 < p) (hp₂ : p ≤ 2) (hγp : -(d : ℝ) < γ + p - 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℝ, 1 ≤ N →
      let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
      eLpNorm (fun v => ((‖v‖ ^ p : ℝ) : ℂ) *
        𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 Φ ξ) v) 2 volume ≤
          C * ENNReal.ofReal (commutatorL2Rate (γ + p + (d : ℝ) / 2) N) := by
  let φ := χ.lowSchwartz 0
  let Φ (q : ℝ) (v : Vel d) := ((‖v‖ ^ q : ℝ) : ℂ) * φ v
  have hq : -(d : ℝ) < γ + p := by linarith
  have hΦ (q : ℝ) (hq : -(d : ℝ) < q) : Integrable (Φ q) :=
    integrable_low_kineticPower χ hq
  have hs : Function.support (φ : Vel d → ℂ) ⊆ closedBall 0 2 :=
    (support_lowSchwartz_zero_subset_ball χ).trans ball_subset_closedBall
  obtain ⟨C₁, hC₁, hcomm⟩ := PDEResLib.exists_eLpNorm_scaledKernel_localizedPower_sub_le
    m (by norm_num : (1 : ℝ) ≤ 2) φ.continuous.measurable
    (SchwartzMap.norm_le_seminorm ℝ φ) hs hp hp₂
    (by simpa only [finrank_euclideanSpace_fin] using hγ)
    (by simpa only [finrank_euclideanSpace_fin] using hγp)
  obtain ⟨C₂, hC₂, hshift⟩ :=
    exists_eLpNorm_fourierInv_dilate_mul_fourier_low_kineticPower_le χ m hr hm hq
  refine ⟨C₁ + C₂, ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩, fun N hN => ?_⟩
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let W (q : ℝ) : Vel d → ℂ := 𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 (Φ q) ξ)
  let P (v : Vel d) := ((‖v‖ ^ p : ℝ) : ℂ) * W γ v
  let E (v : Vel d) := P v - W (γ + p) v
  have hW (q : ℝ) (hq : -(d : ℝ) < q) : Continuous (W q) := by
    have hi : Integrable (fun ξ => m (N⁻¹ • ξ) * 𝓕 (Φ q) ξ) :=
      (m.integrable.comp_smul (inv_ne_zero hN₀.ne')).mul_bdd
        (FourierL2.continuous_fourier_of_integrable (hΦ q hq)).aestronglyMeasurable
        (ae_of_all _ (FourierL2.norm_fourier_le (Φ q)))
    exact FourierL2.continuous_fourierInv_of_integrable hi
  have hE : Measurable E :=
    (((measurable_norm.pow_const p).complex_ofReal.mul (hW γ hγ).measurable).sub
      (hW (γ + p) hq).measurable)
  have he (v : Vel d) := PDEResLib.fourierInv_dilate_mul_fourier_norm_rpow_sub_eq_integral
    m hN₀ (φ : Vel d → ℂ) γ p (hΦ γ hγ) (hΦ (γ + p) hq) v
  have hnormE := hcomm N hN
  dsimp only at hnormE
  simp_rw [← he] at hnormE
  rw [finrank_euclideanSpace_fin] at hnormE
  have hEbound : eLpNorm E 2 volume ≤
      C₁ * ENNReal.ofReal (commutatorL2Rate (γ + p + (d : ℝ) / 2) N) := by
    simpa only [E, P, W, Φ, mul_comm (W γ _) _, commutatorL2Rate] using hnormE
  have hshift' : eLpNorm (W (γ + p)) 2 volume ≤
      C₂ * ENNReal.ofReal (commutatorL2Rate (γ + p + (d : ℝ) / 2) N) :=
    (hshift N hN).trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (PDEResLib.rpow_neg_le_scaledPowerCommutatorRate hN)) _)
  change eLpNorm P 2 volume ≤ _
  rw [show P = E + W (γ + p) by funext v; exact (sub_add_cancel _ _).symm, add_mul]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hEbound hshift')

/-- The annular velocity cutoff as a complex Schwartz test function. -/
private def annularCutoffSchwartz {d : ℕ} {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) : 𝓢(Vel d, ℂ) := by
  have hε : 0 < (1 / 16 : ℝ) := by norm_num
  exact ((AnnularCutoff.hasCompactSupport_cutoff (V := Vel d) hρ hε).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (AnnularCutoff.contDiff_cutoff (V := Vel d) hρ hε))

/-- If `AnnularCutoff.IsProfile ρ` and `annularCutoffSchwartz hρ ξ ≠ 0`, then `(1 / 32 : ℝ)` is
bounded above by the norm of `ξ`. -/
private theorem annularCutoffSchwartz_norm_le {d : ℕ} {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) (ξ : Vel d) (hx : annularCutoffSchwartz hρ ξ ≠ 0) :
    (1 / 32 : ℝ) ≤ ‖ξ‖ := by
  by_contra! hlt
  have hz := AnnularCutoff.cutoff_eq_zero_of_le hρ (by norm_num : 0 < (1 / 16 : ℝ))
    (show ‖ξ‖ ≤ (1 / 16 : ℝ) / 2 by linarith)
  apply hx
  change (AnnularCutoff.cutoff ρ (1 / 16) ξ : ℂ) = 0
  rw [hz, Complex.ofReal_zero]

/-- Rapid weighted decay of an independently localized smooth kinetic
profile. In the Maxwell case of He, Lemma 2.1(1), the profile is the
original low velocity cutoff. -/
theorem exists_rpow_mul_norm_fourierInv_cutoff_schwartz_le
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (P : 𝓢(Vel d, ℂ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ v : Vel d,
      let N := (2 : ℝ) ^ j
      ‖v‖ ^ a * ‖𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (N⁻¹ • ξ) : ℂ) * 𝓕 (P : Vel d → ℂ) ξ) v‖ ≤
        C * N ^ (-(n : ℝ)) := by
  let m : 𝓢(Vel d, ℂ) := annularCutoffSchwartz hρ
  have hmc : HasCompactSupport (m : Vel d → ℂ) :=
    (AnnularCutoff.hasCompactSupport_cutoff (V := Vel d) hρ (by norm_num)).comp_left
      Complex.ofReal_zero
  have hms : ∀ ξ ∈ tsupport (m : Vel d → ℂ), (1 / 32 : ℝ) ≤ ‖ξ‖ :=
    closure_minimal (fun ξ hξ => annularCutoffSchwartz_norm_le hρ ξ hξ)
      (isClosed_le continuous_const continuous_norm)
  obtain ⟨C, hC, hb⟩ :=
    FourierDecayTopOrder.exists_rpow_mul_norm_fourierInv_dilate_mul_dilate_le_of_support_lower_bound
      m (𝓕 P) hmc (by norm_num) hms n
  refine ⟨C, hC, fun j a ha ha₂ v => ?_⟩
  let N := (2 : ℝ) ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hb' := hb 1 N le_rfl hN a ha ha₂ v
  simp only [one_smul, one_pow, one_mul, SchwartzMap.fourier_coe] at hb'
  rw [div_eq_mul_inv, ← Real.rpow_natCast N n, ← Real.rpow_neg (zero_le_one.trans hN)] at hb'
  exact hb'

/-- The low-block estimate for the cutoff used in the separated interactions
of (2.3), with the same normalization as the high-block estimate. -/
theorem exists_eLpNorm_norm_rpow_mul_fourierInv_cutoff_low_kineticPower_le
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) {γ p : ℝ}
    (hγ : -(d : ℝ) < γ) (hp : 0 < p) (hp₂ : p ≤ 2) (hγp : -(d : ℝ) < γ + p - 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ j
      let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
      eLpNorm (fun v => ((‖v‖ ^ p : ℝ) : ℂ) * 𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (N⁻¹ • ξ) : ℂ) * 𝓕 Φ ξ) v) 2 volume ≤
        C * ENNReal.ofReal (commutatorL2Rate (γ + p + (d : ℝ) / 2) N) := by
  obtain ⟨C, hC, H⟩ := exists_eLpNorm_norm_rpow_mul_fourierInv_annular_low_kineticPower_le
    χ (annularCutoffSchwartz hρ) (by norm_num) (annularCutoffSchwartz_norm_le hρ) hγ hp hp₂ hγp
  exact ⟨C, hC, fun j => H ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))⟩

/-- In the positive range of He, Proposition 2.2(ii), the exact cutoff
has two `L²` majorants and one bounded majorant. The second `L²` component
comes from applying the annular symbol to the shifted kinetic power. -/
theorem exists_norm_norm_rpow_mul_fourierInv_cutoff_low_kineticPower_le_add
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) {γ p : ℝ}
    (hγ : -(d : ℝ) < γ) (hp : 0 < p) (hp₂ : p ≤ 2) (hβ : 0 < γ + p) :
    ∃ C D E : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ E ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ j
      let b := min (γ + p) 1
      let Φ (q : ℝ) : Vel d → ℂ := fun v => ((‖v‖ ^ q : ℝ) : ℂ) * χ.lowSchwartz 0 v
      let W (q : ℝ) := 𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (N⁻¹ • ξ) : ℂ) * 𝓕 (Φ q) ξ)
      ∃ B₁ B₂ : Vel d → ℝ,
        eLpNorm B₁ 2 volume ≤ C * ENNReal.ofReal (N ^ (-b - (d : ℝ) / 2)) ∧
        eLpNorm (W (γ + p)) 2 volume ≤ D * ENNReal.ofReal (N ^ (-b - (d : ℝ) / 2)) ∧
        eLpNorm B₂ ∞ volume ≤ E * ENNReal.ofReal (N ^ (-b)) ∧
        ∀ᵐ v ∂volume, ‖((‖v‖ ^ p : ℝ) : ℂ) * W γ v‖ ≤
          ‖B₁ v‖ + ‖W (γ + p) v‖ + ‖B₂ v‖ := by
  let m : 𝓢(Vel d, ℂ) := annularCutoffSchwartz hρ
  let φ := χ.lowSchwartz 0
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hq : -(d : ℝ) < γ + p := by linarith
  have hsupport : Function.support (φ : Vel d → ℂ) ⊆ closedBall 0 2 :=
    (support_lowSchwartz_zero_subset_ball χ).trans ball_subset_closedBall
  obtain ⟨C, E, hC, hE, H⟩ := PDEResLib.exists_norm_scaledKernel_localizedPower_sub_le_near_add_far
    m (by norm_num : (1 : ℝ) ≤ 2) φ.continuous.measurable
    (SchwartzMap.norm_le_seminorm ℝ φ) hsupport hp hp₂
    (by simpa only [finrank_euclideanSpace_fin] using hγ) hβ
  obtain ⟨D, hD, hshift⟩ := exists_eLpNorm_fourierInv_dilate_mul_fourier_low_kineticPower_le
    χ m (by norm_num) (annularCutoffSchwartz_norm_le hρ) hq
  refine ⟨C, D, E, hC, hD, hE, fun j => ?_⟩
  let N := (2 : ℝ) ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨B₁, B₂, h₁, h₂, ha⟩ := H N hN
  rw [finrank_euclideanSpace_fin] at h₁
  refine ⟨B₁, B₂, h₁, ?_, h₂, ?_⟩
  · refine (hshift N hN).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (γ + p) 1])
  · dsimp only at ha ⊢
    simp_rw [← PDEResLib.fourierInv_dilate_mul_fourier_norm_rpow_sub_eq_integral m hN₀
      (φ : Vel d → ℂ) γ p (integrable_low_kineticPower χ hγ)
        (integrable_low_kineticPower χ hq)] at ha
    filter_upwards [ha] with v hv
    let W (q : ℝ) := 𝓕⁻ (fun ξ : Vel d =>
      m (N⁻¹ • ξ) * 𝓕 (fun y => ((‖y‖ ^ q : ℝ) : ℂ) * φ y) ξ)
    let a : ℂ := ((‖v‖ ^ p : ℝ) : ℂ)
    change ‖W γ v * a - W (γ + p) v‖ ≤ _ at hv
    change ‖a * W γ v‖ ≤ ‖B₁ v‖ + ‖W (γ + p) v‖ + ‖B₂ v‖
    rw [mul_comm a (W γ v)]
    exact (norm_le_norm_sub_add (W γ v * a) (W (γ + p) v)).trans
      ((add_le_add hv (le_refl ‖W (γ + p) v‖)).trans_eq (by ac_rfl))

/-- In the positive kinetic range, the weighted localized low block is
bounded pointwise with the decay used in He, Lemma 2.1(2). -/
theorem exists_norm_rpow_mul_norm_fourierInv_cutoff_low_kineticPower_le
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d)) {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) {γ p : ℝ}
    (hγ : -(d : ℝ) < γ) (hp : 0 < p) (hp₂ : p ≤ 2) (hβ : 0 < γ + p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ v : Vel d,
      let N := (2 : ℝ) ^ j
      let Φ : Vel d → ℂ := fun y => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y
      ‖v‖ ^ p * ‖𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (N⁻¹ • ξ) : ℂ) * 𝓕 Φ ξ) v‖ ≤
        C * N ^ (-min (γ + p) 1) := by
  let m : 𝓢(Vel d, ℂ) := annularCutoffSchwartz hρ
  let ψ := χ.lowSchwartz 0
  let b := min (γ + p) 1
  have hq : -(d : ℝ) < γ + p := by linarith
  have hsupport : Function.support (ψ : Vel d → ℂ) ⊆ closedBall 0 2 :=
    (support_lowSchwartz_zero_subset_ball χ).trans ball_subset_closedBall
  obtain ⟨A, B, hA, hB, hSplit⟩ :=
    PDEResLib.exists_norm_scaledKernel_localizedPower_sub_le_near_add_far_top
      m (by norm_num : (1 : ℝ) ≤ 2) ψ.continuous.measurable
      (SchwartzMap.norm_le_seminorm ℝ ψ) hsupport hp hp₂
      (by simpa only [finrank_euclideanSpace_fin] using hγ) hβ
  obtain ⟨D, hD, hShift⟩ := exists_norm_fourierInv_dilate_mul_fourier_low_kineticPower_le
    χ m (by norm_num) (annularCutoffSchwartz_norm_le hρ) hq
  let C := A + B + ENNReal.ofReal D
  have hC : C ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hA, hB⟩, ENNReal.ofReal_ne_top⟩
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun j v => ?_⟩
  let N := (2 : ℝ) ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let Φ (q : ℝ) (y : Vel d) := ((‖y‖ ^ q : ℝ) : ℂ) * ψ y
  let W (q : ℝ) : Vel d → ℂ := 𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 (Φ q) ξ)
  obtain ⟨U, V, hU, hV, hsub⟩ := hSplit N hN
  simp_rw [← PDEResLib.fourierInv_dilate_mul_fourier_norm_rpow_sub_eq_integral
    m hN₀ (ψ : Vel d → ℂ) γ p (integrable_low_kineticPower χ hγ)
      (integrable_low_kineticPower χ hq)] at hsub
  have hM := ENNReal.ofReal_mul (show 0 ≤ C.toReal from ENNReal.toReal_nonneg)
    (q := N ^ (-b))
  rw [ENNReal.ofReal_toReal hC] at hM
  let f (v : Vel d) := ‖v‖ ^ p * ‖W γ v‖
  have hf : Continuous f := by
    have hΦ : Integrable (Φ γ) := integrable_low_kineticPower χ hγ
    have hF : Integrable (fun ξ : Vel d => m (N⁻¹ • ξ) * 𝓕 (Φ γ) ξ) volume :=
      (m.integrable.comp_smul (inv_ne_zero hN₀.ne')).mul_bdd
      (FourierL2.continuous_fourier_of_integrable hΦ).aestronglyMeasurable
      (ae_of_all _ (FourierL2.norm_fourier_le _))
    exact (continuous_norm.rpow_const (fun _ => Or.inr hp.le)).mul
      (FourierL2.continuous_fourierInv_of_integrable hF).norm
  have hs (v : Vel d) : ‖W (γ + p) v‖ ≤ D * N ^ (-b) :=
    (hShift N hN₀ v).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))) hD)
  have hae : ∀ᵐ v ∂(volume : Measure (Vel d)), f v ≤ C.toReal * N ^ (-b) := by
    filter_upwards [hsub, ae_le_eLpNormEssSup (f := U) (μ := volume),
      ae_le_eLpNormEssSup (f := V) (μ := volume)] with y hy hUy hVy
    change ‖W γ y * ((‖y‖ ^ p : ℝ) : ℂ) - W (γ + p) y‖ ≤ ‖U y‖ + ‖V y‖ at hy
    have hbnd : f y ≤ ‖U y‖ + ‖V y‖ + ‖W (γ + p) y‖ := by
      have hbnd := (norm_le_norm_sub_add (W γ y * ((‖y‖ ^ p : ℝ) : ℂ)) (W (γ + p) y)).trans
        (add_le_add_left hy _)
      simpa only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
        0 ≤ ‖y‖ ^ p), mul_comm (‖W γ y‖)] using hbnd
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    refine (ENNReal.ofReal_le_ofReal hbnd).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, hM]
    have hUb : ‖U y‖ₑ ≤ eLpNorm U ∞ volume := hUy.trans
      (PDEResLib.eLpNormWithoutMeasurability_top.symm.le.trans PDEResLib.eLpNormWithoutMeasurability_le)
    have hVb : ‖V y‖ₑ ≤ eLpNorm V ∞ volume := hVy.trans
      (PDEResLib.eLpNormWithoutMeasurability_top.symm.le.trans PDEResLib.eLpNormWithoutMeasurability_le)
    refine (add_le_add (add_le_add (hUb.trans hU) (hVb.trans hV))
      (ENNReal.ofReal_le_ofReal (hs y))).trans_eq ?_
    rw [ENNReal.ofReal_mul hD]
    dsimp only [C]
    simp only [add_mul]
    rfl
  have hclosed : IsClosed {y | f y ≤ C.toReal * N ^ (-b)} :=
    isClosed_le hf continuous_const
  have hall : (Set.univ : Set (Vel d)) ⊆ {y | f y ≤ C.toReal * N ^ (-b)} := by
    have hd := (Measure.dense_of_ae hae).closure_eq
    rw [← hd]
    exact closure_minimal (fun _ h => h) hclosed
  exact hall (Set.mem_univ v)

/-- Quantitative annular decay with any power strictly below one. -/
theorem exists_eLpNorm_norm_rpow_mul_fourierInv_cutoff_low_kineticPower_le_dyadic_of_lt_one
    (χ : Besov.Cutoff (Vel 3)) {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    {γ s : ℝ} (hγ : -3 < γ) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hγs : -(3 / 2 : ℝ) < γ + 2 * s) {r : ℝ}
    (hrb : r ≤ γ + 2 * s + 3 / 2) (hr : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      let N := (2 : ℝ) ^ j
      let Φ : Vel 3 → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
      eLpNorm (fun v => ((‖v‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕⁻ (fun ξ : Vel 3 =>
        (AnnularCutoff.cutoff ρ (1 / 16) (N⁻¹ • ξ) : ℂ) * 𝓕 Φ ξ) v) 2 volume ≤
        C * ENNReal.ofReal (N ^ (-r)) := by
  obtain ⟨C, hC, H⟩ := exists_eLpNorm_norm_rpow_mul_fourierInv_cutoff_low_kineticPower_le
    χ hρ (by exact_mod_cast hγ) (p := 2 * s) (by linarith) (by linarith) (by norm_num; linarith)
  let b := γ + 2 * s + 3 / 2
  obtain ⟨D, hD, hd⟩ := PDEResLib.scaledPowerCommutatorRate_le_rpow_of_lt_one
    (b := b) hrb hr
  refine ⟨C * ENNReal.ofReal D, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, fun j => ?_⟩
  let N := (2 : ℝ) ^ j
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  refine (H j).trans ?_
  change C * ENNReal.ofReal (commutatorL2Rate b N) ≤ _
  rw [mul_assoc, ← ENNReal.ofReal_mul hD]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hd hN)) C

/-- The finite-frequency low kinetic profile is Schwartz. Compact support
of the original kinetic factor gives every Fourier derivative for \`γ > -d\`. -/
theorem exists_schwartz_fourierInv_cutoff_low_kineticPower
    {d : ℕ} [NeZero d] (χ : Besov.Cutoff (Vel d))
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {γ : ℝ} (hγ : -(d : ℝ) < γ) (j : ℕ) :
    ∃ P : 𝓢(Vel d, ℂ), ∀ v,
      P v = 𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
          𝓕 (fun z : Vel d => ((‖z‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 z) ξ) v := by
  let N : ℝ := (2 : ℝ) ^ j
  have hN : 0 < N := by positivity
  let F (z : Vel d) : ℂ := ((‖z‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 z
  have hf : ContDiff ℝ ∞ (𝓕 F) := by
    apply Real.contDiff_fourier (N := ⊤)
    intro n _
    simpa only [norm_smul, Real.norm_eq_abs, abs_pow, abs_norm] using
      (integrable_norm_pow_mul_low_kineticPower χ hγ n).norm
  let m : 𝓢(Vel d, ℂ) := FourierSchwartz.dilate N⁻¹ (inv_ne_zero hN.ne')
    (annularCutoffSchwartz hρ)
  let G (ξ : Vel d) := m ξ * 𝓕 F ξ
  have hG : ContDiff ℝ ∞ G := (m.smooth ⊤).mul hf
  have hGc : HasCompactSupport G := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Vel d) (32 * N))
    intro ξ hξ
    have hbound : 32 * N < ‖ξ‖ := lt_of_not_ge (fun h => hξ (mem_closedBall_zero_iff.mpr h))
    have hscale : (32 : ℝ) ≤ ‖N⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ hN).2 (by simpa only [mul_comm N] using hbound.le)
    have hz := AnnularCutoff.cutoff_eq_zero_of_ge hρ (by norm_num : 0 < (1 / 16 : ℝ))
      (show 2 * (1 / 16 : ℝ)⁻¹ ≤ ‖N⁻¹ • ξ‖ by norm_num; exact hscale)
    change (AnnularCutoff.cutoff ρ (1 / 16) (N⁻¹ • ξ) : ℂ) * 𝓕 F ξ = 0
    rw [hz, Complex.ofReal_zero, zero_mul]
  let P := hGc.toSchwartzMap hG
  refine ⟨𝓕⁻ P, fun v => ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  rfl

/-- The independently localized low kinetic symbol comes from a continuous,
real radial integrable profile when the Littlewood–Paley cutoff is radial. -/
theorem exists_real_profile_fourier_annular_low_kineticPower {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (hχ : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {γ : ℝ} (hγ : -(d : ℝ) < γ)
    (j : ℕ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Integrable (fun v : Vel d => (φ ‖v‖ : ℂ)) ∧
      (∀ v : Vel d, (φ ‖v‖ : ℂ) = 𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        𝓕 (fun y : Vel d => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y) ξ) v) ∧
      ∀ ξ : Vel d, 𝓕 (fun v : Vel d => (φ ‖v‖ : ℂ)) ξ =
        (AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        𝓕 (fun y : Vel d => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y) ξ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Vel d)
  let e : sphere (0 : Vel d) 1 :=
    ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩
  let B : ℝ := ((2 : ℝ) ^ j)⁻¹
  let m : 𝓢(Vel d, ℂ) :=
    FourierSchwartz.dilate B (by dsimp [B]; positivity) (annularCutoffSchwartz hρ)
  let f (y : Vel d) := ‖y‖ ^ γ * χ y
  have hf (y : Vel d) : (f y : ℂ) = ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y := by
    simp [f, Besov.Cutoff.low]
  have hm (ξ : Vel d) : m ξ = (AnnularCutoff.cutoff ρ (1 / 16) (B • ξ) : ℂ) := rfl
  have hmr (A : Vel d ≃ₗᵢ[ℝ] Vel d) (ξ : Vel d) : m (A ξ) = m ξ := by
    rw [hm, hm]
    simp only [AnnularCutoff.cutoff, norm_smul, A.norm_map]
  have hfr (A : Vel d ≃ₗᵢ[ℝ] Vel d) (y : Vel d) : f (A y) = f y := by
    simp only [f, A.norm_map, hχ]
  have hfi : Integrable (fun y : Vel d => (f y : ℂ)) := by
    simpa only [hf] using integrable_low_kineticPower χ hγ
  simpa only [hm, hf] using PDEResLib.exists_real_profile_fourierInv_mul_fourier
    e m f (fun ξ => by rw [hm, Complex.ofReal_im]) hmr hfr hfi

/-- Represent the independently localized Fourier transform of a real radial
Schwartz profile by a real radial Schwartz function. -/
theorem exists_real_profile_fourierInv_cutoff_schwartz {d : ℕ} [NeZero d]
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (j : ℕ) (P : 𝓢(Vel d, ℂ))
    (hP : ∀ v, (P v).im = 0)
    (hPr : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, P (A v) = P v) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∃ W : 𝓢(Vel d, ℂ),
      (∀ v, (φ ‖v‖ : ℂ) = W v) ∧
      (∀ v, (φ ‖v‖ : ℂ) = 𝓕⁻ (fun ξ : Vel d =>
        (AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        𝓕 (P : Vel d → ℂ) ξ) v) ∧
      ∀ ξ, 𝓕 (fun v : Vel d => (φ ‖v‖ : ℂ)) ξ =
        (AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) *
        𝓕 (P : Vel d → ℂ) ξ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Vel d)
  let e : sphere (0 : Vel d) 1 :=
    ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩
  let B : ℝ := ((2 : ℝ) ^ j)⁻¹
  let m : 𝓢(Vel d, ℂ) :=
    FourierSchwartz.dilate B (by dsimp [B]; positivity) (annularCutoffSchwartz hρ)
  have hm (ξ : Vel d) : m ξ = (AnnularCutoff.cutoff ρ (1 / 16) (B • ξ) : ℂ) := rfl
  have hmr (A : Vel d ≃ₗᵢ[ℝ] Vel d) (ξ : Vel d) : m (A ξ) = m ξ := by
    rw [hm, hm]
    simp only [AnnularCutoff.cutoff, norm_smul, A.norm_map]
  have hre : (fun v => ((P v).re : ℂ)) = (P : Vel d → ℂ) :=
    funext fun v => Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hP v).symm)
  obtain ⟨φ, hc, _, hRep, hF⟩ := PDEResLib.exists_real_profile_fourierInv_mul_fourier
    e m (fun v => (P v).re) (fun ξ => by rw [hm, Complex.ofReal_im]) hmr
    (fun A v => by rw [hPr A v]) (by rw [hre]; exact P.integrable)
  rw [hre] at hRep hF
  let W := SchwartzMap.fourierMultiplierCLM ℂ (m : Vel d → ℂ) P
  refine ⟨φ, hc, W, fun v => ?_, fun v => ?_, fun ξ => ?_⟩
  · rw [hRep, show W = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 P)) from rfl,
      SchwartzMap.fourierInv_coe]
    have he : (fun ξ => m ξ * 𝓕 (P : Vel d → ℂ) ξ) =
        ((SchwartzMap.smulLeftCLM ℂ m (𝓕 P)) : Vel d → ℂ) := by
      funext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
        SchwartzMap.fourier_coe]
    rw [he]
  · simpa only [hm] using hRep v
  · simpa only [hm] using hF ξ

end KineticTheory.Boltzmann.NonCutoff
