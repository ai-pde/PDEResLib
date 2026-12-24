import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.LocalizedPowers

/-!
# Commutator bounds for scaled Fourier kernels

The scale dependence comes from the weighted norms of the scaled kernel
and the radial masses of a ball and annulus. These are the convolution
estimates used in He, Proposition 2.2(ii).
-/

open MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform SchwartzMap

noncomputable section

namespace PDEResLib

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- Local notation for `Module.finrank ℝ V`. -/
local notation "d" => Module.finrank ℝ V

-- The three regimes of He, Proposition 2.2(ii).
/-- Local notation for `ite ((b : ℝ) < 1) ((N : ℝ) ^ (-(b : ℝ))) (ite ((b : ℝ) = 1) ((N : ℝ)⁻¹ *
Real.sqrt (1 + Real.log N)) ((N : ℝ)⁻¹))`. -/
local notation "powerRate" b:arg N:arg =>
  ite ((b : ℝ) < 1) ((N : ℝ) ^ (-(b : ℝ)))
    (ite ((b : ℝ) = 1) ((N : ℝ)⁻¹ * Real.sqrt (1 + Real.log N)) ((N : ℝ)⁻¹))

/-- The unmodified power bound is dominated by the commutator rate. -/
theorem rpow_neg_le_scaledPowerCommutatorRate {b N : ℝ} (hN : 1 ≤ N) :
  N ^ (-b) ≤ powerRate b N := by
  rcases lt_trichotomy b 1 with hb | hb | hb
  · simp [hb]
  · rw [hb, if_neg (lt_irrefl _), if_pos rfl, Real.rpow_neg_one]
    refine le_mul_of_one_le_right (by positivity) ?_
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [Real.log_nonneg hN] :
      1 ≤ 1 + Real.log N)
  · rw [if_neg hb.not_gt, if_neg hb.ne', ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- One power majorant across the three regimes, with the critical
logarithm absorbed by the gap between exponents one and three quarters. -/
theorem scaledPowerCommutatorRate_le_rpow {b N : ℝ} (hN : 1 ≤ N) :
    powerRate b N ≤ 2 * N ^ (-min b (3 / 4)) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  rcases lt_trichotomy b 1 with hb | rfl | hb
  · rw [if_pos hb]
    exact (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [if_neg (lt_irrefl _), if_pos rfl, min_eq_right (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    have hNhalf : 1 ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
    have hlog := Real.log_le_rpow_div hN₀.le (show 0 < (1 / 2 : ℝ) by norm_num)
    have hlog' : 1 + Real.log N ≤ 4 * N ^ (1 / 2 : ℝ) := by linarith
    calc
      _ ≤ N⁻¹ * Real.sqrt (4 * N ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog') (inv_nonneg.mpr hN₀.le)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
            norm_num,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hN₀.le, ← Real.rpow_neg_one]
        have hh := Real.rpow_add hN₀ (-1) ((1 / 2 : ℝ) * (1 / 2))
        rw [← mul_left_comm, ← hh]
        norm_num
  · rw [if_neg hb.not_gt, if_neg hb.ne', min_eq_right (by linarith : (3 / 4 : ℝ) ≤ b),
      ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- Below exponent one, the logarithmic commutator rate has a power majorant. -/
theorem scaledPowerCommutatorRate_le_rpow_of_lt_one {b r : ℝ} (hrb : r ≤ b) (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℝ}, 1 ≤ N → powerRate b N ≤ C * N ^ (-r) := by
  let δ := 2 * (1 - r)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C := Real.sqrt (1 + δ⁻¹)
  have hC : 1 ≤ C := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    linarith [inv_nonneg.mpr hδ.le]
  refine ⟨C, (zero_le_one : (0 : ℝ) ≤ 1).trans hC, fun {N} hN => ?_⟩
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  rcases lt_trichotomy b 1 with hb | rfl | hb
  · rw [if_pos hb]
    exact (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hrb)).trans
      (le_mul_of_one_le_left (by positivity) hC)
  · rw [if_neg (lt_irrefl _), if_pos rfl]
    have hNδ : 1 ≤ N ^ δ := Real.one_le_rpow hN hδ.le
    have hl : 1 + Real.log N ≤ (1 + δ⁻¹) * N ^ δ := by
      have H := Real.log_le_rpow_div hN₀.le hδ
      rw [div_eq_mul_inv] at H
      linarith
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (N ^ δ), ← Real.rpow_mul hN₀.le]
    rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hN₀]
    have hexp : -1 + δ * (1 / 2) = -r := by dsimp [δ]; ring
    rw [hexp]
  · rw [if_neg hb.not_gt, if_neg hb.ne', ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) hC)

/-- The weighted ball convolution at scale `N`, with the radial mass explicit. -/
theorem eLpNorm_scaledKernel_convolution_ball_norm_rpow_le
    (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) {γ a M : ℝ} (hγ : -(d : ℝ) < γ)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m hN
    let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
    eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (ball (0 : V) N⁻¹).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
      ENNReal.ofReal (N ^ (-a - γ - d / 2)) *
        (eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 2 volume * (ENNReal.ofReal M *
          (ENNReal.ofReal (d / (d + γ)) * volume (ball (0 : V) 1)))) := by
  dsimp only
  have hk : Measurable (fun v => ‖v‖ ^ a *
      ‖(FourierSchwartz.scaledKernel m hN : 𝓢(V, ℂ)) v‖) :=
    (measurable_norm.pow_const a).mul (SchwartzMap.continuous _).norm.measurable
  refine (PDEResLib.eLpNorm_convolution_indicator_ball_norm_rpow_mul_le
    hγ (inv_pos.mpr hN) hk.aestronglyMeasurable hφ hM).trans ?_
  rw [FourierSchwartz.eLpNorm_norm_rpow_mul_norm_scaledKernel]
  have hexp : (d : ℝ) * (1 - (1 / (2 : ℝ≥0∞)).toReal) - a = d / 2 - a := by
    norm_num
    ring
  have hrad : (d : ℝ) * (N⁻¹) ^ (d + γ) / (d + γ) =
      (N⁻¹) ^ (d + γ) * (d / (d + γ)) := by ring
  rw [hexp, hrad, ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hN.le) _)]
  have hscale : ENNReal.ofReal (N ^ (d / 2 - a)) *
      ENNReal.ofReal ((N⁻¹) ^ (d + γ)) =
      ENNReal.ofReal (N ^ (-a - γ - d / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _), Real.inv_rpow hN.le,
      ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
    congr 2
    ring
  exact le_of_eq (by rw [← hscale]; ac_rfl)

/-- The weighted ball convolution at scale `N`, in the supremum norm. -/
theorem eLpNorm_scaledKernel_convolution_ball_norm_rpow_le_top
    (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) {γ a M : ℝ} (hγ : -(d : ℝ) < γ)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m hN
    let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
    eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (ball (0 : V) N⁻¹).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) ∞ volume ≤
      ENNReal.ofReal (N ^ (-a - γ)) *
        (eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) ∞ volume * (ENNReal.ofReal M *
          (ENNReal.ofReal (d / (d + γ)) * volume (ball (0 : V) 1)))) := by
  dsimp only
  let K := FourierSchwartz.scaledKernel m hN
  let k : V → ℝ := fun v => ‖v‖ ^ a * ‖K v‖
  let f := (ball (0 : V) N⁻¹).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)
  have hk : AEStronglyMeasurable k volume :=
    ((measurable_norm.pow_const a).mul K.continuous.norm.measurable).aestronglyMeasurable
  have hf : AEStronglyMeasurable f volume :=
    ((((measurable_norm.pow_const γ).complex_ofReal.mul hφ).norm).indicator
      measurableSet_ball).aestronglyMeasurable
  have h := PDEResLib.eLpNorm_convolution_indicator_ball_norm_rpow_mul_le_top
    hγ (inv_pos.mpr hN) k hφ hM
  rw [PDEResLib.eLpNormWithoutMeasurability_eq (hk.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf),
    PDEResLib.eLpNormWithoutMeasurability_eq hk] at h
  refine h.trans ?_
  rw [show k = (fun v => ‖v‖ ^ a * ‖FourierSchwartz.scaledKernel m hN v‖) from rfl,
    FourierSchwartz.eLpNorm_norm_rpow_mul_norm_scaledKernel]
  have hexp : (d : ℝ) * (1 - (1 / (∞ : ℝ≥0∞)).toReal) - a = d - a := by simp
  have hrad : (d : ℝ) * (N⁻¹) ^ (d + γ) / (d + γ) =
      (N⁻¹) ^ (d + γ) * (d / (d + γ)) := by ring
  rw [hexp, hrad, ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hN.le) _)]
  have hscale : ENNReal.ofReal (N ^ ((d : ℝ) - a)) *
      ENNReal.ofReal ((N⁻¹) ^ (d + γ)) =
      ENNReal.ofReal (N ^ (-a - γ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _), Real.inv_rpow hN.le,
      ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
    congr 2
    ring
  exact le_of_eq (by rw [← hscale]; ac_rfl)

/-- The weighted annulus convolution at scale `N`, including its logarithmic case. -/
theorem eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le
    (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) {γ a R M : ℝ} (hR : N⁻¹ ≤ R)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m hN
    let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
    let q : ℝ := d + γ * 2
    eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc N⁻¹ R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
      ENNReal.ofReal (N ^ (-a)) * eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
        ((ENNReal.ofReal M ^ (2 : ℝ) * (d * volume (ball (0 : V) 1) *
          ENNReal.ofReal (if q = 0 then Real.log (R / N⁻¹)
            else (R ^ q - (N⁻¹) ^ q) / q))) ^ (1 / 2 : ℝ)) := by
  dsimp only
  have hk : Measurable (fun v => ‖v‖ ^ a *
      ‖(FourierSchwartz.scaledKernel m hN : 𝓢(V, ℂ)) v‖) :=
    (measurable_norm.pow_const a).mul (SchwartzMap.continuous _).norm.measurable
  have h := PDEResLib.eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le (γ := γ)
    (inv_pos.mpr hN) hR hk.aestronglyMeasurable hφ hM
  rw [FourierSchwartz.eLpNorm_norm_rpow_mul_norm_scaledKernel] at h
  simpa only [div_one, ENNReal.toReal_one, sub_self, mul_zero, zero_sub] using h

/-- The piecewise far convolution rate for a scaled Schwartz Fourier symbol. -/
theorem exists_eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le
    (m : 𝓢(V, ℂ)) {γ a R M : ℝ} (ha : 1 ≤ a) (hR : 1 ≤ R)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℝ) (hN : 1 ≤ N),
      let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
      let b : ℝ := a + γ + d / 2
      eLpNorm ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (norm ⁻¹' Ioc N⁻¹ R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) 2 volume ≤
          C * ENNReal.ofReal (if (b : ℝ) < 1 then (N : ℝ) ^ (-(b : ℝ))
            else if (b : ℝ) = 1 then (N : ℝ)⁻¹ * Real.sqrt (1 + Real.log N) else (N : ℝ)⁻¹) := by
  let q : ℝ := d + γ * 2
  let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
  let S := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume
  let T := (ENNReal.ofReal M ^ (2 : ℝ) * (d * volume (ball (0 : V) 1))) ^ (1 / 2 : ℝ)
  obtain ⟨C, hC₀, hC⟩ := PDEResLib.rpow_mul_sqrt_annulus_rpow_factor_le_of_one_le (q := q) ha hR
  have hS : S ≠ ⊤ :=
    (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz K₀ 1 (zero_le_one.trans ha)).eLpNorm_ne_top
  have hT : T ≠ ⊤ := by
    unfold T
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne))
  refine ⟨S * T * ENNReal.ofReal C,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hS hT) ENNReal.ofReal_ne_top, fun N hN => ?_⟩
  let F := if q = 0 then Real.log (R / N⁻¹) else (R ^ q - (N⁻¹) ^ q) / q
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hr : 0 < N⁻¹ := inv_pos.mpr hN₀
  have hrR : N⁻¹ ≤ R := (inv_le_one_of_one_le₀ hN).trans hR
  have hF : 0 ≤ F := by
    unfold F
    rcases lt_trichotomy q 0 with hq | hq | hq
    · rw [if_neg hq.ne]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr
        (Real.rpow_le_rpow_of_nonpos hr hrR hq.le)) hq.le
    · rw [if_pos hq]
      exact Real.log_nonneg ((le_div_iff₀ hr).2 (by simpa using hrR))
    · rw [if_neg hq.ne']
      exact div_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow hr.le hrR hq.le)) hq.le
  have h := eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le m hN₀ (a := a) (γ := γ) hrR hφ hM
  refine h.trans ?_
  change ENNReal.ofReal (N ^ (-a)) * S *
      (ENNReal.ofReal M ^ (2 : ℝ) *
        ((d * volume (ball (0 : V) 1)) * ENNReal.ofReal F)) ^ (1 / 2 : ℝ) ≤ _
  rw [← mul_assoc (ENNReal.ofReal M ^ (2 : ℝ)) _ (ENNReal.ofReal F),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hF (by norm_num),
    ← Real.sqrt_eq_rpow]
  change ENNReal.ofReal (N ^ (-a)) * S * (T * ENNReal.ofReal (Real.sqrt F)) ≤ _
  calc
    _ = S * T * ENNReal.ofReal (N ^ (-a) * Real.sqrt F) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN₀.le _)]
      ac_rfl
    _ ≤ _ := by
      have hb : a + q / 2 = a + γ + d / 2 := by dsimp [q]; ring
      have h' := ENNReal.ofReal_le_ofReal (hC N hN)
      rw [ENNReal.ofReal_mul hC₀, show -a - q / 2 = -(a + q / 2) by ring, hb] at h'
      simpa only [mul_assoc] using mul_le_mul' (le_refl (S * T)) h'

/-- The power-commutator rate is uniform under scaling of a fixed Schwartz Fourier symbol. -/
theorem exists_eLpNorm_scaledKernel_localizedPower_sub_le
    (m : 𝓢(V, ℂ)) {γ p R M : ℝ} (hR : 1 ≤ R)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    (hp : 0 < p) (hp2 : p ≤ 2) (hγ : -(d : ℝ) < γ) (hγp : -(d : ℝ) < γ + p - 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℝ) (hN : 1 ≤ N),
      let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
      eLpNorm (fun v => ∫ y, K (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
        ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)) 2 volume ≤
          C * ENNReal.ofReal (powerRate (γ + p + d / 2) N) := by
  let K (N : ℝ) (hN : 1 ≤ N) : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
  let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
  let b : ℝ := γ + p + d / 2
  let F (N : ℝ) := ENNReal.ofReal (powerRate b N)
  let B (a q : ℝ) (N : ℝ) (hN : 1 ≤ N) :=
    let k := fun v : V => ‖v‖ ^ a * ‖K N hN v‖
    let f := fun v : V => ‖((‖v‖ ^ q : ℝ) : ℂ) * φ v‖
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ball 0 N⁻¹).indicator f)
      2 volume +
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc N⁻¹ R).indicator f) 2 volume
  have hB (a q : ℝ) (ha : 1 ≤ a) (hq : -(d : ℝ) < q) (hb : a + q + d / 2 = b) :
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℝ) (hN : 1 ≤ N), B a q N hN ≤ C * F N := by
    let U := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 2 volume * (ENNReal.ofReal M *
      (ENNReal.ofReal (d / (d + q)) * volume (ball (0 : V) 1)))
    have hU : U ≠ ⊤ := by
      refine ENNReal.mul_ne_top
        (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz K₀ 2 (zero_le_one.trans ha)).eLpNorm_ne_top ?_
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    obtain ⟨C, hC, hc⟩ :=
      exists_eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le m (γ := q) ha hR hφ hM
    refine ⟨U + C, ENNReal.add_ne_top.mpr ⟨hU, hC⟩, fun N hN => ?_⟩
    have hnear := eLpNorm_scaledKernel_convolution_ball_norm_rpow_le m
      (zero_lt_one.trans_le hN) (a := a) hq hφ hM
    have he : -a - q - d / 2 = -b := by linarith
    dsimp only at hnear
    rw [he, mul_comm (ENNReal.ofReal (N ^ (-b)))] at hnear
    dsimp only at hc
    simp only [hb] at hc
    rw [add_mul]
    exact add_le_add (hnear.trans (mul_le_mul' (le_refl U)
      (ENNReal.ofReal_le_ofReal (rpow_neg_le_scaledPowerCommutatorRate hN)))) (hc N hN)
  obtain ⟨C₁, hC₁, h₁⟩ := hB 1 (γ + p - 1) le_rfl hγp (by dsimp [b]; ring)
  have hcomm (N : ℝ) (hN : 1 ≤ N) := PDEResLib.eLpNorm_integral_localizedPower_sub_le (K N hN)
    (inv_pos.mpr (zero_lt_one.trans_le hN))
    ((inv_le_one_of_one_le₀ hN).trans hR)
    hφ hM hs hp hp2 hγ
    hγp
  by_cases hp₁ : p ≤ 1
  · refine ⟨C₁, hC₁, fun N hN => ?_⟩
    have h := hcomm N hN
    simp only [if_pos hp₁] at h
    exact h.trans (h₁ N hN)
  · obtain ⟨C₂, hC₂, h₂⟩ := hB p γ (le_of_lt (lt_of_not_ge hp₁)) hγ (by dsimp [b]; ring)
    refine ⟨ENNReal.ofReal p * (C₁ + C₂), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩), fun N hN => ?_⟩
    refine (hcomm N hN).trans ?_
    simp only [if_neg hp₁]
    change ENNReal.ofReal p * (B 1 (γ + p - 1) N hN + B p γ N hN) ≤
      ENNReal.ofReal p * (C₁ + C₂) * F N
    rw [mul_assoc, add_mul]
    exact mul_le_mul' le_rfl (add_le_add (h₁ N hN) (h₂ N hN))

omit [Nontrivial V] in
/-- Scaled convolution on the far annulus, from the weighted `L¹` kernel bound. -/
theorem eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le_top
    (m : 𝓢(V, ℂ)) {N : ℝ} (hN : 0 < N) (γ a : ℝ) {R M : ℝ}
    {φ : V → ℂ} (hM : ∀ v, ‖φ v‖ ≤ M) :
    let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m hN
    let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
    PDEResLib.eLpNormWithoutMeasurability ((fun v => ‖v‖ ^ a * ‖K v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (norm ⁻¹' Ioc N⁻¹ R).indicator (fun v => ‖((‖v‖ ^ γ : ℝ) : ℂ) * φ v‖)) ∞ volume ≤
      ENNReal.ofReal (N ^ (-a)) * PDEResLib.eLpNormWithoutMeasurability (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
        ENNReal.ofReal (M * max (N ^ (-γ)) (R ^ γ)) := by
  dsimp only
  let K := FourierSchwartz.scaledKernel m hN
  have hk : Measurable (fun v => ‖v‖ ^ a * ‖K v‖) :=
    (measurable_norm.pow_const a).mul K.continuous.norm.measurable
  have h := eLpNorm_convolution_indicator_annulus_norm_rpow_mul_le_top
    (γ := γ) (R := R) (inv_pos.mpr hN) hk.aestronglyMeasurable hM
  have hk₀ : AEStronglyMeasurable (fun v => ‖v‖ ^ a * ‖(𝓕⁻ m) v‖) volume :=
    ((measurable_norm.pow_const a).mul (𝓕⁻ m).continuous.norm.measurable).aestronglyMeasurable
  rw [PDEResLib.eLpNormWithoutMeasurability_eq hk.aestronglyMeasurable,
    FourierSchwartz.eLpNorm_norm_rpow_mul_norm_scaledKernel,
    ← PDEResLib.eLpNormWithoutMeasurability_eq hk₀,
    Real.inv_rpow hN.le, ← Real.rpow_neg hN.le] at h
  simpa only [div_one, ENNReal.toReal_one, sub_self, mul_zero, zero_sub] using h

/-- The positive-weight commutator has an `L²` near majorant and a bounded
far majorant, uniformly over all dilations of the Schwartz symbol. -/
theorem exists_norm_scaledKernel_localizedPower_sub_le_near_add_far
    (m : 𝓢(V, ℂ)) {γ p R M : ℝ} (hR : 1 ≤ R)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    (hp : 0 < p) (hp2 : p ≤ 2) (hγ : -(d : ℝ) < γ) (hβ : 0 < γ + p) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ (N : ℝ) (hN : 1 ≤ N),
      let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
      let b := min (γ + p) 1
      ∃ B₁ B₂ : V → ℝ,
        eLpNorm B₁ 2 volume ≤ C * ENNReal.ofReal (N ^ (-b - d / 2)) ∧
        eLpNorm B₂ ∞ volume ≤ D * ENNReal.ofReal (N ^ (-b)) ∧
        ∀ᵐ v ∂volume, ‖∫ y, K (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
          ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
  let K (N : ℝ) (hN : 1 ≤ N) : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
  let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
  let b := min (γ + p) 1
  let C (a q : ℝ) := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 2 volume *
    (ENNReal.ofReal M * (ENNReal.ofReal (d / (d + q)) * volume (ball (0 : V) 1)))
  let D (a q : ℝ) := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
    ENNReal.ofReal (M * max 1 (R ^ q))
  let P (N : ℝ) := ENNReal.ofReal (N ^ (-b - d / 2))
  let Q (N : ℝ) := ENNReal.ofReal (N ^ (-b))
  let G (N : ℝ) (hN : 1 ≤ N) (s : Set (V)) (a q : ℝ) :=
    (fun v => ‖v‖ ^ a * ‖K N hN v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      s.indicator (fun v => ‖((‖v‖ ^ q : ℝ) : ℂ) * φ v‖)
  have hC (a q : ℝ) (ha : 0 ≤ a) : C a q ≠ ⊤ :=
    ENNReal.mul_ne_top (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz K₀ 2 ha).eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
  have hD (a q : ℝ) (ha : 0 ≤ a) : D a q ≠ ⊤ :=
    ENNReal.mul_ne_top (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz K₀ 1 ha).eLpNorm_ne_top
      ENNReal.ofReal_ne_top
  have hnear (N : ℝ) (hN : 1 ≤ N) (a q : ℝ) (hq : -(d : ℝ) < q) (hab : a + q = γ + p) :
      eLpNorm (G N hN (ball 0 N⁻¹) a q) 2 volume ≤ C a q * P N := by
    have h := eLpNorm_scaledKernel_convolution_ball_norm_rpow_le
      m (zero_lt_one.trans_le hN) (a := a) hq hφ hM
    refine h.trans ?_
    change ENNReal.ofReal (N ^ (-a - q - d / 2)) * C a q ≤ _
    rw [mul_comm]
    have he : -a - q - d / 2 ≤ -b - d / 2 := by dsimp [b]; linarith [min_le_left (γ + p) 1]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hN he))
  have hfar (N : ℝ) (hN : 1 ≤ N) (a q : ℝ) (ha : 1 ≤ a) (hab : a + q = γ + p) :
      eLpNorm (G N hN (norm ⁻¹' Ioc N⁻¹ R) a q) ∞ volume ≤ D a q * Q N := by
    have hk₀ : AEStronglyMeasurable (fun v => ‖v‖ ^ a * ‖K₀ v‖) volume :=
      ((measurable_norm.pow_const a).mul K₀.continuous.norm.measurable).aestronglyMeasurable
    have hm : AEStronglyMeasurable (G N hN (norm ⁻¹' Ioc N⁻¹ R) a q) volume := by
      have hk : Measurable (fun v => ‖v‖ ^ a * ‖K N hN v‖) :=
        (measurable_norm.pow_const a).mul (K N hN).continuous.norm.measurable
      have hf : Measurable ((norm ⁻¹' Ioc N⁻¹ R).indicator
          (fun v : V => ‖((‖v‖ ^ q : ℝ) : ℂ) * φ v‖)) :=
        (((measurable_norm.pow_const q).complex_ofReal.mul hφ).norm).indicator
          (measurable_norm measurableSet_Ioc)
      exact hk.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf.aestronglyMeasurable
    have h := eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le_top
      m (zero_lt_one.trans_le hN) q a (R := R) hM
    dsimp only at h
    rw [PDEResLib.eLpNormWithoutMeasurability_eq hm, PDEResLib.eLpNormWithoutMeasurability_eq hk₀] at h
    refine h.trans ?_
    let S := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume
    have hM₀ : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
    change ENNReal.ofReal (N ^ (-a)) * S *
      ENNReal.ofReal (M * max (N ^ (-q)) (R ^ q)) ≤ D a q * Q N
    have hb := PDEResLib.rpow_neg_mul_max_rpow_le (R := R) (q := q) hN ha
    rw [hab] at hb
    have he := mul_le_mul_of_nonneg_left hb hM₀
    have hr : 0 ≤ N ^ (-a) := by positivity
    have h' := ENNReal.ofReal_le_ofReal he
    rw [show M * (N ^ (-a) * max (N ^ (-q)) (R ^ q)) =
      N ^ (-a) * (M * max (N ^ (-q)) (R ^ q)) by ring,
      ENNReal.ofReal_mul hr, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hM₀ (by positivity))] at h'
    rw [mul_comm (ENNReal.ofReal (N ^ (-a))) S, mul_assoc]
    change S * _ ≤ S * ENNReal.ofReal (M * max 1 (R ^ q)) * ENNReal.ofReal (N ^ (-b))
    rw [mul_assoc]
    exact mul_le_mul' le_rfl h'
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := V)
  have hγp : -(d : ℝ) < γ + p - 1 := by linarith
  let q := γ + p - 1
  have hnear₁ N hN := hnear N hN 1 q hγp (by dsimp [q]; ring)
  have hfar₁ N hN := hfar N hN 1 q le_rfl (by dsimp [q]; ring)
  have hsplit N (hN : 1 ≤ N) :=
    exists_norm_integral_localizedPower_sub_le_near_add_far (K N hN)
      (inv_pos.mpr (zero_lt_one.trans_le hN)) ((inv_le_one_of_one_le₀ hN).trans hR)
      hφ hM hs hp hp2 hγ hγp
  by_cases hp₁ : p ≤ 1
  · refine ⟨C 1 q, D 1 q, hC 1 q zero_le_one, hD 1 q zero_le_one, fun N hN => ?_⟩
    obtain ⟨B₁, B₂, h₁, h₂, hB⟩ := hsplit N hN
    simp only [if_pos hp₁] at h₁ h₂
    exact ⟨B₁, B₂, h₁.trans (hnear₁ N hN), h₂.trans (hfar₁ N hN), hB⟩
  · have ha : 1 ≤ p := (lt_of_not_ge hp₁).le
    let c := ENNReal.ofReal p
    refine ⟨c * (C 1 q + C p γ), c * (D 1 q + D p γ), ?_, ?_, fun N hN => ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hC 1 q zero_le_one, hC p γ hp.le⟩)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hD 1 q zero_le_one, hD p γ hp.le⟩)
    · obtain ⟨B₁, B₂, h₁, h₂, hB⟩ := hsplit N hN
      simp only [if_neg hp₁] at h₁ h₂
      refine ⟨B₁, B₂, h₁.trans ?_, h₂.trans ?_, hB⟩
      · change c * _ ≤ c * (C 1 q + C p γ) * P N
        rw [mul_assoc, add_mul]
        exact mul_le_mul' le_rfl (add_le_add (hnear₁ N hN) (hnear N hN p γ hγ (by ring)))
      · change c * _ ≤ c * (D 1 q + D p γ) * Q N
        rw [mul_assoc, add_mul]
        exact mul_le_mul' le_rfl (add_le_add (hfar₁ N hN) (hfar N hN p γ ha (by ring)))

/-- In the positive kinetic range the near and far commutator majorants
both have a supremum bound at the same dyadic rate. -/
theorem exists_norm_scaledKernel_localizedPower_sub_le_near_add_far_top
    (m : 𝓢(V, ℂ)) {γ p R M : ℝ} (hR : 1 ≤ R)
    {φ : V → ℂ} (hφ : Measurable φ) (hM : ∀ v, ‖φ v‖ ≤ M)
    (hs : Function.support φ ⊆ closedBall 0 R)
    (hp : 0 < p) (hp2 : p ≤ 2) (hγ : -(d : ℝ) < γ) (hβ : 0 < γ + p) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ (N : ℝ) (hN : 1 ≤ N),
      let K : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
      let b := min (γ + p) 1
      ∃ B₁ B₂ : V → ℝ,
        eLpNorm B₁ ∞ volume ≤ C * ENNReal.ofReal (N ^ (-b)) ∧
        eLpNorm B₂ ∞ volume ≤ D * ENNReal.ofReal (N ^ (-b)) ∧
        ∀ᵐ v ∂volume, ‖∫ y, K (v - y) * (((‖y‖ ^ γ : ℝ) : ℂ) * φ y) *
          ((‖v‖ ^ p - ‖y‖ ^ p : ℝ) : ℂ)‖ ≤ ‖B₁ v‖ + ‖B₂ v‖ := by
  let K (N : ℝ) (hN : 1 ≤ N) : 𝓢(V, ℂ) := FourierSchwartz.scaledKernel m (zero_lt_one.trans_le hN)
  let K₀ : 𝓢(V, ℂ) := 𝓕⁻ m
  let b := min (γ + p) 1
  let C (a q : ℝ) := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) ∞ volume *
    (ENNReal.ofReal M * (ENNReal.ofReal (d / (d + q)) * volume (ball (0 : V) 1)))
  let D (a q : ℝ) := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume *
    ENNReal.ofReal (M * max 1 (R ^ q))
  let P (N : ℝ) := ENNReal.ofReal (N ^ (-b))
  let Q (N : ℝ) := ENNReal.ofReal (N ^ (-b))
  let G (N : ℝ) (hN : 1 ≤ N) (s : Set (V)) (a q : ℝ) :=
    (fun v => ‖v‖ ^ a * ‖K N hN v‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      s.indicator (fun v => ‖((‖v‖ ^ q : ℝ) : ℂ) * φ v‖)
  have hC (a q : ℝ) (ha : 0 ≤ a) : C a q ≠ ⊤ :=
    ENNReal.mul_ne_top (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz K₀ ∞ ha).eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
  have hD (a q : ℝ) (ha : 0 ≤ a) : D a q ≠ ⊤ :=
    ENNReal.mul_ne_top (FourierSchwartz.memLp_norm_rpow_mul_norm_schwartz K₀ 1 ha).eLpNorm_ne_top
      ENNReal.ofReal_ne_top
  have hnear (N : ℝ) (hN : 1 ≤ N) (a q : ℝ) (hq : -(d : ℝ) < q) (hab : a + q = γ + p) :
      eLpNorm (G N hN (ball 0 N⁻¹) a q) ∞ volume ≤ C a q * P N := by
    have h := eLpNorm_scaledKernel_convolution_ball_norm_rpow_le_top
      m (zero_lt_one.trans_le hN) (a := a) hq hφ hM
    refine h.trans ?_
    change ENNReal.ofReal (N ^ (-a - q)) * C a q ≤ _
    rw [mul_comm]
    have he : -a - q ≤ -b := by dsimp [b]; linarith [min_le_left (γ + p) 1]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hN he))
  have hfar (N : ℝ) (hN : 1 ≤ N) (a q : ℝ) (ha : 1 ≤ a) (hab : a + q = γ + p) :
      eLpNorm (G N hN (norm ⁻¹' Ioc N⁻¹ R) a q) ∞ volume ≤ D a q * Q N := by
    have hk₀ : AEStronglyMeasurable (fun v => ‖v‖ ^ a * ‖K₀ v‖) volume :=
      ((measurable_norm.pow_const a).mul K₀.continuous.norm.measurable).aestronglyMeasurable
    have hm : AEStronglyMeasurable (G N hN (norm ⁻¹' Ioc N⁻¹ R) a q) volume := by
      have hk : Measurable (fun v => ‖v‖ ^ a * ‖K N hN v‖) :=
        (measurable_norm.pow_const a).mul (K N hN).continuous.norm.measurable
      have hf : Measurable ((norm ⁻¹' Ioc N⁻¹ R).indicator
          (fun v : V => ‖((‖v‖ ^ q : ℝ) : ℂ) * φ v‖)) :=
        (((measurable_norm.pow_const q).complex_ofReal.mul hφ).norm).indicator
          (measurable_norm measurableSet_Ioc)
      exact hk.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf.aestronglyMeasurable
    have h := eLpNorm_scaledKernel_convolution_annulus_norm_rpow_le_top
      m (zero_lt_one.trans_le hN) q a (R := R) hM
    dsimp only at h
    rw [PDEResLib.eLpNormWithoutMeasurability_eq hm, PDEResLib.eLpNormWithoutMeasurability_eq hk₀] at h
    refine h.trans ?_
    let S := eLpNorm (fun v => ‖v‖ ^ a * ‖K₀ v‖) 1 volume
    have hM₀ : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
    change ENNReal.ofReal (N ^ (-a)) * S *
      ENNReal.ofReal (M * max (N ^ (-q)) (R ^ q)) ≤ D a q * Q N
    have hb := PDEResLib.rpow_neg_mul_max_rpow_le (R := R) (q := q) hN ha
    rw [hab] at hb
    have he := mul_le_mul_of_nonneg_left hb hM₀
    have hr : 0 ≤ N ^ (-a) := by positivity
    have h' := ENNReal.ofReal_le_ofReal he
    rw [show M * (N ^ (-a) * max (N ^ (-q)) (R ^ q)) =
      N ^ (-a) * (M * max (N ^ (-q)) (R ^ q)) by ring,
      ENNReal.ofReal_mul hr, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hM₀ (by positivity))] at h'
    rw [mul_comm (ENNReal.ofReal (N ^ (-a))) S, mul_assoc]
    change S * _ ≤ S * ENNReal.ofReal (M * max 1 (R ^ q)) * ENNReal.ofReal (N ^ (-b))
    rw [mul_assoc]
    exact mul_le_mul' le_rfl h'
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := V)
  have hγp : -(d : ℝ) < γ + p - 1 := by linarith
  let q := γ + p - 1
  have hnear₁ N hN := hnear N hN 1 q hγp (by dsimp [q]; ring)
  have hfar₁ N hN := hfar N hN 1 q le_rfl (by dsimp [q]; ring)
  have hsplit N (hN : 1 ≤ N) :=
    exists_norm_integral_localizedPower_sub_le_near_add_far_of_one_le (K N hN)
      (inv_pos.mpr (zero_lt_one.trans_le hN)) ((inv_le_one_of_one_le₀ hN).trans hR)
      hφ hM hs hp hp2 hγ hγp (show (1 : ℝ≥0∞) ≤ ∞ from le_top)
  by_cases hp₁ : p ≤ 1
  · refine ⟨C 1 q, D 1 q, hC 1 q zero_le_one, hD 1 q zero_le_one, fun N hN => ?_⟩
    obtain ⟨B₁, B₂, h₁, h₂, hB⟩ := hsplit N hN
    simp only [if_pos hp₁] at h₁ h₂
    exact ⟨B₁, B₂, h₁.trans (hnear₁ N hN), h₂.trans (hfar₁ N hN), hB⟩
  · have ha : 1 ≤ p := (lt_of_not_ge hp₁).le
    let c := ENNReal.ofReal p
    refine ⟨c * (C 1 q + C p γ), c * (D 1 q + D p γ), ?_, ?_, fun N hN => ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hC 1 q zero_le_one, hC p γ hp.le⟩)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hD 1 q zero_le_one, hD p γ hp.le⟩)
    · obtain ⟨B₁, B₂, h₁, h₂, hB⟩ := hsplit N hN
      simp only [if_neg hp₁] at h₁ h₂
      refine ⟨B₁, B₂, h₁.trans ?_, h₂.trans ?_, hB⟩
      · change c * _ ≤ c * (C 1 q + C p γ) * P N
        rw [mul_assoc, add_mul]
        exact mul_le_mul' le_rfl (add_le_add (hnear₁ N hN) (hnear N hN p γ hγ (by ring)))
      · change c * _ ≤ c * (D 1 q + D p γ) * Q N
        rw [mul_assoc, add_mul]
        exact mul_le_mul' le_rfl (add_le_add (hfar₁ N hN) (hfar N hN p γ ha (by ring)))

end PDEResLib
