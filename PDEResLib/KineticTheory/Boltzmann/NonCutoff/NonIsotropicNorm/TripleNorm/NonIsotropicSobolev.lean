import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianBackground
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzComplexGaussian

/-!
# Sobolev control by the Maxwellian collision energy

The coercivity used to convert the localized Fourier bound of
AMUXY JFA (2012), §3.3, to the non-isotropic energy.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- If `0 ≤ s` and `0 ≤ x`, then `(1 + x ^ 2) ^ s` is bounded above by `(2 : ℝ) ^ s * (1 + x ^ (2
* s))`. -/
private theorem one_add_sq_rpow_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    (1 + x ^ 2) ^ s ≤ (2 : ℝ) ^ s * (1 + x ^ (2 * s)) := by
  rcases le_total x 1 with h | h
  · have h₀ : 1 + x ^ 2 ≤ 2 := by nlinarith
    exact (Real.rpow_le_rpow (by positivity) h₀ hs).trans
      (le_mul_of_one_le_right (by positivity) (by
        linarith [Real.rpow_nonneg hx (2 * s)]))
  · have h₀ : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
    refine (Real.rpow_le_rpow (by positivity) h₀ hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two x, ← Real.rpow_mul hx]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The Maxwell molecule non-isotropic energy controls inhomogeneous
Sobolev order s on real Schwartz functions. -/
theorem HasAngularTailBound.exists_enorm_sq_ofSchwartz_le_nonIsotropicEnergy
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel d, ℝ),
      ‖(PDEResLib.BesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
          PDEResLib.BesselPotentialSpace (Vel d) ℂ s 2)‖ₑ ^ 2 ≤ D * nonIsotropicEnergy K g := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨D, hD, hFourier⟩ :=
    h.exists_lintegral_fourier_le_collisionDifferenceEnergy_add_sq hd hs₀ hs hfwd hk ha haπ hc hlow
  have hkin (r : ℝ) (_ : 0 ≤ r) : K.kin r = r ^ (0 : ℝ) := by rw [hk, Real.rpow_zero]
  obtain ⟨B, hB, hweight⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy
    h.measurable_ang hd hs₀.le ha (haπ.trans (by linarith [Real.pi_pos])) hc hlow hkin
  let A := ENNReal.ofReal ((2 : ℝ) ^ s)
  have hfinite : A * (B + D * (1 + B)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top hD
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hB⟩)⟩)
  refine ⟨A * (B + D * (1 + B)), hfinite, fun g => ?_⟩
  let G := g.postcompCLM Complex.ofRealCLM
  let U (ξ : Vel d) := ‖(𝓕 G : 𝓢(Vel d, ℂ)) ξ‖ₑ ^ 2
  let W (ξ : Vel d) := ENNReal.ofReal (‖ξ‖ ^ (2 * s))
  let E := nonIsotropicEnergy K g
  let L := ∫⁻ v : Vel d, ENNReal.ofReal (g v ^ 2)
  have hU : Measurable U := (𝓕 G : 𝓢(Vel d, ℂ)).continuous.enorm.measurable.pow_const 2
  have hsq : Integrable (fun v => g v ^ 2) := by
    have hi := (g.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
    norm_num [Real.norm_eq_abs, sq_abs] at hi
    exact hi
  have hG (v : Vel d) : G v = (g v : ℂ) := rfl
  have hG₂ : Integrable (fun v => ‖G v‖ ^ 2) := by
    simp_rw [hG, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hsq
  have hnorm : (∫⁻ ξ, U ξ) = L := by
    unfold U L
    rw [SchwartzMap.fourier_coe, FourierL2.lintegral_enorm_fourier_sq_eq_ofReal G.integrable hG₂]
    have hpt (v : Vel d) : ‖G v‖ ^ 2 = g v ^ 2 := by
      rw [hG, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    exact ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hL : L ≤ B * E := by
    refine (lintegral_mono (g := fun v : Vel d =>
      ENNReal.ofReal (bracket v ^ (0 + 2 * s) * g v ^ 2)) (fun v => ?_)).trans
        (hweight g g.continuous.measurable)
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (one_le_bracket v) (by positivity)))
  have hF : (∫⁻ ξ, W ξ * U ξ) ≤ D * (1 + B) * E := by
    have hgF : Integrable (𝓕 (fun v => (g v : ℂ))) := by
      rw [← funext hG, ← SchwartzMap.fourier_coe]
      exact (𝓕 G : 𝓢(Vel d, ℂ)).integrable
    have h := hFourier g.continuous g.integrable hsq hgF
    have he (ξ : Vel d) : U ξ = ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2) := by
      unfold U
      rw [SchwartzMap.fourier_coe, funext hG, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [he]
    refine h.trans ?_
    have hJ : collisionDifferenceEnergy K g ≤ E := by
      unfold E
      rw [nonIsotropicEnergy_eq_add]
      exact le_add_right le_rfl
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_right (add_le_add hJ hL) D
  rw [PDEResLib.BesselPotentialSpace.enorm_sq_ofSchwartz]
  change (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * U ξ) ≤ _
  have hb (ξ : Vel d) :
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * U ξ ≤ A * (U ξ + W ξ * U ξ) := by
    have hbound := ENNReal.ofReal_le_ofReal (one_add_sq_rpow_le hs₀.le (norm_nonneg ξ))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
      (Real.rpow_nonneg (norm_nonneg ξ) _), ENNReal.ofReal_one] at hbound
    refine (mul_le_mul_left hbound _).trans_eq ?_
    rw [mul_assoc, add_mul, one_mul]
  refine (lintegral_mono hb).trans ?_
  have hW : Measurable W := by unfold W; fun_prop
  have hm : Measurable (fun ξ : Vel d => U ξ + W ξ * U ξ) := hU.add (hW.mul hU)
  rw [lintegral_const_mul _ hm, lintegral_add_left hU, hnorm, mul_assoc, add_mul]
  exact mul_le_mul_right (add_le_add hL hF) A

/-- A real Schwartz multiplier acts boundedly on the full non-isotropic
energy when the local angular lower bound is available. -/
theorem HasAngularTailBound.exists_nonIsotropicEnergy_mul_schwartz_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (q : 𝓢(Vel d, ℝ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      nonIsotropicEnergy K (fun v => q v * g v) ≤ D * nonIsotropicEnergy K g := by
  let B := SchwartzMap.seminorm ℝ 0 0 q
  have hB : 0 ≤ B := apply_nonneg _ _
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 1 q, apply_nonneg _ _⟩
  have hL : LipschitzWith L q := by
    refine lipschitzWith_of_nnnorm_fderiv_le q.differentiable fun x => ?_
    have hx := q.norm_iteratedFDeriv_le_seminorm ℝ 1 x
    rw [norm_iteratedFDeriv_one] at hx
    exact_mod_cast hx
  have hqnorm (v : Vel d) : ‖q v‖ ≤ B :=
    SchwartzMap.norm_le_seminorm (𝕜 := ℝ) q v
  let U := max ((L : ℝ) ^ 2) ((2 * B) ^ 2)
  have hU : 0 ≤ U := (sq_nonneg (L : ℝ)).trans (le_max_left _ _)
  have hq (v : Vel d) : q v ^ 2 ≤ B ^ 2 := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (hqnorm v) 2
    simpa only [Real.norm_eq_abs, sq_abs] using he
  have hdiff (v w : Vel d) : (q w - q v) ^ 2 ≤ U * min (‖w - v‖ ^ 2) 1 := by
    have hnear := hL.dist_le_mul w v
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hnear
    have hfar : |q w - q v| ≤ 2 * B := by
      have he := norm_sub_le (q w) (q v)
      rw [Real.norm_eq_abs] at he
      exact he.trans (by linarith [hqnorm w, hqnorm v])
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hnear 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hfar 2
    rw [sq_abs, mul_pow] at h₁
    rw [sq_abs] at h₂
    rw [mul_min_of_nonneg _ _ hU, mul_one]
    exact le_min (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      (h₂.trans (le_max_right _ _))
  obtain ⟨D, hD, hdif⟩ := h.exists_nonIsotropicEnergy_mul_le_of_diff_sq hd hs hγ hk hkin
    q.continuous.measurable (sq_nonneg _) hU hq hdiff
  obtain ⟨A, hA, hweight⟩ :=
    exists_lintegral_weighted_sq_le_nonIsotropicEnergy h.measurable_ang hd hs₀ ha haπ hc hlow hkin
  refine ⟨D * (1 + A), by finiteness, fun g hg => ?_⟩
  refine (hdif g hg).trans ((mul_le_mul_right (add_le_add le_rfl (hweight g hg)) _).trans_eq ?_)
  rw [mul_assoc, add_mul, one_mul]

/-- Positive powers of the Maxwellian as complex Schwartz multipliers. -/
def stdMaxwellianPowerSchwartz (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) : 𝓢(Vel d, ℂ) :=
  ((((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ ρ : ℝ) : ℂ) •
    ComplexGaussianSchwartz.gaussianS ((ρ / 2 : ℝ) : ℂ) (by
      change 0 < ρ / 2
      positivity)

/-- If `0 < ρ`, then `stdMaxwellianPowerSchwartz d ρ hρ v` equals `(stdMaxwellian d v ^ ρ : ℝ)`.
-/
@[simp]
theorem stdMaxwellianPowerSchwartz_apply (ρ : ℝ) (hρ : 0 < ρ) (v : Vel d) :
    stdMaxwellianPowerSchwartz d ρ hρ v = (stdMaxwellian d v ^ ρ : ℝ) := by
  rw [stdMaxwellianPowerSchwartz, smul_apply,
    ComplexGaussianSchwartz.gaussianS_apply, smul_eq_mul, stdMaxwellian_def,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  congr 2
  push_cast
  ring

end NonCutoff

/-- A positive power of the Maxwellian as a real Schwartz function. -/
def stdMaxwellianPowerRealSchwartz (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) : 𝓢(Vel d, ℝ) :=
  (NonCutoff.stdMaxwellianPowerSchwartz d ρ hρ).postcompCLM Complex.reCLM

/-- If `0 < ρ`, then `stdMaxwellianPowerRealSchwartz d ρ hρ v` equals `stdMaxwellian d v ^ ρ`. -/
@[simp]
theorem stdMaxwellianPowerRealSchwartz_apply (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (v : Vel d) :
    stdMaxwellianPowerRealSchwartz d ρ hρ v = stdMaxwellian d v ^ ρ := by
  simp [stdMaxwellianPowerRealSchwartz, NonCutoff.stdMaxwellianPowerSchwartz_apply]

namespace NonCutoff

variable {d : ℕ}

/-- Multiplication by a positive Maxwellian power maps any polynomially
weighted L² input into both L¹ and L². -/
theorem exists_eLpNorm_maxwellianPower_mul_le (ρ : ℝ) (hρ : 0 < ρ) (ℓ : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel d, ℝ),
      let F := SchwartzMap.smulLeftCLM ℂ
        (stdMaxwellianPowerSchwartz d ρ hρ : Vel d → ℂ) (g.postcompCLM Complex.ofRealCLM)
      eLpNorm F 1 volume + eLpNorm F 2 volume ≤
        D * eLpNorm (fun v => bracket v ^ ℓ * g v) 2 volume := by
  let G := stdMaxwellianPowerSchwartz d ρ hρ
  let χ := SchwartzMap.smulLeftCLM ℂ (fun v : Vel d => ((bracket v ^ (-ℓ) : ℝ) : ℂ)) G
  have hχ₂ : eLpNorm χ 2 volume ≠ ⊤ := (χ.memLp 2 two_ne_zero volume).eLpNorm_ne_top
  have hχt : eLpNorm χ ⊤ volume ≠ ⊤ := (χ.memLp ⊤ ENNReal.top_ne_zero volume).eLpNorm_ne_top
  refine ⟨eLpNorm χ 2 volume + eLpNorm χ ⊤ volume, ENNReal.add_ne_top.mpr ⟨hχ₂, hχt⟩,
    fun g => ?_⟩
  let w (v : Vel d) := bracket v ^ ℓ * g v
  let U (v : Vel d) := (w v : ℂ)
  have hw : Continuous w := (continuous_bracket_rpow _).mul g.continuous
  have hU : Continuous U := Complex.continuous_ofReal.comp hw
  have hnorm : eLpNorm U 2 volume = eLpNorm w 2 volume :=
    eLpNorm_congr_norm_ae hU.aestronglyMeasurable hw.aestronglyMeasurable
      (ae_of_all _ fun v => Complex.norm_real (w v))
  let F := SchwartzMap.smulLeftCLM ℂ (G : Vel d → ℂ) (g.postcompCLM Complex.ofRealCLM)
  have hF : (F : Vel d → ℂ) = fun v => χ v • U v := by
    funext v
    unfold F
    rw [SchwartzMap.smulLeftCLM_apply_apply G.hasTemperateGrowth]
    have hχ (v : Vel d) : χ v = (bracket v ^ (-ℓ) : ℝ) * G v := by
      simpa only [smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply
        (PDEResLib.BesselPotentialSpace.hasTemperateGrowth_bracket_rpow (-ℓ)) G v
    rw [hχ]
    change G v * (g v : ℂ) = ((bracket v ^ (-ℓ) : ℝ) : ℂ) * G v * (w v : ℂ)
    rw [show (w v : ℂ) = (bracket v ^ ℓ : ℝ) * (g v : ℂ) from Complex.ofReal_mul _ _]
    have he : ((bracket v ^ (-ℓ) : ℝ) : ℂ) * (bracket v ^ ℓ : ℝ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos v), neg_add_cancel,
        Real.rpow_zero, Complex.ofReal_one]
    calc
      _ = G v * (1 * (g v : ℂ)) := by rw [one_mul]
      _ = _ := by rw [← he]; ring
  change eLpNorm F 1 volume + eLpNorm F 2 volume ≤ _
  rw [hF, add_mul, ← hnorm]
  have hfirst := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (μ := volume) (φ := (χ : Vel d → ℂ)) (f := U)
      χ.continuous.aestronglyMeasurable hU.aestronglyMeasurable
  have hsecond := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm
    (μ := volume) (φ := (χ : Vel d → ℂ)) (f := U) 2 χ.continuous.aestronglyMeasurable
  exact add_le_add hfirst hsecond

/-- Gaussian localization turns the weighted non-isotropic control into
the unweighted Sobolev norm needed for the singular contribution in §3.3. -/
theorem exists_enorm_sq_ofSchwartz_maxwellianPower_le_nonIsotropicEnergy
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K)
    (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      ‖(PDEResLib.BesselPotentialSpace.ofSchwartz (SchwartzMap.smulLeftCLM ℂ
          (stdMaxwellianPowerSchwartz 3 ρ hρ : Vel 3 → ℂ)
            (g.postcompCLM Complex.ofRealCLM)) : PDEResLib.BesselPotentialSpace (Vel 3) ℂ s 2)‖ₑ ^ 2 ≤
      D * nonIsotropicEnergy K g := by
  let R := K.regularizedPower 0
  have hkR (r : ℝ) : R.kin r = 1 := by simp [R, CollisionKernel.regularizedPower]
  have hRf : IsForwardSupported R := hfwd
  obtain ⟨C, hC, a, ha, _, c, hc, hlow⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let t := min a (Real.pi / 2)
  have ht : 0 < t := lt_min ha (by positivity)
  have htr : t ≤ Real.pi / 2 := min_le_right _ _
  have hlowR (θ : ℝ) (hθ : θ ∈ Ioc 0 t) :
      c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (3 - 2 : ℕ) * R.ang (Real.cos θ) :=
    hlow θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩
  have hR : HasAngularTailBound R s C := ⟨hC.measurable_ang, hC.lintegral_Ioc_le⟩
  obtain ⟨B, hB, hSob⟩ := hR.exists_enorm_sq_ofSchwartz_le_nonIsotropicEnergy
    (by decide) hs hs' hRf hkR ht htr hc hlowR
  obtain ⟨P, hP, hbr⟩ := exists_nonIsotropicEnergy_bracket_rpow_le (β := 0)
    K R hs hs' hγ (by norm_num) hb₀ hfwd hb rfl hmass hk
    (fun r _ => (hkR r).trans (Real.rpow_zero r).symm) hasymp
  let w (v : Vel 3) := bracket v ^ (γ / 2)
  have hw : w.HasTemperateGrowth := by unfold w; simp_rw [bracket_rpow_eq]; fun_prop
  let G := stdMaxwellianPowerSchwartz 3 ρ hρ
  let χ := SchwartzMap.smulLeftCLM ℂ (fun v : Vel 3 => (bracket v ^ (-γ / 2) : ℝ) : Vel 3 → ℂ) G
  let L : ℝ := 2 ^ (|s| / 2) * ∫ ζ : Vel 3, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) *
    ‖𝓕 (χ : Vel 3 → ℂ) ζ‖
  have hL : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  refine ⟨ENNReal.ofReal L ^ 2 * (B * P), by finiteness, fun g => ?_⟩
  let u : 𝓢(Vel 3, ℝ) := SchwartzMap.smulLeftCLM ℝ w g
  let U := u.postcompCLM Complex.ofRealCLM
  have hu (v : Vel 3) : u v = bracket v ^ (γ / 2) * g v :=
    SchwartzMap.smulLeftCLM_apply_apply hw g v
  have hχ (v : Vel 3) : χ v = (bracket v ^ (-γ / 2) : ℝ) * G v :=
    SchwartzMap.smulLeftCLM_apply_apply (PDEResLib.BesselPotentialSpace.hasTemperateGrowth_bracket_rpow _) G v
  have he : SchwartzMap.smulLeftCLM ℂ (χ : Vel 3 → ℂ) U =
      SchwartzMap.smulLeftCLM ℂ (G : Vel 3 → ℂ) (g.postcompCLM Complex.ofRealCLM) := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply G.hasTemperateGrowth, hχ]
    change (((bracket v ^ (-γ / 2) : ℝ) : ℂ) * G v) * (u v : ℂ) = G v * (g v : ℂ)
    rw [hu, Complex.ofReal_mul]
    have hcancel : ((bracket v ^ (-γ / 2) : ℝ) : ℂ) * (bracket v ^ (γ / 2) : ℝ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos v),
        show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    calc
      _ = G v * (((bracket v ^ (-γ / 2) : ℝ) : ℂ) * (bracket v ^ (γ / 2) : ℝ)) *
          (g v : ℂ) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hmul := PDEResLib.BesselPotentialSpace.norm_ofSchwartz_smulLeftCLM_le (s := s) χ U
  rw [he] at hmul
  have hd : ‖(PDEResLib.BesselPotentialSpace.ofSchwartz (SchwartzMap.smulLeftCLM ℂ
        (G : Vel 3 → ℂ) (g.postcompCLM Complex.ofRealCLM)) :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ s 2)‖ₑ ≤
      ENNReal.ofReal L * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz U :
        PDEResLib.BesselPotentialSpace (Vel 3) ℂ s 2)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal hmul
  have hU : nonIsotropicEnergy R u ≤ P * nonIsotropicEnergy K g := by
    have heq : (u : Vel 3 → ℝ) = fun v => bracket v ^ ((γ - 0) / 2) * g v := by
      simpa only [sub_zero] using (funext hu)
    rw [heq]
    exact hbr g
  refine (pow_le_pow_left' hd 2).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc B P]
  exact mul_le_mul_right ((hSob u).trans (mul_le_mul_right hU B)) _

/-- A Gaussian-localized input at Maxwell kinetic exponent is bounded
by the original non-isotropic energy. This combines Proposition 2.4
with bounded Schwartz multiplication in that energy. -/
theorem exists_nonIsotropicEnergy_regularizedZero_mul_maxwellianPower_le
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hkin : Measurable K.kin) (hk : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : 𝓢(Vel 3, ℝ),
      nonIsotropicEnergy (K.regularizedPower 0) (fun v => stdMaxwellian 3 v ^ ρ * f v) ≤
        D * nonIsotropicEnergy K f := by
  let R := K.regularizedPower 0
  have hR (r : ℝ) (_ : 0 < r) : R.kin r = r ^ (0 : ℝ) := by
    simp [R, CollisionKernel.regularizedPower]
  obtain ⟨P, hP, hweight⟩ := exists_nonIsotropicEnergy_bracket_rpow_le
    K R hs hs' hγ (by norm_num) hb₀ hfwd hb rfl hmass
    (fun r hr => hk r hr.le) hR hasymp
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  let Q := SchwartzMap.smulLeftCLM ℂ (fun v : Vel 3 => ((bracket v ^ (-γ / 2) : ℝ) : ℂ))
    (stdMaxwellianPowerSchwartz 3 ρ hρ)
  let q := Q.postcompCLM Complex.reCLM
  have hq (v : Vel 3) : q v = bracket v ^ (-γ / 2) * stdMaxwellian 3 v ^ ρ := by
    unfold q Q
    rw [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (PDEResLib.BesselPotentialSpace.hasTemperateGrowth_bracket_rpow _),
      stdMaxwellianPowerSchwartz_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨B, hB, hmult⟩ := hC.exists_nonIsotropicEnergy_mul_schwartz_le
    (by decide) hs.le hs' (by norm_num; linarith) hkin hk ha haπ hc hlo q
  refine ⟨P * B, by finiteness, fun f => ?_⟩
  let u := SchwartzMap.smulLeftCLM ℝ (q : Vel 3 → ℝ) f
  have hu (v : Vel 3) : u v = q v * f v :=
    SchwartzMap.smulLeftCLM_apply_apply q.hasTemperateGrowth f v
  have he (v : Vel 3) : bracket v ^ ((γ - 0) / 2) * u v = stdMaxwellian 3 v ^ ρ * f v := by
    rw [hu, hq, sub_zero, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
      show γ / 2 + -γ / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [← funext he]
  have hmul := hmult (f : Vel 3 → ℝ) f.continuous.measurable
  have huEq : (u : Vel 3 → ℝ) = fun v => q v * f v := funext hu
  rw [← huEq] at hmul
  refine (hweight u).trans ((mul_le_mul_right hmul P).trans_eq ?_)
  rw [mul_assoc]

end KineticTheory.Boltzmann.NonCutoff
