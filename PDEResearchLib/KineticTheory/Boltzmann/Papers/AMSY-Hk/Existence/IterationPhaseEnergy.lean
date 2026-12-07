import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedTimeTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationContraction
import PDEResearchLib.Toolkit.MeasureTheory.L2NormSqIntegral

/-! # Time integration of the lower-weight difference inequality (7.25) -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal Interval InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Assume `0 < T`, `G.MemW 0 T 2 2 u F`, and `G.MemW 0 T 2 2 v J`. Then `G.continuousRep 0 T (u -
v) 0` equals `G.continuousRep 0 T u 0 - G.continuousRep 0 T v 0`. -/
theorem initial_trace_sub {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple E H} {T : ℝ} (hT : 0 < T)
    {u v : ℝ → E} {F J : ℝ → StrongDual ℝ E}
    (hu : G.MemW 0 T 2 2 u F) (hv : G.MemW 0 T 2 2 v J) :
    G.continuousRep 0 T (u - v) 0 =
      G.continuousRep 0 T u 0 - G.continuousRep 0 T v 0 := by
  have h := hu.sub hv
  refine TimeDependent.eqOn_Icc_of_ae_eq hT (h.continuousOn_continuousRep hT)
    ((hu.continuousOn_continuousRep hT).sub (hv.continuousOn_continuousRep hT)) ?_
    (left_mem_Icc.2 hT.le)
  filter_upwards [h.continuousRep_ae_eq hT, hu.continuousRep_ae_eq hT,
    hv.continuousRep_ae_eq hT] with t ht hut hvt
  rw [ht, Pi.sub_apply, Pi.sub_apply, hut, hvt, map_sub]

/-- The energy of a difference with zero initial datum is bounded by
the time integral of its forcing. The same estimate controls the
supremum of the pivot norm and the integral of the dissipation. -/
theorem difference_energy_le_integrated_forcing {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple E H} {T : ℝ} (hT : 0 < T)
    {u : ℝ → E} {F : ℝ → StrongDual ℝ E}
    (hu : G.MemW 0 T 2 2 u F) (h₀ : G.continuousRep 0 T u 0 = 0)
    {b D r : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (hD : IntervalIntegrable D volume 0 T) (hr : IntervalIntegrable r volume 0 T)
    (hb₀ : ∀ t ∈ Icc 0 T, 0 ≤ b t) (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hr₀ : ∀ t ∈ Icc 0 T, 0 ≤ r t) :
    let ν := volume.restrict (Ioo 0 T)
    let M := Real.exp (∫ t in 0..T, r t) * ∫ t in 0..T, b t
    (∀ᵐ t ∂ν, F t (u t) + D t ≤ r t * (‖G.ι (u t)‖ ^ 2 / 2) + b t) →
    (∀ᵐ t ∂ν, ‖G.ι (u t)‖ ^ 2 / 2 ≤ M) ∧ (∫ t in 0..T, D t) ≤ M := by
  intro ν M hE
  have he :
      ∀ t ∈ Icc 0 T, ‖G.continuousRep 0 T u t‖ ^ 2 / 2 + (∫ τ in 0..t, D τ) ≤ M := by
    have he := forward_energy_bound G hT hu hD hb hr hD₀ hb₀ hr₀ ?_
    · simpa only [h₀, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add] using he
    filter_upwards [hE, hu.continuousRep_ae_eq hT] with t ht hrep
    rw [hrep]
    exact ht
  refine ⟨?_, (le_add_of_nonneg_left (by positivity : 0 ≤ ‖G.continuousRep 0 T u T‖ ^ 2 / 2))
    |>.trans (he T (right_mem_Icc.2 hT.le))⟩
  filter_upwards [hu.continuousRep_ae_eq hT, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hmem' := Ioo_subset_Icc_self hmem
  change ‖G.ι (u t)‖ ^ 2 / 2 ≤ M
  rw [← ht]
  refine (le_add_of_nonneg_right ?_).trans (he t hmem')
  rw [intervalIntegral.integral_of_le hmem'.1]
  exact setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
    hD₀ τ (Icc_subset_Icc_right hmem'.2 (Ioc_subset_Icc_self hτ))

/-- Separate Young inequalities absorb both profiles of the mixed collision
term into the fractional dissipation in the difference equation. -/
theorem difference_collision_young {α β A C a b p q x m n : ℝ}
    (hβ : 0 < β) :
    (α / 2 * x ^ 2 + α / 256 * a ^ 2 + A * p ^ 2) +
        C * (m * p + n * b) * q ≤
      α / 2 * x ^ 2 + β / 2 * q ^ 2 + α / 256 * a ^ 2 +
        (A + (C ^ 2 / β) * m ^ 2) * p ^ 2 + (C ^ 2 / β) * n ^ 2 * b ^ 2 := by
  have h (y : ℝ) : C * y * q ≤ β / 4 * q ^ 2 + C ^ 2 / β * y ^ 2 := by
    apply (mul_le_mul_iff_right₀ hβ).mp
    have he : β * (β / 4 * q ^ 2 + C ^ 2 / β * y ^ 2) =
        (β * q) ^ 2 / 4 + (C * y) ^ 2 := by field_simp
    rw [he]
    nlinarith only [sq_nonneg (β * q / 2 - C * y)]
  nlinarith only [h (m * p), h (n * b)]

/-- Integration of the forcing estimate preserves the small factor of the
Maxwellian source and uses the uniform bounds of the two mixed profiles. -/
theorem integrated_difference_forcing_le {T α β A B N R : ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {u v p m : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T)))
    (hm : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T)))
    (hM : (∫ t in Ioo 0 T, m t ^ 2) ≤ R)
    {E D : ℝ} (hE : ∀ᵐ t ∂volume.restrict (Ioo 0 T), p t ^ 2 ≤ 2 * E)
    (hD : (∫ t in Ioo 0 T, α / 2 * u t ^ 2 + β / 2 * v t ^ 2) ≤ D)
    (hN' : B * N ^ 2 ≤ β / 256) :
    let b (t : ℝ) :=
      α / 256 * u t ^ 2 + (A + B * m t ^ 2) * p t ^ 2 + B * N ^ 2 * v t ^ 2
    IntervalIntegrable b volume 0 T ∧
      (∫ t in 0..T, b t) ≤ D / 128 + (2 * (A * T + B * R)) * E := by
  intro b
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [ν, Real.volume_Ioo])
  have hsq {f : ℝ → ℝ} (h : MemLp f 2 ν) : Integrable (fun t => f t ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using
      h.integrable_norm_rpow (by norm_num) (by norm_num)
  have hu₂ := hsq hu
  have hv₂ := hsq hv
  have hm₂ := hsq hm
  have hp₂ : MemLp (fun t => p t ^ 2) ⊤ ν :=
    (hp.mul hp).ae_eq (ae_of_all _ fun t => (pow_two (p t)).symm)
  have hg : Integrable (fun t => A + B * m t ^ 2) ν :=
    (integrable_const A).add (hm₂.const_mul B)
  have hbp : Integrable (fun t => (A + B * m t ^ 2) * p t ^ 2) ν :=
    (hg.mul_of_top_right hp₂).congr (ae_of_all _ fun _ => mul_comm _ _)
  have hbν : Integrable b ν := ((hu₂.const_mul (α / 256)).add hbp).add
    (hv₂.const_mul (B * N ^ 2))
  have hDint : Integrable (fun t => α / 2 * u t ^ 2 + β / 2 * v t ^ 2) ν :=
    (hu₂.const_mul (α / 2)).add (hv₂.const_mul (β / 2))
  have hE₀ : 0 ≤ E := by
    have hν : ν ≠ 0 := by
      intro hz
      have h := congrArg (fun η : Measure ℝ => η univ) hz
      simp [ν, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le.mpr hT] at h
    letI : NeBot (ae ν) := ae_neBot.mpr hν
    obtain ⟨t, ht⟩ := hE.exists
    linarith only [ht, sq_nonneg (p t)]
  have hbp_le : (∫ t, (A + B * m t ^ 2) * p t ^ 2 ∂ν) ≤
      (2 * (A * T + B * R)) * E := by
    refine (integral_mono_ae hbp (hg.mul_const (2 * E)) (hE.mono fun t ht =>
      mul_le_mul_of_nonneg_left ht (by positivity))).trans ?_
    rw [integral_mul_const, integral_add (integrable_const A) (hm₂.const_mul B),
      integral_const_mul, integral_const]
    have hν : ν.real univ = T := by
      simp [ν, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]
    rw [hν, smul_eq_mul, mul_comm T A]
    have h := mul_le_mul_of_nonneg_right (add_le_add (le_refl A)
      (mul_le_mul_of_nonneg_left hM hB)) (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hE₀)
    linarith only [h]
  have hsum (t : ℝ) : b t ≤
      (α / 2 * u t ^ 2 + β / 2 * v t ^ 2) / 128 + (A + B * m t ^ 2) * p t ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hN' (sq_nonneg (v t))
    dsimp [b]
    linarith only [h]
  have hbI : IntervalIntegrable b volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hbν
  refine ⟨hbI, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  refine (integral_mono_ae hbν ((hDint.div_const 128).add hbp) (ae_of_all _ hsum)).trans ?_
  simp only [Pi.add_apply, integral_add (hDint.div_const 128) hbp, integral_div]
  exact add_le_add (div_le_div_of_nonneg_right hD (by norm_num)) hbp_le

/-- The sum of the lower pivot and dissipation energies used for (7.25). -/
def differenceEnergy (ν : Measure ℝ) (α β : ℝ) (p u v : ℝ → ℝ) : ℝ :=
  ((eLpNorm p ⊤ ν).toReal ^ 2 / 2) + ∫ t, α / 2 * u t ^ 2 + β / 2 * v t ^ 2 ∂ν

set_option maxHeartbeats 900000 in
/-- A short time and small uniform profiles yield the same contraction
factor for every pair of frozen solutions with the common trace. -/
theorem differenceEnergy_contracts_of_profiles {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple E H} {T α β A B N R c : ℝ}
    (hT : 0 < T) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hsmall : 2 * (A * T + B * R) ≤ 1 / 8) (hN : B * N ^ 2 ≤ β / 256)
    (hExp : Real.exp (c * T) ≤ 2)
    {U : ℝ → E} {W : ℝ → StrongDual ℝ E}
    (hU : G.MemW 0 T 2 2 U W) (hinit : G.continuousRep 0 T U 0 = 0) :
    let ν := volume.restrict (Ioo 0 T)
    ∀ (p u v p' u' v' m : ℝ → ℝ),
      MemLp p ⊤ ν → MemLp u 2 ν → MemLp v 2 ν →
      MemLp p' ⊤ ν → MemLp u' 2 ν → MemLp v' 2 ν → MemLp m 2 ν →
      (∫ t, m t ^ 2 ∂ν) ≤ R →
      (∀ᵐ t ∂ν, p t = ‖G.ι (U t)‖) →
      (∀ᵐ t ∂ν, W t (U t) + (α / 2 * u t ^ 2 + β / 2 * v t ^ 2) ≤
        c * (‖G.ι (U t)‖ ^ 2 / 2) +
          (α / 256 * u' t ^ 2 + (A + B * m t ^ 2) * p' t ^ 2 + B * N ^ 2 * v' t ^ 2)) →
      differenceEnergy ν α β p u v ≤ differenceEnergy ν α β p' u' v' / 2 := by
  intro ν p u v p' u' v' m hp hu hv hp' hu' hv' hm hR hRep hEq
  let E₀ := (eLpNorm p' ⊤ ν).toReal ^ 2 / 2
  let D₀ := ∫ t, α / 2 * u' t ^ 2 + β / 2 * v' t ^ 2 ∂ν
  let D (t : ℝ) := α / 2 * u t ^ 2 + β / 2 * v t ^ 2
  let b (t : ℝ) := α / 256 * u' t ^ 2 + (A + B * m t ^ 2) * p' t ^ 2 + B * N ^ 2 * v' t ^ 2
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ =>
    add_nonneg (mul_nonneg (div_nonneg hα (by norm_num)) (sq_nonneg _))
      (mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg _))
  have hEss : ∀ᵐ t ∂ν, p' t ^ 2 ≤ 2 * E₀ := by
    filter_upwards [ae_le_eLpNormEssSup (f := p') (μ := ν)] with t ht
    have h := ENNReal.toReal_mono hp'.eLpNorm_ne_top ht
    rw [toReal_enorm, Real.norm_eq_abs] at h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    exact hh.trans_eq (by unfold E₀; ring)
  have hSource := integrated_difference_forcing_le hT hA hB hu' hv' hm hp' hR hEss
    (le_refl D₀) hN
  dsimp only at hSource
  obtain ⟨hb, hbE⟩ := hSource
  have hpow {f : ℝ → ℝ} (h : MemLp f 2 ν) : Integrable (fun t => f t ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using
      h.integrable_norm_rpow (by norm_num) (by norm_num)
  have hD : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      (((hpow hu).const_mul (α / 2)).add ((hpow hv).const_mul (β / 2)))
  have hd (t : ℝ) : 0 ≤ D t := by dsimp [D]; positivity
  have hbn (t : ℝ) : 0 ≤ b t := by dsimp [b]; positivity
  have hBall := difference_energy_le_integrated_forcing hT hU hinit hb hD
    (intervalIntegrable_const (c := c)) (fun t _ => hbn t) (fun t _ => hd t) (fun _ _ => hc) hEq
  let M := Real.exp (c * T) * ∫ t in 0..T, b t
  have heq : (∫ _ : ℝ in 0..T, c) = c * T := by simp [mul_comm]
  rw [heq] at hBall
  have hB₀ : 0 ≤ ∫ t in 0..T, b t := intervalIntegral.integral_nonneg_of_forall hT.le hbn
  have hM : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) hB₀
  have hSup : (eLpNorm p ⊤ ν).toReal ^ 2 / 2 ≤ M := by
    have hAe : ∀ᵐ t ∂ν, ‖p t‖ ≤ Real.sqrt (2 * M) := by
      filter_upwards [hBall.1, hRep] with t ht hrep
      rw [hrep, norm_norm, ← Real.sqrt_sq (norm_nonneg (G.ι (U t)))]
      exact Real.sqrt_le_sqrt (by linarith only [ht])
    have hsp := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hAe)
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hsp
    have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hsp 2
    rw [Real.sq_sqrt (by positivity)] at hs
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa only [eLpNorm_exponent_top, mul_comm] using hs)
  have hD' : ∫ t, D t ∂ν ≤ M := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    exact hBall.2
  have hm' : M ≤ 2 * (D₀ / 128 + (2 * (A * T + B * R)) * E₀) :=
    (mul_le_mul_of_nonneg_right hExp hB₀).trans (mul_le_mul_of_nonneg_left hbE (by norm_num))
  have hCoeff := mul_le_mul_of_nonneg_right hsmall hE₀
  unfold differenceEnergy
  change (eLpNorm p ⊤ ν).toReal ^ 2 / 2 + (∫ t, D t ∂ν) ≤ (E₀ + D₀) / 2
  linarith only [hSup, hD', hm', hCoeff, hD₀]

/-- The dissipation term of (7.25) controls the strong time-space
norm used in the passage to the limit. -/
theorem norm_toLp_sq_le_differenceEnergy {X : Type*} [NormedAddCommGroup X]
    {ν : Measure ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p u : ℝ → ℝ} {v : ℝ → X} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ‖hv.toLp v‖ ^ 2 ≤ (2 / β) * differenceEnergy ν α β p u (fun t => ‖v t‖) := by
  have h₁ : Integrable (fun t => u t ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using
      hu.integrable_norm_rpow (by norm_num) (by norm_num)
  have h₂ : Integrable (fun t => ‖v t‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hv.integrable_norm_rpow (by norm_num) (by norm_num)
  have he : differenceEnergy ν α β p u (fun t => ‖v t‖) =
      (eLpNorm p ⊤ ν).toReal ^ 2 / 2 +
        (α / 2 * (∫ t, u t ^ 2 ∂ν) + β / 2 * ∫ t, ‖v t‖ ^ 2 ∂ν) := by
    unfold differenceEnergy
    exact congrArg ((eLpNorm p ⊤ ν).toReal ^ 2 / 2 + ·) <|
      (integral_add (h₁.const_mul (α / 2)) (h₂.const_mul (β / 2))).trans
        (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
  have hb : β / 2 * ‖hv.toLp v‖ ^ 2 ≤ differenceEnergy ν α β p u (fun t => ‖v t‖) := by
    rw [he, L2NormSq.norm_toLp_sq_eq_integral]
    have hq := mul_nonneg (div_nonneg hα (by norm_num : (0 : ℝ) ≤ 2))
      (integral_nonneg (μ := ν) (fun t => sq_nonneg (u t)))
    linarith only [hq, sq_nonneg (eLpNorm p ⊤ ν).toReal]
  have hi := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / β by positivity)
  exact (show (2 / β) * (β / 2 * ‖hv.toLp v‖ ^ 2) = ‖hv.toLp v‖ ^ 2 by field_simp).ge.trans hi

/-- A difference satisfying (7.25) with itself has zero pivot norm. -/
theorem ae_zero_of_differenceEnergy_self {ν : Measure ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {p u v : ℝ → ℝ} (hp : MemLp p ⊤ ν)
    (h : differenceEnergy ν α β p u v ≤ differenceEnergy ν α β p u v / 2) :
    p =ᵐ[ν] 0 := by
  have hi : 0 ≤ ∫ t, α / 2 * u t ^ 2 + β / 2 * v t ^ 2 ∂ν :=
    integral_nonneg fun _ => by positivity
  have hh : differenceEnergy ν α β p u v ≤ 0 := by linarith only [h]
  have hz : (eLpNorm p ⊤ ν).toReal ^ 2 = 0 := by
    unfold differenceEnergy at hh
    linarith only [hh, hi, sq_nonneg (eLpNorm p ⊤ ν).toReal]
  have hz' := sq_eq_zero_iff.mp hz
  rw [ENNReal.toReal_eq_zero_iff] at hz'
  have h₀ : eLpNorm p ⊤ ν = 0 := hz'.resolve_right hp.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff hp.1 (by norm_num : (⊤ : ℝ≥0∞) ≠ 0)).mp h₀

end KineticTheory.Boltzmann.AMSY
