import PDEResLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.FrequencyLocalization
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.Cancellation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.KineticBlocks.DyadicKineticFactor
import PDEResLib.Toolkit.Calculus.Differentiation.RadialContraction

/-!
# Fourier multiplier for the low kinetic block in the cancellation term

In He, Lemma 2.1, the cancellation term compares the kinetic symbol at
`ξ` and `cos (θ / 2) • ξ`. Only one derivative of the symbol is needed.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The determinant factor in the gain contribution of the cancellation
lemma turns physical dilation into a frequency contraction. Here `Φ` is
the integrable kinetic profile after localization. -/
theorem fourier_cancellationDilate_apply {d : ℕ} {Φ : Vel d → ℂ} (hΦ : Integrable Φ)
    {c : ℝ} (hc : 0 < c) (ξ : Vel d) :
    𝓕 (fun z : Vel d => (c ^ d : ℝ)⁻¹ • Φ (c⁻¹ • z) - Φ z) ξ =
      𝓕 Φ (c • ξ) - 𝓕 Φ ξ := by
  let D : Vel d → ℂ := fun z => (c ^ d : ℝ)⁻¹ • Φ (c⁻¹ • z)
  have hD : Integrable D := by
    simpa only [D, Complex.real_smul] using
      (hΦ.comp_smul (inv_ne_zero hc.ne')).const_mul (↑((c ^ d : ℝ)⁻¹) : ℂ)
  have hL : Continuous fun p : Vel d × Vel d => (innerₗ (Vel d)) p.1 p.2 :=
    continuous_inner (𝕜 := ℝ)
  have h := congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar hL
    (hD.sub hΦ) hΦ) ξ
  rw [sub_add_cancel] at h
  change 𝓕 D ξ = 𝓕 (D - Φ) ξ + 𝓕 Φ ξ at h
  change 𝓕 (D - Φ) ξ = _
  refine (eq_sub_of_add_eq h.symm).trans (congrArg (· - 𝓕 Φ ξ) ?_)
  change 𝓕 (fun z : Vel d => (↑((c ^ d : ℝ)⁻¹) : ℂ) • Φ (c⁻¹ • z)) ξ = 𝓕 Φ (c • ξ)
  rw [FourierSchwartz.fourier_const_smul_apply,
    FourierSchwartz.fourier_comp_smul_apply _ (inv_ne_zero hc.ne'),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, inv_inv,
    abs_of_pos (pow_pos hc _)]
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), Complex.ofReal_one, one_mul]

/-- An integrable angle weight and an integrable velocity profile make
the weighted family of normalized dilations jointly integrable. -/
theorem integrable_weighted_cancellationDilate {d : ℕ}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {Φ : Vel d → ℂ} (hmΦ : Measurable Φ) (hΦ : Integrable Φ)
    {c b : α → ℝ} (hm : Measurable c) (hc : ∀ᵐ t ∂μ, 0 < c t)
    (hmb : Measurable b) (hb : Integrable b μ) :
    Integrable (fun (p : Vel d × α) =>
      b p.2 • (((c p.2) ^ d : ℝ)⁻¹ • Φ ((c p.2)⁻¹ • p.1) - Φ p.1))
      (volume.prod μ) := by
  let G (p : Vel d × α) := b p.2 • (((c p.2) ^ d : ℝ)⁻¹ • Φ ((c p.2)⁻¹ • p.1))
  have hmG : Measurable G := by
    unfold G
    fun_prop
  have hG : Integrable G (volume.prod μ) := by
    apply (integrable_prod_iff' hmG.aestronglyMeasurable).2
    constructor
    · filter_upwards [hc] with t ht
      simpa only [G, Complex.real_smul, ← mul_assoc] using
        (hΦ.comp_smul (inv_ne_zero ht.ne')).const_mul
          ((b t : ℂ) * (↑(((c t) ^ d : ℝ)⁻¹) : ℂ))
    · refine (hb.norm.mul_const (∫ z, ‖Φ z‖)).congr ?_
      filter_upwards [hc] with t ht
      simp only [G, norm_smul, ← mul_assoc, integral_const_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)),
        Measure.integral_comp_inv_smul_of_nonneg volume (fun z : Vel d => ‖Φ z‖) ht.le,
        finrank_euclideanSpace_fin,
        smul_eq_mul, mul_assoc, ← mul_assoc ((c t ^ d)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  have hbase : Integrable (fun p : Vel d × α => b p.2 • Φ p.1) (volume.prod μ) :=
    (hb.smul_prod hΦ).swap
  refine (hG.sub hbase).congr (ae_of_all _ fun p => ?_)
  simp only [G, Pi.sub_apply, smul_sub]

/-- The Fourier transform commutes with integration of the cancellation
dilations whenever the weighted family is jointly integrable. This is the
angle-integration step in the cutoff cancellation formula. -/
theorem fourier_integral_cancellationDilate_apply {d : ℕ}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {Φ : Vel d → ℂ} (hΦ : Integrable Φ) (c b : α → ℝ) (hc : ∀ᵐ t ∂μ, 0 < c t)
    (hjoint : Integrable (fun (p : Vel d × α) =>
      b p.2 • (((c p.2) ^ d : ℝ)⁻¹ • Φ ((c p.2)⁻¹ • p.1) - Φ p.1))
      (volume.prod μ)) (ξ : Vel d) :
    𝓕 (fun z : Vel d =>
      ∫ t, b t • (((c t) ^ d : ℝ)⁻¹ • Φ ((c t)⁻¹ • z) - Φ z) ∂μ) ξ =
        ∫ t, b t • (𝓕 Φ (c t • ξ) - 𝓕 Φ ξ) ∂μ := by
  let D (t : α) (z : Vel d) := ((c t) ^ d : ℝ)⁻¹ • Φ ((c t)⁻¹ • z) - Φ z
  let E (z : Vel d) : ℂ := (Real.fourierChar (-⟪z, ξ⟫) : ℂ)
  have hphase : Continuous (fun z : Vel d => -⟪z, ξ⟫) := by fun_prop
  have hE : Continuous E := continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp hphase)
  have hEnorm (z : Vel d) : ‖E z‖ = 1 := Circle.norm_coe _
  let J (z : Vel d) (t : α) := E z * (b t • D t z)
  have hJ : Integrable (Function.uncurry J) (volume.prod μ) := by
    refine hjoint.norm.mono' ((hE.measurable.comp measurable_fst).aestronglyMeasurable
      |>.mul hjoint.aestronglyMeasurable) ?_
    refine ae_of_all _ fun p => ?_
    change ‖E p.1 * (b p.2 • D p.2 p.1)‖ ≤ ‖b p.2 • D p.2 p.1‖
    rw [norm_mul, hEnorm, one_mul]
  rw [Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul]
  calc
    _ = ∫ z : Vel d, ∫ t : α, J z t ∂μ := by simp only [J, D, E, integral_const_mul]
    _ = ∫ t : α, (∫ z : Vel d, J z t) ∂μ := integral_integral_swap hJ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hc] with t ht
      have hangle : (∫ z, E z * D t z) = 𝓕 Φ (c t • ξ) - 𝓕 Φ ξ := by
        rw [← fourier_cancellationDilate_apply hΦ ht ξ, Real.fourier_eq]
        rfl
      have hcomm (z : Vel d) : J z t = b t • (E z * D t z) :=
        smul_comm (E z) (b t) (D t z)
      simp_rw [hcomm]
      rw [integral_smul, hangle]

/-- Fourier symbol of the signed cutoff cancellation kernel in He,
Lemma 2.1, Step 2. The angle weight is integrable at each positive cutoff
by the angular tail bound. -/
private theorem integrable_and_fourier_cancellationKernel
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ))) (ξ : Vel d) :
    let Φ : Vel d → ℂ := fun z => (φ ‖z‖ : ℂ)
    let S : Vel d → ℂ := fun z =>
      (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
    Integrable S ∧ 𝓕 S ξ =
      (UnitSphereArea.unitSphereArea (d - 1) : ℂ) * ∫ θ in Ioc ε (Real.pi / 2),
        (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) •
          (𝓕 Φ (Real.cos (θ / 2) • ξ) - 𝓕 Φ ξ) := by
  let Φ : Vel d → ℂ := fun z => (φ ‖z‖ : ℂ)
  let c (θ : ℝ) := Real.cos (θ / 2)
  let b (θ : ℝ) : ℝ := Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)
  let τ := (volume : Measure ℝ).restrict (Ioc ε (Real.pi / 2))
  have hmΦ : Measurable Φ := Complex.continuous_ofReal.measurable.comp
    (hφ.comp continuous_norm.measurable)
  have hmc : Measurable c := by unfold c; fun_prop
  have hmb : Measurable b := (Real.continuous_sin.measurable.pow_const _).mul
    (h.measurable_ang.comp Real.continuous_cos.measurable)
  have hc : ∀ᵐ θ ∂τ, 0 < c θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have hb : Integrable b τ := by
    refine ⟨hmb.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : ∀ᵐ θ ∂τ, ‖b θ‖ = b θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact Real.norm_of_nonneg (mul_nonneg
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (hε.trans hθ.1).le (by linarith [hθ.2, Real.pi_pos])) _)
        (K.ang_nonneg _))
    rw [lintegral_congr_ae (hnorm.mono fun _ he => congrArg ENNReal.ofReal he)]
    have hsub : Ioc ε (Real.pi / 2) ⊆ Ioc ε Real.pi :=
      Ioc_subset_Ioc_right (by linarith [Real.pi_pos])
    exact (lintegral_mono_set hsub).trans_lt
      ((h.lintegral_Ioc_le ε ⟨hε, by linarith [Real.pi_pos]⟩).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
  have hform (z : Vel d) :
      (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ) =
        (UnitSphereArea.unitSphereArea (d - 1) : ℂ) •
          ∫ θ, b θ • ((c θ ^ d : ℝ)⁻¹ • Φ ((c θ)⁻¹ • z) - Φ z) ∂τ := by
    rw [cancellationKernel, Complex.ofReal_mul, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hc] with θ hθ hpos
    unfold cancellationIntegrand Φ
    rw [show Real.cos (θ / 2) = c θ from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), div_eq_inv_mul]
    simp only [b, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
    ring
  have hjoint := integrable_weighted_cancellationDilate hmΦ hΦ hmc hc hmb hb
  have hSint : Integrable (fun z : Vel d =>
      (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)) := by
    simp_rw [hform]
    exact hjoint.integral_prod_left.fun_smul _
  refine ⟨hSint, ?_⟩
  simp_rw [hform]
  rw [FourierSchwartz.fourier_const_smul_apply,
    fourier_integral_cancellationDilate_apply hΦ c b hc hjoint]
  rfl

/-- Fourier symbol of the signed cutoff cancellation kernel in He,
Lemma 2.1, Step 2. The angle weight is integrable at each positive cutoff
by the angular tail bound. -/
theorem HasAngularTailBound.fourier_cancellationKernel_apply
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ))) (ξ : Vel d) :
    let Φ : Vel d → ℂ := fun z => (φ ‖z‖ : ℂ)
    𝓕 (fun z : Vel d =>
        (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)) ξ =
      (UnitSphereArea.unitSphereArea (d - 1) : ℂ) * ∫ θ in Ioc ε (Real.pi / 2),
        (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) •
          (𝓕 Φ (Real.cos (θ / 2) • ξ) - 𝓕 Φ ξ) :=
  (integrable_and_fourier_cancellationKernel h hε hεπ φ hφ hΦ ξ).2

/-- The signed cancellation kernel is integrable at every positive
angular cutoff below `π/2` when its radial profile is integrable. -/
theorem HasAngularTailBound.integrable_cancellationKernel
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi / 2)
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ))) :
    Integrable (fun z : Vel d =>
      (cancellationKernel d (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)) :=
  (integrable_and_fourier_cancellationKernel h hε hεπ φ hφ hΦ 0).1

/-- The low physical block multiplier in He, Lemma 2.1. The contraction factor
is explicit, and the bound remains valid at zero frequency. -/
theorem exists_norm_sub_fourier_low_kineticPower_le {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) {γ : ℝ} (hγ : -(d : ℝ) < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 → ∀ ξ : Vel d,
      let Φ : Vel d → ℂ := fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v
      ‖𝓕 Φ (c • ξ) - 𝓕 Φ ξ‖ ≤
        C * (1 - c) * (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ (-((d : ℝ) + γ)) := by
  let φ : 𝓢(Vel d, ℂ) := χ.lowSchwartz 0
  let Φ (v : Vel d) : ℂ := ((‖v‖ ^ γ : ℝ) : ℂ) * φ v
  have hs : Function.support (φ : Vel d → ℂ) ⊆ ball 0 2 := by
    intro v hv
    rw [mem_ball_zero_iff]
    by_contra! h
    apply hv
    have hz : χ.low 0 v = 0 := χ.low_eq_zero (by simpa using h)
    simp [φ, hz]
  have hi {q : ℝ} (hq : -(d : ℝ) < q) :
      Integrable (fun v : Vel d => ((‖v‖ ^ q : ℝ) : ℂ) * φ v) :=
    PDEResLib.integrable_norm_rpow_mul_of_support_subset_ball
      (by simpa only [finrank_euclideanSpace_fin] using hq)
      φ.continuous.measurable (SchwartzMap.norm_le_seminorm ℝ φ) hs
  have hm : Integrable (fun v => ‖v‖ * ‖Φ v‖) := by
    refine (hi (q := γ + 1) (by linarith)).norm.congr ?_
    filter_upwards [Measure.ae_ne volume (0 : Vel d)] with v hv
    rw [Real.rpow_add (norm_pos_iff.mpr hv), Real.rpow_one]
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    ring
  have hd : Differentiable ℝ (𝓕 Φ) := Real.differentiable_fourier (hi hγ) hm
  obtain ⟨A, hA, hbound⟩ := norm_iteratedFDeriv_fourier_low_kineticPower_le χ hγ 1
  let β : ℝ := (d : ℝ) + γ
  have hβ : 0 < β := by dsimp [β]; linarith
  refine ⟨A * 2 ^ (β + 1), by positivity, fun c hc hc₁ ξ => ?_⟩
  let R := Real.sqrt (1 + ‖ξ‖ ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR₂ : R ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hxR : ‖ξ‖ ≤ R := by nlinarith [norm_nonneg ξ]
  have hderiv (t : ℝ) (ht : t ∈ Icc c 1) :
      ‖fderiv ℝ (𝓕 Φ) (t • ξ)‖ ≤ A * 2 ^ (β + 1) * R ^ (-(β + 1)) := by
    have ht' : 1 / 2 ≤ t := hc.trans ht.1
    let Rt := Real.sqrt (1 + ‖t • ξ‖ ^ 2)
    have hRt₂ : Rt ^ 2 = 1 + ‖t • ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have htx : ‖ξ‖ / 2 ≤ ‖t • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
      linarith [mul_le_mul_of_nonneg_right ht' (norm_nonneg ξ)]
    have hRR : R / 2 ≤ Rt := by
      nlinarith [Real.sqrt_nonneg (1 + ‖t • ξ‖ ^ 2),
        pow_le_pow_left₀ (by positivity : 0 ≤ ‖ξ‖ / 2) htx 2]
    have hb := hbound (t • ξ)
    rw [norm_iteratedFDeriv_one, Nat.cast_one] at hb
    change ‖fderiv ℝ (𝓕 Φ) (t • ξ)‖ ≤ _ at hb
    refine hb.trans ?_
    change A * Rt ^ (-(β + 1)) ≤ _
    calc
      _ ≤ A * (R / 2) ^ (-(β + 1)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hRR (by linarith)) hA
      _ = _ := by
        rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
        rw [div_inv_eq_mul]
        ring
  change ‖𝓕 Φ (c • ξ) - 𝓕 Φ ξ‖ ≤ _
  calc
    _ ≤ (A * 2 ^ (β + 1) * R ^ (-(β + 1))) * ((1 - c) * ‖ξ‖) :=
      norm_sub_smul_le_mul_of_norm_fderiv_le hc₁ (fun _ _ => hd _) hderiv
    _ ≤ (A * 2 ^ (β + 1) * R ^ (-(β + 1))) * ((1 - c) * R) := by gcongr
    _ = A * 2 ^ (β + 1) * (1 - c) * R ^ (-β) := by
      rw [show R ^ (-β) = R ^ (-(β + 1)) * R by
        conv_rhs => arg 2; rw [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1
        ring]
      ring

/-- The angular integral of a contraction difference is controlled by the
second angular moment. This uses only the tail bound and forward support,
and applies to all angular truncations with the same tail constant. -/
theorem HasAngularTailBound.lintegral_sphere_norm_sub_cos_smul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) {e : Vel d} (he : ‖e‖ = 1)
    (F : Vel d → ℂ) (ξ : Vel d) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 → ‖F (c • ξ) - F ξ‖ ≤ A * (1 - c)) :
    let θ := fun σ : sphere (0 : Vel d) 1 => Real.arccos ⟪e, (σ : Vel d)⟫
    ∫⁻ σ, ENNReal.ofReal
        (K.ang ⟪e, (σ : Vel d)⟫ * ‖F (Real.cos (θ σ / 2) • ξ) - F ξ‖)
        ∂sphereMeasure d ≤
      ENNReal.ofReal (A / 8) *
        (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
          (2 / (2 - 2 * s) * Real.pi ^ (2 - 2 * s)))) := by
  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hK.lintegral_sphere_arccos_rpow_le hd he (by norm_num : 0 < (2 : ℝ)) (by linarith))
    bot_le)
  rw [← lintegral_const_mul _ (by
    exact (hK.measurable_ang.comp (by fun_prop) |>.mul
      (Real.continuous_arccos.measurable.comp (by fun_prop) |>.pow_const (2 : ℝ))).ennreal_ofReal)]
  apply lintegral_mono
  intro σ
  let t := ⟪e, (σ : Vel d)⟫
  let θ := Real.arccos t
  change ENNReal.ofReal (K.ang t * ‖F (Real.cos (θ / 2) • ξ) - F ξ‖) ≤
    ENNReal.ofReal (A / 8) * ENNReal.ofReal (K.ang t * θ ^ (2 : ℝ))
  by_cases ht : 0 ≤ t
  · have hθ : 0 ≤ θ := Real.arccos_nonneg t
    have hθπ : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 ht
    have hc : 1 / 2 ≤ Real.cos (θ / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ K.ang t * (A * (1 - Real.cos (θ / 2))) :=
        mul_le_mul_of_nonneg_left (hF _ hc (Real.cos_le_one _)) (K.ang_nonneg _)
      _ ≤ K.ang t * (A * (θ ^ 2 / 8)) := by
        have h := K.ang_nonneg t
        gcongr
        nlinarith
      _ = _ := by ring
  · have habs : |t| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (by rw [he, norm_eq_of_mem_sphere σ, one_mul])
    have hz : K.ang t = 0 := hforward.ang_eq_zero ⟨(abs_le.mp habs).1, lt_of_not_ge ht⟩
    simp [hz]

/-- Angular integration of the Fourier transform of the gain-minus-loss
dilation in the cancellation term of He, Lemma 2.1. On the input shell the
bound on the original symbol `F` suffices for the localized kinetic profile. -/
theorem HasAngularTailBound.lintegral_sphere_norm_fourier_cancellationDilate_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) {e : Vel d} (he : ‖e‖ = 1)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {R : ℝ} (hR : 0 < R)
    {ξ : Vel d} (hξa : R / 2 ≤ ‖ξ‖) (hξb : ‖ξ‖ ≤ 3 * R)
    {Φ F : Vel d → ℂ} (hΦ : Integrable Φ)
    (hEq : ∀ z, 𝓕 Φ z = (AnnularCutoff.cutoff ρ (1 / 16) (R⁻¹ • z) : ℂ) * F z)
    {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 → ‖F (c • ξ) - F ξ‖ ≤ A * (1 - c)) :
    let c := fun σ : sphere (0 : Vel d) 1 => Real.cos (Real.arccos ⟪e, (σ : Vel d)⟫ / 2)
    ∫⁻ σ, ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ *
        ‖𝓕 (fun z : Vel d => ((c σ) ^ d : ℝ)⁻¹ • Φ ((c σ)⁻¹ • z) - Φ z) ξ‖)
        ∂sphereMeasure d ≤
      ENNReal.ofReal (A / 8) * (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
        (2 / (2 - 2 * s) * Real.pi ^ (2 - 2 * s)))) := by
  dsimp only
  have hlocalized (c : ℝ) (hc₁ : 1 / 2 ≤ c) (hc₂ : c ≤ 1) :
      ‖𝓕 Φ (c • ξ) - 𝓕 Φ ξ‖ ≤ A * (1 - c) := by
    rw [hEq, hEq, sub_kineticSymbol_smul_eq_of_scaled_annular_cutoff hρ hR hξa hξb hc₁ hc₂ F]
    exact hF c hc₁ hc₂
  refine (lintegral_mono fun σ => ?_).trans
    (hK.lintegral_sphere_norm_sub_cos_smul_le hforward hd hs he (𝓕 Φ) ξ hA hlocalized)
  let t := ⟪e, (σ : Vel d)⟫
  let c := Real.cos (Real.arccos t / 2)
  change ENNReal.ofReal (K.ang t *
    ‖𝓕 (fun z : Vel d => (c ^ d : ℝ)⁻¹ • Φ (c⁻¹ • z) - Φ z) ξ‖) ≤
      ENNReal.ofReal (K.ang t * ‖𝓕 Φ (c • ξ) - 𝓕 Φ ξ‖)
  by_cases ht : 0 ≤ t
  · have hc : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.arccos_nonneg t, Real.pi_pos],
        by linarith [Real.arccos_le_pi_div_two.2 ht, Real.pi_pos]⟩
    rw [fourier_cancellationDilate_apply hΦ hc]
  · have habs : |t| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (by rw [he, norm_eq_of_mem_sphere σ, one_mul])
    rw [hforward.ang_eq_zero ⟨(abs_le.mp habs).1, lt_of_not_ge ht⟩, zero_mul, zero_mul]

/-- The frequency pairing of the localized cancellation multiplier is
controlled by two `L²` norms. The symbol majorant can be put on the incoming
block before applying Cauchy–Schwarz. -/
theorem HasAngularTailBound.lintegral_fourier_cancellationDilate_mul_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) {e : Vel d} (he : ‖e‖ = 1)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) {R : ℝ} (hR : 0 < R)
    {Φ F : Vel d → ℂ} (hΦ : Integrable Φ)
    (hEq : ∀ z, 𝓕 Φ z = (AnnularCutoff.cutoff ρ (1 / 16) (R⁻¹ • z) : ℂ) * F z)
    {G H : Vel d → ℂ} {A : Vel d → ℝ} (hA : ∀ ξ, 0 ≤ A ξ)
    (hG : AEStronglyMeasurable (fun ξ => (A ξ / 8) • G ξ) volume)
    (hH : AEStronglyMeasurable H volume)
    (hShell : ∀ ξ, G ξ ≠ 0 → R / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 * R)
    (hF : ∀ ξ, G ξ ≠ 0 → ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 1 →
      ‖F (c • ξ) - F ξ‖ ≤ A ξ * (1 - c)) :
    let c := fun σ : sphere (0 : Vel d) 1 => Real.cos (Real.arccos ⟪e, (σ : Vel d)⟫ / 2)
    ∫⁻ ξ, (∫⁻ σ, ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫ *
        ‖𝓕 (fun z : Vel d => ((c σ) ^ d : ℝ)⁻¹ • Φ ((c σ)⁻¹ • z) - Φ z) ξ‖)
        ∂sphereMeasure d) * (‖G ξ‖ₑ * ‖H ξ‖ₑ) ≤
      (C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
        (2 / (2 - 2 * s) * Real.pi ^ (2 - 2 * s)))) *
        (eLpNorm (fun ξ => (A ξ / 8) • G ξ) 2 volume * eLpNorm H 2 volume) := by
  dsimp only
  let B : ℝ≥0∞ := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
    (2 / (2 - 2 * s) * Real.pi ^ (2 - 2 * s)))
  let M := fun ξ => (A ξ / 8) • G ξ
  change _ ≤ B * (eLpNorm M 2 volume * eLpNorm H 2 volume)
  have hprod (ξ : Vel d) : ‖M ξ * H ξ‖ₑ =
      ENNReal.ofReal (A ξ / 8) * (‖G ξ‖ₑ * ‖H ξ‖ₑ) := by
    simp only [M, enorm_mul, Complex.real_smul, mul_assoc]
    rw [← ofReal_norm (↑(A ξ / 8) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hA ξ) (by norm_num))]
  refine (lintegral_mono fun ξ => ?_ : _ ≤ ∫⁻ ξ, B * ‖M ξ * H ξ‖ₑ).trans ?_
  · by_cases hzero : G ξ = 0
    · simp [hzero]
    · obtain ⟨hξa, hξb⟩ := hShell ξ hzero
      have hM := hK.lintegral_sphere_norm_fourier_cancellationDilate_le
        hforward hd hs he hρ hR hξa hξb hΦ hEq (hA ξ) (hF ξ hzero)
      dsimp only at hM
      rw [hprod]
      have hbound := mul_le_mul_left hM (‖G ξ‖ₑ * ‖H ξ‖ₑ)
      exact hbound.trans_eq (by change (ENNReal.ofReal (A ξ / 8) * B) * _ = _; ac_rfl)
  · have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hm : AEStronglyMeasurable (fun ξ => M ξ * H ξ) volume := hG.mul hH
    rw [lintegral_const_mul' _ _ hB, ← eLpNorm_one_eq_lintegral_eNorm hm]
    exact mul_le_mul_right (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hG hH) B

end KineticTheory.Boltzmann.NonCutoff
