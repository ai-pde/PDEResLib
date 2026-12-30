import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.DecayInTime
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.WeightedPoincare

/-!
# The square mean of the logarithm

Let `v ≥ 0` satisfy the logarithmic estimate on `Q_R(t, x)`, and let `v = 0` on a fixed fraction of
the past region `(t − R², t − R²/2] × B_{R/2}(x)`. Then the square mean of `v` on the later cylinder
`Q_{R/2}(t, x)` is bounded by a constant.

## Main results

* `exists_lintegral_sq_le_of_log_energy`: the bound.

## Implementation notes

The weighted mean value `y` of `v` satisfies `y' + c y² ≤ M` at the times at which `v` vanishes on a
fixed fraction of the ball, by the weighted Poincaré inequality. This bounds `y` after these times.
The logarithmic estimate then bounds the integral of `|∇v|²`, and Poincaré's inequality the square
mean.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The Cauchy–Schwarz inequality on a finite measure space. -/
private theorem sq_integral_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {g : X → ℝ} (hg : MemLp g 2 ν) : (∫ x, g x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, g x ^ 2 ∂ν := by
  set I := ∫ x, g x ∂ν with hI
  set V := ν.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have i1 : Integrable g ν := hg.integrable one_le_two
  have i2 : Integrable (fun x ↦ g x ^ 2) ν := hg.integrable_sq
  have h1 : ∫ x, (V * g x - I) ^ 2 ∂ν = V * (V * (∫ x, g x ^ 2 ∂ν) - I ^ 2) := by
    have e (x : X) : (V * g x - I) ^ 2 = V ^ 2 * g x ^ 2 - 2 * V * I * g x + I ^ 2 := by ring
    have i3 := i2.const_mul (V ^ 2)
    have i4 := i1.const_mul (2 * V * I)
    have i5 : Integrable (fun x ↦ V ^ 2 * g x ^ 2 - 2 * V * I * g x) ν := i3.sub i4
    simp only [e]
    rw [integral_add i5 (integrable_const _), integral_sub i3 i4,
      integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, ← hI]
    ring
  have h2 : 0 ≤ V * (V * (∫ x, g x ^ 2 ∂ν) - I ^ 2) := h1 ▸ integral_nonneg fun x ↦ sq_nonneg _
  rcases hV.eq_or_lt with h | h
  · have h3 : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h.symm
    simp [hI, h3]
  · linarith [nonneg_of_mul_nonneg_right h2 h]

variable {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A bounded weight preserves integrability. -/
private theorem integrable_weight_mul {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hη : Continuous η) (hη1 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g ν) : Integrable (fun x ↦ η x ^ 2 * g x) ν :=
  Integrable.bdd_mul (c := 1) hg (hη.pow 2).aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hη1 x).1 (hη1 x).2)

/-- The square of the weighted mean value is bounded by the weighted energy. -/
private theorem sq_weighted_mean_le (hη : Continuous η) (hη1 : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hf : MemLp f 2 (volume.restrict (ball x₀ R))) (hDf : MemLp Df 2 (volume.restrict (ball x₀ R)))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2) * ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal K * ∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2) * ‖Df x‖ₑ ^ (2 : ℝ)) :
    (∫ x in ball x₀ R, η x ^ 2 * f x) ^ 2 ≤
      volume.real (ball x₀ R) * K * ∫ x in ball x₀ R, η x ^ 2 * ‖Df x‖ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have i1 := integrable_weight_mul hη hη1 hf.integrable_sq
  have i2 := integrable_weight_mul hη hη1 hDf.norm.integrable_sq
  have hηn (x : EuclideanSpace ℝ (Fin d)) : ‖η x ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hη1 x).1 (hη1 x).2
  have hg : MemLp (fun x ↦ η x ^ 2 * f x) 2 (volume.restrict (ball x₀ R)) :=
    hf.mono ((hη.pow 2).aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hηn x))
  have e {G : Type _} [NormedAddCommGroup G] (g : EuclideanSpace ℝ (Fin d) → G)
      (hi : Integrable (fun x ↦ η x ^ 2 * ‖g x‖ ^ 2) (volume.restrict (ball x₀ R))) :
      ENNReal.ofReal (∫ x in ball x₀ R, η x ^ 2 * ‖g x‖ ^ 2) =
        ∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2) * ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.rpow_two]
  have h1 : ∫ x in ball x₀ R, η x ^ 2 * f x ^ 2 ≤ K * ∫ x in ball x₀ R, η x ^ 2 * ‖Df x‖ ^ 2 := by
    have e1 : (fun x ↦ η x ^ 2 * f x ^ 2) = fun x ↦ η x ^ 2 * ‖f x‖ ^ 2 := by simp
    rw [e1] at i1 ⊢
    rw [← e f i1, ← e Df i2, ← ENNReal.ofReal_mul hK] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hK (integral_nonneg fun x ↦ by positivity))).1 h
  have h2 := sq_integral_le hg
  rw [measureReal_restrict_apply_univ] at h2
  have h3 : ∫ x in ball x₀ R, (η x ^ 2 * f x) ^ 2 ≤ ∫ x in ball x₀ R, η x ^ 2 * f x ^ 2 := by
    refine integral_mono hg.integrable_sq i1 fun x ↦ ?_
    have h4 := hηn x
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h4
    have : 0 ≤ η x ^ 2 * f x ^ 2 := by positivity
    calc (η x ^ 2 * f x) ^ 2 = η x ^ 2 * (η x ^ 2 * f x ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_left this h4
  calc _ ≤ _ := h2
    _ ≤ volume.real (ball x₀ R) * (K * ∫ x in ball x₀ R, η x ^ 2 * ‖Df x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h3.trans h1) measureReal_nonneg
    _ = _ := by ring

/-- **The logarithmic estimate** for `v` on the cylinder of radius `R`, as a property of `v`. -/
def HasLogEnergy (lam Lam B : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : Prop :=
  ∀ η : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ ball z.2 R → (∀ x, 0 ≤ η x) →
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo (z.1 - R ^ 2) z.1), t ∈ S) ∧
      S ⊆ Ioo (z.1 - R ^ 2) z.1 ∧ ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
        (∫ x in ball z.2 R, η x ^ 2 * v (t₂, x)) +
          ∫ y in Ioc t₁ t₂ ×ˢ ball z.2 R, lam / 2 * (η y.2 ^ 2 * ‖Dv y‖ ^ 2) ≤
        (∫ x in ball z.2 R, η x ^ 2 * v (t₁, x)) + ∫ y in Ioc t₁ t₂ ×ˢ ball z.2 R,
          (4 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + B ^ 2 / lam * η y.2 ^ 2)

variable {lam Lam κ B : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
  {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- The bound of the right side of the logarithmic estimate. -/
private theorem integral_data_le {C₁ : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hB : 0 ≤ B)
    (hκ : B * R ≤ κ) (hη1 : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁ / R)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
    ∫ y in Ioc t₁ t₂ ×ˢ ball x₀ R,
        (4 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + B ^ 2 / lam * η y.2 ^ 2) ≤
      volume.real (ball x₀ R) * ((4 * Lam ^ 2 / lam * C₁ ^ 2 + κ ^ 2 / lam) / R ^ 2) *
        (t₂ - t₁) := by
  set M := (4 * Lam ^ 2 / lam * C₁ ^ 2 + κ ^ 2 / lam) / R ^ 2 with hM
  have hv : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).real (Ioc t₁ t₂ ×ˢ ball x₀ R) =
      (t₂ - t₁) * volume.real (ball x₀ R) := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le h12]
  have hvt : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (Ioc t₁ t₂ ×ˢ ball x₀ R) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_ball_lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const (C := M)
    (f := fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
      4 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + B ^ 2 / lam * η y.2 ^ 2) hvt fun y _ ↦ by
    rw [Real.norm_of_nonneg (by positivity), hM, add_div, div_right_comm (κ ^ 2)]
    have h2 : ‖fderiv ℝ η y.2‖ ^ 2 ≤ C₁ ^ 2 / R ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hηD _) 2
    have h3 : B ^ 2 ≤ κ ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hκ 2
    have h4 : η y.2 ^ 2 ≤ 1 := pow_le_one₀ (hη1 _).1 (hη1 _).2
    have h5 : B ^ 2 / lam * η y.2 ^ 2 ≤ κ ^ 2 / R ^ 2 / lam := by
      calc B ^ 2 / lam * η y.2 ^ 2 ≤ B ^ 2 / lam := mul_le_of_le_one_right (by positivity) h4
        _ ≤ _ := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * Lam ^ 2 / lam)
    linarith [mul_div_assoc (4 * Lam ^ 2 / lam) (C₁ ^ 2) (R ^ 2)]
  rw [hv] at h1
  exact ((le_abs_self _).trans h1).trans_eq (by ring)

/-- The weighted energy density is integrable. -/
private theorem integrable_energy {T₀ T₁ : ℝ} (hη : Continuous η)
    (hη1 : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hv : MemL2H1 T₀ T₁ (openBall x₀ R) v Dv) :
    Integrable (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ η y.2 ^ 2 * ‖Dv y‖ ^ 2)
      ((volume.restrict (Ioo T₀ T₁)).prod (volume.restrict (ball x₀ R))) := by
  have h1 := hv.memLp_deriv.norm.integrable_sq
  rw [restrict_timeCylinder] at h1
  refine Integrable.bdd_mul (c := 1) h1 ((hη.pow 2).comp
    continuous_snd).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  change ‖η y.2 ^ 2‖ ≤ 1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (hη1 _).1 (hη1 _).2

/-- The energy on the half ball is bounded up to the final time, if the weighted energy is bounded
before almost every time. -/
private theorem lintegral_energy_le {T₀ T₁ T M : ℝ} (hη : Continuous η)
    (hη1 : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hηB : ∀ x ∈ ball x₀ (R / 2), η x = 1) (hR : 0 < R)
    (hv : MemL2H1 T₀ T₁ (openBall x₀ R) v Dv) (hT0 : T₀ < T) (hT : T < T₁)
    (h : ∀ᵐ t ∂volume.restrict (Ioo T T₁),
      ∫ s in Ioc T t, ∫ x in ball x₀ R, η x ^ 2 * ‖Dv (s, x)‖ ^ 2 ≤ M) :
    ∫⁻ s in Ioo T T₁, ∫⁻ x in ball x₀ (R / 2), ‖Dv (s, x)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal M := by
  have hint := integrable_energy hη hη1 hv
  have hB : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  refine lintegral_Ioo_le_of_ae hT ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htT
  have hsub : Ioc T t ⊆ Ioo T₀ T₁ := fun s hs ↦ ⟨hT0.trans hs.1, hs.2.trans_lt htT.2⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ht)
  rw [ofReal_integral_eq_lintegral_ofReal
    (hint.integral_prod_left.mono_measure (Measure.restrict_mono hsub le_rfl))
    (.of_forall fun s ↦ integral_nonneg fun x ↦ by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hint.prod_right_ae] with s hs
  rw [ofReal_integral_eq_lintegral_ofReal hs (.of_forall fun x ↦ by positivity)]
  refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_) (lintegral_mono_set hB)
  rw [hηB x hx, one_pow, one_mul, ENNReal.rpow_two, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- The constants of the logarithmic estimate: a radial cutoff, the weighted Poincaré inequality and
the decay in time bound the weighted mean of `v` after the past region, and the energy. -/
private theorem exists_mean_bound (d : ℕ+) (hlam : 0 < lam) (Lam κ : ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B R : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
      {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ},
      0 < R → 0 ≤ B → B * R ≤ κ → Measurable v →
      MemL2H1 (z.1 - R ^ 2) z.1 (openBall z.2 R) v Dv → (∀ y, 0 ≤ v y) →
      HasLogEnergy lam Lam B z R v Dv →
      ENNReal.ofReal μ₀ * volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2)) ≤
        volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2) ∩ {y | v y = 0}) →
      ∃ (η : EuclideanSpace ℝ (Fin d) → ℝ) (S : Set ℝ), Continuous η ∧
        (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball z.2 (R / 2), η x = 1) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (z.1 - R ^ 2) z.1), t ∈ S) ∧ S ⊆ Ioo (z.1 - R ^ 2) z.1 ∧
        ∀ T ∈ S, z.1 - R ^ 2 / 2 ≤ T →
          ∫ x in ball z.2 R, η x ^ 2 * v (T, x) ≤ K * volume.real (ball z.2 R) ∧
          ∀ t ∈ S, T ≤ t →
            ∫ s in Ioc T t, ∫ x in ball z.2 R, η x ^ 2 * ‖Dv (s, x)‖ ^ 2 ≤
              K * volume.real (ball z.2 R) := by
  have hd2 : (0 : ℝ) < 2 ^ (d : ℕ) := by positivity
  obtain ⟨C₁, hC₁, hcut⟩ := exists_radial_cutoff d
  obtain ⟨C₂, hC₂, hP⟩ := exists_weighted_poincare d (μ₀ := μ₀ / 2 / 2 ^ (d : ℕ)) (by positivity)
  set K₀ : ℝ := 4 * Lam ^ 2 / lam * C₁ ^ 2 + κ ^ 2 / lam with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set K₁ : ℝ := 128 * C₂ / (lam * μ₀) + K₀ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨(K₁ + K₀) * (1 + 2 / lam), by positivity,
    fun {B R z v Dv} hR hB hκ hv hvL hv0 hlog hinfo ↦ ?_⟩
  set V := volume.real (ball z.2 R) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  obtain ⟨η, hη, hηc, hηs, hη1, hηI, hηD, hηconv⟩ := hcut z.2 R hR
  obtain ⟨S, hS, hST, hle⟩ := hlog η hη hηc hηs fun x ↦ (hηI x).1
  set E : ℝ → ℝ := fun s ↦ ∫ x in ball z.2 R, η x ^ 2 * ‖Dv (s, x)‖ ^ 2 with hE
  have hE0 (s : ℝ) : 0 ≤ E s := integral_nonneg fun x ↦ by positivity
  -- the energy as an iterated integral
  have hint := (integrable_energy hη.continuous hηI hvL).const_mul (lam / 2)
  have hEi : IntegrableOn (fun s ↦ lam / 2 * E s) (Ioo (z.1 - R ^ 2) z.1) := by
    have h1 := hint.integral_prod_left
    simp only [integral_const_mul] at h1
    exact h1
  have hsub {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) : Ioc t₁ t₂ ⊆ Ioo (z.1 - R ^ 2) z.1 :=
    fun t ht ↦ ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩
  have hfub {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) :
      ∫ y in Ioc t₁ t₂ ×ˢ ball z.2 R, lam / 2 * (η y.2 ^ 2 * ‖Dv y‖ ^ 2) =
        ∫ s in Ioc t₁ t₂, lam / 2 * E s := by
    rw [Measure.volume_eq_prod, setIntegral_prod]
    · simp only [integral_const_mul, hE]
    · rw [IntegrableOn, ← Measure.prod_restrict]
      exact hint.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (hsub h1 h2) le_rfl) le_rfl)
  set y : ℝ → ℝ := fun t ↦ ∫ x in ball z.2 R, η x ^ 2 * v (t, x) with hy
  have hy0 (t : ℝ) : 0 ≤ y t := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hv0 _)
  have hmain (t₁ : ℝ) (h1 : t₁ ∈ S) (t₂ : ℝ) (h2 : t₂ ∈ S) (h12 : t₁ ≤ t₂) :
      y t₂ + ∫ s in Ioc t₁ t₂, lam / 2 * E s ≤ y t₁ + V * (K₀ / R ^ 2) * (t₂ - t₁) := by
    rw [← hfub h1 h2]
    exact (hle t₁ h1 t₂ h2 h12).trans
      (add_le_add le_rfl (integral_data_le hlam hR hB hκ hηI hηD h12))
  -- the times at which `v` vanishes on a fraction of the ball
  obtain ⟨G, hGI, hG, hGv, hGs⟩ := exists_good_slices (ν := volume)
    (measurableSet_eq_fun hv measurable_const) measurableSet_Ioc measure_Ioc_lt_top.ne
    measurableSet_ball (measure_ball_pos volume z.2 (half_pos hR)).ne' measure_ball_lt_top.ne
    hμ₀.le hinfo
  have hGt : volume G ≠ ⊤ := ((measure_mono hGI).trans_lt measure_Ioc_lt_top).ne
  have hGr : μ₀ * R ^ 2 / 4 ≤ volume.real G := by
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)] at hGv
    exact (le_of_eq (by ring)).trans ((ENNReal.ofReal_le_iff_le_toReal hGt).1 hGv)
  set c : ℝ := lam / (2 * (V * (C₂ * R ^ 2))) with hc
  have hc0 : 0 < c := by positivity
  have hye : ∀ᵐ t ∂volume.restrict (Ioo (z.1 - R ^ 2) z.1),
      t ∈ G → c * y t ^ 2 ≤ lam / 2 * E t := by
    filter_upwards [hvL.hasWeakFDeriv, ae_memLp_slice hvL.memLp, ae_memLp_slice hvL.memLp_deriv]
      with t h1 h2 h3 htG
    have h4 := hP z.2 R hR (fun x ↦ η x ^ 2) (ball z.2 (R / 2) ∩ Prod.mk t ⁻¹' {y | v y = 0})
      (hη.continuous.pow 2) (fun x ↦ ⟨sq_nonneg _, pow_le_one₀ (hηI x).1 (hηI x).2⟩) hηconv
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηs h)])
      (fun x hx ↦ by simp [hη1 x hx.1]) ?_ (fun x ↦ v (t, x)) (fun x ↦ Dv (t, x)) h1 h2 h3
      ((ae_restrict_iff' (measurableSet_ball.inter (measurable_prodMk_left
        (measurableSet_eq_fun hv measurable_const)))).2 (.of_forall fun x hx ↦ hx.2))
    · have h5 := sq_weighted_mean_le hη.continuous hηI h2 h3 (by positivity) h4
      calc c * y t ^ 2 ≤ c * (V * (C₂ * R ^ 2) * E t) := mul_le_mul_of_nonneg_left h5 hc0.le
        _ = _ := by
            rw [hc]
            field_simp
    · refine le_trans (le_of_eq ?_) (hGs t htG)
      rw [show R = 2 * (R / 2) by ring, Measure.addHaar_ball_mul volume z.2 zero_le_two,
        finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Measure.addHaar_ball_center volume z.2, div_mul_cancel₀ _ hd2.ne']
      simp
  refine ⟨η, S, hη.continuous, hηI, hη1, hS, hST, fun T hT hT2 ↦ ?_⟩
  have haT := (hST hT).1
  have hTz := (hST hT).2
  have hyT : y T ≤ K₁ * V := by
    have hGT : G ∩ Ioc (z.1 - R ^ 2) T = G :=
      inter_eq_left.2 (hGI.trans (Ioc_subset_Ioc_right hT2))
    have h1 := le_of_forall_add_integral_le (e := fun s ↦ lam / 2 * E s) hG haT hc0
      (M := V * (K₀ / R ^ 2)) (by positivity)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hTz.le) hS) hT
      (by rw [hGT]; exact lt_of_lt_of_le (by positivity) hGr)
      (hEi.mono_set fun t ht ↦ ⟨ht.1, ht.2.trans_lt hTz⟩)
      (fun s ↦ mul_nonneg (by positivity) (hE0 s))
      (fun t₁ h1 t₂ h2 _ h12 _ ↦ hmain t₁ h1 t₂ h2 h12)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hTz.le) hye)
    rw [hGT] at h1
    have h2 : 16 / (c * volume.real G) ≤ 128 * C₂ / (lam * μ₀) * V := by
      calc 16 / (c * volume.real G) ≤ 16 / (c * (μ₀ * R ^ 2 / 4)) := by gcongr
        _ = _ := by
            rw [hc]
            field_simp
            ring
    have h3 : V * (K₀ / R ^ 2) * (T - (z.1 - R ^ 2)) ≤ V * (K₀ / R ^ 2) * R ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : V * (K₀ / R ^ 2) * R ^ 2 = K₀ * V := by
      field_simp
    rw [hK₁, add_mul]
    linarith
  have hKK : 0 ≤ (K₁ + K₀) * V := by positivity
  have hle1 : (K₁ + K₀) * V ≤ (K₁ + K₀) * (1 + 2 / lam) * V := by
    have : 0 ≤ (K₁ + K₀) * V * (2 / lam) := by positivity
    linarith
  refine ⟨hyT.trans (le_trans (by nlinarith) hle1), fun t ht hTt ↦ ?_⟩
  have h1 := hmain T hT t ht hTt
  rw [integral_const_mul] at h1
  have h2 : V * (K₀ / R ^ 2) * (t - T) ≤ K₀ * V := by
    calc V * (K₀ / R ^ 2) * (t - T) ≤ V * (K₀ / R ^ 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [(hST ht).2]) (by positivity)
      _ = _ := by field_simp
  have h3 : lam / 2 * ∫ s in Ioc T t, E s ≤ (K₁ + K₀) * V := by linarith [hy0 t]
  have h4 : ∫ s in Ioc T t, E s ≤ 2 / lam * ((K₁ + K₀) * V) := by
    calc ∫ s in Ioc T t, E s = 2 / lam * (lam / 2 * ∫ s in Ioc T t, E s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact h4.trans (by linarith)

/-- The square mean of a function on a ball in terms of its mean and its gradient. -/
private theorem exists_lintegral_sq_le_mean (d : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      HasWeakFDeriv volume (openBall x₀ r) f Df → MemLp f 2 (volume.restrict (ball x₀ r)) →
      MemLp Df 2 (volume.restrict (ball x₀ r)) → ∀ m : ℝ, |⨍ x in ball x₀ r, f x| ≤ m →
      ∫⁻ x in ball x₀ r, ‖f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C * r ^ 2) * (∫⁻ x in ball x₀ r, ‖Df x‖ₑ ^ (2 : ℝ)) +
          2 * (ENNReal.ofReal (m ^ 2) * volume (ball x₀ r)) := by
  obtain ⟨C, hC, h⟩ := exists_convex_poincare d one_pos
  refine ⟨2 * C, by positivity, fun x₀ r hr f Df hf hf2 hDf2 m hm ↦ ?_⟩
  have h1 := h x₀ r hr (openBall x₀ r) (ball x₀ r) (convex_ball _ _) Subset.rfl Subset.rfl
    (by simp) f Df hf hf2 hDf2
  set c := ⨍ x in ball x₀ r, f x
  have h2 (x : EuclideanSpace ℝ (Fin d)) :
      ‖f x‖ₑ ^ (2 : ℝ) ≤ 2 * ‖f x - c‖ₑ ^ (2 : ℝ) + 2 * ENNReal.ofReal (m ^ 2) := by
    have h3 : f x ^ 2 ≤ 2 * (f x - c) ^ 2 + 2 * m ^ 2 := by
      have h4 : c ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hm).1]) (abs_le.1 hm).2
      nlinarith [sq_nonneg (f x - c - c)]
    have e (s : ℝ) : ‖s‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (s ^ 2) := by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
        sq_abs]
    rw [e, e, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h3
  calc ∫⁻ x in ball x₀ r, ‖f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in ball x₀ r, (2 * ‖f x - c‖ₑ ^ (2 : ℝ) + 2 * ENNReal.ofReal (m ^ 2)) :=
        lintegral_mono h2
    _ = 2 * (∫⁻ x in ball x₀ r, ‖f x - c‖ₑ ^ (2 : ℝ)) +
          2 * (ENNReal.ofReal (m ^ 2) * volume (ball x₀ r)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          setLIntegral_const, mul_assoc]
    _ ≤ _ := by
        refine add_le_add ((mul_le_mul' le_rfl h1).trans_eq ?_) le_rfl
        rw [mul_assoc 2 C, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
        rfl

/-- **The square mean of the logarithm**: let `v ≥ 0` satisfy the logarithmic estimate on `Q_R(z)`,
and let `v = 0` on a fraction `μ₀` of the past region. Then `∫_{Q_{R/2}(z)} v² ≤ K R² |B_R|`, with
`K = K(d, lam, Lam, κ, μ₀)`. -/
theorem exists_lintegral_sq_le_of_log_energy (d : ℕ+) (hlam : 0 < lam) (Lam κ : ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B R : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
      {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {Dv : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ},
      0 < R → 0 ≤ B → B * R ≤ κ → Measurable v →
      MemL2H1 (z.1 - R ^ 2) z.1 (openBall z.2 R) v Dv → (∀ y, 0 ≤ v y) →
      HasLogEnergy lam Lam B z R v Dv →
      ENNReal.ofReal μ₀ * volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2)) ≤
        volume (Ioc (z.1 - R ^ 2) (z.1 - R ^ 2 / 2) ×ˢ ball z.2 (R / 2) ∩ {y | v y = 0}) →
      ∫⁻ y in cylinder z (R / 2), ‖v y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (K * R ^ 2) * volume (ball z.2 R) := by
  obtain ⟨K₂, hK₂, hmean⟩ := exists_mean_bound d hlam Lam κ hμ₀
  obtain ⟨C, hC, hball⟩ := exists_lintegral_sq_le_mean d
  set m : ℝ := K₂ * 2 ^ (d : ℕ) with hm
  refine ⟨C / 4 * K₂ + 2 * m ^ 2, by positivity,
    fun {B R z v Dv} hR hB hκ hv hvL hv0 hlog hinfo ↦ ?_⟩
  obtain ⟨η, S, hη, hηI, hη1, hS, hST, hmain⟩ := hmean hR hB hκ hv hvL hv0 hlog hinfo
  have hR2 : 0 < R ^ 2 := by positivity
  have hhalf := half_pos hR
  have hBB : ball z.2 (R / 2) ⊆ ball z.2 R := ball_subset_ball (by linarith)
  set V := volume.real (ball z.2 R) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  have hV2 : V = 2 ^ (d : ℕ) * volume.real (ball z.2 (R / 2)) := by
    have h1 := Measure.addHaar_ball_mul volume z.2 zero_le_two (R / 2)
    rw [mul_div_cancel₀ R two_ne_zero, finrank_euclideanSpace_fin,
      ← Measure.addHaar_ball_center volume z.2] at h1
    rw [hV, measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      measureReal_def]
  -- a time between the past region and the later cylinder
  obtain ⟨T, hT, hT1, hT2⟩ : ∃ T ∈ S, z.1 - R ^ 2 / 2 < T ∧ T < z.1 - R ^ 2 / 4 := by
    have h1 : Ioo (z.1 - R ^ 2 / 2) (z.1 - R ^ 2 / 4) ⊆ Ioo (z.1 - R ^ 2) z.1 :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    have : (ae (volume.restrict (Ioo (z.1 - R ^ 2 / 2) (z.1 - R ^ 2 / 4)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      linarith
    obtain ⟨T, h2, h3⟩ := ((ae_restrict_of_ae_restrict_of_subset h1 hS).and
      (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨T, h2, h3⟩
  have hTz := (hST hT).2
  have hsub : Ioo T z.1 ⊆ Ioo (z.1 - R ^ 2) z.1 := Ioo_subset_Ioo_left (hST hT).1.le
  have hST' := ae_restrict_of_ae_restrict_of_subset hsub hS
  have hE := lintegral_energy_le hη hηI hη1 hR hvL (hST hT).1 hTz (M := K₂ * V) (by
    filter_upwards [hST', ae_restrict_mem measurableSet_Ioo] with t h1 h2
    exact (hmain T hT hT1.le).2 t h1 h2.1.le)
  -- the bound on almost every time slice
  have hslice : ∀ᵐ s ∂volume.restrict (Ioo T z.1),
      ∫⁻ x in ball z.2 (R / 2), ‖v (s, x)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C * (R / 2) ^ 2) *
          (∫⁻ x in ball z.2 (R / 2), ‖Dv (s, x)‖ₑ ^ (2 : ℝ)) +
          2 * (ENNReal.ofReal (m ^ 2) * volume (ball z.2 (R / 2))) := by
    filter_upwards [hST', ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hvL.hasWeakFDeriv,
      ae_restrict_of_ae_restrict_of_subset hsub (ae_memLp_slice hvL.memLp),
      ae_restrict_of_ae_restrict_of_subset hsub (ae_memLp_slice hvL.memLp_deriv)]
      with s h1 h2 h3 h4 h5
    refine hball z.2 (R / 2) hhalf _ _ (h3.mono hBB)
      (h4.mono_measure (Measure.restrict_mono hBB le_rfl))
      (h5.mono_measure (Measure.restrict_mono hBB le_rfl)) m ?_
    have h6 := (hmain s h1 (hT1.le.trans h2.1.le)).1
    have hfin : IsFiniteMeasure (volume.restrict (ball z.2 R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h7 : Integrable (fun x ↦ v (s, x)) (volume.restrict (ball z.2 R)) :=
      h4.integrable one_le_two
    have h8 : ∫ x in ball z.2 (R / 2), v (s, x) ≤ K₂ * V := by
      calc ∫ x in ball z.2 (R / 2), v (s, x) = ∫ x in ball z.2 (R / 2), η x ^ 2 * v (s, x) :=
            setIntegral_congr_fun measurableSet_ball fun x hx ↦ by simp [hη1 x hx]
        _ ≤ ∫ x in ball z.2 R, η x ^ 2 * v (s, x) :=
            setIntegral_mono_set (integrable_weight_mul hη hηI h7)
              (.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hv0 _)) (.of_forall fun x hx ↦ hBB hx)
        _ ≤ _ := h6
    have hV3 : 0 < volume.real (ball z.2 (R / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hhalf).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ hv0 _)), inv_mul_le_iff₀ hV3, hm]
    exact h8.trans_eq (by rw [hV2]; ring)
  have hcyl : volume.restrict (cylinder z (R / 2)) ≤
      (volume.restrict (Ioo T z.1)).prod (volume.restrict (ball z.2 (R / 2))) := by
    rw [restrict_cylinder, restrict_timeCylinder]
    exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by
      rw [div_pow]
      linarith)) le_rfl) le_rfl
  have hvm : Measurable fun y ↦ ‖v y‖ₑ ^ (2 : ℝ) := hv.eNorm.pow_const _
  calc ∫⁻ y in cylinder z (R / 2), ‖v y‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ s in Ioo T z.1, ∫⁻ x in ball z.2 (R / 2), ‖v (s, x)‖ₑ ^ (2 : ℝ) := by
        refine (lintegral_mono' hcyl le_rfl).trans_eq ?_
        rw [lintegral_prod _ hvm.aemeasurable]
    _ ≤ ENNReal.ofReal (C * (R / 2) ^ 2) * ENNReal.ofReal (K₂ * V) +
          2 * (ENNReal.ofReal (m ^ 2) * volume (ball z.2 R)) * ENNReal.ofReal (R ^ 2) := by
        refine (lintegral_mono_ae hslice).trans ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const, Real.volume_Ioo]
        have h1 : z.1 - T ≤ R ^ 2 := by linarith [(hST hT).1]
        exact add_le_add (mul_le_mul' le_rfl hE) (mul_le_mul' (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl (measure_mono hBB))) (ENNReal.ofReal_le_ofReal h1))
    _ = _ := by
        have h1 : volume (ball z.2 R) = ENNReal.ofReal V := (ofReal_measureReal).symm
        rw [h1, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end EllipticRegularity.Parabolic
