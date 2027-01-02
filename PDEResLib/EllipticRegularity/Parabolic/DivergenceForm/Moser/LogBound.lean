import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.DeGiorgi.Regularity
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.DecayInTime
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Moser.WeightedPoincare
import PDEResLib.Toolkit.MeasureTheory.Kernels.VolterraKernelL2Bound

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
  have i2 := integrable_weight_mul hη hη1 hDf.norm.integrable_sq
  have e : ENNReal.ofReal (∫ x in ball x₀ R, η x ^ 2 * ‖Df x‖ ^ 2) =
      ∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2) * ‖Df x‖ₑ ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal i2 (.of_forall fun x ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.rpow_two]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.eNorm_eq_ofReal_abs]
  calc ‖∫ x in ball x₀ R, η x ^ 2 * f x‖ₑ ^ 2
      ≤ (∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2) * ‖f x‖ₑ) ^ 2 := by
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x ↦ ?_)
        rw [eNorm_mul, Real.eNorm_eq_ofReal (sq_nonneg _)]
    _ ≤ (∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2)) *
          ∫⁻ x in ball x₀ R, ENNReal.ofReal (η x ^ 2) * ‖f x‖ₑ ^ 2 :=
        VolterraKernel.lintegral_mul_sq_le _ (by fun_prop) hf.aestronglyMeasurable.eNorm
    _ ≤ volume (ball x₀ R) * (ENNReal.ofReal K * ENNReal.ofReal
          (∫ x in ball x₀ R, η x ^ 2 * ‖Df x‖ ^ 2)) := by
        simp only [← ENNReal.rpow_two, e]
        refine mul_le_mul' ((lintegral_mono (g := 1) fun x ↦ ENNReal.ofReal_le_one.2
          (pow_le_one₀ (hη1 x).1 (hη1 x).2)).trans_eq (by simp)) h
    _ = _ := by
        rw [← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul hK,
          ← ENNReal.ofReal_mul measureReal_nonneg, mul_assoc]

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
  have h1 := norm_setIntegral_le_of_norm_le_const (C := M) (s := Ioc t₁ t₂ ×ˢ ball x₀ R)
    (μ := volume)
    (f := fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
      4 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + B ^ 2 / lam * η y.2 ^ 2)
    ((isBounded_Ioc _ _).prod isBounded_ball).measure_lt_top fun y _ ↦ by
    have h2 : B ≤ κ / R := (le_div_iff₀ hR).2 hκ
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 4 * Lam ^ 2 / lam * (C₁ / R) ^ 2 + (κ / R) ^ 2 / lam * 1 := by
          gcongr
          exacts [hηD _, pow_le_one₀ (hη1 _).1 (hη1 _).2]
      _ = M := by
          rw [hM]
          field_simp
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le h12] at h1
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

/-- **The energy at a good time**: if `f` vanishes on a fixed fraction of `B_{R/2}`, then the
weighted Poincaré inequality gives `(∫ η² f)² ≤ C R² |B_R| ∫ η² |Df|²`. -/
private theorem exists_sq_mean_le_energy (d : ℕ+) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
      {f : EuclideanSpace ℝ (Fin d) → ℝ}
      {Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
      {Z : Set (EuclideanSpace ℝ (Fin d))}, 0 < R → Continuous η → (∀ x, η x ∈ Icc (0 : ℝ) 1) →
      (∀ l, 0 < l → Convex ℝ {x | l < η x ^ 2}) → tsupport η ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (R / 2), η x = 1) → HasWeakFDeriv volume (openBall x₀ R) f Df →
      MemLp f 2 (volume.restrict (ball x₀ R)) → MemLp Df 2 (volume.restrict (ball x₀ R)) →
      MeasurableSet Z → (∀ x ∈ Z, f x = 0) →
      ENNReal.ofReal μ₀ * volume (ball x₀ (R / 2)) ≤ volume (ball x₀ (R / 2) ∩ Z) →
      (∫ x in ball x₀ R, η x ^ 2 * f x) ^ 2 ≤
        volume.real (ball x₀ R) * (C * R ^ 2) * ∫ x in ball x₀ R, η x ^ 2 * ‖Df x‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := exists_weighted_poincare d (μ₀ := μ₀ / 2 ^ (d : ℕ)) (by positivity)
  refine ⟨C, hC, fun {x₀ R η f Df Z} hR hη hηI hηc hηs hη1 hD hf hDf hZ hfZ hm ↦
    sq_weighted_mean_le hη hηI hf hDf (by positivity) <|
      hP x₀ R hR (fun x ↦ η x ^ 2) (ball x₀ (R / 2) ∩ Z) (hη.pow 2)
        (fun x ↦ ⟨sq_nonneg _, pow_le_one₀ (hηI x).1 (hηI x).2⟩) hηc
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηs h)])
        (fun x hx ↦ by simp [hη1 x hx.1]) (hm.trans' (le_of_eq ?_)) f Df hD hf hDf
        ((ae_restrict_iff' (measurableSet_ball.inter hZ)).2 (.of_forall fun x hx ↦ hfZ x hx.2))⟩
  rw [volume_ball_eq_two_pow_mul x₀ R, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (by positivity)]

/-- The logarithmic estimate for the functions `y(t) = ∫ η² v(t, ·)` and `E(t) = ∫ η² |∇v(t, ·)|²`:
`y(t₂) + lam/2 ∫ E ≤ y(t₁) + K₀ |B_R| R⁻² (t₂ − t₁)`. -/
private theorem add_integral_energy_le {C₁ : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hB : 0 ≤ B)
    (hκ : B * R ≤ κ) (hη : Continuous η) (hη1 : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hηD : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁ / R) {T₀ T₁ t₁ t₂ : ℝ}
    (hv : MemL2H1 T₀ T₁ (openBall x₀ R) v Dv) (h1 : T₀ < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < T₁)
    (h : (∫ x in ball x₀ R, η x ^ 2 * v (t₂, x)) +
        ∫ y in Ioc t₁ t₂ ×ˢ ball x₀ R, lam / 2 * (η y.2 ^ 2 * ‖Dv y‖ ^ 2) ≤
      (∫ x in ball x₀ R, η x ^ 2 * v (t₁, x)) + ∫ y in Ioc t₁ t₂ ×ˢ ball x₀ R,
        (4 * Lam ^ 2 / lam * ‖fderiv ℝ η y.2‖ ^ 2 + B ^ 2 / lam * η y.2 ^ 2)) :
    (∫ x in ball x₀ R, η x ^ 2 * v (t₂, x)) +
        lam / 2 * ∫ s in Ioc t₁ t₂, ∫ x in ball x₀ R, η x ^ 2 * ‖Dv (s, x)‖ ^ 2 ≤
      (∫ x in ball x₀ R, η x ^ 2 * v (t₁, x)) +
        volume.real (ball x₀ R) * ((4 * Lam ^ 2 / lam * C₁ ^ 2 + κ ^ 2 / lam) / R ^ 2) *
          (t₂ - t₁) := by
  have hi : IntegrableOn (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ η y.2 ^ 2 * ‖Dv y‖ ^ 2)
      (Ioc t₁ t₂ ×ˢ ball x₀ R) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hsub : Ioc t₁ t₂ ⊆ Ioo T₀ T₁ := fun t ht ↦ ⟨h1.trans ht.1, ht.2.trans_lt h2⟩
    exact (integrable_energy hη hη1 hv).mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod _ hi] at h
  exact h.trans (add_le_add le_rfl (integral_data_le hlam hR hB hκ hη1 hηD h12))

/-- **Consequence of the differential inequality** `y' + (lam/2) E ≤ K₀ V R⁻²` on `(T₁ − R², T₁)`:
if `y² ≤ C R² V E` at the times of a set `G` of measure at least `μ₀ R²/4` in the first half, then
`y` is bounded by a multiple of `V` in the second half, and so is the integral of `E`. -/
private theorem mean_bound_of_energy_decay {μ₀ C K₀ V T₁ : ℝ} (hlam : 0 < lam) (hμ₀ : 0 < μ₀)
    (hC : 0 < C) (hK₀ : 0 ≤ K₀) (hR : 0 < R) (hV : 0 < V) {y E : ℝ → ℝ} {S G : Set ℝ}
    (hy : ∀ t, 0 ≤ y t) (hE : ∀ t, 0 ≤ E t) (hEi : IntegrableOn E (Ioo (T₁ - R ^ 2) T₁))
    (hS : ∀ᵐ t ∂volume.restrict (Ioo (T₁ - R ^ 2) T₁), t ∈ S) (hST : S ⊆ Ioo (T₁ - R ^ 2) T₁)
    (hmain : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
      y t₂ + lam / 2 * ∫ s in Ioc t₁ t₂, E s ≤ y t₁ + V * (K₀ / R ^ 2) * (t₂ - t₁))
    (hG : MeasurableSet G) (hGI : G ⊆ Ioc (T₁ - R ^ 2) (T₁ - R ^ 2 / 2))
    (hGr : μ₀ * R ^ 2 / 4 ≤ volume.real G)
    (hyE : ∀ᵐ t ∂volume.restrict (Ioo (T₁ - R ^ 2) T₁),
      t ∈ G → y t ^ 2 ≤ V * (C * R ^ 2) * E t)
    {T : ℝ} (hT : T ∈ S) (hT2 : T₁ - R ^ 2 / 2 ≤ T) :
    y T ≤ (128 * C / (lam * μ₀) + K₀) * V ∧
      ∀ t ∈ S, T ≤ t → lam / 2 * ∫ s in Ioc T t, E s ≤
        (128 * C / (lam * μ₀) + K₀ + K₀) * V := by
  have hKV {T t : ℝ} (hT : T₁ - R ^ 2 ≤ T) (ht : t ≤ T₁) :
      V * (K₀ / R ^ 2) * (t - T) ≤ K₀ * V := by
    calc V * (K₀ / R ^ 2) * (t - T) ≤ V * (K₀ / R ^ 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  set c : ℝ := lam / (2 * (V * (C * R ^ 2))) with hc
  have hc0 : 0 < c := by positivity
  have hsub : Ioo (T₁ - R ^ 2) T ⊆ Ioo (T₁ - R ^ 2) T₁ := Ioo_subset_Ioo_right (hST hT).2.le
  have hGT : G ∩ Ioc (T₁ - R ^ 2) T = G := inter_eq_left.2 (hGI.trans (Ioc_subset_Ioc_right hT2))
  have h1 := le_of_forall_add_integral_le (e := fun s ↦ lam / 2 * E s) hG (hST hT).1 hc0
    (M := V * (K₀ / R ^ 2)) (by positivity) (ae_restrict_of_ae_restrict_of_subset hsub hS) hT
    (by rw [hGT]; exact lt_of_lt_of_le (by positivity) hGr)
    (IntegrableOn.mono_set (hEi.const_mul (lam / 2)) fun t ht ↦ ⟨ht.1, ht.2.trans_lt (hST hT).2⟩)
    (fun s ↦ mul_nonneg (by positivity) (hE s))
    (fun t₁ h1 t₂ h2 _ h12 _ ↦ by rw [integral_const_mul]; exact hmain t₁ h1 t₂ h2 h12)
    ((ae_restrict_of_ae_restrict_of_subset hsub hyE).mono fun t ht htG ↦ by
      refine (mul_le_mul_of_nonneg_left (ht htG) hc0.le).trans_eq ?_
      rw [hc]
      field_simp)
  have h2 : 16 / (c * volume.real G) ≤ 128 * C / (lam * μ₀) * V := by
    calc 16 / (c * volume.real G) ≤ 16 / (c * (μ₀ * R ^ 2 / 4)) := by gcongr
      _ = _ := by
          rw [hc]
          field_simp
          ring
  rw [hGT] at h1
  have hyT : y T ≤ (128 * C / (lam * μ₀) + K₀) * V := by
    linarith [hKV le_rfl (hST hT).2.le]
  refine ⟨hyT, fun t ht hTt ↦ ?_⟩
  linarith [hy t, hmain T hT t ht hTt, hKV (hST hT).1.le (hST ht).2.le]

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
  obtain ⟨C₁, hC₁, hcut⟩ := exists_radial_cutoff d
  obtain ⟨C₂, hC₂, hP⟩ := exists_sq_mean_le_energy d (half_pos hμ₀)
  set K₀ : ℝ := 4 * Lam ^ 2 / lam * C₁ ^ 2 + κ ^ 2 / lam
  have hK₀0 : 0 ≤ K₀ := by positivity
  set K₁ : ℝ := 128 * C₂ / (lam * μ₀) + K₀
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨(K₁ + K₀) * (1 + 2 / lam), by positivity,
    fun {B R z v Dv} hR hB hκ hv hvL hv0 hlog hinfo ↦ ?_⟩
  set V := volume.real (ball z.2 R)
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  obtain ⟨η, hη, hηc, hηs, hη1, hηI, hηD, hηconv⟩ := hcut z.2 R hR
  obtain ⟨S, hS, hST, hle⟩ := hlog η hη hηc hηs fun x ↦ (hηI x).1
  -- the times at which `v` vanishes on a fraction of the ball
  have hv0' : MeasurableSet {y | v y = 0} := measurableSet_eq_fun hv measurable_const
  obtain ⟨G, hGI, hG, hGv, hGs⟩ := exists_good_slices (ν := volume) hv0' measurableSet_Ioc
    measure_Ioc_lt_top.ne measurableSet_ball (measure_ball_pos volume z.2 (half_pos hR)).ne'
    measure_ball_lt_top.ne hμ₀.le hinfo
  have hGr : μ₀ * R ^ 2 / 4 ≤ volume.real G := by
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)] at hGv
    exact (le_of_eq (by ring)).trans ((ENNReal.ofReal_le_iff_le_toReal
      (measure_ne_top_of_subset hGI measure_Ioc_lt_top.ne)).1 hGv)
  refine ⟨η, S, hη.continuous, hηI, hη1, hS, hST, fun T hT hT2 ↦ ?_⟩
  obtain ⟨hyT, hET⟩ := mean_bound_of_energy_decay hlam hμ₀ hC₂ hK₀0 hR hV0
    (fun t ↦ integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hv0 _))
    (fun t ↦ integral_nonneg fun x ↦ by positivity)
    (integrable_energy hη.continuous hηI hvL).integral_prod_left hS hST
    (fun t₁ h1 t₂ h2 h12 ↦ add_integral_energy_le hlam hR hB hκ hη.continuous hηI hηD hvL
      (hST h1).1 h12 (hST h2).2 (hle t₁ h1 t₂ h2 h12)) hG hGI hGr (by
      filter_upwards [hvL.hasWeakFDeriv, ae_memLp_slice hvL.memLp, ae_memLp_slice hvL.memLp_deriv]
        with t h1 h2 h3 htG
      exact hP hR hη.continuous hηI hηconv hηs hη1 h1 h2 h3
        (measurable_prodMk_left hv0') (fun x hx ↦ hx) (hGs t htG)) hT hT2
  rw [mul_right_comm, mul_one_add]
  refine ⟨(hyT.trans (by gcongr; linarith)).trans (le_add_of_nonneg_right (by positivity)),
    fun t ht hTt ↦ ?_⟩
  have h3 := hET t ht hTt
  rw [← le_div_iff₀' (by positivity), ← mul_one_div, one_div_div] at h3
  exact h3.trans (le_add_of_nonneg_left (by positivity))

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
    have h3 : ‖f x‖ₑ ≤ ‖f x - c‖ₑ + ENNReal.ofReal m := by
      refine (sub_add_cancel (f x) c ▸ eNorm_add_le (f x - c) c).trans ?_
      rw [Real.eNorm_eq_ofReal_abs c]
      gcongr
    have h4 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f x - c‖ₑ (ENNReal.ofReal m) one_le_two
    rw [ENNReal.ofReal_pow ((abs_nonneg _).trans hm), ← mul_add, ← ENNReal.rpow_two]
    exact (ENNReal.rpow_le_rpow h3 zero_le_two).trans (h4.trans_eq (by norm_num))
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

/-- The mean value over the half ball of a function `f ≥ 0` with `∫_{B_R} η² f ≤ K |B_R|`, where
`η = 1` on `B_{R/2}`, is at most `2^d K`. -/
private theorem abs_setAverage_half_le (hη : Continuous η) (hηI : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hη1 : ∀ x ∈ ball x₀ (R / 2), η x = 1) (hR : 0 < R) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (ball x₀ R)) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ}
    (h : ∫ x in ball x₀ R, η x ^ 2 * f x ≤ K * volume.real (ball x₀ R)) :
    |⨍ x in ball x₀ (R / 2), f x| ≤ K * 2 ^ (d : ℕ) := by
  have hBB : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hV : 0 < volume.real (ball x₀ (R / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (half_pos hR)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg hf0)), inv_mul_le_iff₀ hV]
  calc ∫ x in ball x₀ (R / 2), f x = ∫ x in ball x₀ (R / 2), η x ^ 2 * f x :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by simp [hη1 x hx]
    _ ≤ ∫ x in ball x₀ R, η x ^ 2 * f x :=
        setIntegral_mono_set (integrable_weight_mul hη hηI hf)
          (.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hf0 _)) (.of_forall fun x hx ↦ hBB hx)
    _ ≤ _ := h.trans_eq (by
        rw [measureReal_def, volume_ball_eq_two_pow_mul x₀ R, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), measureReal_def]
        ring)

/-- An integral over the cylinder `Q_{R/2}(z)` from bounds on the time slices after a time `T` with
`z₁ − R² < T ≤ z₁ − R²/4`. -/
private theorem setLIntegral_cylinder_half_le {T : ℝ} (hT1 : z.1 - R ^ 2 < T)
    (hT2 : T ≤ z.1 - R ^ 2 / 4) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    {G : ℝ → ℝ≥0∞} {c K m : ℝ≥0∞} (hc : c ≠ ⊤) (hG : ∫⁻ s in Ioo T z.1, G s ≤ K)
    (h : ∀ᵐ s ∂volume.restrict (Ioo T z.1), ∫⁻ x in ball z.2 (R / 2), f (s, x) ≤ c * G s + m) :
    ∫⁻ y in cylinder z (R / 2), f y ≤ c * K + m * ENNReal.ofReal (R ^ 2) := by
  have hcyl : volume.restrict (cylinder z (R / 2)) ≤
      (volume.restrict (Ioo T z.1)).prod (volume.restrict (ball z.2 (R / 2))) := by
    rw [restrict_cylinder, restrict_timeCylinder]
    exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (by
      rw [div_pow]
      linarith)) le_rfl) le_rfl
  refine (lintegral_mono' hcyl le_rfl).trans ?_
  rw [lintegral_prod _ hf.aemeasurable]
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hc, setLIntegral_const,
    Real.volume_Ioo]
  gcongr
  linarith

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
  -- a time between the past region and the later cylinder
  obtain ⟨T, hT1, hT2, hT⟩ := exists_between_of_ae_Ioo hS (b := z.1 - R ^ 2 / 2)
    (c := z.1 - R ^ 2 / 4) (by linarith) (by linarith) (by linarith)
  have hTz := (hST hT).2
  have hsub : Ioo T z.1 ⊆ Ioo (z.1 - R ^ 2) z.1 := Ioo_subset_Ioo_left (hST hT).1.le
  have hST' := ae_restrict_of_ae_restrict_of_subset hsub hS
  have hE := lintegral_energy_le hη hηI hη1 hR hvL (hST hT).1 hTz (M := K₂ * V) (by
    filter_upwards [hST', ae_restrict_mem measurableSet_Ioo] with t h1 h2
    exact (hmain T hT hT1.le).2 t h1 h2.1.le)
  have : IsFiniteMeasure (volume.restrict (openBall z.2 R : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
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
    exact hball z.2 (R / 2) hhalf _ _ (h3.mono hBB)
      (h4.mono_measure (Measure.restrict_mono hBB le_rfl))
      (h5.mono_measure (Measure.restrict_mono hBB le_rfl)) m
      (abs_setAverage_half_le hη hηI hη1 hR (h4.integrable one_le_two) (fun x ↦ hv0 _)
        (hmain s h1 (hT1.le.trans h2.1.le)).1)
  calc ∫⁻ y in cylinder z (R / 2), ‖v y‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal (C * (R / 2) ^ 2) * ENNReal.ofReal (K₂ * V) +
          2 * (ENNReal.ofReal (m ^ 2) * volume (ball z.2 R)) * ENNReal.ofReal (R ^ 2) := by
        refine (setLIntegral_cylinder_half_le (hST hT).1 hT2.le (hv.eNorm.pow_const _)
          ENNReal.ofReal_ne_top hE hslice).trans ?_
        gcongr
    _ = _ := by
        have h1 : volume (ball z.2 R) = ENNReal.ofReal V := (ofReal_measureReal).symm
        rw [h1, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end EllipticRegularity.Parabolic
