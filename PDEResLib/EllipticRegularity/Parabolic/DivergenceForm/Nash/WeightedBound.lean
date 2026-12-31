import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.WholeSpace
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Nash.Decay
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Nash.WeightedEnergy

/-!
# Pointwise bounds with exponential weights

Let `φ` be a bounded smooth function on `ℝᵈ` with `|∇φ| ≤ α`, and let `u` solve
`∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` with initial value `f`. Then
`e^{φ(x)} |u(t, x)| ≤ C (t − T₀)^{−d/2} exp(K α² (t − T₀)) ∫ e^φ |f|`, with constants that depend
only on the dimension and the ellipticity constants.

## Main results

* `exists_ae_abs_le_exp_mul_eLpNorm`: the bound from the weighted `L²` norm to a pointwise bound.
* `exists_eLpNorm_exp_mul_le_integral`: the bound from the weighted `L¹` norm to the weighted `L²`
  norm, by duality.
* `exists_ae_abs_le_exp_mul_integral`: the bound from the weighted `L¹` norm to a pointwise bound.

## Implementation notes

The first bound combines the weighted energy estimate with local boundedness on a cylinder of radius
comparable to `√(t − T₀)`, on which the weight changes by a factor of at most `exp(α √(t − T₀))`.

## References

* E. B. Davies, *Explicit constants for Gaussian upper bounds on heat kernels*, American Journal of
  Mathematics 109 (1987), 319–333.
* E. B. Fabes, D. W. Stroock, *A new proof of Moser's parabolic Harnack inequality using the old
  ideas of Nash*, Archive for Rational Mechanics and Analysis 96 (1986), 327–338.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The mean of `u²` over a cylinder by the weighted norms of the slices. -/
theorem laverage_sq_le_of_weight {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hφ : IsBoundedWeight α φ)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {R Y : ℝ} (hR : 0 < R) (hY : 0 ≤ Y)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc (z.1 - R ^ 2) z.1 ×ˢ univ)))
    (h : ∀ᵐ t ∂volume.restrict (Ioc (z.1 - R ^ 2) z.1),
      MemLp (fun x ↦ Real.exp (φ x) * u (t, x)) 2 volume ∧
      eLpNorm (fun x ↦ Real.exp (φ x) * u (t, x)) 2 volume ≤ ENNReal.ofReal Y) :
    ((⨍⁻ y in cylinder z R, ENNReal.ofReal (u y ^ 2)) ^ (1 / 2 : ℝ)).toReal ≤
      Real.exp (α * R - φ z.2) * (Y / √(volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        √(R ^ (d : ℕ))⁻¹) := by
  set w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ |Real.exp (φ y.2) * u y| with hw
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioc (z.1 - R ^ 2) z.1 ×ˢ univ)) :=
    ((Real.continuous_exp.comp (hφ.contDiff.continuous.comp
      continuous_snd)).aestronglyMeasurable.mul hu).norm
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (z.1 - R ^ 2) z.1),
      (Integrable fun x ↦ max (w (t, x)) 0 ^ 2) ∧ ∫ x, max (w (t, x)) 0 ^ 2 ≤ Y ^ 2 := by
    filter_upwards [h] with t ht
    have e (x) : max (w (t, x)) 0 ^ 2 = (Real.exp (φ x) * u (t, x)) ^ 2 := by
      rw [max_eq_left (abs_nonneg _), sq_abs]
    simp only [e]
    refine ⟨ht.1.integrable_sq, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg Y),
      ofReal_integral_eq_lintegral_ofReal ht.1.integrable_sq (.of_forall fun x ↦ sq_nonneg _),
      ENNReal.ofReal_pow hY]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left ht.2 2)
    rw [eLpNorm_two_sq ht.1.aestronglyMeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
  have h1 := laverage_cylinder_le hR (sq_nonneg Y) hwm hs
  rw [Real.sqrt_div (sq_nonneg Y), Real.sqrt_sq hY] at h1
  have hexp : 0 ≤ Real.exp (α * R - φ z.2) := Real.exp_nonneg _
  have hfin : ⨍⁻ y in cylinder z R, ENNReal.ofReal (max (w y - 0) 0 ^ 2) ≠ ⊤ :=
    ((setLAverage_cylinder_le hR hwm hs).trans_lt ENNReal.ofReal_lt_top).ne
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hexp)
  rw [← ENNReal.toReal_ofReal hexp, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)) ?_
  have e : ENNReal.ofReal (Real.exp (α * R - φ z.2)) =
      (ENNReal.ofReal (Real.exp (α * R - φ z.2)) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← ENNReal.ofReal_pow hexp, setLAverage_eq, setLAverage_eq, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_cylinder _ _) fun y hy ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), sub_zero, max_eq_left (abs_nonneg _), sq_abs, mul_pow,
    ← mul_assoc, ← mul_pow, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (Real.one_le_exp ?_)))
  have h2 := (abs_le.1 (hφ.abs_sub_le y.2 z.2)).1
  have hα : 0 ≤ α := (norm_nonneg _).trans (hφ.norm_fderiv_le 0)
  have h3 : α * ‖y.2 - z.2‖ ≤ α * R :=
    mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy.2).le hα
  linarith

/-- **From the weighted `L²` norm to pointwise bounds**: `e^{φ(x)} |u(t, x)| ≤
C (t − T₀)^{−d/4} exp(K α² (t − T₀)) ‖e^φ f‖₂` for almost all `(t, x)`. -/
theorem exists_ae_abs_le_exp_mul_eLpNorm (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (f φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ),
      IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 → MemLp f 2 volume →
      HasInitialValue T₀ T₁ ⊤ u f → IsBoundedWeight α φ →
      ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
        |u z| ≤ C * (z.1 - T₀) ^ (-((d : ℝ) / 4)) * Real.exp (K * α ^ 2 * (z.1 - T₀)) *
          (eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume).toReal * Real.exp (-φ z.2) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_ae_abs_le_of_isWeakSolution d hlam Lam 0
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβd
  have hβ : 0 < β :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.pos
  set K₀ := 2 * (Lam ^ 2 / lam) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨C₂ * Real.exp 1 * (√β)⁻¹ * 2 ^ ((d : ℝ) / 4), 2 * K₀ + 1, by positivity, by positivity,
    fun T₀ T₁ A u Du f φ α hu hA hf hi hφ ↦ ?_⟩
  have hα : 0 ≤ α := (norm_nonneg _).trans (hφ.norm_fderiv_le 0)
  have hen := hu.ae_eLpNorm_exp_mul_le hA hf hi hφ
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice hu.1.memLp
  set N := (eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNe : eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (hφ.memLp_exp_mul hf).eLpNorm_ne_top).symm
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    hu.1.memLp.aestronglyMeasurable
  have hms : MeasurableSet (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    measurableSet_Ioo.prod .univ
  rw [ae_restrict_iff' hms, ae_iff]
  refine measure_null_of_locally_null _ fun z₀ hz₀ ↦ ?_
  obtain ⟨hz, -⟩ := Classical.not_imp.1 hz₀
  have h0 : T₀ < z₀.1 := hz.1.1
  have h1 : z₀.1 < T₁ := hz.1.2
  set ε := min ((T₁ - z₀.1) / 2) ((z₀.1 - T₀) / 8) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (T₁ - z₀.1) / 2 := min_le_left _ _
  have hε2 : ε ≤ (z₀.1 - T₀) / 8 := min_le_right _ _
  set z : ℝ × EuclideanSpace ℝ (Fin d) := (z₀.1 + ε, z₀.2) with hzd
  set a := (z.1 - T₀) / 2 with ha
  have hza : z.1 = z₀.1 + ε := rfl
  have ha0 : 0 < a := by linarith
  set R := √a with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 ha0
  have hR2 : R ^ 2 = a := Real.sq_sqrt ha0.le
  have hsub : Ioc (z.1 - R ^ 2) z.1 ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hRd : √(R ^ (d : ℕ))⁻¹ = a ^ (-((d : ℝ) / 4)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hR0.le, ← Real.rpow_mul hR0.le,
      ← hR2, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le]
    congr 1
    push_cast
    ring
  have h2 := laverage_sq_le_of_weight (u := u) (z := z) (Y := Real.exp (K₀ * α ^ 2 * (2 * a)) * N)
    hφ hR0 (by positivity) (hum.mono_measure (Measure.restrict_mono (prod_mono hsub Subset.rfl)
      le_rfl)) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hen,
        ae_restrict_of_ae_restrict_of_subset hsub hslice, ae_restrict_mem measurableSet_Ioc]
        with t h3 h4 h5
      refine ⟨hφ.memLp_exp_mul h4, h3.trans ?_⟩
      rw [hNe, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      linarith [h5.2])
  have h3 := hbd T₀ T₁ ⊤ A 0 u Du 0 hu hA z R hR0 (by linarith) (by linarith) (subset_univ _)
    (by simp)
  have h4 : cylinder z (R / 2) ∈ 𝓝 z₀ := by
    refine prod_mem_nhds (Ioc_mem_nhds ?_ (by linarith)) (ball_mem_nhds _ (by positivity))
    rw [div_pow, hR2]
    linarith
  refine ⟨cylinder z (R / 2) ∩ {y | ¬(y ∈ Ioo T₀ T₁ ×ˢ univ →
    |u y| ≤ C₂ * Real.exp 1 * (√β)⁻¹ * 2 ^ ((d : ℝ) / 4) * (y.1 - T₀) ^ (-((d : ℝ) / 4)) *
      Real.exp ((2 * K₀ + 1) * α ^ 2 * (y.1 - T₀)) * N * Real.exp (-φ y.2))},
    inter_mem (mem_nhdsWithin_of_mem_nhds h4) self_mem_nhdsWithin, ?_⟩
  rw [ae_restrict_iff' (measurableSet_cylinder _ _), ae_iff] at h3
  refine measure_mono_null (fun y hy ↦ ?_) h3
  change ¬_
  intro h5
  refine hy.2 fun hyT ↦ (h5 hy.1).trans ?_
  have h6 : y.1 ≤ z.1 := hy.1.1.2
  have h7 : 0 < y.1 - T₀ := sub_pos.2 hyT.1.1
  have h8 : a ≤ y.1 - T₀ := by
    have := hy.1.1.1
    rw [div_pow, hR2] at this
    linarith
  have h9 : α * R - φ z.2 ≤ 1 + α ^ 2 * (y.1 - T₀) - φ y.2 := by
    have k1 := (abs_le.1 (hφ.abs_sub_le y.2 z.2)).2
    have k2 : α * ‖y.2 - z.2‖ ≤ α * (R / 2) :=
      mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy.1.2).le hα
    have k3 : α ^ 2 * R ^ 2 ≤ α ^ 2 * (y.1 - T₀) := by
      rw [hR2]
      gcongr
    nlinarith [sq_nonneg (α * R - 1)]
  calc _ ≤ C₂ * (Real.exp (α * R - φ z.2) *
        (Real.exp (K₀ * α ^ 2 * (2 * a)) * N / √β * √(R ^ (d : ℕ))⁻¹)) := by gcongr
    _ ≤ C₂ * (Real.exp (1 + α ^ 2 * (y.1 - T₀) - φ y.2) *
        (Real.exp (K₀ * α ^ 2 * (2 * (y.1 - T₀))) * N / √β *
          ((y.1 - T₀) / 2) ^ (-((d : ℝ) / 4)))) := by
        rw [hRd]
        gcongr ?_ * (?_ * (?_ * ?_))
        · gcongr
        · gcongr
        · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (neg_nonpos.2 (by positivity))
    _ = _ := by
        rw [Real.div_rpow h7.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
          show (2 * K₀ + 1) * α ^ 2 * (y.1 - T₀) =
            K₀ * α ^ 2 * (2 * (y.1 - T₀)) + α ^ 2 * (y.1 - T₀) by ring,
          show 1 + α ^ 2 * (y.1 - T₀) - φ y.2 = 1 + α ^ 2 * (y.1 - T₀) + -φ y.2 by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring

/-- **From the weighted `L¹` norm to the weighted `L²` norm**: `‖e^φ u(T₁)‖₂ ≤
C (T₁ − T₀)^{−d/4} exp(K α² (T₁ − T₀)) ∫ e^φ |u(T₀)|`. -/
theorem exists_eLpNorm_exp_mul_le_integral (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ), T₀ < T₁ →
      IsSolutionPath T₀ T₁ A u Du uc →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 → IsBoundedWeight α φ →
      Integrable (uc T₀) volume →
      (eLpNorm (fun x ↦ Real.exp (φ x) * uc T₁ x) 2 volume).toReal ≤
        C * (T₁ - T₀) ^ (-((d : ℝ) / 4)) * Real.exp (K * α ^ 2 * (T₁ - T₀)) *
          ∫ x, Real.exp (φ x) * |uc T₀ x| := by
  obtain ⟨C, K, hC, hK, hb⟩ := exists_ae_abs_le_exp_mul_eLpNorm d hlam Lam
  refine ⟨C, K, hC, hK, fun T₀ T₁ A u Du uc φ α hT hu hA hφ hi ↦ ?_⟩
  obtain ⟨N, hN⟩ := hφ.exists_bound
  have hw := hφ.memLp_exp_mul (Lp.memLp (uc T₁))
  have hg := hφ.memLp_exp_mul hw
  obtain ⟨u₂, v, Du₂, Dv, uc₂, vc, h1, h2, h3, h4, h5⟩ :=
    exists_isSolutionPath_adjoint hT hA (uc T₀) (hg.toLp _)
  have h6 : uc₂ T₁ = uc T₁ := h1.eqOn hu hT hA h3 (right_mem_Icc.2 hT.le)
  set W := (eLpNorm (fun x ↦ Real.exp (φ x) * uc T₁ x) 2 volume).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have eN : eLpNorm (fun x ↦ Real.exp (-φ x) * (hg.toLp _ : EuclideanSpace ℝ (Fin d) → ℝ) x) 2
      volume = eLpNorm (fun x ↦ Real.exp (φ x) * uc T₁ x) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  -- the pointwise bound of the dual solution at the final time
  have h7 := hb T₀ T₁ _ v Dv _ _ α h2.isWeakSolution hA.reversedAdjoint (Lp.memLp (vc T₀))
    (h2.hasInitialValue (left_mem_Ico.2 hT)) hφ.neg
  rw [h4, eN, ← hW, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h7
  have h8 : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), ∀ᵐ x, |v (s, x)| ≤
      (C * (s - T₀) ^ (-((d : ℝ) / 4)) * Real.exp (K * α ^ 2 * (s - T₀)) * W) *
        Real.exp (φ x) := by
    simpa only [neg_neg] using Measure.ae_ae_of_ae_prod h7
  have hT' : 0 < T₁ - T₀ := sub_pos.2 hT
  have h9 := h2.ae_abs_le (right_mem_Ioc.2 hT) (m := fun s ↦
    C * (s - T₀) ^ (-((d : ℝ) / 4)) * Real.exp (K * α ^ 2 * (s - T₀)) * W) (by
      have : ContinuousAt (fun s : ℝ ↦ (s - T₀) ^ (-((d : ℝ) / 4))) T₁ :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl hT'.ne')
      fun_prop) h8
  set m := C * (T₁ - T₀) ^ (-((d : ℝ) / 4)) * Real.exp (K * α ^ 2 * (T₁ - T₀)) with hm
  have hm0 : 0 ≤ m := by positivity
  -- the two sides of the duality identity
  have e1 : ⟪uc₂ T₁, hg.toLp _⟫_ℝ = W ^ 2 := by
    rw [h6, L2.inner_def, hW, ← ENNReal.toReal_pow, eLpNorm_two_sq hw.aestronglyMeasurable,
      ← integral_toReal (hw.aestronglyMeasurable.eNorm.pow_const 2)
        (.of_forall fun x ↦ ENNReal.pow_lt_top eNorm_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hφi : Integrable (fun x ↦ Real.exp (φ x) * |uc T₀ x|) volume :=
    Integrable.bdd_mul (c := Real.exp N) hi.abs
      (Real.continuous_exp.comp hφ.contDiff.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.2 (abs_le.1 (hN x)).2)
  have e2 : ⟪uc T₀, vc T₁⟫_ℝ ≤ m * W * ∫ x, Real.exp (φ x) * |uc T₀ x| := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner _ _) (hφi.const_mul _) ?_
    filter_upwards [h9] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    calc vc T₁ x * uc T₀ x ≤ |vc T₁ x| * |uc T₀ x| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ m * W * Real.exp (φ x) * |uc T₀ x| := by gcongr
      _ = _ := by ring
  rw [← h5, e1] at e2
  rcases hW0.eq_or_lt with h10 | h10
  · rw [← h10]
    exact mul_nonneg hm0 (integral_nonneg fun x ↦ by positivity)
  · refine le_of_mul_le_mul_right ?_ h10
    linarith

/-- **From the weighted `L¹` norm to pointwise bounds**: `e^{φ(x)} |u(t, x)| ≤
C (t − T₀)^{−d/2} exp(K α² (t − T₀)) ∫ e^φ |u(T₀)|` for almost all `(t, x)`. -/
theorem exists_ae_abs_le_exp_mul_integral (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ),
      IsSolutionPath T₀ T₁ A u Du uc →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam 0 A 0 → IsBoundedWeight α φ →
      Integrable (uc T₀) volume →
      ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
        |u z| ≤ C * (z.1 - T₀) ^ (-((d : ℝ) / 2)) * Real.exp (K * α ^ 2 * (z.1 - T₀)) *
          (∫ x, Real.exp (φ x) * |uc T₀ x|) * Real.exp (-φ z.2) := by
  obtain ⟨C₁, K₁, hC₁, hK₁, hb₁⟩ := exists_ae_abs_le_exp_mul_eLpNorm d hlam Lam
  obtain ⟨C₂, K₂, hC₂, hK₂, hb₂⟩ := exists_eLpNorm_exp_mul_le_integral d hlam Lam
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.pos
  refine ⟨C₁ * C₂ * 3 ^ ((d : ℝ) / 2), K₁ + K₂, by positivity, by positivity,
    fun T₀ T₁ A u Du uc φ α hu hA hφ hi ↦ ?_⟩
  set I := ∫ x, Real.exp (φ x) * |uc T₀ x|
  have hI : 0 ≤ I := integral_nonneg fun x ↦ by positivity
  -- the composition at the rational intermediate times
  have key : ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ q : ℚ, T₀ < q → (q : ℝ) < z.1 →
        |u z| ≤ C₁ * (z.1 - q) ^ (-((d : ℝ) / 4)) * Real.exp (K₁ * α ^ 2 * (z.1 - q)) *
          (C₂ * (q - T₀) ^ (-((d : ℝ) / 4)) * Real.exp (K₂ * α ^ 2 * (q - T₀)) * I) *
            Real.exp (-φ z.2) := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : T₀ < q ∧ (q : ℝ) < T₁
    · have h1 := hb₂ T₀ q A u Du uc φ α hq.1 (hu.mono le_rfl hq.2.le)
        (hA.mono (timeCylinder_mono le_rfl hq.2.le le_rfl)) hφ hi
      have h2 := hu.mono hq.1.le le_rfl
      have h3 := hb₁ q T₁ A u Du _ φ α h2.isWeakSolution
        (hA.mono (timeCylinder_mono hq.1.le le_rfl le_rfl)) (Lp.memLp (uc q))
        (h2.hasInitialValue (left_mem_Ico.2 hq.2)) hφ
      rw [ae_restrict_iff' (measurableSet_Ioo.prod .univ)] at h3 ⊢
      filter_upwards [h3] with z hz hzT _ hqz
      refine (hz ⟨⟨hqz, hzT.1.2⟩, mem_univ _⟩).trans ?_
      have h4 : 0 < z.1 - q := sub_pos.2 hqz
      gcongr
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod .univ)] with z hz h1 h2
      exact absurd ⟨h1, h2.trans hz.1.2⟩ hq
  filter_upwards [key, ae_restrict_mem (measurableSet_Ioo.prod .univ)] with z hz hzT
  have hτ : 0 < z.1 - T₀ := sub_pos.2 hzT.1.1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show T₀ + (z.1 - T₀) / 3 < T₀ + 2 * (z.1 - T₀) / 3 by linarith)
  have h1 : (z.1 - T₀) / 3 ≤ z.1 - q := by linarith
  have h2 : (z.1 - T₀) / 3 ≤ q - T₀ := by linarith
  have hpow {s : ℝ} (hs : (z.1 - T₀) / 3 ≤ s) :
      s ^ (-((d : ℝ) / 4)) ≤ ((z.1 - T₀) / 3) ^ (-((d : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hs (neg_nonpos.2 (by positivity))
  have h3 : 0 < z.1 - q := by linarith
  have h4 : 0 < (q : ℝ) - T₀ := by linarith
  refine (hz q (by linarith) (by linarith)).trans ?_
  calc _ ≤ C₁ * ((z.1 - T₀) / 3) ^ (-((d : ℝ) / 4)) * Real.exp (K₁ * α ^ 2 * (z.1 - T₀)) *
        (C₂ * ((z.1 - T₀) / 3) ^ (-((d : ℝ) / 4)) * Real.exp (K₂ * α ^ 2 * (z.1 - T₀)) * I) *
          Real.exp (-φ z.2) := by
        have k1 := hpow h1
        have k2 := hpow h2
        gcongr <;> linarith
    _ = _ := by
        have e : ((z.1 - T₀) / 3) ^ (-((d : ℝ) / 4)) * ((z.1 - T₀) / 3) ^ (-((d : ℝ) / 4)) =
            (z.1 - T₀) ^ (-((d : ℝ) / 2)) * 3 ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_add (by positivity),
            show -((d : ℝ) / 4) + -((d : ℝ) / 4) = -((d : ℝ) / 2) by ring,
            Real.div_rpow hτ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            div_inv_eq_mul]
        rw [show (K₁ + K₂) * α ^ 2 * (z.1 - T₀) =
          K₁ * α ^ 2 * (z.1 - T₀) + K₂ * α ^ 2 * (z.1 - T₀) by ring, Real.exp_add]
        linear_combination C₁ * C₂ * Real.exp (K₁ * α ^ 2 * (z.1 - T₀)) *
          Real.exp (K₂ * α ^ 2 * (z.1 - T₀)) * I * Real.exp (-φ z.2) * e

end EllipticRegularity.Parabolic
