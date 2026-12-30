import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.FundamentalSolution.Gaussian

/-!
# Conservation of mass

The integral over `ℝᵈ` of a solution of `∂ₜu − ∇·(A ∇u) = 0` with integrable initial value of
bounded support does not depend on time.

## Main results

* `IsWeakSolution.exists_forall_cutoff_eq`: the equation tested with a cutoff function in space.
* `IsWeakSolution.exists_forall_weighted_gradient_le`: the weighted energy estimate for the
  gradient.
* `IsSolutionPath.integral_eq`: **conservation of mass**.

## Implementation notes

The equation is tested with cutoff functions of radius `R`. The error is the integral of
`|∇u| / R` over the region where `|x|` is between `R / 2` and `R`. The energy estimate with
exponential weights bounds it by a multiple of `exp(−R / 4) (1 + R^d)`.

## References

* D. G. Aronson, *Non-negative solutions of linear parabolic equations*, Annali della Scuola Normale
  Superiore di Pisa 22 (1968), 607–694.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {T₀ T₁ lam Lam B α : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {f φ ζ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The equation tested with a cutoff function in space, on a bounded set, with a drift. -/
private theorem IsWeakSubsolution.exists_forall_cutoff_drift_le
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsFiniteMeasure (volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))))]
    (h : IsWeakSubsolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hR : tsupport ζ ⊆ Ω) (hζ0 : ∀ x, 0 ≤ ζ x) :
    IntegrableOn (fun z ↦ (ζ z.2 • (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
      (1 : ℝ) • fderiv ℝ ζ z.2) (A z (gradOf (Du z))) + Du z (b z) * (ζ z.2 * 1))
      (timeCylinder T₀ T₁ Ω) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x in Ω, ζ x * u (t₂, x)) +
        ∫ z in Ioc t₁ t₂ ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((ζ z.2 • (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
            (1 : ℝ) • fderiv ℝ ζ z.2) (A z (gradOf (Du z))) + Du z (b z) * (ζ z.2 * 1)) ≤
          ∫ x in Ω, ζ x * u (t₁, x) := by
  have hw : MemL2H1 T₀ T₁ Ω (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) :=
    ⟨memLp_const 1, memLp_const 0, .of_forall fun t ↦ hasWeakFDeriv_const 1⟩
  exact exists_forall_slice_le (H := fun y ↦ y) (P := fun z ↦ Du z (b z))
    (R := fun z ↦ A z (gradOf (Du z))) h.1.memLp (h.1.memLp_drift hA) (h.1.memLp_flux hA)
    h.integral_tested_le hw (fun _ ↦ zero_le_one) (fun z y ↦ by simp)
    (h.1.memLp.integrable one_le_two) hζ hζc hR hζ0

/-- The equation tested with a cutoff function in space, on a ball. -/
private theorem IsWeakSubsolution.exists_forall_cutoff_ball_le {R : ℝ}
    (h : IsWeakSubsolution T₀ T₁ (openBall 0 R) A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ (openBall 0 R)) lam Lam B A 0) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hR : tsupport ζ ⊆ ball 0 R) (hζ0 : ∀ x, 0 ≤ ζ x) :
    IntegrableOn (fun z ↦ fderiv ℝ ζ z.2 (A z (gradOf (Du z)))) (Ioo T₀ T₁ ×ˢ ball 0 R) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x in ball 0 R, ζ x * u (t₂, x)) +
        ∫ z in Ioc t₁ t₂ ×ˢ ball 0 R, fderiv ℝ ζ z.2 (A z (gradOf (Du z))) ≤
          ∫ x in ball 0 R, ζ x * u (t₁, x) := by
  have : IsFiniteMeasure (volume.restrict ((timeCylinder T₀ T₁ (openBall 0 R) :
      Opens (ℝ × EuclideanSpace ℝ (Fin d))) : Set (ℝ × EuclideanSpace ℝ (Fin d)))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (volume_cylinder_ne_top T₀ T₁ 0 R).lt_top
  have key := h.exists_forall_cutoff_drift_le hA hζ hζc hR hζ0
  simp only [Pi.zero_apply, smul_zero, one_smul, zero_add, map_zero, zero_mul, add_zero] at key
  exact key

/-- The equation tested with a cutoff function in space, for subsolutions. -/
private theorem IsWeakSubsolution.exists_forall_cutoff_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζ0 : ∀ x, 0 ≤ ζ x) :
    IntegrableOn (fun z ↦ fderiv ℝ ζ z.2 (A z (gradOf (Du z)))) (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, ζ x * u (t₂, x)) +
        ∫ z in Ioc t₁ t₂ ×ˢ univ, fderiv ℝ ζ z.2 (A z (gradOf (Du z))) ≤
          ∫ x, ζ x * u (t₁, x) := by
  obtain ⟨R, -, hR⟩ := hζc.isCompact.isBounded.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin d))
  have hz1 {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ ball 0 R) : ζ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hR hx')
  have hz2 {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ ball 0 R) : fderiv ℝ ζ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hR (tsupport_fderiv_subset ℝ hx'))
  have h' : IsWeakSubsolution T₀ T₁ (openBall 0 R) A 0 0 0 u Du := h.mono le_rfl le_rfl le_top
  obtain ⟨hK, S, hS, hST, hle⟩ := h'.exists_forall_cutoff_ball_le
    (hA.mono (timeCylinder_mono le_rfl le_rfl le_top)) hζ hζc hR hζ0
  refine ⟨IntegrableOn.of_forall_sdiff_eq_zero hK (measurableSet_Ioo.prod .univ) fun z hz ↦ ?_,
    S, hS, hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  · rw [hz2 fun h3 ↦ hz.2 ⟨hz.1.1, h3⟩, zero_apply]
  have h3 := hle t₁ h1 t₂ h2 h12
  have e1 (t : ℝ) : ∫ x in ball 0 R, ζ x * u (t, x) = ∫ x, ζ x * u (t, x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hz1 hx, zero_mul]
  have e2 : ∫ z in Ioc t₁ t₂ ×ˢ ball 0 R, fderiv ℝ ζ z.2 (A z (gradOf (Du z))) =
      ∫ z in Ioc t₁ t₂ ×ˢ univ, fderiv ℝ ζ z.2 (A z (gradOf (Du z))) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.prod .univ)
      (prod_mono Subset.rfl (subset_univ _)) fun z hz ↦ ?_).symm
    rw [hz2 fun h3 ↦ hz.2 ⟨hz.1.1, h3⟩, zero_apply]
  rwa [e1, e1, e2] at h3

/-- **The equation tested with a cutoff function in space**: `∫ ζ u(t₂) + ∫_{t₁}^{t₂} ∫ ⟪A ∇u, ∇ζ⟫ =
∫ ζ u(t₁)` for almost all times. -/
theorem IsWeakSolution.exists_forall_cutoff_eq (h : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζ0 : ∀ x, 0 ≤ ζ x) :
    IntegrableOn (fun z ↦ fderiv ℝ ζ z.2 (A z (gradOf (Du z)))) (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, ζ x * u (t₂, x)) +
        ∫ z in Ioc t₁ t₂ ×ˢ univ, fderiv ℝ ζ z.2 (A z (gradOf (Du z))) =
          ∫ x, ζ x * u (t₁, x) := by
  have h' : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) := by
    simpa using h.neg.isWeakSubsolution
  obtain ⟨hK, S, hS, hST, hle⟩ := h.isWeakSubsolution.exists_forall_cutoff_le hA hζ hζc hζ0
  obtain ⟨-, S', hS', -, hle'⟩ := h'.exists_forall_cutoff_le hA hζ hζc hζ0
  refine ⟨hK, S ∩ S', hS.and hS', inter_subset_left.trans hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have h3 := hle t₁ h1.1 t₂ h2.1 h12
  have h4 := hle' t₁ h1.2 t₂ h2.2 h12
  have e (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : gradOf (-ℓ) = -gradOf ℓ := by simp [gradOf]
  simp only [Pi.neg_apply, e, map_neg, mul_neg, integral_neg] at h4
  linarith

/-- The weighted energy estimate for the gradient of the positive part. -/
private theorem IsWeakSubsolution.exists_forall_weighted_gradient_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) (hφ : IsBoundedWeight α φ) :
    IntegrableOn (fun z ↦ Real.exp (2 * φ z.2) * ‖{z | 0 < u z}.indicator Du z‖ ^ 2)
      (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → lam * ∫ z in Ioc t₁ t₂ ×ˢ univ,
          Real.exp (2 * φ z.2) * ‖{z | 0 < u z}.indicator Du z‖ ^ 2 ≤
        (1 + 4 * (Lam ^ 2 / lam) * α ^ 2 * (T₁ - T₀)) *
          (Real.exp (2 * (Lam ^ 2 / lam) * α ^ 2 * (T₁ - T₀)) *
            (eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume).toReal) ^ 2 := by
  have hlam := hA.lam_pos
  obtain ⟨hyi, hD, S, hS, hST, hle⟩ := h.exists_forall_weighted_energy_le hA hφ
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  set y : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (2 * φ x) * max (u (t, x)) 0 ^ 2 with hy
  have hy0 (t : ℝ) : 0 ≤ y t := integral_nonneg fun x ↦ by positivity
  set N := (eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume).toReal
  have hNe : eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (hφ.memLp_exp_mul hf).eLpNorm_ne_top).symm
  set G := Real.exp (2 * (Lam ^ 2 / lam) * α ^ 2 * (T₁ - T₀))
  have hyle : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), y t ≤ (G * N) ^ 2 := by
    filter_upwards [h.ae_eLpNorm_exp_mul_posPart_le hA hf hi hφ, hslice,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← eLpNorm_exp_mul_posPart_sq hφ h2,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (Real.exp_nonneg _), ← hNe]
    refine pow_le_pow_left (h1.trans (mul_le_mul' ?_ ?_)) 2
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      gcongr
      exact h3.2.le
    · refine eLpNorm_mono (hφ.memLp_exp_mul hf.pos_part).aestronglyMeasurable fun x ↦ ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨hD, S ∩ {t | y t ≤ (G * N) ^ 2}, hS.and hyle, inter_subset_left.trans hST,
    fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have h3 := hle t₁ h1.1 t₂ h2.1 h12
  have hsub : Ioc t₁ t₂ ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨(hST h1.1).1.trans ht.1, ht.2.trans_lt (hST h2.1).2⟩
  have h4 : ∫ t in Ioc t₁ t₂, y t ≤ (T₁ - T₀) * (G * N) ^ 2 := by
    calc ∫ t in Ioc t₁ t₂, y t ≤ ∫ _ in Ioc t₁ t₂, (G * N) ^ 2 :=
          setIntegral_mono_ae_restrict (hyi.mono_set hsub)
            (integrableOn_const measure_Ioc_lt_top.ne)
            (ae_restrict_of_ae_restrict_of_subset hsub hyle)
      _ = (t₂ - t₁) * (G * N) ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le h12, smul_eq_mul]
      _ ≤ _ := by
          gcongr
          · exact (hST h2.1).2.le
          · exact (hST h1.1).1.le
  have h5 : 4 * (Lam ^ 2 / lam) * α ^ 2 * ∫ t in Ioc t₁ t₂, y t ≤
      4 * (Lam ^ 2 / lam) * α ^ 2 * ((T₁ - T₀) * (G * N) ^ 2) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : y t₁ ≤ (G * N) ^ 2 := h1.2
  linarith [hy0 t₂]

/-- **The weighted energy estimate for the gradient**: the integral of `e^{2φ} |∇u|²` is bounded by
a multiple of `‖e^φ f‖₂²`, where `f` is the initial value. -/
theorem IsWeakSolution.exists_forall_weighted_gradient_le (h : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) (hφ : IsBoundedWeight α φ) :
    IntegrableOn (fun z ↦ Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ →
        lam * ∫ z in Ioc t₁ t₂ ×ˢ univ, Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2 ≤
        2 * ((1 + 4 * (Lam ^ 2 / lam) * α ^ 2 * (T₁ - T₀)) *
          (Real.exp (2 * (Lam ^ 2 / lam) * α ^ 2 * (T₁ - T₀)) *
            (eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume).toReal) ^ 2) := by
  have h' : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) := by
    simpa using h.neg.isWeakSubsolution
  obtain ⟨hD, S, hS, hST, hle⟩ := h.isWeakSubsolution.exists_forall_weighted_gradient_le hA hf hi hφ
  obtain ⟨hD', S', hS', -, hle'⟩ := h'.exists_forall_weighted_gradient_le hA hf.neg hi.neg hφ
  have eN : eLpNorm (fun x ↦ Real.exp (φ x) * (-f) x) 2 volume =
      eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume := by
    rw [← eLpNorm_neg]
    congr 1
    ext x
    simp
  rw [eN] at hle'
  -- the gradient vanishes almost everywhere where `u = 0`
  have hum := h.1.memLp.aestronglyMeasurable
  have hDum := h.1.memLp_deriv.aestronglyMeasurable
  have hzero : ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
      u z = 0 → Du z = 0 := by
    rw [restrict_timeCylinder] at hum hDum
    have h0 := nullMeasurableSet_eq_fun hum.aemeasurable (g := fun _ ↦ (0 : ℝ)) aemeasurable_const
    have h0' := nullMeasurableSet_eq_fun hDum.norm.aemeasurable (g := fun _ ↦ (0 : ℝ))
      aemeasurable_const
    have h1 := h0.compl.union h0'
    have e : {z | u z = 0}ᶜ ∪ {z | ‖Du z‖ = 0} = {z | u z = 0 → Du z = 0} := by
      ext z
      simp [imp_iff_not_or]
    rw [e] at h1
    have h2 := ae_prod_of_ae_ae h1 (h.1.hasWeakFDeriv.mono fun t ht ↦ ht.ae_eq_zero_of_eq 0)
    rw [← restrict_timeCylinder] at h2
    exact h2
  have hsum : ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))),
      Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2 =
        Real.exp (2 * φ z.2) * ‖{z | 0 < u z}.indicator Du z‖ ^ 2 +
          Real.exp (2 * φ z.2) * ‖{z | 0 < (-u) z}.indicator (-Du) z‖ ^ 2 := by
    filter_upwards [hzero] with z hz
    rcases lt_trichotomy (u z) 0 with h1 | h1 | h1
    · rw [indicator_of_notMem (show z ∉ {z | 0 < u z} from h1.not_gt),
        indicator_of_mem (show z ∈ {z | 0 < (-u) z} from neg_pos.2 h1)]
      simp
    · rw [hz h1, indicator_of_notMem (show z ∉ {z | 0 < u z} from h1.not_gt),
        indicator_of_notMem (show z ∉ {z | 0 < (-u) z} from (neg_eq_zero.2 h1).not_gt)]
      simp
    · rw [indicator_of_mem (show z ∈ {z | 0 < u z} from h1),
        indicator_of_notMem (show z ∉ {z | 0 < (-u) z} from (neg_neg_of_pos h1).not_gt)]
      simp
  refine ⟨(hD.add hD').congr (hsum.mono fun z hz ↦ hz.symm), S ∩ S', hS.and hS',
    inter_subset_left.trans hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST h1.1).1.trans ht.1, ht.2.trans_lt (hST h2.1).2⟩) Subset.rfl
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hsum),
    integral_add (hD.mono_set hsub) (hD'.mono_set hsub), mul_add]
  linarith [hle t₁ h1.1 t₂ h2.1 h12, hle' t₁ h1.2 t₂ h2.2 h12]

/-- The error of the cutoff function of radius `R`. -/
private theorem exists_abs_integral_cutoff_sub_le {uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace
    ℝ (Fin d)))} (h : IsSolutionPath T₀ T₁ A u Du uc) (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) {ρ : ℝ}
    (hsupp : ∀ᵐ x, ρ ≤ ‖x‖ → uc T₀ x = 0) :
    ∃ K : ℝ, ∀ R : ℝ, 0 < R → ∀ ζ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ ball 0 R → (∀ x ∈ ball 0 (R / 2), ζ x = 1) →
      (∀ x, 0 ≤ ζ x) → ∀ N, (∀ x, ‖fderiv ℝ ζ x‖ ≤ N) →
      ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧
        ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → |(∫ x, ζ x * u (t₂, x)) - ∫ x, ζ x * u (t₁, x)| ≤
          N * Real.exp (-(R / 4)) * (K * (R ^ (d : ℕ) + 1)) := by
  have hlam := hA.lam_pos
  have hT' : 0 ≤ T₁ - T₀ := (sub_pos.2 hT).le
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβ
  set n₀ := Real.exp ρ * ‖uc T₀‖ with hn₀
  set Q := 2 * ((1 + 4 * (Lam ^ 2 / lam) * 1 ^ 2 * (T₁ - T₀)) *
    (Real.exp (2 * (Lam ^ 2 / lam) * 1 ^ 2 * (T₁ - T₀)) * n₀) ^ 2) with hQ
  refine ⟨|Lam| * ((T₁ - T₀) * β + Q / lam), fun R hR ζ hζ hζc hζR hζ1 hζ0 N hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  -- the weight
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    1 * (R / 2 - (R / 2) ^ 3 / ((R / 2) ^ 2 + ‖y - 0‖ ^ 2)) with hφd
  have hφ : IsBoundedWeight 1 φ := isBoundedWeight_radial zero_le_one (half_pos hR) 0
  have hφ0 : φ 0 = 0 := by
    simp only [hφd, sub_self, norm_zero]
    field_simp
    ring
  have hφle (x) : φ x ≤ ‖x‖ := by
    have := (abs_le.1 (hφ.abs_sub_le x 0)).2
    rwa [hφ0, sub_zero, sub_zero, one_mul] at this
  have hφge (x : EuclideanSpace ℝ (Fin d)) (hx : R / 2 ≤ ‖x‖) : R / 4 ≤ φ x := by
    have h7 : (R / 2) ^ 3 / ((R / 2) ^ 2 + ‖x - 0‖ ^ 2) ≤ R / 4 := by
      rw [sub_zero, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hR.le (sub_nonneg.2 (pow_le_pow_left₀ (half_pos hR).le hx 2))]
    simp only [hφd]
    linarith
  have hf := Lp.memLp (uc T₀)
  have hNφ : (eLpNorm (fun x ↦ Real.exp (φ x) * uc T₀ x) 2 volume).toReal ≤ n₀ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [hn₀, ENNReal.ofReal_mul (Real.exp_nonneg _), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hφ.memLp_exp_mul hf).aestronglyMeasurable ?_ 2
    filter_upwards [hsupp] with x hx
    rcases le_total ρ ‖x‖ with h1 | h1
    · simp [hx h1]
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      gcongr
      exact (hφle x).trans h1
  obtain ⟨-, S₁, hS₁, hST, h1⟩ := h.isWeakSolution.exists_forall_cutoff_eq hA hζ hζc hζ0
  obtain ⟨hDi, S₂, hS₂, -, h2⟩ := h.isWeakSolution.exists_forall_weighted_gradient_le hA hf
    (h.hasInitialValue (left_mem_Ico.2 hT)) hφ
  refine ⟨S₁ ∩ S₂, hS₁.and hS₂, fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_⟩
  have h3 := h1 t₁ ht₁.1 t₂ ht₂.1 h12
  have h4 := h2 t₁ ht₁.2 t₂ ht₂.2 h12
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST ht₁.1).1.trans ht.1, ht.2.trans_lt (hST ht₂.1).2⟩) Subset.rfl
  have h5 : ∫ z in Ioc t₁ t₂ ×ˢ univ, Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2 ≤ Q / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    refine h4.trans ?_
    rw [hQ]
    gcongr
  -- the pointwise bound of the error
  set P : Set (ℝ × EuclideanSpace ℝ (Fin d)) := univ ×ˢ ball 0 R with hP
  have hPm : MeasurableSet P := MeasurableSet.univ.prod measurableSet_ball
  have hvol : (volume.restrict (Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))) P =
      ENNReal.ofReal ((t₂ - t₁) * (R ^ (d : ℕ) * β)) := by
    rw [Measure.restrict_apply hPm, hP, prod_inter_prod, univ_inter, inter_univ,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      Measure.addHaar_ball volume _ hR.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (sub_nonneg.2 h12), ENNReal.ofReal_mul (by positivity), hβ,
      ofReal_measureReal measure_ball_lt_top.ne]
  have hPi : Integrable (P.indicator fun _ ↦ (1 : ℝ))
      (volume.restrict (Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))) :=
    (integrable_indicator_iff hPm).2 (integrableOn_const (by
      rw [hvol]
      exact ENNReal.ofReal_ne_top))
  have h6 : ‖∫ z in Ioc t₁ t₂ ×ˢ univ, fderiv ℝ ζ z.2 (A z (gradOf (Du z)))‖ ≤
      ∫ z in Ioc t₁ t₂ ×ˢ univ, N * |Lam| * Real.exp (-(R / 4)) *
        (P.indicator (fun _ ↦ (1 : ℝ)) z + Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2) := by
    refine norm_integral_le_of_norm_le ((hPi.add (hDi.mono_set hsub)).const_mul _) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hA.upper] with z hz
    have hpos : 0 ≤ P.indicator (fun _ ↦ (1 : ℝ)) z :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) z
    have hrhs : 0 ≤ N * |Lam| * Real.exp (-(R / 4)) *
        (P.indicator (fun _ ↦ (1 : ℝ)) z + Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2) := by positivity
    by_cases hz1 : z.2 ∈ ball 0 (R / 2)
    · have e : ζ =ᶠ[𝓝 z.2] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hz1] with y hy using hζ1 y hy
      rw [e.fderiv_eq, fderiv_const_apply, zero_apply, norm_zero]
      exact hrhs
    by_cases hz2 : z.2 ∈ ball 0 R
    · have hz3 : R / 2 ≤ ‖z.2‖ := by simpa using hz1
      have hz4 : z ∈ P := ⟨mem_univ _, hz2⟩
      have k1 : ‖A z (gradOf (Du z))‖ ≤ |Lam| * ‖Du z‖ := by
        simpa only [norm_gradOf] using
          ContinuousLinearMap.le_of_opNorm_le _ (hz.trans (le_abs_self _)) (gradOf (Du z))
      have k2 : ‖Du z‖ ≤ Real.exp (-(R / 4)) * (1 + Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2) := by
        have k3 : Real.exp (-φ z.2) ≤ Real.exp (-(R / 4)) :=
          Real.exp_le_exp.2 (neg_le_neg (hφge _ hz3))
        have k4 : ‖Du z‖ = Real.exp (-φ z.2) * (Real.exp (φ z.2) * ‖Du z‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        have k5 : Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2 = (Real.exp (φ z.2) * ‖Du z‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          norm_num
        rw [k5]
        set c := Real.exp (φ z.2) * ‖Du z‖
        have k6 : c ≤ 1 + c ^ 2 := by nlinarith [sq_nonneg (c - 1)]
        calc ‖Du z‖ = Real.exp (-φ z.2) * c := k4
          _ ≤ Real.exp (-(R / 4)) * (1 + c ^ 2) := by gcongr
      rw [indicator_of_mem hz4]
      calc ‖fderiv ℝ ζ z.2 (A z (gradOf (Du z)))‖ ≤ N * ‖A z (gradOf (Du z))‖ :=
            ContinuousLinearMap.le_of_opNorm_le _ (hN _) _
        _ ≤ N * (|Lam| * (Real.exp (-(R / 4)) *
            (1 + Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (k1.trans ?_) hN0
            exact mul_le_mul_of_nonneg_left k2 (abs_nonneg _)
        _ = _ := by ring
    · have e : fderiv ℝ ζ z.2 = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦
        hz2 (hζR (tsupport_fderiv_subset ℝ hx'))
      rw [e, zero_apply, norm_zero]
      exact hrhs
  have h7 : (∫ x, ζ x * u (t₂, x)) - ∫ x, ζ x * u (t₁, x) =
      -∫ z in Ioc t₁ t₂ ×ˢ univ, fderiv ℝ ζ z.2 (A z (gradOf (Du z))) := by linarith
  rw [h7, abs_neg, ← Real.norm_eq_abs]
  refine h6.trans ?_
  have h11 : ∫ z in Ioc t₁ t₂ ×ˢ univ, P.indicator (fun _ ↦ (1 : ℝ)) z =
      (t₂ - t₁) * (R ^ (d : ℕ) * β) := by
    have := sub_nonneg.2 h12
    refine (integral_indicator_one hPm).trans ?_
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_const_mul, integral_add hPi (hDi.mono_set hsub), h11]
  have h8 : (t₂ - t₁) * (R ^ (d : ℕ) * β) ≤ (T₁ - T₀) * (R ^ (d : ℕ) * β) := by
    gcongr
    · exact (hST ht₂.1).2.le
    · exact (hST ht₁.1).1.le
  have h9 : 0 ≤ Q / lam := by positivity
  have h10 : (t₂ - t₁) * (R ^ (d : ℕ) * β) + (∫ z in Ioc t₁ t₂ ×ˢ univ,
      Real.exp (2 * φ z.2) * ‖Du z‖ ^ 2) ≤
        ((T₁ - T₀) * β + Q / lam) * (R ^ (d : ℕ) + 1) := by
    have k1 : 0 ≤ (T₁ - T₀) * β := by positivity
    have k2 : 0 ≤ Q / lam * R ^ (d : ℕ) := by positivity
    linarith
  calc _ ≤ N * |Lam| * Real.exp (-(R / 4)) *
        (((T₁ - T₀) * β + Q / lam) * (R ^ (d : ℕ) + 1)) := by gcongr
    _ = _ := by ring

/-- The values of the path are integrable if the initial value is. -/
theorem IsSolutionPath.integrable {uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsSolutionPath T₀ T₁ A u Du uc) (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hi : Integrable (uc T₀) volume)
    {t : ℝ} (ht : t ∈ Icc T₀ T₁) : Integrable (uc t) volume := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact hi
  have h' : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) := by
    simpa using h.isWeakSolution.neg.isWeakSubsolution
  have hiv := h.hasInitialValue (left_mem_Ico.2 hT)
  have hf := Lp.memLp (uc T₀)
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.isWeakSolution.1.memLp
  set M := (∫⁻ x, ENNReal.ofReal (uc T₀ x)) + ∫⁻ x, ENNReal.ofReal ((-uc T₀ : EuclideanSpace ℝ
    (Fin d) → ℝ) x)
  have hfin {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
      ∫⁻ x, ENNReal.ofReal (f x) < ⊤ :=
    (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f x)).trans_lt hf.2
  have hM : M < ⊤ := ENNReal.add_lt_top.2 ⟨hfin hi, hfin hi.neg⟩
  have hbd : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁), AEStronglyMeasurable (fun x ↦ u (s, x)) volume ∧
      ∫⁻ x, ‖u (s, x)‖ₑ ≤ M := by
    filter_upwards [h.isWeakSolution.isWeakSubsolution.ae_lintegral_le hA hf hiv,
      h'.ae_lintegral_le hA hf.neg hiv.neg, hslice] with s h1 h2 h3
    refine ⟨h3.aestronglyMeasurable, le_trans (le_of_eq ?_) (add_le_add h1 h2)⟩
    rw [← lintegral_add_left' h3.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.neg_apply, ← ofReal_norm, Real.norm_eq_abs]
    rcases le_total 0 (u (s, x)) with h4 | h4
    · rw [abs_of_nonneg h4, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h4), add_zero]
    · rw [abs_of_nonpos h4, ENNReal.ofReal_of_nonpos h4, zero_add]
  obtain ⟨s, hs, -, hae⟩ := h.exists_seq_tendsto ⟨ht0, ht.2⟩ hbd
  refine ⟨(Lp.memLp (uc t)).aestronglyMeasurable, lt_of_le_of_lt ?_ hM⟩
  calc ∫⁻ x, ‖uc t x‖ₑ = ∫⁻ x, liminf (fun n ↦ ‖u (s n, x)‖ₑ) atTop :=
        lintegral_congr_ae (hae.mono fun x hx ↦ hx.eNorm.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ‖u (s n, x)‖ₑ) atTop :=
        lintegral_liminf_le' fun n ↦ (hs n).2.1.eNorm
    _ ≤ M := liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ (hs n).2.2).frequently

/-- **Conservation of mass**: the integral of the solution does not depend on time, for integrable
initial values that vanish outside a ball. -/
theorem IsSolutionPath.integral_eq {uc : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : IsSolutionPath T₀ T₁ A u Du uc) (hT : T₀ < T₁)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hi : Integrable (uc T₀) volume)
    {ρ : ℝ} (hsupp : ∀ᵐ x, ρ ≤ ‖x‖ → uc T₀ x = 0) {t : ℝ} (ht : t ∈ Icc T₀ T₁) :
    ∫ x, uc t x = ∫ x, uc T₀ x := by
  obtain ⟨K, hK⟩ := exists_abs_integral_cutoff_sub_le h hT hA hsupp
  obtain ⟨C, hC, hcut⟩ := exists_radial_cutoff d
  choose ζ hζ hζc hζR hζ1 hζI hζD _ using fun n : ℕ ↦ hcut 0 ((n : ℝ) + 1) (by positivity)
  set ε : ℕ → ℝ := fun n ↦ C / ((n : ℝ) + 1) * Real.exp (-(((n : ℝ) + 1) / 4)) *
    (K * (((n : ℝ) + 1) ^ (d : ℕ) + 1)) with hε
  -- the estimate at every time
  have key (n : ℕ) : |(∫ x, ζ n x * uc t x) - ∫ x, ζ n x * uc T₀ x| ≤ ε n := by
    obtain ⟨S, hS, hle⟩ := hK ((n : ℝ) + 1) (by positivity) (ζ n) (hζ n) (hζc n) (hζR n) (hζ1 n)
      (fun x ↦ (hζI n x).1) _ (hζD n)
    have hζL : MemLp (ζ n) 2 volume := (hζ n).continuous.memLp_of_hasCompactSupport (hζc n)
    have hcont : ContinuousOn (fun s ↦ ∫ x, ζ n x * uc s x) (Icc T₀ T₁) := by
      have h1 : ContinuousOn (fun s ↦ inner ℝ (hζL.toLp _) (uc s)) (Icc T₀ T₁) :=
        continuousOn_const.inner h.continuousOn
      refine h1.congr fun s _ ↦ ?_
      beta_reduce
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hζL.coeFn_toLp] with x hx
      rw [hx]
      simp [mul_comm]
    have heq : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁),
        ∫ x, ζ n x * u (s, x) = ∫ x, ζ n x * uc s x := by
      filter_upwards [h.ae_eq] with s hs
      exact integral_congr_ae (hs.mono fun x hx ↦ by simp only [hx])
    have h1 : ∀ᵐ s ∂volume.restrict (Ioo T₀ T₁),
        |(∫ x, ζ n x * uc s x) - ∫ x, ζ n x * uc T₀ x| ≤ ε n := by
      filter_upwards [hS, heq, ae_restrict_mem measurableSet_Ioo] with s hs hs' hsT
      have := neBot_nhds_inf_ae hT
      have h2 : Tendsto (fun r ↦ ∫ x, ζ n x * uc r x) (𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁)))
          (𝓝 (∫ x, ζ n x * uc T₀ x)) :=
        (hcont T₀ (left_mem_Icc.2 hT.le)).tendsto.mono_left (inf_le_inf le_rfl
          (le_principal_iff.2 (mem_of_superset (ae_restrict_mem measurableSet_Ioo)
            Ioo_subset_Icc_self)))
      refine le_of_tendsto (tendsto_const_nhds.sub h2).abs ?_
      filter_upwards [eventually_mem_and_le hsT.1 hS, heq.filter_mono inf_le_right] with r hr hr'
      rw [← hs', ← hr']
      exact hle r hr.1 s hs hr.2
    have h3 := TimeDependent.eqOn_Icc_of_ae_eq hT.ne
      ((hcont.sub continuousOn_const).abs.sup continuousOn_const) continuousOn_const
      (h1.mono fun s hs ↦ max_eq_right hs) ht
    exact (le_max_left _ _).trans h3.le
  -- the limit of the cutoff functions
  have hlim {s : ℝ} (hs : s ∈ Icc T₀ T₁) :
      Tendsto (fun n ↦ ∫ x, ζ n x * uc s x) atTop (𝓝 (∫ x, uc s x)) := by
    have hsi := h.integrable hT hA hi hs
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦
      (hζ n).continuous.aestronglyMeasurable.mul hsi.aestronglyMeasurable) hsi.norm
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hζI n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hζI n x).2
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h4 : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [hζ1 n x (mem_ball_zero_iff.2 (by linarith)), one_mul]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 4) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d : ℕ)).comp h1
    have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h1
    have h4 : Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have h5 := h4.mul (((h2.const_mul (4 ^ (d : ℕ))).add h3).const_mul K)
    simp only [mul_zero, add_zero] at h5
    refine h5.congr fun n ↦ ?_
    simp only [hε, Function.comp_apply, div_pow, pow_zero, one_mul]
    field_simp
  have h6 := ((hlim ht).sub (hlim (left_mem_Icc.2 hT.le))).abs
  have h7 := le_of_tendsto_of_tendsto' h6 hε0 key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h7)

end EllipticRegularity.Parabolic
