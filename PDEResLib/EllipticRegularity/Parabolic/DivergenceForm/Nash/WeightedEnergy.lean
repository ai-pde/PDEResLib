import Mathlib.Analysis.ODE.Gronwall
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Comparison

/-!
# Energy estimates with exponential weights

Let `φ` be a bounded smooth function on `ℝᵈ` with `|∇φ| ≤ α`. For solutions of
`∂ₜu − ∇·(A ∇u) = 0` on `(T₀, T₁) × ℝᵈ` the weighted norm `‖e^φ u(t)‖₂` grows at most like
`exp(K α² t)`, where `K` depends only on the ellipticity constants. This is the first step of the
**Davies method** for Gaussian bounds.

## Main definitions

* `IsBoundedWeight α φ`: the function `φ` is smooth and bounded with `|∇φ| ≤ α`.

## Main results

* `IsWeakSubsolution.exists_forall_weighted_energy_le`: the energy inequality with the weight
  `e^{2φ}`.
* `IsWeakSubsolution.exists_forall_weighted_sq_le`: the growth of `∫ e^{2φ} u₊²` between two times.
* `IsWeakSolution.ae_eLpNorm_exp_mul_le`: the bound of `‖e^φ u(t)‖₂` by the initial value.

## References

* E. B. Davies, *Explicit constants for Gaussian upper bounds on heat kernels*, American Journal of
  Mathematics 109 (1987), 319–333.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- Bounded smooth functions with gradient at most `α`. -/
structure IsBoundedWeight (α : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The weight is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The weight is bounded. -/
  exists_bound : ∃ N : ℝ, ∀ x, |φ x| ≤ N
  /-- The gradient is at most `α`. -/
  norm_fderiv_le : ∀ x, ‖fderiv ℝ φ x‖ ≤ α

/-- The negative of a bounded weight. -/
theorem IsBoundedWeight.neg {α : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsBoundedWeight α φ) : IsBoundedWeight α fun x ↦ -φ x := by
  obtain ⟨N, hN⟩ := h.exists_bound
  refine ⟨h.contDiff.neg, ⟨N, fun x ↦ by simpa using hN x⟩, fun x ↦ ?_⟩
  rw [fderiv_fun_neg, norm_neg]
  exact h.norm_fderiv_le x

/-- A bounded weight is Lipschitz continuous. -/
theorem IsBoundedWeight.abs_sub_le {α : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsBoundedWeight α φ) (x y : EuclideanSpace ℝ (Fin d)) :
    |φ x - φ y| ≤ α * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ h.contDiff.differentiable (by simp) x) (fun x _ ↦ h.norm_fderiv_le x) convex_univ
    (mem_univ y) (mem_univ x)

/-- The product of a square integrable function and the exponential of a bounded weight. -/
theorem IsBoundedWeight.memLp_exp_mul {α : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsBoundedWeight α φ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun x ↦ Real.exp (φ x) * g x) 2 volume := by
  obtain ⟨N, hN⟩ := h.exists_bound
  refine (hg.const_mul (Real.exp N)).of_le ((Real.continuous_exp.comp
    h.contDiff.continuous).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 (hN x)).2) (norm_nonneg _)

/-- **Grönwall's inequality** for an integral inequality that holds outside a null set of times. -/
theorem le_mul_exp_of_forall_le_add_integral {T₀ T₁ K : ℝ} {S : Set ℝ} {y : ℝ → ℝ} (hK : 0 ≤ K)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) (hST : S ⊆ Ioo T₀ T₁)
    (hyi : IntegrableOn y (Ioo T₀ T₁))
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → y t₂ ≤ y t₁ + K * ∫ t in Ioc t₁ t₂, y t)
    (hy0 : ∀ t, 0 ≤ y t) :
    ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → y t₂ ≤ y t₁ * Real.exp (K * (t₂ - t₁)) := by
  intro t₁ h1 t₂ h2 h12
  have hsub : Icc t₁ t₂ ⊆ Ioo T₀ T₁ := fun t ht ↦
    ⟨(hST h1).1.trans_le ht.1, ht.2.trans_lt (hST h2).2⟩
  have hi : IntegrableOn y (Icc t₁ t₂) := hyi.mono_set hsub
  set L : ℝ → ℝ := fun t ↦ y t₁ + K * ∫ s in t₁..t, y s with hL
  have hLt {t : ℝ} (ht : t₁ ≤ t) : L t = y t₁ + K * ∫ s in Ioc t₁ t, y s := by
    rw [hL]
    simp only [intervalIntegral.integral_of_le ht]
  have hcont : ContinuousOn L (Icc t₁ t₂) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := y) (a := t₁)
      (b := t₂) (by rwa [uIcc_of_le h12])
    rwa [uIcc_of_le h12] at this
  -- increments of the right side
  have hinc {r t : ℝ} (hr : t₁ ≤ r) (hrt : r ≤ t) (ht : t ≤ t₂) :
      L t - L r = K * ∫ s in Ioc r t, y s := by
    have j1 : IntervalIntegrable y volume t₁ r := (intervalIntegrable_iff_integrableOn_Icc_of_le
      hr).2 (hi.mono_set (Icc_subset_Icc_right (hrt.trans ht)))
    have j2 : IntervalIntegrable y volume r t := (intervalIntegrable_iff_integrableOn_Icc_of_le
      hrt).2 (hi.mono_set (Icc_subset_Icc hr ht))
    rw [← intervalIntegral.integral_of_le hrt]
    simp only [hL]
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2]
    ring
  have hmono {r t : ℝ} (hr : t₁ ≤ r) (hrt : r ≤ t) (ht : t ≤ t₂) : L r ≤ L t := by
    rw [← sub_nonneg, hinc hr hrt ht]
    exact mul_nonneg hK (integral_nonneg hy0)
  have hyL {t : ℝ} (ht : t ∈ S) (h1t : t₁ ≤ t) : y t ≤ L t := by
    rw [hLt h1t]
    exact h t₁ h1 t ht h1t
  have hslope {r t : ℝ} (hr : t₁ ≤ r) (hrt : r ≤ t) (ht : t ≤ t₂) :
      L t - L r ≤ K * L t * (t - r) := by
    rw [hinc hr hrt ht, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have hs : Ioc r t ⊆ Ioo T₀ T₁ := fun s hs ↦ hsub ⟨hr.trans hs.1.le, hs.2.trans ht⟩
    calc ∫ s in Ioc r t, y s ≤ ∫ _ in Ioc r t, L t := by
          refine setIntegral_mono_ae_restrict (hyi.mono_set hs)
            (integrableOn_const measure_Ioc_lt_top.ne) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hS,
            ae_restrict_mem measurableSet_Ioc] with s h3 h4
          exact (hyL h3 (hr.trans h4.1.le)).trans (hmono (hr.trans h4.1.le) h4.2 ht)
      _ = L t * (t - r) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hrt, smul_eq_mul, mul_comm]
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := L) (f' := fun t ↦ K * L t)
    (δ := y t₁) (K := K) (ε := 0) hcont (fun r hr ρ hρ ↦ ?_) (by simp [hL])
    (fun t _ ↦ by simp) t₂ (right_mem_Icc.2 h12)
  · rw [gronwallBound_ε0] at key
    exact (hyL h2 h12).trans key
  · refine Eventually.frequently ?_
    have h3 : Tendsto (fun t ↦ K * L t) (𝓝[>] r) (𝓝 (K * L r)) :=
      ((hcont r ⟨hr.1, hr.2.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (mem_of_superset
        (Ioo_mem_nhdsGT hr.2) fun t ht ↦ ⟨hr.1.trans ht.1.le, ht.2.le⟩))).const_mul K
    filter_upwards [h3.eventually (gt_mem_nhds hρ), Ioo_mem_nhdsGT hr.2] with t h4 h5
    refine lt_of_le_of_lt ?_ h4
    rw [inv_mul_le_iff₀ (sub_pos.2 h5.1), mul_comm]
    exact hslope hr.1 h5.1.le h5.2.le

variable {T₀ T₁ lam Lam B α : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {f φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **The weighted energy inequality** with the gradient term:
`∫ e^{2φ} u₊(t₂)² + lam ∫∫ e^{2φ} |∇u₊|² ≤ ∫ e^{2φ} u₊(t₁)² + 4 (Lam² / lam) α² ∫∫ e^{2φ} u₊²`. -/
theorem IsWeakSubsolution.exists_forall_weighted_energy_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hφ : IsBoundedWeight α φ) :
    IntegrableOn (fun t ↦ ∫ x, Real.exp (2 * φ x) * max (u (t, x)) 0 ^ 2) (Ioo T₀ T₁) ∧
    IntegrableOn (fun z ↦ Real.exp (2 * φ z.2) * ‖{z | 0 < u z}.indicator Du z‖ ^ 2)
      (Ioo T₀ T₁ ×ˢ univ) ∧
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, Real.exp (2 * φ x) * max (u (t₂, x)) 0 ^ 2) +
        lam * ∫ z in Ioc t₁ t₂ ×ˢ univ,
          Real.exp (2 * φ z.2) * ‖{z | 0 < u z}.indicator Du z‖ ^ 2 ≤
        (∫ x, Real.exp (2 * φ x) * max (u (t₁, x)) 0 ^ 2) + 4 * (Lam ^ 2 / lam) * α ^ 2 *
          ∫ t in Ioc t₁ t₂, ∫ x, Real.exp (2 * φ x) * max (u (t, x)) 0 ^ 2 := by
  obtain ⟨N, hN⟩ := hφ.exists_bound
  have hlam := hA.lam_pos
  have hα : 0 ≤ α := (norm_nonneg _).trans (hφ.norm_fderiv_le 0)
  set η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (2 * φ x) with hη
  have hηs : ContDiff ℝ ∞ η := (contDiff_const.mul hφ.contDiff).exp
  have hη0 (x) : 0 < η x := Real.exp_pos _
  have hηN (x) : η x ≤ Real.exp (2 * N) :=
    Real.exp_le_exp.2 (by linarith [(abs_le.1 (hN x)).2])
  have hDη (x) : fderiv ℝ η x = (2 * η x) • fderiv ℝ φ x := by
    have h1 := ((hφ.contDiff.differentiable (by simp) x).hasFDerivAt.const_mul 2).exp
    rw [h1.fderiv, smul_smul, mul_comm]
  have hηD (x) : ‖fderiv ℝ η x‖ ≤ 2 * Real.exp (2 * N) * α := by
    rw [hDη, norm_smul, Real.norm_of_nonneg (by have := hη0 x; positivity)]
    gcongr
    · exact hηN x
    · exact hφ.norm_fderiv_le x
  have hw := h.1.posPart
  have hi : IntegrableOn (fun z ↦ max (u z) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) := hw.memLp.integrable_sq
  have hηi : IntegrableOn (fun z ↦ η z.2 * max (u z) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ)
      (volume.prod volume) :=
    Integrable.bdd_mul hi (hηs.continuous.comp continuous_snd).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hη0 z.2).le]
        exact hηN z.2)
  obtain ⟨hK, S, hS, hST, -, hle⟩ := h.exists_forall_weighted_slice_le hA hw
    (H := fun y ↦ max y 0 ^ 2 / 2) (fun z ↦ le_max_right _ _)
    (fun z y ↦ by simpa using half_posPart_sq_add_le 0 (u z) y) (hi.div_const 2) hηs
    (fun x ↦ (hη0 x).le) hηN hηD
  have hDi : IntegrableOn (fun z ↦ ‖{z | 0 < u z}.indicator Du z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp_deriv.norm.integrable_sq
  have hηDi : IntegrableOn (fun z ↦ η z.2 * ‖{z | 0 < u z}.indicator Du z‖ ^ 2)
      (Ioo T₀ T₁ ×ˢ univ) :=
    Integrable.bdd_mul hDi (hηs.continuous.comp continuous_snd).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hη0 z.2).le]
        exact hηN z.2)
  refine ⟨?_, hηDi, S, hS, hST, fun t₁ h1 t₂ h2 h12 ↦ ?_⟩
  · have := hηi
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at this
    exact this.integral_prod_left
  have h3 := hle t₁ h1 t₂ h2 h12
  have hsub : Ioc t₁ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ioo T₀ T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨(hST h1).1.trans ht.1, ht.2.trans_lt (hST h2).2⟩) Subset.rfl
  have h4 : ∫ z in Ioc t₁ t₂ ×ˢ univ, (lam / 2 * (η z.2 * ‖{z | 0 < u z}.indicator Du z‖ ^ 2) -
        2 * (Lam ^ 2 / lam) * α ^ 2 * (η z.2 * max (u z) 0 ^ 2)) ≤
      ∫ z in Ioc t₁ t₂ ×ˢ univ, ((η z.2 • {z | 0 < u z}.indicator Du z +
        max (u z) 0 • fderiv ℝ η z.2) (A z (gradOf (Du z))) +
        Du z ((0 : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z) *
          (η z.2 * max (u z) 0)) := by
    refine setIntegral_mono_ae_restrict (IntegrableOn.mono_set (Integrable.sub (hηDi.const_mul _)
      (Integrable.const_mul hηi _)) hsub)
      (hK.mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hA.lower,
      ae_restrict_of_ae_restrict_of_subset hsub hA.upper] with z hz hz'
    have h5 := hz (gradOf (Du z))
    rw [real_inner_comm, inner_gradOf, norm_gradOf] at h5
    by_cases h6 : 0 < u z
    · rw [indicator_of_mem (show z ∈ {z | 0 < u z} from h6), max_eq_left h6.le]
      simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, add_apply, smul_apply, smul_eq_mul,
        hDη]
      set g := ‖Du z‖
      set F := A z (gradOf (Du z))
      have h7 : |fderiv ℝ φ z.2 F| ≤ α * (Lam * g) := by
        rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_of_opNorm_le _ (hφ.norm_fderiv_le _) _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hα
        simpa only [norm_gradOf] using ContinuousLinearMap.le_of_opNorm_le _ hz' (gradOf (Du z))
      have h8 : -(u z * (α * (Lam * g))) ≤ u z * fderiv ℝ φ z.2 F := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (abs_le.1 h7).1 h6.le
      have h9 : 0 ≤ lam / 2 * g ^ 2 - 2 * (u z * (α * (Lam * g))) +
          2 * (Lam ^ 2 / lam) * α ^ 2 * u z ^ 2 := by
        have e : lam / 2 * g ^ 2 - 2 * (u z * (α * (Lam * g))) +
            2 * (Lam ^ 2 / lam) * α ^ 2 * u z ^ 2 =
            lam / 2 * (g - 2 * Lam * α * u z / lam) ^ 2 := by
          field_simp
          ring
        rw [e]
        positivity
      have h10 : 0 ≤ η z.2 * (Du z F + 2 * (u z * fderiv ℝ φ z.2 F) - lam / 2 * g ^ 2 +
          2 * (Lam ^ 2 / lam) * α ^ 2 * u z ^ 2) := mul_nonneg (hη0 _).le (by linarith)
      linarith
    · rw [indicator_of_notMem (show z ∉ {z | 0 < u z} from h6), max_eq_right (not_lt.1 h6)]
      simp
  have h5 : ∫ z in Ioc t₁ t₂ ×ˢ univ, η z.2 * max (u z) 0 ^ 2 =
      ∫ t in Ioc t₁ t₂, ∫ x, η x * max (u (t, x)) 0 ^ 2 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hηi.mono_set hsub)]
    simp only [Measure.restrict_univ]
  rw [integral_sub (IntegrableOn.mono_set (hηDi.const_mul _) hsub)
    (IntegrableOn.mono_set (Integrable.const_mul hηi _) hsub), integral_const_mul,
    integral_const_mul, h5] at h4
  simp only [mul_div_assoc', integral_div] at h3
  linarith

/-- **The growth of weighted norms**: the integral `∫ e^{2φ} u₊(t)²` of a subsolution grows at
most like `exp(4 (Lam² / lam) α² t)`. -/
theorem IsWeakSubsolution.exists_forall_weighted_sq_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hφ : IsBoundedWeight α φ) :
    ∃ S : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S) ∧ S ⊆ Ioo T₀ T₁ ∧
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (∫ x, Real.exp (2 * φ x) * max (u (t₂, x)) 0 ^ 2) ≤
        (∫ x, Real.exp (2 * φ x) * max (u (t₁, x)) 0 ^ 2) *
          Real.exp (4 * (Lam ^ 2 / lam) * α ^ 2 * (t₂ - t₁)) := by
  have hlam := hA.lam_pos
  obtain ⟨hi, -, S, hS, hST, hle⟩ := h.exists_forall_weighted_energy_le hA hφ
  refine ⟨S, hS, hST, le_mul_exp_of_forall_le_add_integral (by positivity) hS hST hi
    (fun t₁ h1 t₂ h2 h12 ↦ (le_add_of_nonneg_right ?_).trans (hle t₁ h1 t₂ h2 h12))
    fun t ↦ integral_nonneg fun x ↦ by positivity⟩
  exact mul_nonneg hlam.le (integral_nonneg fun z ↦ by positivity)

/-- The weighted norm of the positive part as an integral. -/
theorem eLpNorm_exp_mul_posPart_sq {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedWeight α φ) (hw : MemLp w 2 volume) :
    eLpNorm (fun x ↦ Real.exp (φ x) * max (w x) 0) 2 volume ^ 2 =
      ENNReal.ofReal (∫ x, Real.exp (2 * φ x) * max (w x) 0 ^ 2) := by
  have hp : MemLp (fun x ↦ max (w x) 0) 2 volume := hw.pos_part
  have h1 := hφ.memLp_exp_mul hp
  have e (x) : Real.exp (2 * φ x) * max (w x) 0 ^ 2 = (Real.exp (φ x) * max (w x) 0) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    norm_num
  simp only [e]
  rw [eLpNorm_two_sq h1.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal h1.integrable_sq (.of_forall fun x ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity)]

/-- The weighted norm of the positive part of a subsolution at almost every time. -/
theorem IsWeakSubsolution.ae_eLpNorm_exp_mul_posPart_le
    (h : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) (hφ : IsBoundedWeight α φ) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      eLpNorm (fun x ↦ Real.exp (φ x) * max (u (t, x)) 0) 2 volume ≤
        ENNReal.ofReal (Real.exp (2 * (Lam ^ 2 / lam) * α ^ 2 * (t - T₀))) *
          eLpNorm (fun x ↦ Real.exp (φ x) * max (f x) 0) 2 volume := by
  obtain ⟨S, hS, hST, hle⟩ := h.exists_forall_weighted_sq_le hA hφ
  obtain ⟨N, hN⟩ := hφ.exists_bound
  have hlam := hA.lam_pos
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  set S' := S ∩ {t | MemLp (fun x ↦ u (t, x)) 2 volume}
  have hS' : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), t ∈ S' := hS.and hslice
  filter_upwards [hS'] with t₂ h2
  have hT : T₀ < t₂ := (hST h2.1).1
  have := neBot_nhds_inf_ae (hT.trans (hST h2.1).2)
  set c := ENNReal.ofReal (Real.exp (2 * (Lam ^ 2 / lam) * α ^ 2 * (t₂ - T₀)))
  have hlim := ENNReal.Tendsto.const_mul (a := c) (Tendsto.const_add
    (eLpNorm (fun x ↦ Real.exp (φ x) * max (f x) 0) 2 volume) (ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (Real.exp N)) hi (Or.inr ENNReal.ofReal_ne_top)))
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  have hafter : ∀ᶠ t in 𝓝 T₀ ⊓ ae (volume.restrict (Ioo T₀ T₁)), T₀ < t :=
    (show ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), T₀ < t from
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ht.1).filter_mono inf_le_right
  filter_upwards [eventually_mem_and_le hT hS', hafter] with t₁ h1 h3
  simp only [Opens.coe_top, Measure.restrict_univ]
  have h4 : eLpNorm (fun x ↦ Real.exp (φ x) * max (u (t₂, x)) 0) 2 volume ≤
      c * eLpNorm (fun x ↦ Real.exp (φ x) * max (u (t₁, x)) 0) 2 volume := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, eLpNorm_exp_mul_posPart_sq hφ h2.2, eLpNorm_exp_mul_posPart_sq hφ h1.1.2,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_natCast_mul]
    refine ENNReal.ofReal_le_ofReal ((hle t₁ h1.1.1 t₂ h2.1 h1.2).trans ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (integral_nonneg fun x ↦ by positivity)
    have h5 : 0 ≤ 2 * (Lam ^ 2 / lam) * α ^ 2 := by positivity
    push_cast
    nlinarith
  refine h4.trans (mul_le_mul_right ?_ c)
  have hd := h1.1.2.sub hf
  have h6 : eLpNorm (fun x ↦ Real.exp (φ x) * max (u (t₁, x)) 0 - Real.exp (φ x) * max (f x) 0)
      2 volume ≤ ENNReal.ofReal (Real.exp N) * eLpNorm (fun x ↦ u (t₁, x) - f x) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hφ.memLp_exp_mul h1.1.2.pos_part).sub
      (hφ.memLp_exp_mul hf.pos_part)).aestronglyMeasurable) (.of_forall fun x ↦ ?_) 2
    rw [Pi.sub_apply, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (Real.exp_le_exp.2 (abs_le.1 (hN x)).2) (abs_max_sub_max_le_abs _ _ _)
      (norm_nonneg _) (Real.exp_nonneg _)
  have e2 : (fun x ↦ Real.exp (φ x) * max (u (t₁, x)) 0) =
      (fun x ↦ Real.exp (φ x) * max (f x) 0) +
        fun x ↦ Real.exp (φ x) * max (u (t₁, x)) 0 - Real.exp (φ x) * max (f x) 0 := by
    ext x
    simp
  rw [e2]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl h6)

/-- **The weighted energy estimate**: `‖e^φ u(t)‖₂ ≤ exp(2 (Lam² / lam) α² (t − T₀)) ‖e^φ f‖₂` for
the solution with initial value `f`, at almost every time. -/
theorem IsWeakSolution.ae_eLpNorm_exp_mul_le (h : IsWeakSolution T₀ T₁ ⊤ A 0 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A 0) (hf : MemLp f 2 volume)
    (hi : HasInitialValue T₀ T₁ ⊤ u f) (hφ : IsBoundedWeight α φ) :
    ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), eLpNorm (fun x ↦ Real.exp (φ x) * u (t, x)) 2 volume ≤
      ENNReal.ofReal (Real.exp (2 * (Lam ^ 2 / lam) * α ^ 2 * (t - T₀))) *
        eLpNorm (fun x ↦ Real.exp (φ x) * f x) 2 volume := by
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), MemLp (fun x ↦ u (t, x)) 2 volume := by
    simpa using ae_memLp_slice h.1.memLp
  have h' : IsWeakSubsolution T₀ T₁ ⊤ A 0 0 0 (-u) (-Du) := by
    simpa using h.neg.isWeakSubsolution
  have e (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
      max (Real.exp (φ x) * y - 0) 0 = Real.exp (φ x) * max y 0 := by
    rw [sub_zero, mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_zero]
  have e' (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
      max (-(Real.exp (φ x) * y) - 0) 0 = Real.exp (φ x) * max (-y) 0 := by
    rw [← mul_neg, e]
  filter_upwards [h.isWeakSubsolution.ae_eLpNorm_exp_mul_posPart_le hA hf hi hφ,
    h'.ae_eLpNorm_exp_mul_posPart_le hA hf.neg hi.neg hφ, hslice] with t h1 h2 h3
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_sq_eq_add_posPart (hφ.memLp_exp_mul h3),
    eLpNorm_sq_eq_add_posPart (hφ.memLp_exp_mul hf), mul_add, ← mul_pow, ← mul_pow]
  simp only [e, e']
  exact add_le_add (pow_le_pow_left h1 2) (pow_le_pow_left h2 2)

end EllipticRegularity.Parabolic
