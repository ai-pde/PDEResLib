import PDEResLib.EllipticRegularity.Nonlocal.Equation.WeakSolutions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density

/-!
# Smooth test functions suffice

The weak formulation of `L_K u = f` in `Nonlocal/Equation/WeakSolutions.lean` uses all test
functions in `H^s` with compact support. This file proves that smooth ones suffice.

## Main results

* `HasLocalEnergy.exists_abs_nonlocalForm_le`: for `u` of local energy the form is a bounded
  functional of the test functions supported in a fixed compact subset of `Ω`.
* `isNonlocalWeakSol_of_contDiff`: the equation for smooth test functions with compact support
  implies the equation for all test functions, for `f` locally square integrable.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal Topology ContDiff Convolution

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s lam Lam A : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The square of a finite Gagliardo seminorm as a Bochner integral. -/
theorem integral_sq_sub_eq_toReal_sq (hφ : fracDiffENorm volume univ 2 s φ < ⊤) :
    ∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ∂(volume.prod volume) =
      (fracDiffENorm volume univ 2 s φ).toReal ^ 2 := by
  have h := memLp_fracDiffQuot two_ne_zero hφ
  rw [Measure.restrict_univ] at h
  have h2 := h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [fracDiffENorm, Measure.restrict_univ, h2, ENNReal.toReal_ofReal (by positivity)]
  have e : (fun z : E × E ↦ ‖fracDiffQuot 2 s φ z‖ ^ (2 : ℝ≥0∞).toReal) = fun z ↦
      (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := by
    funext z
    rw [← fracDiffQuot_two_sq, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  rw [e, ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul]
  · norm_num
  · exact integral_nonneg fun z ↦ by positivity

/-- The square of the Gagliardo seminorm of a test function as a Bochner integral. -/
theorem IsNonlocalTest.integral_sq_sub (hφ : IsNonlocalTest s Ω φ) :
    ∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) ∂(volume.prod volume) =
      (fracDiffENorm volume univ 2 s φ).toReal ^ 2 :=
  integral_sq_sub_eq_toReal_sq hφ.energy

/-- `∬ g(x)² (K(x, y) − K(y, x))² |x − y|^{d+2s} dy dx ≤ A ∫ g²`. -/
theorem integral_sq_mul_kernelDrift_le (hK : IsNonlocalKernel s lam Lam A K) {g : E → ℝ}
    (hg : MemLp g 2 volume) :
    ∫ z : E × E, g z.1 ^ 2 * kernelDrift s K z ∂(volume.prod volume) ≤ A * ∫ x, g x ^ 2 := by
  have hi := integrable_sq_mul_kernelDrift hK hg
  rw [integral_prod _ hi, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_left (hg.integrable_sq.const_mul A) ?_
  filter_upwards [hK.drift] with x hx
  simp only [integral_const_mul]
  rw [mul_comm A]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ kernelDrift_nonneg s K (x, y))
    ((measurable_kernelDrift hK.measurable s).comp measurable_prodMk_left).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK.drift_nonneg hx

/-- **The form is bounded on test functions** supported in a compact `C ⊆ Ω`, normalized version. -/
theorem HasLocalEnergy.exists_abs_nonlocalForm_le_of_le_one (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) {C : Set E}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, IsNonlocalTest s Ω φ → tsupport φ ⊆ C → ∫ x, φ x ^ 2 ≤ 1 →
      (fracDiffENorm volume univ 2 s φ).toReal ≤ 1 → |nonlocalForm K u φ| ≤ B := by
  obtain ⟨δ, hδ, hδΩ⟩ := hC.exists_cthickening_subset_open hΩ hCΩ
  have hC' : IsCompact (cthickening δ C) := hC.cthickening
  obtain ⟨M, hM0, hM⟩ := exists_kernel_le_weight (d := d) hs hC hδ
  have hfar : ∀ x ∈ C, ∀ y ∉ cthickening δ C, δ ≤ ‖x - y‖ := fun x hx y hy ↦ by
    by_contra h
    exact hy (mem_cthickening_of_dist_le y x δ _ hx (by rw [dist_comm, dist_eq_norm]; linarith))
  set w : E → ℝ := fun y ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 2 * s))
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by positivity
  set G : E × E → ℝ := (cthickening δ C ×ˢ cthickening δ C).indicator fun z : E × E ↦
    (u z.1 - u z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
  have hG : Integrable G (volume.prod volume) := by
    rw [integrable_indicator_iff (hC'.measurableSet.prod hC'.measurableSet), IntegrableOn,
      ← Measure.prod_restrict]
    exact integrable_sq_sub_of_fracDiffENorm_lt_top (hu.energy _ hδΩ hC')
  set W := ∫ y, w y
  set W' := ∫ y, |u y| * w y
  have hW : 0 ≤ W := integral_nonneg hw0
  have hW' : 0 ≤ W' := integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw0 y)
  set U := ∫ x in C, u x ^ 2
  have hU : 0 ≤ U := integral_nonneg fun x ↦ sq_nonneg _
  set V := volume.real C
  have hG0 : 0 ≤ ∫ z, G z ∂(volume.prod volume) :=
    integral_nonneg fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) z
  have hA := hK.drift_nonneg
  refine ⟨(|Lam| + 1) * ∫ z, G z ∂(volume.prod volume) + |Lam| + 2 * A +
    2 * (|Lam| * M) * ((U + 1) * W + (V + 1) * W'), by positivity, fun φ hφ hφC h2 hen ↦ ?_⟩
  have hφ0 : ∀ x ∉ C, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφC h)
  have hsq := hφ.memLp.integrable_sq
  have hsqC : ∫ x in C, φ x ^ 2 ≤ 1 :=
    (setIntegral_le_integral hsq (.of_forall fun x ↦ sq_nonneg _)).trans h2
  have huC := (hu.memLp C hCΩ hC).integrable_sq
  have b1 : ∫ x, |u x * φ x| ≤ U + 1 := by
    have e : ∫ x, |u x * φ x| = ∫ x in C, |u x * φ x| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ0 x hx]).symm
    rw [e]
    calc _ ≤ ∫ x in C, (u x ^ 2 + φ x ^ 2) := by
          refine integral_mono (hu.integrable_mul hφ).abs.integrableOn
            (huC.add hsq.integrableOn) fun x ↦ ?_
          simp only [abs_mul]
          nlinarith [sq_nonneg (|u x| - |φ x|), sq_abs (u x), sq_abs (φ x)]
      _ ≤ _ := by
          rw [integral_add huC hsq.integrableOn]
          linarith
  have b2 : ∫ x, |φ x| ≤ V + 1 := by
    have e : ∫ x, |φ x| = ∫ x in C, |φ x| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ0 x hx]).symm
    have hone : IntegrableOn (fun _ : E ↦ (1 : ℝ)) C := integrableOn_const hC.measure_lt_top.ne
    rw [e]
    calc _ ≤ ∫ x in C, (1 + φ x ^ 2) := by
          refine integral_mono hφ.integrable.abs.integrableOn (hone.add hsq.integrableOn) fun x ↦ ?_
          simp only
          nlinarith [sq_nonneg (|φ x| - 1), sq_abs (φ x)]
      _ ≤ _ := by
          rw [integral_add hone hsq.integrableOn]
          simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
          linarith
  have hF := integrable_formTailMajorant hs hu hφ
  have b3 : ∫ z, formTailMajorant s u φ z ∂(volume.prod volume) ≤ (U + 1) * W + (V + 1) * W' := by
    have hw : Integrable w := by simpa only [one_mul] using (integrableWeighted_const (d := d)
      (show 0 < 2 * s by positivity) 1).integrable
    have huw : Integrable fun y : E ↦ |u y| * w y := by
      refine hu.weighted.integrable.norm.congr (.of_forall fun y ↦ ?_)
      simp only [norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (hw0 y)]
    unfold formTailMajorant
    rw [integral_add ((hu.integrable_mul hφ).abs.mul_prod hw) (hφ.integrable.abs.mul_prod huw),
      integral_prod_mul (fun x ↦ |u x * φ x|) w, integral_prod_mul (fun x ↦ |φ x|)
        fun y ↦ |u y| * w y]
    gcongr
  have b3' : ∫ z, formTailMajorant s u φ z.swap ∂(volume.prod volume) ≤
      (U + 1) * W + (V + 1) * W' := by
    rwa [integral_prod_swap (μ := volume) (ν := volume) (formTailMajorant s u φ)]
  have hH := integrable_sq_mul_kernelDrift hK hφ.memLp
  have b4 : ∫ z : E × E, φ z.1 ^ 2 * kernelDrift s K z ∂(volume.prod volume) ≤ A :=
    (integral_sq_mul_kernelDrift_le hK hφ.memLp).trans (mul_le_of_le_one_right hA h2)
  have eH : (fun z : E × E ↦ φ z.2 ^ 2 * kernelDrift s K z) =
      fun z ↦ φ z.swap.1 ^ 2 * kernelDrift s K z.swap := by
    funext z
    simp only [kernelDrift, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2]
    ring
  have hH' : Integrable (fun z : E × E ↦ φ z.2 ^ 2 * kernelDrift s K z) (volume.prod volume) := by
    rw [eH]
    exact hH.swap
  have b4' : ∫ z : E × E, φ z.2 ^ 2 * kernelDrift s K z ∂(volume.prod volume) ≤ A := by
    rw [eH, integral_prod_swap (μ := volume) (ν := volume)
      fun z : E × E ↦ φ z.1 ^ 2 * kernelDrift s K z]
    exact b4
  have b5 : ∫ z : E × E, (φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))
      ∂(volume.prod volume) ≤ 1 := by
    rw [hφ.integral_sq_sub]
    exact pow_le_one₀ ENNReal.toReal_nonneg hen
  have i1 := hG.const_mul (|Lam| + 1)
  have i2 := hφ.integrable_sq_sub.const_mul |Lam|
  have i3 := (hF.add hF.swap).const_mul (|Lam| * M)
  have hbound : ∀ᵐ z ∂(volume.prod volume : Measure (E × E)), ‖nonlocalIntegrand K u φ z‖ ≤
      (|Lam| + 1) * G z + |Lam| * ((φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
        (φ z.1 ^ 2 * kernelDrift s K z + φ z.2 ^ 2 * kernelDrift s K z) +
        |Lam| * M * (formTailMajorant s u φ z + formTailMajorant s u φ z.swap) := by
    filter_upwards [hK.lower, hK.upper, hK.transpose.lower, hK.transpose.upper]
      with z h1 h2 h1' h2'
    have hL : ∀ {t}, t ≤ Lam * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) →
        t ≤ |Lam| * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s)) := fun h ↦
      h.trans (mul_le_mul_of_nonneg_right (le_abs_self Lam) (by positivity))
    exact abs_nonlocalIntegrand_le_majorant (self_subset_cthickening _) hM0
      (fun x hx y hy ↦ hM x hx y (hfar x hx y hy)) hφ0 hK.lam_pos h1 h1' (hL h2) (hL h2')
  have hint := norm_integral_le_of_norm_le (((i1.add i2).add (hH.add hH')).add i3) hbound
  have hsum : ∫ z : E × E, ((|Lam| + 1) * G z +
      |Lam| * ((φ z.1 - φ z.2) ^ 2 * ‖z.1 - z.2‖ ^ (-((d : ℝ) + 2 * s))) +
        (φ z.1 ^ 2 * kernelDrift s K z + φ z.2 ^ 2 * kernelDrift s K z) +
        |Lam| * M * (formTailMajorant s u φ z + formTailMajorant s u φ z.swap))
      ∂(volume.prod volume) ≤ (|Lam| + 1) * ∫ z, G z ∂(volume.prod volume) + |Lam| + 2 * A +
    2 * (|Lam| * M) * ((U + 1) * W + (V + 1) * W') := by
    refine (integral_add ((i1.add i2).add (hH.add hH')) i3).trans_le ?_
    refine (add_le_add_left ((integral_add (i1.add i2) (hH.add hH')).trans_le (add_le_add_left
      (integral_add i1 i2).le _)) _).trans ?_
    have e3 := integral_add hF hF.swap
    have e4 := integral_add hH hH'
    simp only [Pi.add_apply, Function.comp_apply] at e3 e4 ⊢
    rw [integral_const_mul, integral_const_mul, integral_const_mul, e3, e4]
    have h1 := mul_le_mul_of_nonneg_left b5 (abs_nonneg Lam)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add b3 b3')
      (show 0 ≤ |Lam| * M by positivity)
    linarith
  rw [nonlocalForm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := hint.trans hsum
  rw [Real.norm_eq_abs] at this
  linarith [abs_nonneg (∫ z, nonlocalIntegrand K u φ z ∂(volume.prod volume))]

/-- Multiples of test functions are test functions. -/
theorem IsNonlocalTest.const_mul (hφ : IsNonlocalTest s Ω φ) (c : ℝ) :
    IsNonlocalTest s Ω fun x ↦ c * φ x where
  memLp := hφ.memLp.const_mul c
  energy := by
    have h := fracDiffENorm_const_smul (μ := volume) (Ω := univ) (p := 2) (s := s) c φ
    exact h ▸ ENNReal.mul_lt_top eNorm_lt_top hφ.energy
  compact := hφ.compact.mul_left
  subset := tsupport_mul_subset_right.trans hφ.subset

/-- Differences of test functions are test functions. -/
theorem IsNonlocalTest.sub (hφ : IsNonlocalTest s Ω φ) (hψ : IsNonlocalTest s Ω ψ) :
    IsNonlocalTest s Ω (φ - ψ) where
  memLp := hφ.memLp.sub hψ.memLp
  energy := (fracDiffENorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.2
    ⟨hφ.energy, hψ.energy⟩)
  compact := hφ.compact.sub hψ.compact
  subset := (tsupport_sub φ ψ).trans (union_subset hφ.subset hψ.subset)

/-- The form is homogeneous in the test function. -/
theorem nonlocalForm_const_mul_right (K : E → E → ℝ) (u φ : E → ℝ) (c : ℝ) :
    nonlocalForm K u (fun x ↦ c * φ x) = c * nonlocalForm K u φ := by
  have e : nonlocalIntegrand K u (fun x ↦ c * φ x) = fun z ↦ c * nonlocalIntegrand K u φ z := by
    funext z
    simp only [nonlocalIntegrand]
    ring
  unfold nonlocalForm
  rw [e, integral_const_mul]
  ring

/-- The form is additive in the test function. -/
theorem nonlocalForm_sub_right (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) (hφ : IsNonlocalTest s Ω φ)
    (hψ : IsNonlocalTest s Ω ψ) :
    nonlocalForm K u (φ - ψ) = nonlocalForm K u φ - nonlocalForm K u ψ := by
  unfold nonlocalForm
  rw [← mul_sub, ← integral_sub (integrable_nonlocalIntegrand hs hK hu hΩ hφ)
    (integrable_nonlocalIntegrand hs hK hu hΩ hψ)]
  congr 2
  funext z
  simp only [nonlocalIntegrand, Pi.sub_apply]
  ring

/-- **The form is a bounded functional** of the test functions supported in a compact `C ⊆ Ω`, for
the norm of `H^s`. -/
theorem HasLocalEnergy.exists_abs_nonlocalForm_le (hs : 0 < s)
    (hK : IsNonlocalKernel s lam Lam A K) (hu : HasLocalEnergy s Ω u) (hΩ : IsOpen Ω) {C : Set E}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, IsNonlocalTest s Ω φ → tsupport φ ⊆ C → ∀ N : ℝ, 0 < N →
      eLpNorm φ 2 volume ≤ ENNReal.ofReal N →
      fracDiffENorm volume univ 2 s φ ≤ ENNReal.ofReal N → |nonlocalForm K u φ| ≤ B * N := by
  obtain ⟨B, hB, h⟩ := hu.exists_abs_nonlocalForm_le_of_le_one hs hK hΩ hC hCΩ
  refine ⟨B, hB, fun φ hφ hφC N hN h2 hen ↦ ?_⟩
  have hψ := hφ.const_mul N⁻¹
  have hinv : ‖N⁻¹‖ₑ * ENNReal.ofReal N = 1 := by
    rw [Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hN.ne', ENNReal.ofReal_one]
  have e1 : eLpNorm (fun x ↦ N⁻¹ * φ x) 2 volume ≤ 1 := by
    have := eLpNorm_const_smul N⁻¹ φ 2 volume
    calc _ = ‖N⁻¹‖ₑ * eLpNorm φ 2 volume := this
      _ ≤ _ := (mul_le_mul' le_rfl h2).trans hinv.le
  have e2 : fracDiffENorm volume univ 2 s (fun x ↦ N⁻¹ * φ x) ≤ 1 := by
    have := fracDiffENorm_const_smul (μ := volume) (Ω := univ) (p := 2) (s := s) N⁻¹ φ
    calc _ = ‖N⁻¹‖ₑ * fracDiffENorm volume univ 2 s φ := this
      _ ≤ _ := (mul_le_mul' le_rfl hen).trans hinv.le
  have e1' : ∫ x, (N⁻¹ * φ x) ^ 2 ≤ 1 := by
    have h3 := hψ.memLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at h3
    rw [h3, ENNReal.ofReal_le_one] at e1
    have h0 : 0 ≤ ∫ x, (N⁻¹ * φ x) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    by_contra hlt
    exact absurd e1 (not_le.2 (Real.one_lt_rpow (not_le.1 hlt) (by norm_num)))
  have key := h _ hψ (tsupport_mul_subset_right.trans hφC) e1'
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using e2))
  rw [nonlocalForm_const_mul_right, abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le),
    inv_mul_le_iff₀ hN] at key
  linarith

/-- `|∫ f ψ| ≤ ‖f‖_{L²(C)} ‖ψ‖_{L²}` for `ψ` supported in `C`. -/
theorem abs_integral_mul_le_of_support {C : Set E} (hf : MemLp f 2 (volume.restrict C))
    (hψ : AEStronglyMeasurable ψ volume) (hψC : ∀ x ∉ C, ψ x = 0) {N : ℝ} (hN : 0 ≤ N)
    (h : eLpNorm ψ 2 volume ≤ ENNReal.ofReal N) :
    |∫ x, f x * ψ x| ≤ (eLpNorm f 2 (volume.restrict C)).toReal * N := by
  have e : ∫ x, f x * ψ x = ∫ x in C, f x * ψ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hψC x hx]).symm
  have h1 : ‖∫ x in C, f x * ψ x‖ₑ ≤ eLpNorm f 2 (volume.restrict C) * ENNReal.ofReal N := by
    calc _ ≤ ∫⁻ x in C, ‖f x * ψ x‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (fun x ↦ f x * ψ x) 1 (volume.restrict C) :=
          (eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.mul hψ.restrict)).symm
      _ ≤ eLpNorm f 2 (volume.restrict C) * eLpNorm ψ 2 (volume.restrict C) :=
          eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hψ.restrict
      _ ≤ _ := by
          gcongr
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h
  rw [e, ← Real.norm_eq_abs, ← toReal_eNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top ENNReal.ofReal_ne_top)
    h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN]

/-- **Approximation by smooth test functions** in the norm of `H^s`, with supports in a fixed
neighbourhood of the support. -/
theorem IsNonlocalTest.exists_contDiff_close (hφ : IsNonlocalTest s Ω φ) {δ : ℝ} (hδ : 0 < δ)
    (hδΩ : cthickening δ (tsupport φ) ⊆ Ω) {N : ℝ} (hN : 0 < N) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ IsNonlocalTest s Ω ψ ∧
      tsupport ψ ⊆ cthickening δ (tsupport φ) ∧ eLpNorm (ψ - φ) 2 volume ≤ ENNReal.ofReal N ∧
      fracDiffENorm volume univ 2 s (ψ - φ) ≤ ENNReal.ofReal N := by
  set η : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hr : ∀ n, (η n).rOut = 1 / ((n : ℝ) + 1) := fun n ↦ bumpOfRadius_rOut (by positivity)
  have hη : Tendsto (fun n ↦ (η n).rOut) atTop (𝓝 0) := by
    simp only [hr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := tendsto_eLpNorm_normed_convolution_sub (μ := volume) hη one_le_two
    ENNReal.ofNat_ne_top hφ.memLp
  have h2 := tendsto_fracDiffENorm_normed_convolution_sub (μ := volume) (s := s) hη one_le_two
    ENNReal.ofNat_ne_top hφ.memLp hφ.energy.ne
  have hN' : 0 < ENNReal.ofReal N := ENNReal.ofReal_pos.2 hN
  obtain ⟨n, hn1, hn2, hn3⟩ := ((h1.eventually (ge_mem_nhds hN')).and
    ((h2.eventually (ge_mem_nhds hN')).and (hη.eventually (ge_mem_nhds hδ)))).exists
  set ψ := (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hloc := hφ.memLp.locallyIntegrable one_le_two
  have hsupp : tsupport ψ ⊆ cthickening δ (tsupport φ) := by
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_cthickening
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine mem_cthickening_of_dist_le _ b δ _ (subset_tsupport φ hb) ?_
    rw [(η n).support_normed_eq, mem_ball_zero_iff] at ha
    simpa [dist_eq_norm] using ha.le.trans hn3
  have hsm : ContDiff ℝ ∞ ψ := (η n).hasCompactSupport_normed.contDiff_convolution_left _
    (η n).contDiff_normed hloc
  have hcomp : HasCompactSupport ψ :=
    hφ.compact.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp
  have eψ : ψ = (ψ - φ) + φ := (sub_add_cancel ψ φ).symm
  refine ⟨ψ, hsm, ⟨hsm.continuous.memLp_of_hasCompactSupport hcomp, ?_, hcomp,
    hsupp.trans hδΩ⟩, hsupp, hn1, hn2⟩
  rw [eψ]
  exact (fracDiffENorm_add_le one_le_two).trans_lt (ENNReal.add_lt_top.2
    ⟨hn2.trans_lt ENNReal.ofReal_lt_top, hφ.energy⟩)

/-- **Smooth test functions suffice**: if `E(u, φ) = ∫ f φ` for all `φ ∈ C_c^∞(Ω)`, then `u` is a
weak solution of `L_K u = f`. -/
theorem isNonlocalWeakSol_of_contDiff (hs : 0 < s) (hK : IsNonlocalKernel s lam Lam A K)
    (hΩ : IsOpen Ω) (hu : HasLocalEnergy s Ω u)
    (hf : ∀ C ⊆ Ω, IsCompact C → MemLp f 2 (volume.restrict C))
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      nonlocalForm K u φ = ∫ x, f x * φ x) : IsNonlocalWeakSol s Ω K f u := by
  refine ⟨hu, fun φ hφ ↦ ?_⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hφ.compact.exists_cthickening_subset_open hΩ hφ.subset
  have hC : IsCompact (cthickening δ (tsupport φ)) := hφ.compact.cthickening
  have hfC := hf _ hδΩ hC
  obtain ⟨B, hB, hform⟩ := hu.exists_abs_nonlocalForm_le hs hK hΩ hC hδΩ
  set F := (eLpNorm f 2 (volume.restrict (cthickening δ (tsupport φ)))).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have key : ∀ N : ℝ, 0 < N → |nonlocalForm K u φ - ∫ x, f x * φ x| ≤ (B + F) * N := by
    intro N hN
    obtain ⟨ψ, hψ, hψt, hψs, h1, h2⟩ := hφ.exists_contDiff_close hδ hδΩ hN
    have hsupp : tsupport (ψ - φ) ⊆ cthickening δ (tsupport φ) :=
      (tsupport_sub ψ φ).trans (union_subset hψs (self_subset_cthickening _))
    have e1 := hform _ (hψt.sub hφ) hsupp N hN h1 h2
    have e2 := abs_integral_mul_le_of_support hfC (hψt.sub hφ).memLp.aestronglyMeasurable
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)) hN.le h1
    have i {χ : E → ℝ} (hχ : IsNonlocalTest s Ω χ)
        (hχC : tsupport χ ⊆ cthickening δ (tsupport φ)) : Integrable fun x ↦ f x * χ x := by
      refine (integrableOn_iff_integrable_of_support_subset
        (s := cthickening δ (tsupport φ)) fun x hx ↦ ?_).1
          (hfC.integrable_mul (hχ.memLp.restrict _))
      by_contra hx'
      exact hx (by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx' (hχC h)])
    have e3 : ∫ x, f x * (ψ - φ) x = (∫ x, f x * ψ x) - ∫ x, f x * φ x := by
      rw [← integral_sub (i hψt hψs) (i hφ (self_subset_cthickening _))]
      simp only [Pi.sub_apply, mul_sub]
    rw [nonlocalForm_sub_right hs hK hu hΩ hψt hφ, h ψ hψ hψt.compact hψt.subset] at e1
    rw [e3] at e2
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  have hBF : 0 < B + F + 1 := by positivity
  refine (key (ε / (B + F + 1)) (by positivity)).trans ?_
  rw [zero_add, ← mul_div_assoc, div_le_iff₀ hBF]
  nlinarith

end EllipticRegularity
