import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.SequentialCompactOperator
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResLib.Toolkit.MeasureTheory.Lp.L2NormSqIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Compact integral operators with square-integrable kernels -/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The space of square-integrable functions `Lp ℝ 2 μ`. -/
local notation "LX" => Lp ℝ 2 μ
/-- The space of square-integrable functions `Lp ℝ 2 ν`. -/
local notation "LY" => Lp ℝ 2 ν

/-- The pointwise integral of a scalar kernel against an input. -/
def kernelIntegral (ν : Measure Y) (k : X × Y → ℝ) (u : Y → ℝ) (x : X) : ℝ :=
  ∫ y, k (x, y) * u y ∂ν

omit [MeasurableSpace X] [SFinite ν] in
/-- If the map `fun y => k (x, y)` belongs to $L^2$ with respect to `ν`, then `kernelIntegral ν k
u x` equals `⟪hx.toLp (fun y => k (x, y)), u⟫_ℝ`. -/
private theorem kernelIntegral_eq_inner (k : X × Y → ℝ) (u : LY) {x : X}
    (hx : MemLp (fun y => k (x, y)) 2 ν) :
    kernelIntegral ν k u x = ⟪hx.toLp (fun y => k (x, y)), u⟫_ℝ := by
  rw [kernelIntegral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y hy
  simp [hy, RCLike.inner_apply, mul_comm]

omit [SFinite μ] in
/-- If `k` belongs to $L^2$ with respect to `μ.prod ν`, then `kernelIntegral ν k u` is almost
everywhere strongly measurable with respect to `μ`. -/
private theorem aestronglyMeasurable_kernelIntegral {k : X × Y → ℝ}
    (hk : MemLp k 2 (μ.prod ν)) (u : LY) :
    AEStronglyMeasurable (kernelIntegral ν k u) μ := by
  have hu := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν))
  exact (hk.aestronglyMeasurable.mul hu).integral_prod_right'

omit [SFinite μ] in
/-- If `k` belongs to $L^2$ with respect to `μ.prod ν`, then for almost every `x` with respect to
`μ`, the squared norm of `kernelIntegral ν k u x` is bounded above by `(∫ y, k (x, y) ^ 2 ∂ν) *
‖u‖ ^ 2`. -/
private theorem ae_norm_kernelIntegral_sq_le {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν))
    (u : LY) :
    ∀ᵐ x ∂μ, ‖kernelIntegral ν k u x‖ ^ 2 ≤ (∫ y, k (x, y) ^ 2 ∂ν) * ‖u‖ ^ 2 := by
  filter_upwards [TimeDependent.ae_memLp_prodMk_left (by norm_num) hk] with x hx
  rw [kernelIntegral_eq_inner k u hx]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq ?_
  rw [mul_pow, L2NormSq.norm_toLp_sq_eq_integral hx]
  simp only [Real.norm_eq_abs, sq_abs]

omit [SFinite μ] in
/-- If `k` belongs to $L^2$ with respect to `μ.prod ν`, then `kernelIntegral ν k u` belongs to
$L^2$ with respect to `μ`. -/
private theorem memLp_kernelIntegral {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν)) (u : LY) :
    MemLp (kernelIntegral ν k u) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_kernelIntegral hk u)).2
  have h := ae_norm_kernelIntegral_sq_le hk u
  refine (hk.integrable_sq.integral_prod_left.mul_const (‖u‖ ^ 2)).mono'
    ((aestronglyMeasurable_kernelIntegral hk u).norm.pow _) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx

/-- The integral operator associated to a square-integrable kernel, as a linear map between $L^2$
spaces. -/
private def kernelIntegralLinear {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν)) : LY →ₗ[ℝ] LX where
  toFun u := (memLp_kernelIntegral hk u).toLp (kernelIntegral ν k u)
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [TimeDependent.ae_memLp_prodMk_left (by norm_num) hk] with x hx
    unfold kernelIntegral
    have hu : Integrable (fun y => k (x, y) * u y) ν := hx.integrable_mul (Lp.memLp u)
    have hv : Integrable (fun y => k (x, y) * v y) ν := hx.integrable_mul (Lp.memLp v)
    simp only [Pi.add_apply]
    rw [← integral_add hu hv]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with y hy
    rw [hy, Pi.add_apply, mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    unfold kernelIntegral
    rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with y hy
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    ring

/-- If `k` belongs to $L^2$ with respect to `μ.prod ν`, then the norm of `kernelIntegralLinear hk
u` is bounded above by `(eLpNorm k 2 (μ.prod ν)).toReal * ‖u‖`. -/
private theorem norm_kernelIntegralLinear_le {k : X × Y → ℝ}
    (hk : MemLp k 2 (μ.prod ν)) (u : LY) :
    ‖kernelIntegralLinear hk u‖ ≤ (eLpNorm k 2 (μ.prod ν)).toReal * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖(memLp_kernelIntegral hk u).toLp (kernelIntegral ν k u)‖ ^ 2 ≤ _
  rw [L2NormSq.norm_toLp_sq_eq_integral, mul_pow]
  have hki : Integrable (fun x => ∫ y, k (x, y) ^ 2 ∂ν) μ :=
    hk.integrable_sq.integral_prod_left
  have hi := integral_mono_ae ((memLp_kernelIntegral hk u).integrable_norm_pow (by norm_num))
    (hki.mul_const (‖u‖ ^ 2)) (ae_norm_kernelIntegral_sq_le hk u)
  refine hi.trans_eq ?_
  rw [integral_mul_const, ← integral_prod _ hk.integrable_sq]
  congr 1
  have h := L2NormSq.norm_toLp_sq_eq_integral hk
  rw [Lp.norm_toLp] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h.symm

/-- A square-integrable kernel defines a bounded map between the two real L² spaces. -/
def squareIntegrableKernelOperator {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν)) : LY →L[ℝ] LX :=
  (kernelIntegralLinear hk).mkContinuous _ (norm_kernelIntegralLinear_le hk)

/-- The operator agrees almost everywhere with the pointwise kernel integral. -/
theorem coe_squareIntegrableKernelOperator {k : X × Y → ℝ}
    (hk : MemLp k 2 (μ.prod ν)) (u : LY) :
    (squareIntegrableKernelOperator hk u : X → ℝ) =ᵐ[μ] kernelIntegral ν k u :=
  (memLp_kernelIntegral hk u).coeFn_toLp

/-- On a separable real L² domain, the integral operator of a square-integrable kernel
is compact. Its sections test weak convergence, and their squared norms dominate the
integrands for norm convergence. -/
theorem isCompactOperator_squareIntegrableKernelOperator
    [TopologicalSpace.SeparableSpace LY] {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν)) :
    IsCompactOperator (squareIntegrableKernelOperator hk) := by
  apply CompactOperator.isCompactOperator_of_exists_subseq_tendsto
  intro u M hM
  obtain ⟨s, v, hs, hweak⟩ := bounded_seq_weak_subseq hM
  let w (n : ℕ) := u (s n) - v
  let T := squareIntegrableKernelOperator hk
  refine ⟨s, T v, hs, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n => ‖T (u (s n)) - T v‖) atTop (𝓝 0)
  have he (n : ℕ) : T (u (s n)) - T v = T (w n) := (map_sub T _ _).symm
  simp_rw [he]
  have hSq : Tendsto (fun n => ‖T (w n)‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖T (w n)‖ ^ 2 = ∫ x, ‖kernelIntegral ν k (w n) x‖ ^ 2 ∂μ :=
      L2NormSq.norm_toLp_sq_eq_integral (memLp_kernelIntegral hk (w n))
    simp_rw [heq]
    let C := M + ‖v‖
    have hC : 0 ≤ C := add_nonneg ((norm_nonneg _).trans (hM 0)) (norm_nonneg _)
    let J (x : X) := ∫ y, k (x, y) ^ 2 ∂ν
    have hJ : Integrable J μ := hk.integrable_sq.integral_prod_left
    have hJu (x : X) : 0 ≤ J x := integral_nonneg fun _ => sq_nonneg _
    have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖‖kernelIntegral ν k (w n) x‖ ^ 2‖ ≤ J x * C ^ 2 := by
      filter_upwards [ae_norm_kernelIntegral_sq_le hk (w n)] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hJu x))
      exact (norm_sub_le _ _).trans (add_le_add_left (hM (s n)) _)
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖kernelIntegral ν k (w n) x‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards [TimeDependent.ae_memLp_prodMk_left (by norm_num) hk] with x hx
      let z := hx.toLp (fun y => k (x, y))
      have h : Tendsto (fun n => kernelIntegral ν k (w n) x) atTop (𝓝 0) := by
        have hr (n : ℕ) : kernelIntegral ν k (w n) x =
            ⟪u (s n), z⟫_ℝ - ⟪v, z⟫_ℝ := by
          rw [kernelIntegral_eq_inner k _ hx]
          change ⟪z, w n⟫_ℝ = _
          calc
            _ = ⟪w n, z⟫_ℝ := real_inner_comm (w n) z
            _ = _ := inner_sub_left _ _ _
        simp_rw [hr]
        simpa only [sub_self] using
          (hweak z).sub (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => ⟪v, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
      simpa only [norm_zero, zero_pow two_ne_zero] using h.norm.pow 2
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (F := fun n x =>
        ‖kernelIntegral ν k (w n) x‖ ^ 2) (f := fun _ => 0) (fun x => J x * C ^ 2)
        (fun n => (aestronglyMeasurable_kernelIntegral hk (w n)).norm.pow _)
        (hJ.mul_const _) hdom hlim
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hSq.sqrt

/-- The (L²) pairing of the kernel operator is the product-space kernel integral. -/
theorem inner_squareIntegrableKernelOperator {k : X × Y → ℝ} (hk : MemLp k 2 (μ.prod ν))
    (u : LY) (v : LX) :
    ⟪v, squareIntegrableKernelOperator hk u⟫_ℝ =
      ∫ xy, k xy * (v xy.1 * u xy.2) ∂μ.prod ν := by
  let F (xy : X × Y) := v xy.1 * u xy.2
  have hF : MemLp F 2 (μ.prod ν) := by
    have hm : AEStronglyMeasurable F (μ.prod ν) :=
      ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hpow : eLpNorm F 2 (μ.prod ν) ^ 2 < ⊤ := by
      rw [← PDEResLib.eLpNormWithoutMeasurability_eq hm, eLpNorm_two_sq]
      have he (xy : X × Y) : ‖F xy‖ₑ ^ 2 = ‖v xy.1‖ₑ ^ 2 * ‖u xy.2‖ₑ ^ 2 := by
        simp only [F, enorm_mul, mul_pow]
      simp_rw [he]
      rw [lintegral_prod_mul ((Lp.stronglyMeasurable v).aemeasurable.enorm.pow_const (2 : ℕ))
        ((Lp.stronglyMeasurable u).aemeasurable.enorm.pow_const (2 : ℕ))]
      rw [← eLpNorm_two_sq (v : X → ℝ), ← eLpNorm_two_sq (u : Y → ℝ),
        PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable v),
        PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable u)]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (Lp.eLpNorm_ne_top v).lt_top)
        (ENNReal.pow_lt_top (Lp.eLpNorm_ne_top u).lt_top)
    exact lt_top_iff_ne_top.mpr fun he => by simp [he] at hpow
  have hi : Integrable (fun xy => k xy * F xy) (μ.prod ν) := hk.integrable_mul hF
  rw [L2.inner_def, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [coe_squareIntegrableKernelOperator hk u] with x hx
  have hv : ⟪v x, (squareIntegrableKernelOperator hk u) x⟫_ℝ =
      v x * (squareIntegrableKernelOperator hk u) x := by
    simp [RCLike.inner_apply, mul_comm]
  rw [hv, hx, kernelIntegral, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by dsimp only [F]; ring

omit [SFinite μ] [SFinite ν] in
/-- A measure dominated by a finite constant times a product measure on a set of
finite product measure has a square-integrable Radon–Nikodym kernel. -/
theorem memLp_rnDeriv_of_le_smul_restrict [SigmaFinite μ] [SigmaFinite ν]
    {ξ : Measure (X × Y)}
    {S : Set (X × Y)} (hS : MeasurableSet S) (hSt : (μ.prod ν) S ≠ ⊤)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hξ : ξ ≤ C • (μ.prod ν).restrict S) :
    MemLp (fun xy => (ξ.rnDeriv (μ.prod ν) xy).toReal) 2 (μ.prod ν) := by
  let ζ := μ.prod ν
  letI : SigmaFinite ζ := by dsimp [ζ]; infer_instance
  let ρ := ξ.rnDeriv ζ
  let B := S.indicator (fun _ : X × Y => C)
  have hρ : Measurable ρ := Measure.measurable_rnDeriv ξ ζ
  have hbound : ρ ≤ᵐ[ζ] B := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρ fun A hA _ => ?_
    have hA' : (∫⁻ z in A, B z ∂ζ) = (C • ζ.restrict S) A := by
      have he : ζ.withDensity B = C • ζ.restrict S := by
        unfold B
        rw [withDensity_indicator hS, withDensity_const]
      rw [← he, withDensity_apply _ hA]
    exact (Measure.setLIntegral_rnDeriv_le A).trans ((hξ A).trans_eq hA'.symm)
  have hh : AEMeasurable (fun xy => (ρ xy).toReal) ζ := hρ.ennreal_toReal.aemeasurable
  have ht : (∫⁻ xy, ‖(ρ xy).toReal‖ₑ ^ (2 : ℕ) ∂ζ) < ⊤ := by
    refine lt_of_le_of_lt (b := ∫⁻ xy, S.indicator (fun _ => C ^ (2 : ℕ)) xy ∂ζ)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [hbound] with xy hxy
      change ρ xy ≤ S.indicator (fun _ => C) xy at hxy
      show ‖(ρ xy).toReal‖ₑ ^ (2 : ℕ) ≤ S.indicator (fun _ => C ^ (2 : ℕ)) xy
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      by_cases hx : xy ∈ S
      · rw [indicator_of_mem hx] at hxy ⊢
        gcongr
        exact ENNReal.ofReal_toReal_le.trans hxy
      · rw [indicator_of_notMem hx] at hxy ⊢
        rw [le_zero_iff.mp hxy]
        simp
    · rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hCt.lt_top) hSt.lt_top
  rw [← eLpNorm_two_sq, PDEResLib.eLpNormWithoutMeasurability_eq hh.aestronglyMeasurable] at ht
  change eLpNorm (fun xy => (ρ xy).toReal) 2 ζ < ∞
  exact lt_top_iff_ne_top.mpr fun he => by simp [he] at ht

/-- A measure with bounded density supported on a set of finite product measure
defines a compact pairing on the two L² spaces. -/
theorem exists_compact_pairing_of_le_smul_restrict [SigmaFinite μ] [SigmaFinite ν]
    [TopologicalSpace.SeparableSpace LY] {ξ : Measure (X × Y)}
    {S : Set (X × Y)} (hS : MeasurableSet S) (hSt : (μ.prod ν) S ≠ ⊤)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hξ : ξ ≤ C • (μ.prod ν).restrict S) :
    ∃ K : LY →L[ℝ] LX, IsCompactOperator K ∧
      ∀ (u : LY) (v : LX), ⟪v, K u⟫_ℝ = ∫ xy, v xy.1 * u xy.2 ∂ξ := by
  let ζ := μ.prod ν
  letI : IsFiniteMeasure ξ := ⟨by
    have h := hξ univ
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h
    exact h.trans_lt (ENNReal.mul_lt_top hCt.lt_top hSt.lt_top)⟩
  have hk := memLp_rnDeriv_of_le_smul_restrict hS hSt hCt hξ
  refine ⟨squareIntegrableKernelOperator hk, isCompactOperator_squareIntegrableKernelOperator hk,
    fun u v => ?_⟩
  have hac : ξ ≪ ζ := (Measure.absolutelyContinuous_of_le_smul hξ).trans
    (Measure.restrict_le_self : ζ.restrict S ≤ ζ).absolutelyContinuous
  exact (inner_squareIntegrableKernelOperator hk u v).trans
    (integral_toReal_rnDeriv_mul hac)

end PDEResLib
