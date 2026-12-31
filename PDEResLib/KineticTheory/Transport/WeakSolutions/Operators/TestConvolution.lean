import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.CompactTests
import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.PositionConvolution

/-! # Position convolution of phase tests

Convolution in position with a compactly supported integrable kernel maps phase tests to phase
tests, agrees with the pivot convolution `convolvePositionL2` on embedded tests, and moves the free
transport derivative onto the kernel.

## Main definitions and results

* `convolvePositionTest`: `φ ↦ (x, v) ↦ ∫ η(y) φ(x - y, v) dy` on phase tests.
* `phaseTestL2_convolvePositionTest`: the pivot convolution of an embedded test is the embedded
  convolved test.
* `transportDeriv_convolvePositionTest`: `v·∇ₓ (η ⋆ₓ φ) = Σᵢ vᵢ (∂ᵢη ⋆ₓ φ)`.

## Implementation notes

The velocity variable is a parameter in Mathlib's smoothness theorem for convolutions. The pivot
identity is proved by pairing with an arbitrary `w ∈ L²` and Fubini.
-/

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Convolution Pointwise RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))
local notation "τ" => translatePositionLp (E := ℝ) (volume : Measure (Vel d))
local notation "B" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Convolve a phase test in position, `(x, v) ↦ ∫ η(y) φ(x - y, v) dy`. -/
def convolvePositionTest (η : Vel d → ℝ) (hη : Integrable η volume)
    (hηc : HasCompactSupport η) (φ : phaseTestFunctions d) : phaseTestFunctions d := by
  let g (v x : Vel d) := φ.val (x, v)
  let F (z : Vel d × Vel d) := (η ⋆[B, volume] g z.2) z.1
  let C := Prod.fst '' tsupport φ.val
  have hC : IsCompact C := φ.property.2.isCompact.image continuous_fst
  have hZero (v x : Vel d) (_ : v ∈ (univ : Set (Vel d))) (hx : x ∉ C) : g v x = 0 := by
    by_contra! h
    exact hx ⟨(x, v), subset_tsupport _ h, rfl⟩
  have hs : ContDiff ℝ ∞ (Prod.swap : Vel d × Vel d → Vel d × Vel d) :=
    contDiff_snd.prodMk contDiff_fst
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := φ.property.1.comp hs
  refine ⟨F, ?_, ?_⟩
  · have h := contDiffOn_convolution_right_with_param B isOpen_univ hC hZero hη.locallyIntegrable
      hg.contDiffOn
    rw [univ_prod_univ, contDiffOn_univ] at h
    have h' := h.comp hs
    simpa only [Function.comp_def, F, Prod.swap] using h'
  · let Emb (y : Vel d) : Vel d × Vel d := (y, 0)
    have hS : IsCompact (tsupport φ.val + Emb '' tsupport η) :=
      φ.property.2.isCompact.add (hηc.isCompact.image (continuous_id.prodMk continuous_const))
    apply HasCompactSupport.intro hS
    intro z hz
    change (∫ y : Vel d, η y * φ.val (translatePosition y z)) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    change η y * φ.val (translatePosition y z) = 0
    by_cases hy : η y = 0
    · rw [hy, zero_mul]
    have hy' : y ∈ tsupport η := subset_tsupport _ hy
    have hzero : φ.val (translatePosition y z) = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦
      hz (mem_add.2 ⟨translatePosition y z, hx, Emb y, ⟨y, hy', rfl⟩, by
        rcases z with ⟨x, v⟩
        simp [translatePosition, Emb, Prod.mk_add_mk]⟩)
    rw [hzero, mul_zero]

/-- The convolution of a test function in position as an integral. -/
theorem convolvePositionTest_apply {η : Vel d → ℝ} (hη : Integrable η volume)
    (hηc : HasCompactSupport η) (φ : phaseTestFunctions d) (z : Vel d × Vel d) :
    (convolvePositionTest η hη hηc φ).val z = ∫ y, η y * φ.val (translatePosition y z) :=
  rfl

/-- The convolution integrand `y ↦ η(y) φ(x - y, v)` is integrable. -/
theorem integrable_convolvePositionTest_integrand {η : Vel d → ℝ} (hη : Integrable η volume)
    (φ : phaseTestFunctions d) (z : Vel d × Vel d) :
    Integrable (fun y ↦ η y * φ.val (translatePosition y z)) volume := by
  obtain ⟨C, hC⟩ := φ.property.1.continuous.bounded_above_of_compact_support φ.property.2
  refine (hη.norm.mul_const C).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact hη.1.mul (φ.property.1.continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

/-- The pairing integrand `η(y) φ(x - y, v) w(x, v)` is integrable on `ℝᵈ × ℝ²ᵈ`. -/
private theorem integrable_convolutionPairing {η : Vel d → ℝ} (hη : Integrable η volume)
    (φ : phaseTestFunctions d) (w : L²) :
    Integrable (fun q : Vel d × (Vel d × Vel d) ↦
      η q.1 * (φ.val (translatePosition q.1 q.2) * w q.2))
      ((volume : Measure (Vel d)).prod (volume : Measure (Vel d × Vel d))) := by
  let μ : Measure (Vel d) := volume
  let ν : Measure (Vel d × Vel d) := volume
  let f (y : Vel d) (z : Vel d × Vel d) := φ.val (translatePosition y z) * w z
  let F (q : Vel d × (Vel d × Vel d)) := η q.1 * f q.1 q.2
  have hm : AEStronglyMeasurable F (μ.prod ν) := by
    have hf : Continuous (fun q : Vel d × (Vel d × Vel d) ↦ φ.val (translatePosition q.1 q.2)) :=
      φ.property.1.continuous.comp
        ((continuous_snd.fst.sub continuous_fst).prodMk continuous_snd.snd)
    exact (hη.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
      (hf.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable w).comp_quasiMeasurePreserving quasiMeasurePreserving_snd))
  have hs (y : Vel d) : MemLp (fun z ↦ φ.val (translatePosition y z)) 2 ν :=
    (memLp_phaseTest φ 2).comp_measurePreserving (translatePosition_measurePreserving μ y)
  have hi (y : Vel d) : Integrable (f y) ν := (hs y).integrable_mul (Lp.memLp w)
  refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun y ↦ (hi y).const_mul (η y), ?_⟩
  let C := ‖phaseTestL2 φ‖ * ‖w‖
  refine (hη.norm.mul_const C).mono' hm.norm.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
  have he : (hs y).toLp _ = τ y (phaseTestL2 φ) := by
    apply Lp.ext
    refine ((hs y).coeFn_toLp).trans ?_
    exact ((coeFn_phaseTestL2 φ).comp_tendsto
      (translatePosition_measurePreserving μ y).quasiMeasurePreserving.tendsto_ae).symm.trans
      (coeFn_translatePositionLp μ y _).symm
  change ‖∫ z, ‖η y * f y z‖ ∂ν‖ ≤ ‖η y‖ * C
  rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg (η y * f y z))]
  simp_rw [norm_mul (η y), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ = ⟪|(hs y).toLp _|, |w|⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs ((hs y).toLp _), Lp.coeFn_abs w, (hs y).coeFn_toLp]
        with z hzφ hzw hz
      rw [Real.inner_apply, hzφ, hzw, hz]
      simp only [f, norm_mul, Real.norm_eq_abs, mul_comm]
    _ ≤ C := by
      have hAbs (u : L²) : ‖|u|‖ = ‖u‖ := by
        simp only [Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
          ((Lp.coeFn_abs u).mono fun z hz ↦ by simp only [hz, Real.norm_eq_abs, abs_abs]))
      simpa only [hAbs, he, LinearIsometry.norm_map, C] using
        (real_inner_le_norm (|(hs y).toLp _|) (|w|))

/-- On embedded tests the pivot convolution is the pointwise convolution. -/
theorem phaseTestL2_convolvePositionTest {η : Vel d → ℝ} (hη : Integrable η volume)
    (hηc : HasCompactSupport η) (φ : phaseTestFunctions d) :
    convolvePositionL2 η hη (phaseTestL2 φ) = phaseTestL2 (convolvePositionTest η hη hηc φ) := by
  apply ext_inner_right ℝ
  intro w
  let L : L² →L[ℝ] ℝ := (innerSL ℝ).flip w
  change L (convolvePositionL2 η hη (phaseTestL2 φ)) = _
  rw [convolvePositionL2_apply, ← L.integral_comp_comm (integrable_convolvePositionL2 hη _)]
  have hp (y : Vel d) := translatePosition_measurePreserving (volume : Measure (Vel d)) y
  calc
    _ = ∫ y : Vel d, ∫ z : Vel d × Vel d, η y * (φ.val (translatePosition y z) * w z) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [L, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_translatePositionLp volume y (phaseTestL2 φ),
        (coeFn_phaseTestL2 φ).comp_tendsto (hp y).quasiMeasurePreserving.tendsto_ae] with z hz hz'
      rw [Real.inner_apply, hz, hz']
      rfl
    _ = ∫ z : Vel d × Vel d, ∫ y : Vel d, η y * (φ.val (translatePosition y z) * w z) :=
      integral_integral_swap (integrable_convolutionPairing hη φ w)
    _ = _ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_phaseTestL2 (convolvePositionTest η hη hηc φ)] with z hz
      simp only [Real.inner_apply, hz, convolvePositionTest_apply, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

/-- The transport derivative of a convolved test falls on the kernel:
`v·∇ₓ (η ⋆ₓ φ)(x, v) = ∫ Dη(y)[v] φ(x - y, v) dy`. -/
theorem transportDeriv_convolvePositionTest {η : Vel d → ℝ} (hη : Integrable η volume)
    (hη₁ : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (φ : phaseTestFunctions d)
    (z : Vel d × Vel d) :
    transportDeriv (convolvePositionTest η hη hηc φ).val z =
      ∫ y, fderiv ℝ η y z.2 * φ.val (translatePosition y z) := by
  let f (x : Vel d) := φ.val (x, z.2)
  have hfc : Continuous f := φ.property.1.continuous.comp (continuous_id.prodMk continuous_const)
  change fderiv ℝ (η ⋆[B, volume] f) z.1 z.2 = _
  rw [PDEResLib.fderiv_convolution_lsmul_apply_of_hasCompactSupport hη₁ hηc
    hfc.locallyIntegrable]
  rfl

/-- `Dη(y)[v] = Σᵢ vᵢ ∂ᵢη(y)`. -/
theorem fderiv_apply_eq_sum (η : Vel d → ℝ) (y v : Vel d) :
    fderiv ℝ η y v = ∑ i, v i * fderiv ℝ η y (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp [_root_.map_sum, map_smul]

end KineticTheory
