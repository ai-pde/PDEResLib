import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.MollifierPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.TransportTest

/-! # Spatial convolution preserves the compact physical test core

Convolution in position with a compactly supported integrable kernel maps compact smooth phase tests
to compact smooth phase tests. The velocity variable is treated as a parameter in Mathlib's
convolution smoothness theorem. This lets the regularization of `TransportRegularization.lean` act
on the test core as well as on the graph.

## Main definitions and results

* `compactPositionConvolution`: `φ ↦ (x, v) ↦ ∫ η(y) φ(x - y, v) dy`.
* `compactPositionConvolution_apply`.

## Implementation notes

The velocity variable is a parameter. The result is smooth in `(x, v)` by Mathlib's theorem on
convolutions depending smoothly on a parameter, with the kernel `η` integrable and compactly
supported.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff Convolution Pointwise

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "B" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Convolve a compact phase test in position, `(x, v) ↦ ∫ η(y) φ(x - y, v) dy`, treating velocity
as the parameter in the existing convolution smoothness theorem. The support of the result lies in
`tsupport η + tsupport φ` in position, so it is again compact. -/
def compactPositionConvolution (η : V → ℝ) (hη : Integrable η volume)
    (hηc : HasCompactSupport η) (φ : S) : S := by
  let g (v x : V) := (φ : Phase → ℝ) (x, v)
  let F (z : Phase) := (η ⋆[B, volume] g z.2) z.1
  let C := Prod.fst '' tsupport (φ : Phase → ℝ)
  have hC : IsCompact C := φ.property.2.isCompact.image continuous_fst
  have hZero (v x : V) (_ : v ∈ (univ : Set V)) (hx : x ∉ C) : g v x = 0 := by
    by_contra! h
    exact hx ⟨(x, v), subset_tsupport _ h, rfl⟩
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := φ.property.1.comp
    (contDiff_snd.prodMk contDiff_fst)
  refine ⟨F, ?_, ?_⟩
  · have h := contDiffOn_convolution_right_with_param B isOpen_univ hC hZero hη.locallyIntegrable
      hg.contDiffOn
    rw [univ_prod_univ, contDiffOn_univ] at h
    exact h.comp (contDiff_snd.prodMk contDiff_fst)
  · let Emb (y : V) : Phase := (y, 0)
    have hS : IsCompact (tsupport (φ : Phase → ℝ) + Emb '' tsupport η) :=
      φ.property.2.isCompact.add (hηc.isCompact.image (continuous_id.prodMk continuous_const))
    apply HasCompactSupport.intro hS
    intro z hz
    change (∫ y : V, η y * φ.val (shiftPosition y z)) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    change η y * φ.val (shiftPosition y z) = 0
    by_cases hy : η y = 0
    · rw [hy, zero_mul]
    have hy' : y ∈ tsupport η := subset_tsupport _ hy
    have hzero : φ.val (shiftPosition y z) = 0 := image_eq_zero_of_notMem_tsupport fun hx =>
      hz (mem_add.2 ⟨shiftPosition y z, hx, Emb y, ⟨y, hy', rfl⟩, by
        rcases z with ⟨x, v⟩
        simp [shiftPosition, Emb, Prod.mk_add_mk]⟩)
    rw [hzero, mul_zero]

/-- Pointwise formula for `compactPositionConvolution`. -/
theorem compactPositionConvolution_apply (η : V → ℝ) (hη : Integrable η volume)
    (hηc : HasCompactSupport η) (φ : S) (z : Phase) :
    (compactPositionConvolution η hη hηc φ : Phase → ℝ) z =
      ∫ y : V, η y * φ.val (shiftPosition y z) := rfl

/-- The convolution integrand `y ↦ η(y) φ(x - y, v)` is integrable. -/
private theorem integrable_compactPositionConvolutionIntegrand (η : V → ℝ)
    (hη : Integrable η volume) (φ : S) (z : Phase) :
    Integrable (fun y => η y * φ.val (shiftPosition y z)) volume := by
  obtain ⟨C, hC⟩ := φ.property.1.continuous.bounded_above_of_compact_support φ.property.2
  refine (hη.norm.mul_const C).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact hη.1.mul (φ.property.1.continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable
  · change ‖η y * φ.val (shiftPosition y z)‖ ≤ ‖η y‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

end KineticTheory.Boltzmann.AMUXY.JFA
