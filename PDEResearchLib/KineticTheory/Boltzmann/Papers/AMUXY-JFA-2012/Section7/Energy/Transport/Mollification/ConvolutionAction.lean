import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.CompactConvolution

/-! # Exact action of the spatial convolution on the compact core

On the image of a compact test in the collision graph, the Bochner convolution `positionConvolution`
agrees with the pointwise convolution `compactPositionConvolution`. So the regularization maps the
embedded test core into itself, as `TestedEnergy.lean` requires.

## Main result

* `positionConvolution_smoothGraphLinear`.

## Proof outline

Both sides are elements of the order-zero collision graph, which is determined by its `L²`
coordinate. The `L²` coordinate of the Bochner convolution is `∫ η(y) τ_y φ dy` in `L²`. Pairing it
with an arbitrary `v ∈ L²(ℝ⁶)` and using Fubini (`integrable_convolutionPairing`) gives the pairing
of the pointwise convolution with `v`.
-/

open Filter MeasureTheory MeasureTheory.Measure PDEResLib Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "X" => smoothCollisionCore
local notation "J" => plainFieldL2

/-- The integrand `η(y) φ(x - y, v) w(x, v)` is integrable on `ℝ³ × ℝ⁶`, which is needed to swap the
Bochner integral with the pairing. -/
private theorem integrable_convolutionPairing (η : V → ℝ) (hη : Integrable η volume)
    (φ : X) (v : H) :
    Integrable (fun q : V × Phase => η q.1 * ((φ.val (shiftPosition q.1 q.2)) * v q.2))
      ((volume : Measure V).prod (volume : Measure Phase)) := by
  let μ : Measure V := volume
  let ν : Measure Phase := volume
  let f (y : V) (z : Phase) := φ.val (shiftPosition y z) * v z
  let F (q : V × Phase) := η q.1 * f q.1 q.2
  have hm : AEStronglyMeasurable F (μ.prod ν) := by
    have hf : Continuous (fun q : V × Phase => φ.val (shiftPosition q.1 q.2)) :=
      φ.property.1.continuous.comp
        ((continuous_snd.fst.sub continuous_fst).prodMk continuous_snd.snd)
    exact (hη.1.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
      (hf.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving quasiMeasurePreserving_snd))
  have hs (y : V) : MemLp (fun z => φ.val (shiftPosition y z)) 2 ν :=
    ((compactCoreSchwartz φ).memLp 2 ν).comp_measurePreserving
      (shiftPosition_measurePreserving μ y)
  have hi (y : V) : Integrable (f y) ν := (hs y).integrable_mul (Lp.memLp v)
  refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun y => (hi y).const_mul (η y), ?_⟩
  let C := ‖(compactCoreSchwartz φ).toLp 2 ν‖ * ‖v‖
  refine (hη.norm.mul_const C).mono' hm.norm.integral_prod_right' (ae_of_all _ fun y => ?_)
  have he : (hs y).toLp _ = positionShiftLp μ y ((compactCoreSchwartz φ).toLp 2 ν) := by
    apply Lp.ext
    refine ((hs y).coeFn_toLp).trans ?_
    exact (((compactCoreSchwartz φ).coeFn_toLp 2 ν).comp_tendsto
      (shiftPosition_measurePreserving μ y).quasiMeasurePreserving.tendsto_ae).symm.trans
      (Lp.coeFn_compMeasurePreserving _ (shiftPosition_measurePreserving μ y)).symm
  change ‖∫ z, ‖η y * f y z‖ ∂ν‖ ≤ ‖η y‖ * C
  rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg (η y * f y z))]
  simp_rw [norm_mul (η y), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ = ⟪|(hs y).toLp _|, |v|⟫ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs ((hs y).toLp _), Lp.coeFn_abs v, (hs y).coeFn_toLp]
        with z hzφ hzv hz
      rw [Real.inner_apply, hzφ, hzv, hz]
      simp only [f, norm_mul, Real.norm_eq_abs, mul_comm]
    _ ≤ C := by
      have hAbs (u : H) : ‖|u|‖ = ‖u‖ := by
        simp only [Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          ((Lp.coeFn_abs u).mono fun z hz => by simp only [hz, Real.norm_eq_abs, abs_abs]))
      simpa only [hAbs, he, LinearIsometry.norm_map, C] using
        (real_inner_le_norm (|(hs y).toLp _|) (|v|))

/-- The Bochner integral of translated graph elements agrees with the ordinary convolution when the
graph element comes from a compact test. -/
theorem positionConvolution_smoothGraphLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {η : V → ℝ} (hη : Integrable η volume)
    (hηc : HasCompactSupport η) (φ : X) :
    positionConvolution K η hη (hK.smoothGraphLinear 0 0 0 φ) =
      hK.smoothGraphLinear 0 0 0 (compactPositionConvolution η hη hηc φ) := by
  let u := hK.smoothGraphLinear 0 0 0 φ
  let w := hK.smoothGraphLinear 0 0 0 (compactPositionConvolution η hη hηc φ)
  have hφ := (hK.smoothGraphLinear_spec 0 0 0 φ).1
  have hw := (hK.smoothGraphLinear_spec 0 0 0
    (compactPositionConvolution η hη hηc φ)).1
  have hJu : J K u =ᵐ[volume] φ.val := (plainFieldL2_representative u).eventuallyEq.trans hφ
  have hJw : J K w =ᵐ[volume] (compactPositionConvolution η hη hηc φ).val :=
    (plainFieldL2_representative w).eventuallyEq.trans hw
  apply plainFieldL2_injective K
  apply ext_inner_right ℝ
  intro v
  let L : PlainCollisionGraph K →L[ℝ] ℝ := ((innerSL ℝ).flip v).comp (J K)
  change L (positionConvolution K η hη u) = ⟪J K w, v⟫
  rw [positionConvolution_apply, ← L.integral_comp_comm (integrable_positionConvolution hη u)]
  calc
    _ = ∫ y : V, ∫ z : Phase, η y * (φ.val (shiftPosition y z) * v z) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      dsimp only
      rw [map_smul]
      change η y * ⟪J K (plainPositionShift K y u), v⟫ = _
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul, plainFieldL2_plainPositionShift]
      apply integral_congr_ae
      have hp := shiftPosition_measurePreserving (volume : Measure V) y
      filter_upwards [Lp.coeFn_compMeasurePreserving (J K u) hp,
        hJu.comp_tendsto hp.quasiMeasurePreserving.tendsto_ae] with z hz hz'
      change η y * ⟪positionShiftLp volume y (J K u) z, v z⟫ = _
      change positionShiftLp volume y (J K u) z = J K u (shiftPosition y z) at hz
      change J K u (shiftPosition y z) = φ.val (shiftPosition y z) at hz'
      rw [Real.inner_apply, hz, hz']
    _ = ∫ z : Phase, ∫ y : V, η y * (φ.val (shiftPosition y z) * v z) :=
      integral_integral_swap (integrable_convolutionPairing η hη φ v)
    _ = _ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJw] with z hz
      simp only [Real.inner_apply, hz, compactPositionConvolution_apply, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)

end KineticTheory.Boltzmann.AMUXY.JFA
