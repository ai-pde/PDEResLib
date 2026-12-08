import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.SpatialTranslation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Convolution in position in the collision energy norm

Spatial convolution `u ↦ ∫ η(h) τ_h u dh` with an integrable kernel, defined on the order-zero
collision graph `B⁰` and on `L²(ℝ⁶)` as a Bochner average of the translations of
`SpatialTranslation.lean`. For a normalized bump `η`, the convolution is a contraction. It converges
strongly to the identity as the support shrinks, without requiring any spatial derivatives of `u`.

## Main definitions and results

* `positionConvolution`, `positionConvolutionL2`: the convolution on `B⁰` and on `L²(ℝ⁶)`.
* `positionMollifier`: the normalized bump case, with `norm_positionMollifier_le` and
  `tendsto_positionMollifier`.
* `plainFieldL2_positionConvolution`: the two convolutions agree under the embedding.
-/

open Filter MeasureTheory PDEResLib Set
open scoped Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => PlainCollisionGraph

section Averaging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (shift : V → E →ₗᵢ[ℝ] E) (hshift : ∀ u, Continuous (fun y => shift y u))

/-! ### Averages of an isometric translation family

In this section `shift` is a family of linear isometries of a Banach space `E` indexed by positions,
and the average is `∫ η(h) shift_h u dh`.
-/

include hshift in
omit [CompleteSpace E] in
/-- `h ↦ η(h) τ_h u` is Bochner integrable for an integrable kernel and an isometric family `τ`. -/
private theorem integrable_shiftAverage {η : V → ℝ}
    (hη : Integrable η volume) (u : E) :
    Integrable (fun y => η y • shift y u) volume := by
  refine (hη.norm.mul_const ‖u‖).mono (hη.1.smul (hshift u).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by
    rw [norm_smul, LinearIsometry.norm_map,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg (η y)) (norm_nonneg u))]

/-- The average `u ↦ ∫ η(h) τ_h u dh` of an isometric translation family, as a bounded operator. -/
private def shiftAverage (η : V → ℝ) (hη : Integrable η volume) : E →L[ℝ] E := by
  let F : E →ₗ[ℝ] E :=
    { toFun := fun u => ∫ y, η y • shift y u
      map_add' := fun u v => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_shiftAverage shift hshift hη u)
          (integrable_shiftAverage shift hshift hη v)
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, map_smul, smul_comm (η _) c, integral_smul] }
  refine F.mkContinuous (∫ y, ‖η y‖) fun u => ?_
  change ‖∫ y, η y • shift y u‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const, le_refl]

/-- Averaging with a normalized bump is a contraction. -/
private theorem norm_shiftAverage_normed_le (φ : ContDiffBump (0 : V)) (u : E) :
    ‖shiftAverage shift hshift (φ.normed volume) φ.integrable_normed u‖ ≤ ‖u‖ := by
  change ‖∫ y, φ.normed volume y • shift y u‖ ≤ ‖u‖
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, LinearIsometry.norm_map, Real.norm_of_nonneg (φ.nonneg_normed _),
    integral_mul_const, φ.integral_normed, one_mul, le_refl]

/-- `(average of u) - u = ∫ η(h) (τ_h u - u) dh` for a normalized bump. -/
private theorem shiftAverage_normed_sub (φ : ContDiffBump (0 : V)) (u : E) :
    shiftAverage shift hshift (φ.normed volume) φ.integrable_normed u - u =
      ∫ y, φ.normed volume y • (shift y u - u) := by
  change (∫ y, φ.normed volume y • shift y u) - u = _
  calc
    _ = (∫ y, φ.normed volume y • shift y u) - (∫ y, φ.normed volume y • u) := by
      rw [φ.integral_normed_smul volume u]
    _ = _ := by
      rw [← integral_sub (integrable_shiftAverage shift hshift φ.integrable_normed u)
        (φ.integrable_normed.smul_const u)]
      simp only [smul_sub]

/-- Averages over shrinking normalized bumps converge to `u` when the family is strongly continuous
at zero. -/
private theorem tendsto_shiftAverage_normed (u : E) (hzero : shift 0 u = u)
    {φ : ℕ → ContDiffBump (0 : V)} (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => shiftAverage shift hshift ((φ n).normed volume)
      (φ n).integrable_normed u) atTop (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  have hshift₀ : Tendsto (fun y => shift y u) (𝓝 0) (𝓝 u) := by
    have ht := (hshift u).continuousAt (x := (0 : V))
    change Tendsto (fun y => shift y u) (𝓝 0) (𝓝 (shift 0 u)) at ht
    rwa [hzero] at ht
  have hn := Metric.tendsto_nhds.1
    (tendsto_iff_norm_sub_tendsto_zero.1 hshift₀) (ε / 2) hε'
  obtain ⟨δ, hδ, hloc⟩ := Metric.eventually_nhds_iff.1 hn
  filter_upwards [Metric.tendsto_nhds.1 hφ δ hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (φ n).rOut_pos] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), shiftAverage_normed_sub]
  refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hε)
  calc
    _ ≤ ∫ y, (φ n).normed volume y * (ε / 2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((φ n).integrable_normed.mul_const _) (ae_of_all _ fun y => ?_)
      change ‖(φ n).normed volume y • (shift y u - u)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
      by_cases hy : y ∈ Function.support ((φ n).normed (volume : Measure V))
      · rw [(φ n).support_normed_eq] at hy
        have he := hloc ((Metric.mem_ball.1 hy).trans hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at he
        exact mul_le_mul_of_nonneg_left he.le ((φ n).nonneg_normed y)
      · have he : (φ n).normed volume y = 0 := Function.notMem_support.1 hy
        simp only [he, zero_mul, le_rfl]
    _ = ε / 2 := by rw [integral_mul_const, (φ n).integral_normed, one_mul]

end Averaging

/-! ### Convolution on the collision graph -/

/-- The graph-valued integrand `h ↦ η(h) τ_h u` defining spatial convolution is integrable. -/
theorem integrable_positionConvolution {K : CollisionKernel 3} {η : V → ℝ}
    (hη : Integrable η volume) (u : W K) :
    Integrable (fun h => η h • plainPositionShift K h u) volume :=
  integrable_shiftAverage (plainPositionShift K) continuous_plainPositionShift hη u

/-- Spatial convolution by an integrable kernel, defined by averaging the isometric translations on
the graph. -/
def positionConvolution (K : CollisionKernel 3) (η : V → ℝ) (hη : Integrable η volume) :
    W K →L[ℝ] W K :=
  shiftAverage (plainPositionShift K) continuous_plainPositionShift η hη

/-- `positionConvolution K η u = ∫ η(h) τ_h u dh`. -/
theorem positionConvolution_apply {K : CollisionKernel 3} {η : V → ℝ}
    (hη : Integrable η volume) (u : W K) :
    positionConvolution K η hη u = ∫ h, η h • plainPositionShift K h u := rfl

/-- The normalized compactly supported smooth convolution in position. It is contractive in the
order-zero collision graph. -/
def positionMollifier (K : CollisionKernel 3) (φ : ContDiffBump (0 : V)) : W K →L[ℝ] W K :=
  positionConvolution K (φ.normed volume) φ.integrable_normed

/-- The position mollifier is a contraction. -/
theorem norm_positionMollifier_le {K : CollisionKernel 3} (φ : ContDiffBump (0 : V)) (u : W K) :
    ‖positionMollifier K φ u‖ ≤ ‖u‖ :=
  norm_shiftAverage_normed_le (plainPositionShift K) continuous_plainPositionShift φ u

/-- Shrinking the position convolution kernel gives strong convergence in the collision graph,
without demanding any position derivatives. It is the abstract statement
`tendsto_shiftAverage_normed` for the strongly continuous translation group of `B⁰`. -/
theorem tendsto_positionMollifier {K : CollisionKernel 3} (u : W K)
    {φ : ℕ → ContDiffBump (0 : V)} (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => positionMollifier K (φ n) u) atTop (𝓝 u) :=
  tendsto_shiftAverage_normed (plainPositionShift K) continuous_plainPositionShift u
    (plainPositionShift_zero u) hφ

local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2
local notation "τ" => positionShiftLp (E := ℝ) (volume : Measure V)

/-! ### Convolution on the phase pivot -/

/-- Translations are strongly continuous on the phase pivot. -/
private theorem continuous_pivotShift (u : H) : Continuous (fun y => τ y u) :=
  continuous_positionShiftLp (volume : Measure V) u

/-- The same position convolution on the ordinary phase pivot `L²(ℝ⁶)`. -/
def positionConvolutionL2 (η : V → ℝ) (hη : Integrable η volume) : H →L[ℝ] H :=
  shiftAverage τ continuous_pivotShift η hη

/-- `positionConvolutionL2 η u = ∫ η(y) τ_y u dy`. -/
theorem positionConvolutionL2_apply {η : V → ℝ} (hη : Integrable η volume) (u : H) :
    positionConvolutionL2 η hη u = ∫ y, η y • τ y u := rfl

/-- The pivot-valued integrand of `positionConvolutionL2` is integrable. -/
theorem integrable_positionConvolutionL2 {η : V → ℝ} (hη : Integrable η volume) (u : H) :
    Integrable (fun y => η y • τ y u) volume :=
  integrable_shiftAverage τ continuous_pivotShift hη u

/-- The pivot and graph integrals agree under the continuous embedding. -/
theorem plainFieldL2_positionConvolution {K : CollisionKernel 3}
    {η : V → ℝ} (hη : Integrable η volume) (u : W K) :
    J K (positionConvolution K η hη u) = positionConvolutionL2 η hη (J K u) := by
  rw [positionConvolution_apply hη u, ← (J K).integral_comp_comm
    (integrable_positionConvolution hη u), positionConvolutionL2_apply hη (J K u)]
  simp only [map_smul, plainFieldL2_plainPositionShift]

/-- Mollification on the pivot converges strongly to the identity as the bump shrinks. -/
theorem tendsto_positionMollifierL2 (u : H)
    {φ : ℕ → ContDiffBump (0 : V)} (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => positionConvolutionL2 ((φ n).normed volume) (φ n).integrable_normed u)
      atTop (𝓝 u) :=
  tendsto_shiftAverage_normed τ continuous_pivotShift u
    (positionShiftLp_zero volume u) hφ

/-- Mollification on the pivot is a contraction. -/
theorem norm_positionMollifierL2_le (φ : ContDiffBump (0 : V)) (u : H) :
    ‖positionConvolutionL2 (φ.normed volume) φ.integrable_normed u‖ ≤ ‖u‖ :=
  norm_shiftAverage_normed_le τ continuous_pivotShift φ u

end KineticTheory.Boltzmann.AMUXY.JFA
