import PDEResLib.KineticTheory.Transport.WeakSolutions.Operators.PositionShift

/-!
# Convolution in position

Convolution in position `u ↦ ∫ η(h) τ_h u dh` with an integrable kernel, defined for any strongly
continuous family of linear isometries `τ` indexed by positions as a Bochner average
(`translationAverage`), and on the phase pivot `L²(ℝᵈ × ℝᵈ)` for the translations of
`PositionShift.lean` (`convolvePositionL2`). For a normalized bump the average is a contraction,
and it converges strongly to the identity as the support shrinks, without any position
derivatives. On the pivot, convolutions commute with translations, with every operator commuting
with translations, and with each other; the adjoint is the convolution with the reflected kernel,
so even kernels give self-adjoint and odd kernels skew-adjoint operators.

## Main definitions and results

* `translationAverage`, `norm_translationAverage_normed_le`, `tendsto_translationAverage_normed`.
* `convolvePositionL2`, `map_convolvePositionL2`, `convolvePositionL2_comm`,
  `inner_convolvePositionL2_even`, `inner_convolvePositionL2_odd`, `fderiv_neg_of_even`.

## Implementation notes

Generalized from the `d = 3` mollification of the AMUXY JFA formalization (`SpatialMollifier`,
`ConvolutionSymmetry`), with the collision graph replaced by an arbitrary Banach space.
-/

open Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

section Averaging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (τ : Vel d → E →ₗᵢ[ℝ] E) (hτ : ∀ u, Continuous (fun y ↦ τ y u))

include hτ in
/-- `h ↦ η(h) τ_h u` is Bochner integrable for an integrable kernel and an isometric family. -/
theorem integrable_translationAverage {η : Vel d → ℝ} (hη : Integrable η volume) (u : E) :
    Integrable (fun y ↦ η y • τ y u) volume := by
  refine (hη.norm.mul_const ‖u‖).mono (hη.1.smul (hτ u).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y ↦ by
    rw [norm_smul, LinearIsometry.norm_map,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg (η y)) (norm_nonneg u))]

/-- The average `u ↦ ∫ η(h) τ_h u dh` of an isometric translation family, a bounded operator. -/
def translationAverage (η : Vel d → ℝ) (hη : Integrable η volume) : E →L[ℝ] E := by
  let F : E →ₗ[ℝ] E :=
    { toFun := fun u ↦ ∫ y, η y • τ y u
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        exact integral_add (integrable_translationAverage τ hτ hη u)
          (integrable_translationAverage τ hτ hη v)
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, map_smul, smul_comm (η _) c, integral_smul] }
  refine F.mkContinuous (∫ y, ‖η y‖) fun u ↦ ?_
  change ‖∫ y, η y • τ y u‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const, le_refl]

/-- `translationAverage τ hτ η hη u = ∫ η(y) τ_y u dy`. -/
theorem translationAverage_apply {η : Vel d → ℝ} (hη : Integrable η volume) (u : E) :
    translationAverage τ hτ η hη u = ∫ y, η y • τ y u := rfl

/-- Averaging with a normalized bump is a contraction. -/
theorem norm_translationAverage_normed_le (φ : ContDiffBump (0 : Vel d)) (u : E) :
    ‖translationAverage τ hτ (φ.normed volume) φ.integrable_normed u‖ ≤ ‖u‖ := by
  change ‖∫ y, φ.normed volume y • τ y u‖ ≤ ‖u‖
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, LinearIsometry.norm_map, Real.norm_of_nonneg (φ.nonneg_normed _),
    integral_mul_const, φ.integral_normed, one_mul, le_refl]

/-- `(average of u) - u = ∫ η(h) (τ_h u - u) dh` for a normalized bump. -/
private theorem translationAverage_normed_sub [CompleteSpace E] (φ : ContDiffBump (0 : Vel d))
    (u : E) :
    translationAverage τ hτ (φ.normed volume) φ.integrable_normed u - u =
      ∫ y, φ.normed volume y • (τ y u - u) := by
  change (∫ y, φ.normed volume y • τ y u) - u = _
  calc
    _ = (∫ y, φ.normed volume y • τ y u) - (∫ y, φ.normed volume y • u) := by
      rw [φ.integral_normed_smul volume u]
    _ = _ := by
      rw [← integral_sub (integrable_translationAverage τ hτ φ.integrable_normed u)
        (φ.integrable_normed.smul_const u)]
      simp only [smul_sub]

/-- Averages over shrinking normalized bumps converge to `u` when `τ_0 u = u`. -/
theorem tendsto_translationAverage_normed [CompleteSpace E] (u : E) (hzero : τ 0 u = u)
    {φ : ℕ → ContDiffBump (0 : Vel d)} (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ translationAverage τ hτ ((φ n).normed volume)
      (φ n).integrable_normed u) atTop (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  have hτ₀ : Tendsto (fun y ↦ τ y u) (𝓝 0) (𝓝 u) := by
    have ht := (hτ u).continuousAt (x := (0 : Vel d))
    change Tendsto (fun y ↦ τ y u) (𝓝 0) (𝓝 (τ 0 u)) at ht
    rwa [hzero] at ht
  have hn := Metric.tendsto_nhds.1 (tendsto_iff_norm_sub_tendsto_zero.1 hτ₀) (ε / 2) hε'
  obtain ⟨δ, hδ, hloc⟩ := Metric.eventually_nhds_iff.1 hn
  filter_upwards [Metric.tendsto_nhds.1 hφ δ hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (φ n).rOut_pos] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), translationAverage_normed_sub]
  refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hε)
  calc
    _ ≤ ∫ y, (φ n).normed volume y * (ε / 2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((φ n).integrable_normed.mul_const _) (ae_of_all _ fun y ↦ ?_)
      change ‖(φ n).normed volume y • (τ y u - u)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
      by_cases hy : y ∈ Function.support ((φ n).normed (volume : Measure (Vel d)))
      · rw [(φ n).support_normed_eq] at hy
        have he := hloc ((Metric.mem_ball.1 hy).trans hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at he
        exact mul_le_mul_of_nonneg_left he.le ((φ n).nonneg_normed y)
      · have he : (φ n).normed volume y = 0 := Function.notMem_support.1 hy
        simp only [he, zero_mul, le_rfl]
    _ = ε / 2 := by rw [integral_mul_const, (φ n).integral_normed, one_mul]

end Averaging

/-! ### Convolution on the phase pivot -/

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))
local notation "τ" => translatePositionLp (E := ℝ) (volume : Measure (Vel d))

/-- Translations are strongly continuous on the phase pivot. -/
theorem continuous_translatePositionL2 (u : L²) : Continuous (fun y ↦ τ y u) :=
  continuous_translatePositionLp (volume : Measure (Vel d)) u

/-- Convolution in position on the phase pivot, `u ↦ ∫ η(y) τ_y u dy`. -/
def convolvePositionL2 (η : Vel d → ℝ) (hη : Integrable η volume) : L² →L[ℝ] L² :=
  translationAverage τ continuous_translatePositionL2 η hη

/-- The convolution in position is the average of the translates. -/
theorem convolvePositionL2_apply {η : Vel d → ℝ} (hη : Integrable η volume) (u : L²) :
    convolvePositionL2 η hη u = ∫ y, η y • τ y u := rfl

/-- The integrand of the convolution in position is integrable. -/
theorem integrable_convolvePositionL2 {η : Vel d → ℝ} (hη : Integrable η volume) (u : L²) :
    Integrable (fun y ↦ η y • τ y u) volume :=
  integrable_translationAverage τ continuous_translatePositionL2 hη u

/-- Mollification on the pivot is a contraction. -/
theorem norm_convolvePositionL2_normed_le (φ : ContDiffBump (0 : Vel d)) (u : L²) :
    ‖convolvePositionL2 (φ.normed volume) φ.integrable_normed u‖ ≤ ‖u‖ :=
  norm_translationAverage_normed_le τ continuous_translatePositionL2 φ u

/-- Mollification on the pivot converges strongly to the identity as the bump shrinks. -/
theorem tendsto_convolvePositionL2_normed (u : L²)
    {φ : ℕ → ContDiffBump (0 : Vel d)} (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ convolvePositionL2 ((φ n).normed volume) (φ n).integrable_normed u)
      atTop (𝓝 u) :=
  tendsto_translationAverage_normed τ continuous_translatePositionL2 u
    (translatePositionLp_zero volume u) hφ

/-- A bounded map commuting with each position translation commutes with position convolution. -/
theorem map_convolvePositionL2 {η : Vel d → ℝ} (hη : Integrable η volume)
    (M : L² →L[ℝ] L²) (hM : ∀ y u, M (τ y u) = τ y (M u)) (u : L²) :
    M (convolvePositionL2 η hη u) = convolvePositionL2 η hη (M u) := by
  rw [convolvePositionL2_apply, convolvePositionL2_apply,
    ← M.integral_comp_comm (integrable_convolvePositionL2 hη u)]
  simp only [map_smul, hM]

/-- Position convolution commutes with position translation. -/
theorem convolvePositionL2_translate {η : Vel d → ℝ} (hη : Integrable η volume)
    (y : Vel d) (u : L²) :
    convolvePositionL2 η hη (τ y u) = τ y (convolvePositionL2 η hη u) := by
  symm
  apply map_convolvePositionL2 hη (τ y).toContinuousLinearMap
  intro x u
  change τ y (τ x u) = τ x (τ y u)
  rw [← translatePositionLp_add volume y x, ← translatePositionLp_add volume x y, add_comm y x]

/-- Position convolutions commute. -/
theorem convolvePositionL2_comm {η κ : Vel d → ℝ}
    (hη : Integrable η volume) (hκ : Integrable κ volume) (u : L²) :
    convolvePositionL2 η hη (convolvePositionL2 κ hκ u) =
      convolvePositionL2 κ hκ (convolvePositionL2 η hη u) :=
  map_convolvePositionL2 hκ _ (convolvePositionL2_translate hη) u

/-- The adjoint of a convolution is the convolution with the reflected kernel. -/
theorem inner_convolvePositionL2 {η : Vel d → ℝ}
    (hη : Integrable η volume) (hη' : Integrable (fun y ↦ η (-y)) volume) (u v : L²) :
    ⟪convolvePositionL2 η hη u, v⟫ = ⟪u, convolvePositionL2 _ hη' v⟫ := by
  let L := (innerSL ℝ).flip v
  let R := innerSL ℝ u
  change L (convolvePositionL2 η hη u) = R (convolvePositionL2 _ hη' v)
  rw [convolvePositionL2_apply, convolvePositionL2_apply,
    ← L.integral_comp_comm (integrable_convolvePositionL2 hη u),
    ← R.integral_comp_comm (integrable_convolvePositionL2 hη' v)]
  have hp := (measurePreserving_neg (volume : Measure (Vel d))).integral_comp'
    (f := MeasurableEquiv.neg (Vel d)) (g := fun y ↦ η (-y) * ⟪u, τ y v⟫)
  simp only [map_smul, smul_eq_mul, L, R, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  calc
    _ = ∫ y : Vel d, η y * ⟪u, τ (-y) v⟫ :=
      integral_congr_ae (ae_of_all _ fun y ↦
        congrArg (η y * ·) (inner_translatePositionLp y u v))
    _ = _ := by simpa only [MeasurableEquiv.neg_apply, neg_neg] using hp

/-- Convolution with an even kernel is self-adjoint. -/
theorem inner_convolvePositionL2_even {η : Vel d → ℝ} (hη : Integrable η volume)
    (he : ∀ y, η (-y) = η y) (u v : L²) :
    ⟪convolvePositionL2 η hη u, v⟫ = ⟪u, convolvePositionL2 η hη v⟫ := by
  have hη' : Integrable (fun y ↦ η (-y)) volume :=
    (measurePreserving_neg (volume : Measure (Vel d))).integrable_comp_of_integrable hη
  rw [inner_convolvePositionL2 hη hη', convolvePositionL2_apply hη' v,
    convolvePositionL2_apply hη v]
  simp only [he]

/-- Convolution with an odd kernel is skew-adjoint. -/
theorem inner_convolvePositionL2_odd {η : Vel d → ℝ} (hη : Integrable η volume)
    (he : ∀ y, η (-y) = -η y) (u v : L²) :
    ⟪convolvePositionL2 η hη u, v⟫ = -⟪u, convolvePositionL2 η hη v⟫ := by
  have hη' : Integrable (fun y ↦ η (-y)) volume :=
    (measurePreserving_neg (volume : Measure (Vel d))).integrable_comp_of_integrable hη
  rw [inner_convolvePositionL2 hη hη', convolvePositionL2_apply hη' v,
    convolvePositionL2_apply hη v]
  simp only [he, neg_smul, integral_neg, inner_neg_right]

/-- The directional derivative of an even differentiable kernel is odd. -/
theorem fderiv_neg_of_even {η : Vel d → ℝ} (hη : Differentiable ℝ η)
    (he : ∀ y, η (-y) = η y) (y e : Vel d) :
    fderiv ℝ η (-y) e = -fderiv ℝ η y e := by
  have hd := ((hη (-y)).hasFDerivAt.comp y (ContinuousLinearMap.id ℝ (Vel d)).hasFDerivAt.neg)
  have hfun : η ∘ (Neg.neg : Vel d → Vel d) = η := funext he
  rw [hfun] at hd
  have h := congrArg (fun L : Vel d →L[ℝ] ℝ ↦ L e) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h
  rw [h, neg_neg]

/-- Each directional derivative of a compactly supported `C¹` kernel is integrable. -/
theorem integrable_fderiv_apply {η : Vel d → ℝ} (hη₁ : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (e : Vel d) :
    Integrable (fun y ↦ fderiv ℝ η y e) volume := by
  have h := (hη₁.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))
  exact h.integrable_of_hasCompactSupport
    ((hηc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : Vel d →L[ℝ] ℝ ↦ A e) rfl)

end KineticTheory
