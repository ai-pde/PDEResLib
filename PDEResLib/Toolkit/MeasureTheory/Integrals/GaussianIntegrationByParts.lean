import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Integration by parts for the standard Gaussian measure

The standard Gaussian measure `γ` of a finite-dimensional Euclidean space has the density
`(2π)^{-n/2} exp(-|x|²/2)`. Since the gradient of the density is `-x` times the density, every
function `g` with bounded derivative satisfies `∫ ⟪x, v⟫ g dγ = ∫ ∂_v g dγ`.

## Main results

* `stdGaussian_eq_withDensity`: the density.
* `integral_inner_mul_stdGaussian`: **Gaussian integration by parts** (Stein's identity).
* `integral_fderiv_affine_stdGaussian`: integration by parts along affine maps.
-/

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The density of the standard Gaussian measure. -/
def gaussianDensity (x : E) : ℝ :=
  (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density is positive. -/
theorem gaussianDensity_pos (x : E) : 0 < gaussianDensity x := by
  unfold gaussianDensity; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density is smooth. -/
theorem contDiff_gaussianDensity {n : WithTop ℕ∞} : ContDiff ℝ n (gaussianDensity (E := E)) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

/-- **The standard Gaussian measure has the density** `(2π)^{-n/2} exp(-|x|²/2)`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity x) := by
  have hint : Integrable (gaussianDensity (E := E)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (1 / 2 : ℂ)) (by norm_num)
      0 (0 : E)).norm
    refine (h.congr (.of_forall fun y ↦ ?_)).const_mul _
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  have : IsFiniteMeasure (volume.withDensity fun x : E ↦ ENNReal.ofReal (gaussianDensity x)) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by unfold gaussianDensity; fun_prop) (by simp)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (1 / 2 : ℂ)) (by norm_num)
    Complex.I t
  have hc : (((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (Real.pi / (1 / 2 : ℂ)) ^ (finrank ℝ E / 2 : ℂ) = 1 := by
    rw [show (Real.pi / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (finrank ℝ E / 2 : ℂ) = ((finrank ℝ E / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    simp [neg_div]
  calc Complex.exp (-‖t‖ ^ 2 / 2) = ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) *
        ∫ v : E, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
        rw [h, ← mul_assoc, hc, one_mul, Complex.I_sq]
        ring_nf
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        beta_reduce
        rw [ENNReal.toReal_ofReal (gaussianDensity_pos x).le, gaussianDensity, Complex.real_smul,
          Complex.exp_add, real_inner_comm x t, mul_comm Complex.I]
        push_cast
        ring

/-- Integrals with respect to the standard Gaussian measure. -/
theorem integral_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) :
    ∫ x, g x ∂stdGaussian E = ∫ x, gaussianDensity x • g x := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (by unfold gaussianDensity; fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (gaussianDensity_pos _).le]

/-- Integrability with respect to the standard Gaussian measure. -/
theorem integrable_stdGaussian_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} : Integrable g (stdGaussian E) ↔ Integrable fun x ↦ gaussianDensity x • g x := by
  rw [stdGaussian_eq_withDensity, integrable_withDensity_iff_integrable_smul'
    (by unfold gaussianDensity; fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (gaussianDensity_pos _).le]

/-- **Gaussian integration by parts**: `∫ ⟪x, v⟫ g dγ = ∫ ∂_v g dγ`. -/
theorem integral_inner_mul_stdGaussian {g : E → ℝ} (hg : Differentiable ℝ g) (v : E)
    (h0 : Integrable g (stdGaussian E)) (h1 : Integrable (fun x ↦ ⟪x, v⟫ * g x) (stdGaussian E))
    (h2 : Integrable (fun x ↦ fderiv ℝ g x v) (stdGaussian E)) :
    ∫ x, ⟪x, v⟫ * g x ∂stdGaussian E = ∫ x, fderiv ℝ g x v ∂stdGaussian E := by
  have hd : ∀ x : E, fderiv ℝ gaussianDensity x v = -(gaussianDensity x * ⟪x, v⟫) := fun x ↦ by
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).exp).const_mul
      ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2))
    refine (congrArg (· v) h.fderiv).trans ?_
    simp [gaussianDensity]
    ring
  rw [integral_stdGaussian, integral_stdGaussian]
  rw [integrable_stdGaussian_iff] at h0 h1 h2
  simp only [smul_eq_mul] at h0 h1 h2 ⊢
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) ?_ h2 h0
    (fun x _ ↦ (contDiff_gaussianDensity (n := 1)).differentiable one_ne_zero x) fun x _ ↦ hg x]
  · simp only [hd, neg_mul, integral_neg, neg_neg, mul_assoc]
  · simpa only [hd, neg_mul, mul_assoc] using h1.fun_neg

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ}

/-- The differential of a `C¹` function with compact support is bounded. -/
theorem exists_norm_fderiv_le_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C :=
  (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)

/-- The product of a coordinate with a directional derivative along an affine map is integrable. -/
private theorem integrable_inner_mul_fderiv_affine (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (w : F) (Z : E →L[ℝ] F) (v : E) (a : F) :
    Integrable (fun x ↦ ⟪x, v⟫ * fderiv ℝ g (w + Z x) a) (stdGaussian E) := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport hg hgc
  have hx : Integrable (fun x : E ↦ ⟪x, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v
  exact hx.mul_bdd (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
    continuous_const).aestronglyMeasurable
      (.of_forall fun x ↦ ContinuousLinearMap.le_of_opNorm_le _ (hC (w + Z x)) a)

/-- Integration by parts of a directional derivative along an affine map. -/
private theorem integral_inner_mul_fderiv_affine (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (w : F) (Z : E →L[ℝ] F) (v : E) (a : F) :
    ∫ x, ⟪x, v⟫ * fderiv ℝ g (w + Z x) a ∂stdGaussian E =
      ∫ x, fderiv ℝ (fderiv ℝ g) (w + Z x) (Z v) a ∂stdGaussian E := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h2 := h1.continuous_fderiv one_ne_zero
  have hZ : Continuous fun x ↦ w + Z x := by fun_prop
  have hc := hgc.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport (hg.of_le one_le_two) hgc
  obtain ⟨D, hD⟩ := exists_norm_fderiv_le_of_hasCompactSupport h1 hc
  have hd : ∀ x, DifferentiableAt ℝ (fun x ↦ fderiv ℝ g (w + Z x)) x := fun x ↦
    (h1.differentiable one_ne_zero (w + Z x)).comp x (by fun_prop)
  have e : ∀ x, fderiv ℝ (fun x ↦ fderiv ℝ g (w + Z x) a) x v =
      fderiv ℝ (fderiv ℝ g) (w + Z x) (Z v) a := fun x ↦ by
    have h := (h1.differentiable one_ne_zero (w + Z x)).hasFDerivAt.comp x
      (Z.hasFDerivAt.const_add w)
    rw [fderiv_clm_apply (hd x) (differentiableAt_const a)]
    simp [show fderiv ℝ (fun x ↦ fderiv ℝ g (w + Z x)) x = _ from h.fderiv]
  have i0 : Integrable (fun x ↦ fderiv ℝ g (w + Z x) a) (stdGaussian E) :=
    .of_bound (C := C * ‖a‖) ((h1.continuous.comp hZ).clm_apply
      continuous_const).aestronglyMeasurable
        (.of_forall fun x ↦ ContinuousLinearMap.le_of_opNorm_le _ (hC (w + Z x)) a)
  have i2 : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ g) (w + Z x) (Z v) a) (stdGaussian E) :=
    .of_bound (C := D * ‖Z v‖ * ‖a‖) (((h2.comp hZ).clm_apply continuous_const).clm_apply
      continuous_const).aestronglyMeasurable (.of_forall fun x ↦
        ContinuousLinearMap.le_of_opNorm_le _
          (ContinuousLinearMap.le_of_opNorm_le _ (hD (w + Z x)) (Z v)) a)
  have h := integral_inner_mul_stdGaussian
    (fun x ↦ (hd x).clm_apply (differentiableAt_const a)) v i0
    (integrable_inner_mul_fderiv_affine (hg.of_le one_le_two) hgc w Z v a)
  simp only [e] at h
  exact h i2

/-- The derivative along a linear map at the points of an affine map is integrable. -/
theorem integrable_fderiv_affine_stdGaussian (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (w : F) (Z S : E →L[ℝ] F) :
    Integrable (fun x ↦ fderiv ℝ g (w + Z x) (S x)) (stdGaussian E) := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport hg hgc
  exact ((IsGaussian.integrable_fun_id.norm.const_mul ‖S‖).const_mul C).mono'
    (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
      S.continuous).aestronglyMeasurable
    (.of_forall fun x ↦ ContinuousLinearMap.le_of_opNorm_le_of_le _ (hC _) (S.le_opNorm x))

/-- **Gaussian integration by parts along affine maps**: for linear maps `Z` and `S`,
`∫ Dg(w + Z x)(S x) dγ = ∑ i, ∫ D²g(w + Z x)(Z bᵢ, S bᵢ) dγ`, with an orthonormal basis `b`. -/
theorem integral_fderiv_affine_stdGaussian (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (w : F) (Z S : E →L[ℝ] F) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∫ x, fderiv ℝ g (w + Z x) (S x) ∂stdGaussian E =
      ∑ i, ∫ x, fderiv ℝ (fderiv ℝ g) (w + Z x) (Z (b i)) (S (b i)) ∂stdGaussian E := by
  simp only [← integral_inner_mul_fderiv_affine hg hgc]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_inner_mul_fderiv_affine (hg.of_le one_le_two) hgc w Z (b i) (S (b i))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h : S x = ∑ i, ⟪x, b i⟫ • S (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, b.repr_apply_apply, real_inner_comm]
  simp only [h, map_sum, map_smul, smul_eq_mul]

end Affine

end PDEResLib
