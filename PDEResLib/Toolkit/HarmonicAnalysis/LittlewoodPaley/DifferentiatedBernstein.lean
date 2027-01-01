import Mathlib.Analysis.Complex.OperatorNorm
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BernsteinL2
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2

/-!
# Directional derivatives of functions supported in a frequency ball
-/

open MeasureTheory Metric
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap LineDeriv

noncomputable section

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An (L²) directional derivative bound on a frequency ball. -/
theorem eLpNorm_lineDerivOp_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) (m : V) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (∂_{m} f : 𝓢(V, ℂ)) 2 volume ≤
      ENNReal.ofReal (2 * Real.pi * (R * ‖m‖)) * eLpNorm f 2 volume := by
  let A := 2 * Real.pi * (R * ‖m‖)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [← LittlewoodPaleySquare.eLpNorm_fourier_eq_of_integrable (∂_{m} f : 𝓢(V, ℂ)).integrable,
    ← LittlewoodPaleySquare.eLpNorm_fourier_eq_of_integrable f.integrable,
    ← Real.eNorm_eq_ofReal hA, ← eLpNorm_const_smul]
  refine eLpNorm_mono (𝓕 (∂_{m} f : 𝓢(V, ℂ))).continuous.aestronglyMeasurable ?_
  intro ξ
  rw [← SchwartzMap.fourier_coe, FourierSchwartz.fourier_lineDerivOp_apply,
    SchwartzMap.fourier_coe, Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hA]
  by_cases hzero : 𝓕 (f : V → ℂ) ξ = 0
  · simp [hzero]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm ξ m).trans
      (mul_le_mul_of_nonneg_right (hf ξ hzero) (norm_nonneg _))) (by positivity)

/-- If `𝓕(∂_m f)(ξ) ≠ 0`, then `𝓕 f(ξ) ≠ 0`. -/
private theorem fourier_ne_zero_of_fourier_lineDerivOp_ne_zero {f : 𝓢(V, ℂ)} {m ξ : V}
    (h : 𝓕 ((∂_{m} f : 𝓢(V, ℂ)) : V → ℂ) ξ ≠ 0) : 𝓕 (f : V → ℂ) ξ ≠ 0 := fun hz ↦ h (by
  rw [← SchwartzMap.fourier_coe, FourierSchwartz.fourier_lineDerivOp_apply,
    SchwartzMap.fourier_coe, hz, smul_zero])

/-- The same Bernstein bound for two successive directional derivatives. -/
theorem eLpNorm_lineDerivOp_lineDerivOp_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) (m n : V) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (∂_{m} (∂_{n} f) : 𝓢(V, ℂ)) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi * R) ^ 2 * ‖m‖ * ‖n‖) * eLpNorm f 2 volume := by
  refine (eLpNorm_lineDerivOp_le_of_fourier_support_ball (∂_{n} f) m hR fun ξ hξ ↦
    hf ξ (fourier_ne_zero_of_fourier_lineDerivOp_ne_zero hξ)).trans ((mul_le_mul' le_rfl
      (eLpNorm_lineDerivOp_le_of_fourier_support_ball f n hR hf)).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `D` is bounded above by `∑ i, ‖D (stdOrthonormalBasis ℝ V i)‖`. -/
private theorem norm_clm_le_sum_norm_orthonormalBasis {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : V →L[ℝ] F) :
    ‖D‖ ≤ ∑ i, ‖D (stdOrthonormalBasis ℝ V i)‖ := by
  let b := stdOrthonormalBasis ℝ V
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have he := congrArg D (b.sum_repr' x)
  simp only [map_sum, map_smul] at he
  rw [← he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [b.orthonormal.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) x


omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- The Hessian evaluated on two vectors agrees with the corresponding
two directional derivatives. -/
private theorem lineDerivOp_lineDerivOp_eq_fderiv_fderiv_apply [NormedSpace ℝ V]
    (f : 𝓢(V, ℂ)) (m n x : V) :
    (∂_{m} (∂_{n} f) : 𝓢(V, ℂ)) x = (fderiv ℝ (fderiv ℝ f) x) m n := by
  have he : ((∂_{n} f : 𝓢(V, ℂ)) : V → ℂ) = fun y ↦ fderiv ℝ f y n :=
    funext (SchwartzMap.lineDerivOp_apply_eq_fderiv n f)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (SchwartzMap.fderivCLM ℝ V ℂ f).differentiable x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he, fderiv_clm_apply hd (differentiableAt_const n)]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- The pointwise Hessian norm is controlled by the sum of the norms of
its entries in the standard orthonormal basis. -/
private theorem norm_fderiv_fderiv_le_sum_directional (f : 𝓢(V, ℂ)) (x : V) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤
      ∑ ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V),
        ‖(∂_{stdOrthonormalBasis ℝ V ij.1} (∂_{stdOrthonormalBasis ℝ V ij.2} f) :
          𝓢(V, ℂ)) x‖ := by
  simp_rw [Fintype.sum_prod_type, lineDerivOp_lineDerivOp_eq_fderiv_fderiv_apply]
  exact (norm_clm_le_sum_norm_orthonormalBasis _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_clm_le_sum_norm_orthonormalBasis _)

/-- If `‖h(x)‖ ≤ ∑ᵢ ‖Dᵢ(x)‖` for a finite family of Schwartz functions with `‖Dᵢ‖_{L^p} ≤ C`,
`p ≥ 1`, then `‖h‖_{L^p} ≤ N C`, where `N` is the number of indices. -/
private theorem eLpNorm_le_card_mul_of_norm_le_sum {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] {h : V → F} (hh : AEStronglyMeasurable h volume) (D : ι → 𝓢(V, ℂ))
    (hD : ∀ x, ‖h x‖ ≤ ∑ i, ‖D i x‖) {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : ∀ i, eLpNorm (D i) p volume ≤ C) :
    eLpNorm h p volume ≤ (Fintype.card ι : ℝ≥0∞) * C := by
  refine (eLpNorm_mono_real (g := ∑ i, fun x ↦ ‖D i x‖) hh fun x ↦ by simpa using hD x).trans
    ((eLpNorm_sum_le hp).trans ((Finset.sum_le_card_nsmul _ _ C fun i _ ↦ ?_).trans_eq (by simp)))
  rw [eLpNorm_norm _ (D i).continuous.aestronglyMeasurable]
  exact hC i

/-- The operator norm of the Hessian of a Schwartz function with Fourier
support in a frequency ball has the quadratic Bernstein bound in (L²). -/
theorem eLpNorm_fderiv_fderiv_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (fderiv ℝ (fderiv ℝ f)) 2 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((2 * Real.pi * R) ^ 2) * eLpNorm f 2 volume := by
  let b := stdOrthonormalBasis ℝ V
  have h := eLpNorm_le_card_mul_of_norm_le_sum (measurable_fderiv ℝ _).aestronglyMeasurable _
    (norm_fderiv_fderiv_le_sum_directional f) one_le_two
    (C := ENNReal.ofReal ((2 * Real.pi * R) ^ 2) * eLpNorm f 2 volume) fun ij ↦ by
      simpa only [b.orthonormal.norm_eq_one, mul_one] using
        eLpNorm_lineDerivOp_lineDerivOp_le_of_fourier_support_ball f (b ij.1) (b ij.2) hR hf
  rw [mul_assoc]
  simpa only [Fintype.card_prod, Fintype.card_fin, ← pow_two, Nat.cast_pow] using h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- The norm of `fderiv ℝ (fderiv ℝ (fun y ↦ (f y).re)) x` is bounded above by the norm of
`fderiv ℝ (fderiv ℝ f) x`. -/
private theorem norm_fderiv_fderiv_re_le [NormedSpace ℝ V] (f : 𝓢(V, ℂ)) (x : V) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ (f y).re)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let L := ContinuousLinearMap.compL ℝ V ℂ ℝ Complex.reCLM
  have hL (m : V →L[ℝ] ℂ) : ‖L m‖ ≤ ‖m‖ := by
    change ‖Complex.reCLM.comp m‖ ≤ ‖m‖
    simpa only [Complex.reCLM_norm, one_mul] using
      ContinuousLinearMap.opNorm_comp_le Complex.reCLM m
  have hD : fderiv ℝ (fun y ↦ (f y).re) = L ∘ fderiv ℝ f := by
    funext y
    exact (Complex.reCLM.hasFDerivAt.comp y (f.differentiable y).hasFDerivAt).fderiv
  have hDf : Differentiable ℝ (fderiv ℝ (f : V → ℂ)) :=
    (SchwartzMap.fderivCLM ℝ V ℂ f).differentiable
  rw [hD, (L.hasFDerivAt.comp x (hDf x).hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
    (hL _).trans (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) x) y)

/-- Real parts preserve the Hessian Bernstein bound. This applies to real
blocks represented with the complex Fourier transform. -/
theorem eLpNorm_fderiv_fderiv_re_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (fderiv ℝ (fderiv ℝ (fun x ↦ (f x).re))) 2 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((2 * Real.pi * R) ^ 2) * eLpNorm f 2 volume :=
  (eLpNorm_mono (f := fderiv ℝ (fderiv ℝ fun x ↦ (f x).re)) (g := fderiv ℝ (fderiv ℝ f))
    (measurable_fderiv ℝ _).aestronglyMeasurable (norm_fderiv_fderiv_re_le f)).trans
    (eLpNorm_fderiv_fderiv_le_of_fourier_support_ball f hR hf)

/-- If `1 ≤ p` and `∀ i, eLpNorm (∂_{stdOrthonormalBasis ℝ V i} f : 𝓢(V, ℂ)) p volume ≤ C`, then
the $L^{p}$ seminorm of `fderiv ℝ (fun x ↦ (f x).re)` for `volume` is bounded above by
`(Module.finrank ℝ V : ℝ≥0∞) * C`. -/
private theorem eLpNorm_fderiv_re_le_of_lineDerivOp_le
    (f : 𝓢(V, ℂ)) {p C : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hC : ∀ i, eLpNorm (∂_{stdOrthonormalBasis ℝ V i} f : 𝓢(V, ℂ)) p volume ≤ C) :
    eLpNorm (fderiv ℝ (fun x ↦ (f x).re)) p volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * C := by
  have h := eLpNorm_le_card_mul_of_norm_le_sum (h := fderiv ℝ fun x ↦ (f x).re)
    (measurable_fderiv ℝ _).aestronglyMeasurable _ (fun x ↦ ?_) hp₁ hC
  · simpa only [Fintype.card_fin] using h
  have hD : fderiv ℝ (fun y ↦ (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
    (Complex.reCLM.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt).fderiv
  rw [hD]
  refine ((ContinuousLinearMap.opNorm_comp_le Complex.reCLM _).trans_eq (by
    rw [Complex.reCLM_norm, one_mul])).trans ?_
  simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact norm_clm_le_sum_norm_orthonormalBasis (fderiv ℝ f x)

/-- The gradient of the real part has the (L⁶) Bernstein bound. The
radius factor is quadratic in dimension three. -/
theorem eLpNorm_fderiv_re_six_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    eLpNorm (fderiv ℝ (fun x ↦ (f x).re)) 6 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * (volume (ball (0 : V) 1)) ^ (1 / 3 : ℝ) *
        ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 3)) *
        eLpNorm f 2 volume := by
  refine (eLpNorm_fderiv_re_le_of_lineDerivOp_le f (p := 6)
    (C := (volume (ball (0 : V) 1)) ^ (1 / 3 : ℝ) *
      ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 3)) * eLpNorm f 2 volume)
    (by norm_num) fun i ↦ ?_).trans_eq (by simp only [mul_assoc])
  have hd := eLpNorm_lineDerivOp_le_of_fourier_support_ball f (stdOrthonormalBasis ℝ V i) hR.le
    (fun ξ hξ ↦ (hf ξ hξ).le)
  rw [(stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one, mul_one] at hd
  refine (eLpNorm_schwartz_six_le_of_fourier_support_ball _ hR fun ξ hξ ↦
    hf ξ (fourier_ne_zero_of_fourier_lineDerivOp_ne_zero hξ)).trans
    ((mul_le_mul' le_rfl hd).trans_eq ?_)
  rw [ENNReal.ofReal_mul (show 0 ≤ 2 * Real.pi * R by positivity)]
  ac_rfl

/-- The (L^2) gradient bound for the real part of a band-limited Schwartz function. -/
theorem eLpNorm_fderiv_re_two_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (fderiv ℝ (fun x ↦ (f x).re)) 2 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi * R) * eLpNorm f 2 volume := by
  rw [mul_assoc]
  apply eLpNorm_fderiv_re_le_of_lineDerivOp_le f (by norm_num)
  intro i
  have hb := eLpNorm_lineDerivOp_le_of_fourier_support_ball f (stdOrthonormalBasis ℝ V i) hR hf
  rwa [(stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one, mul_one] at hb

/-- The supremum gradient bound for the real part of a band-limited Schwartz function. -/
theorem eLpNorm_fderiv_re_top_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    eLpNorm (fderiv ℝ (fun x ↦ (f x).re)) ∞ volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 2)) *
        eLpNorm f 2 volume := by
  refine (eLpNorm_fderiv_re_le_of_lineDerivOp_le f (p := ∞)
    (C := (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 2)) * eLpNorm f 2 volume)
    le_top fun i ↦ ?_).trans_eq (by simp only [mul_assoc])
  have hl := eLpNorm_lineDerivOp_le_of_fourier_support_ball f (stdOrthonormalBasis ℝ V i) hR.le
    (fun ξ hξ ↦ (hf ξ hξ).le)
  rw [(stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one, mul_one] at hl
  rw [eLpNorm_exponent_top (SchwartzMap.continuous _).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound (ae_enorm_schwartz_le_of_fourier_support_ball _ hR
    fun ξ hξ ↦ hf ξ (fourier_ne_zero_of_fourier_lineDerivOp_ne_zero hξ))).trans
    ((mul_le_mul' le_rfl hl).trans_eq ?_)
  rw [ENNReal.ofReal_mul (show 0 ≤ 2 * Real.pi * R by positivity)]
  ac_rfl

end FourierL2
