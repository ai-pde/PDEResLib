import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.OperatorNorm
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BernsteinL2
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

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
    ← Real.enorm_eq_ofReal hA, ← eLpNorm_const_smul]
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

/-- The same Bernstein bound for two successive directional derivatives. -/
theorem eLpNorm_lineDerivOp_lineDerivOp_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) (m n : V) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (∂_{m} (∂_{n} f) : 𝓢(V, ℂ)) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi * R) ^ 2 * ‖m‖ * ‖n‖) * eLpNorm f 2 volume := by
  have hD (ξ : V) (hξ : 𝓕 ((∂_{n} f : 𝓢(V, ℂ)) : V → ℂ) ξ ≠ 0) : ‖ξ‖ ≤ R := by
    apply hf
    intro hz
    apply hξ
    rw [← SchwartzMap.fourier_coe, FourierSchwartz.fourier_lineDerivOp_apply,
      SchwartzMap.fourier_coe, hz, smul_zero]
  refine (eLpNorm_lineDerivOp_le_of_fourier_support_ball (∂_{n} f) m hR hD).trans ?_
  have he := eLpNorm_lineDerivOp_le_of_fourier_support_ball f n hR hf
  refine (mul_le_mul' (le_refl _) he).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `D` is bounded above by `∑ i, ‖D (stdOrthonormalBasis ℝ V i)‖`. -/
private theorem norm_clm_le_sum_norm_orthonormalBasis {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : V →L[ℝ] F) :
    ‖D‖ ≤ ∑ i, ‖D (stdOrthonormalBasis ℝ V i)‖ := by
  let b := stdOrthonormalBasis ℝ V
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have he : D x = ∑ i, ⟪b i, x⟫ • D (b i) := by
    calc
      _ = D (∑ i, ⟪b i, x⟫ • b i) := congrArg D (b.sum_repr' x).symm
      _ = _ := by simp
  rw [he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hi : |⟪b i, x⟫| ≤ ‖x‖ := by
    simpa only [b.orthonormal.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) x
  rw [mul_comm |⟪b i, x⟫|]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)


omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Hessian evaluated on two vectors agrees with the corresponding
two directional derivatives. -/
private theorem lineDerivOp_lineDerivOp_eq_fderiv_fderiv_apply
    (f : 𝓢(V, ℂ)) (m n x : V) :
    (∂_{m} (∂_{n} f) : 𝓢(V, ℂ)) x = (fderiv ℝ (fderiv ℝ f) x) m n := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let D := SchwartzMap.fderivCLM ℝ V ℂ f
  have hD : (D : V → V →L[ℝ] ℂ) = fderiv ℝ f := rfl
  have h₁ : HasFDerivAt (D : V → V →L[ℝ] ℂ) (fderiv ℝ (D : V → V →L[ℝ] ℂ) x) x :=
    (D.differentiable x).hasFDerivAt
  rw [hD] at h₁
  have h₂ := (h₁.clm_apply (hasFDerivAt_const n x)).fderiv
  have he : ((∂_{n} f : 𝓢(V, ℂ)) : V → ℂ) = fun y => fderiv ℝ f y n :=
    funext (SchwartzMap.lineDerivOp_apply_eq_fderiv n f)
  rw [he, h₂]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- The pointwise Hessian norm is controlled by the sum of the norms of
its entries in the standard orthonormal basis. -/
private theorem norm_fderiv_fderiv_le_sum_directional (f : 𝓢(V, ℂ)) (x : V) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤
      ∑ ij : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V),
        ‖(∂_{stdOrthonormalBasis ℝ V ij.1} (∂_{stdOrthonormalBasis ℝ V ij.2} f) :
          𝓢(V, ℂ)) x‖ := by
  rw [Fintype.sum_prod_type]
  let A : V →L[ℝ] (V →L[ℝ] ℂ) := fderiv ℝ (fderiv ℝ f) x
  let b := stdOrthonormalBasis ℝ V
  have hA : ‖A‖ ≤ ∑ i, ‖A (b i)‖ := norm_clm_le_sum_norm_orthonormalBasis A
  refine hA.trans (Finset.sum_le_sum fun i _ => ?_)
  calc
    ‖A (b i)‖ ≤ ∑ j, ‖A (b i) (b j)‖ :=
      norm_clm_le_sum_norm_orthonormalBasis (A (b i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [lineDerivOp_lineDerivOp_eq_fderiv_fderiv_apply]

/-- The operator norm of the Hessian of a Schwartz function with Fourier
support in a frequency ball has the quadratic Bernstein bound in (L²). -/
theorem eLpNorm_fderiv_fderiv_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (fderiv ℝ (fderiv ℝ f)) 2 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((2 * Real.pi * R) ^ 2) * eLpNorm f 2 volume := by
  let ι := Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V)
  let b := stdOrthonormalBasis ℝ V
  let D (ij : ι) : 𝓢(V, ℂ) := ∂_{b ij.1} (∂_{b ij.2} f)
  let M (ij : ι) : V → ℝ := fun x => ‖D ij x‖
  have hnorm (x : V) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖(∑ ij : ι, M ij) x‖ := by
    rw [Finset.sum_apply, Real.norm_of_nonneg (by positivity : 0 ≤ ∑ ij : ι, M ij x)]
    exact norm_fderiv_fderiv_le_sum_directional f x
  let C := ENNReal.ofReal ((2 * Real.pi * R) ^ 2) * eLpNorm f 2 volume
  have hC (ij : ι) : eLpNorm (M ij) 2 volume ≤ C := by
    change eLpNorm (fun x => ‖D ij x‖) 2 volume ≤ C
    rw [eLpNorm_norm _ (D ij).continuous.aestronglyMeasurable]
    simpa only [D, C, b.orthonormal.norm_eq_one, mul_one] using
      eLpNorm_lineDerivOp_lineDerivOp_le_of_fourier_support_ball f (b ij.1) (b ij.2) hR hf
  have hmon : eLpNorm (fderiv ℝ (fderiv ℝ f)) 2 volume ≤
      eLpNorm (∑ ij : ι, M ij) 2 volume :=
    eLpNorm_mono (f := fderiv ℝ (fderiv ℝ f)) (g := ∑ ij : ι, M ij)
      (measurable_fderiv ℝ _).aestronglyMeasurable hnorm
  have hsum : eLpNorm (∑ ij : ι, M ij) 2 volume ≤ ∑ ij : ι, eLpNorm (M ij) 2 volume :=
    eLpNorm_sum_le (μ := (volume : Measure V)) (p := 2) (f := M) (s := Finset.univ) (by norm_num)
  have hsumC : (∑ ij : ι, eLpNorm (M ij) 2 volume) ≤ ∑ _ij : ι, C :=
    Finset.sum_le_sum fun ij _ => hC ij
  refine (hmon.trans (hsum.trans hsumC)).trans_eq ?_
  have hcard : Fintype.card ι = (Module.finrank ℝ V) ^ 2 := by
    simp only [ι, Fintype.card_prod, Fintype.card_fin, pow_two]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
  exact (mul_assoc _ _ _).symm

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `fderiv ℝ (fderiv ℝ (fun y => (f y).re)) x` is bounded above by the norm of
`fderiv ℝ (fderiv ℝ f) x`. -/
private theorem norm_fderiv_fderiv_re_le (f : 𝓢(V, ℂ)) (x : V) :
    ‖fderiv ℝ (fderiv ℝ (fun y => (f y).re)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let L := ContinuousLinearMap.compL ℝ V ℂ ℝ Complex.reCLM
  have hL (m : V →L[ℝ] ℂ) : ‖L m‖ ≤ ‖m‖ := by
    change ‖Complex.reCLM.comp m‖ ≤ ‖m‖
    simpa only [Complex.reCLM_norm, one_mul] using
      ContinuousLinearMap.opNorm_comp_le Complex.reCLM m
  have hD : fderiv ℝ (fun y => (f y).re) = L ∘ fderiv ℝ f := by
    funext y
    exact (Complex.reCLM.hasFDerivAt.comp y (f.differentiable y).hasFDerivAt).fderiv
  have hDf : Differentiable ℝ (fderiv ℝ (f : V → ℂ)) :=
    (SchwartzMap.fderivCLM ℝ V ℂ f).differentiable
  rw [hD, (L.hasFDerivAt.comp x (hDf x).hasFDerivAt).fderiv]
  let D : V →L[ℝ] (V →L[ℝ] ℂ) := fderiv ℝ (fderiv ℝ f) x
  change ‖L.comp D‖ ≤ ‖D‖
  refine ContinuousLinearMap.opNorm_le_bound (L.comp D) (norm_nonneg D) fun y => ?_
  exact (hL (D y)).trans (ContinuousLinearMap.le_opNorm D y)

/-- Real parts preserve the Hessian Bernstein bound. This applies to real
blocks represented with the complex Fourier transform. -/
theorem eLpNorm_fderiv_fderiv_re_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (fderiv ℝ (fderiv ℝ (fun x => (f x).re))) 2 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((2 * Real.pi * R) ^ 2) * eLpNorm f 2 volume := by
  have hm : eLpNorm (fderiv ℝ (fderiv ℝ fun x => (f x).re)) 2 volume ≤
      eLpNorm (fderiv ℝ (fderiv ℝ f)) 2 volume :=
    eLpNorm_mono (f := fderiv ℝ (fderiv ℝ fun x => (f x).re))
      (g := fderiv ℝ (fderiv ℝ f)) (measurable_fderiv ℝ _).aestronglyMeasurable
      (norm_fderiv_fderiv_re_le f)
  exact hm.trans (eLpNorm_fderiv_fderiv_le_of_fourier_support_ball f hR hf)

/-- If `1 ≤ p` and `∀ i, eLpNorm (∂_{stdOrthonormalBasis ℝ V i} f : 𝓢(V, ℂ)) p volume ≤ C`, then
the $L^{p}$ seminorm of `fderiv ℝ (fun x => (f x).re)` for `volume` is bounded above by
`(Module.finrank ℝ V : ℝ≥0∞) * C`. -/
private theorem eLpNorm_fderiv_re_le_of_lineDerivOp_le
    (f : 𝓢(V, ℂ)) {p C : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hC : ∀ i, eLpNorm (∂_{stdOrthonormalBasis ℝ V i} f : 𝓢(V, ℂ)) p volume ≤ C) :
    eLpNorm (fderiv ℝ (fun x => (f x).re)) p volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * C := by
  let ι := Fin (Module.finrank ℝ V)
  let b := stdOrthonormalBasis ℝ V
  let D (i : ι) : 𝓢(V, ℂ) := ∂_{b i} f
  let M (i : ι) : V → ℝ := fun x => ‖D i x‖
  have hp (x : V) : ‖fderiv ℝ (fun y => (f y).re) x‖ ≤ ‖(∑ i : ι, M i) x‖ := by
    rw [Finset.sum_apply, Real.norm_of_nonneg (by positivity : 0 ≤ ∑ i : ι, M i x)]
    have hD : fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
      (Complex.reCLM.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt).fderiv
    rw [hD]
    refine ((ContinuousLinearMap.opNorm_comp_le Complex.reCLM _).trans_eq (by
      rw [Complex.reCLM_norm, one_mul])).trans ?_
    have hM (i : ι) : M i x = ‖fderiv ℝ f x (b i)‖ := by
      simp only [M, D, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simp_rw [hM]
    exact norm_clm_le_sum_norm_orthonormalBasis (fderiv ℝ f x)
  have hm : eLpNorm (fderiv ℝ (fun x => (f x).re)) p volume ≤
      eLpNorm (∑ i : ι, M i) p volume :=
    eLpNorm_mono (f := fderiv ℝ (fun x => (f x).re)) (g := ∑ i : ι, M i)
      (measurable_fderiv ℝ _).aestronglyMeasurable hp
  have hs : eLpNorm (∑ i : ι, M i) p volume ≤ ∑ i : ι, eLpNorm (M i) p volume :=
    eLpNorm_sum_le (μ := (volume : Measure V)) (p := p) (f := M) (s := Finset.univ) hp₁
  have hb (i : ι) : eLpNorm (M i) p volume ≤ C := by
    change eLpNorm (fun x => ‖D i x‖) p volume ≤ C
    rw [eLpNorm_norm _ (D i).continuous.aestronglyMeasurable]
    exact hC i
  refine (hm.trans (hs.trans (Finset.sum_le_sum fun i _ => hb i))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [ι, Fintype.card_fin]

/-- The gradient of the real part has the (L⁶) Bernstein bound. The
radius factor is quadratic in dimension three. -/
theorem eLpNorm_fderiv_re_six_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ < R) :
    eLpNorm (fderiv ℝ (fun x => (f x).re)) 6 volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * (volume (ball (0 : V) 1)) ^ (1 / 3 : ℝ) *
        ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 3)) *
        eLpNorm f 2 volume := by
  let C := (volume (ball (0 : V) 1)) ^ (1 / 3 : ℝ) *
    ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 3)) *
    eLpNorm f 2 volume
  have he := eLpNorm_fderiv_re_le_of_lineDerivOp_le f (p := 6) (C := C) (by norm_num)
  refine (he fun i => ?_).trans_eq ?_
  · let b := stdOrthonormalBasis ℝ V
    let D : 𝓢(V, ℂ) := ∂_{b i} f
    have hs (ξ : V) (hξ : 𝓕 (D : V → ℂ) ξ ≠ 0) : ‖ξ‖ < R := by
      apply hf
      intro hz
      apply hξ
      change 𝓕 ((∂_{b i} f : 𝓢(V, ℂ)) : V → ℂ) ξ = 0
      rw [← SchwartzMap.fourier_coe, FourierSchwartz.fourier_lineDerivOp_apply,
        SchwartzMap.fourier_coe, hz, smul_zero]
    have hl := eLpNorm_schwartz_six_le_of_fourier_support_ball (D) hR hs
    have hd := eLpNorm_lineDerivOp_le_of_fourier_support_ball f (b i) hR.le
      (fun ξ hξ => (hf ξ hξ).le)
    rw [b.orthonormal.norm_eq_one, mul_one] at hd
    refine hl.trans ((mul_le_mul' (le_refl _) hd).trans_eq ?_)
    dsimp only [C]
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * Real.pi * R by positivity)]
    ac_rfl
  · dsimp only [C]
    ac_rfl

/-- The (L^2) gradient bound for the real part of a band-limited Schwartz function. -/
theorem eLpNorm_fderiv_re_two_le_of_fourier_support_ball
    (f : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ ξ, 𝓕 (f : V → ℂ) ξ ≠ 0 → ‖ξ‖ ≤ R) :
    eLpNorm (fderiv ℝ (fun x => (f x).re)) 2 volume ≤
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
    eLpNorm (fderiv ℝ (fun x => (f x).re)) ∞ volume ≤
      (Module.finrank ℝ V : ℝ≥0∞) * (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * Real.pi * R * R ^ ((Module.finrank ℝ V : ℝ) / 2)) *
        eLpNorm f 2 volume := by
  let b := stdOrthonormalBasis ℝ V
  let A := (volume (ball (0 : V) 1)) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal (R ^ ((Module.finrank ℝ V : ℝ) / 2))
  let B := ENNReal.ofReal (2 * Real.pi * R)
  have hb := eLpNorm_fderiv_re_le_of_lineDerivOp_le f (p := ∞)
    (C := A * (B * eLpNorm f 2 volume)) le_top
  refine (hb fun i => ?_).trans_eq ?_
  · let D : 𝓢(V, ℂ) := ∂_{b i} f
    have hs (ξ : V) (hξ : 𝓕 (D : V → ℂ) ξ ≠ 0) : ‖ξ‖ < R := by
      apply hf
      intro hz
      apply hξ
      change 𝓕 ((∂_{b i} f : 𝓢(V, ℂ)) : V → ℂ) ξ = 0
      rw [← SchwartzMap.fourier_coe, FourierSchwartz.fourier_lineDerivOp_apply,
        SchwartzMap.fourier_coe, hz, smul_zero]
    have hD : eLpNorm D ∞ volume ≤ A * eLpNorm D 2 volume := by
      rw [eLpNorm_exponent_top D.continuous.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_enorm_bound
        (ae_enorm_schwartz_le_of_fourier_support_ball D hR hs)
    have hl := eLpNorm_lineDerivOp_le_of_fourier_support_ball f (b i) hR.le
      (fun ξ hξ => (hf ξ hξ).le)
    rw [b.orthonormal.norm_eq_one, mul_one] at hl
    exact hD.trans (mul_le_mul_right hl A)
  · dsimp only [A, B]
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * Real.pi * R by positivity)]
    ac_rfl

end FourierL2
