import PDEResLib.Toolkit.FunctionSpaces.BD.Strain

/-!
# Korn's first inequality

For a smooth compactly supported vector field `φ` on `E`,
`∫ |sym ∇φ|² = (∫ |∇φ|² + ∫ (div φ)²) / 2`. Hence `∫ |∇φ|² ≤ 2 ∫ |sym ∇φ|²`, and the inequality
extends to `W₀^{1,2}(Ω; E)` for every open set `Ω`, with the constant `√2` for the norms.

Korn's second inequality, for fields without boundary condition, is in
`PDEResLib.Toolkit.FunctionSpaces.BD.KornSecond` for bounded convex sets and finite unions of them.

## Main results

* `PDEResLib.integral_norm_sq_sym_fderiv`: the identity for compactly supported `C²` fields.
* `PDEResLib.integral_norm_sq_fderiv_le`: Korn's inequality for these fields.
* `PDEResLib.MemWkpZero.eLpNorm_fderiv_le`: **Korn's first inequality** in `W₀^{1,2}(Ω; E)`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `∫ (∂_v f) (∂_w g) = ∫ (∂_w f) (∂_v g)` for `C²` functions with compact support. -/
theorem integral_fderiv_mul_fderiv_comm [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (v w : E) :
    ∫ x, fderiv ℝ f x v * fderiv ℝ g x w ∂μ = ∫ x, fderiv ℝ f x w * fderiv ℝ g x v ∂μ := by
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hf1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have key (v w : E) : ∫ x, fderiv ℝ f x v * fderiv ℝ g x w ∂μ =
      -∫ x, f x * fderiv ℝ (fderiv ℝ g) x v w ∂μ := by
    have hd : Differentiable ℝ fun x ↦ fderiv ℝ g x w :=
      (hg1.clm_apply contDiff_const).differentiable one_ne_zero
    have e (x : E) : fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w := by
      rw [fderiv_clm_apply (hg1.differentiable one_ne_zero x) (differentiableAt_const _)]
      simp
    have h2 : Continuous fun x ↦ fderiv ℝ (fderiv ℝ g) x v w :=
      ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
    have h3 : Continuous fun x ↦ fderiv ℝ g x w := hd.continuous
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := f)
      (g := fun x ↦ fderiv ℝ g x w) (v := v)
      (((hf1.clm_apply continuous_const).mul h3).integrable_of_hasCompactSupport
        ((hfc.fderiv_apply ℝ v).mul_right))
      (by
        simp only [e]
        exact (hf.continuous.mul h2).integrable_of_hasCompactSupport hfc.mul_right)
      ((hf.continuous.mul h3).integrable_of_hasCompactSupport hfc.mul_right)
      (fun x _ ↦ hf.differentiable (by norm_num) x) (fun x _ ↦ hd x)
    simp only [e] at h
    rw [h, neg_neg]
  rw [key v w, key w v]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x ↦ ?_))
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  exact congrArg (f x * ·) (hs v w)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The square of the norm of a continuous function with compact support is integrable. -/
private theorem integrable_norm_sq_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ] {H : Type*}
    [NormedAddCommGroup H] {g : E → H} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) μ := by
  have h1 : Continuous fun x ↦ ‖g x‖ ^ 2 := hg.norm.pow 2
  have h2 : HasCompactSupport fun x ↦ ‖g x‖ ^ 2 :=
    hgs.comp_left (g := fun A ↦ ‖A‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

section Smooth

variable {φ : E → E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The product `⟪∇φ, (∇φ)ᵀ⟫` in coordinates. -/
private theorem inner_transpose_fderiv_eq (hφ : Differentiable ℝ φ) (x : E) :
    ⟪HSHom.ofCLM E E (fderiv ℝ φ x), HSHom.transpose (HSHom.ofCLM E E (fderiv ℝ φ x))⟫ =
      ∑ i, ∑ j, fderiv ℝ (fun y ↦ ⟪stdOrthonormalBasis ℝ E j, φ y⟫) x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ (fun y ↦ ⟪stdOrthonormalBasis ℝ E i, φ y⟫) x (stdOrthonormalBasis ℝ E j) := by
  have e (a v : E) : fderiv ℝ (fun y ↦ ⟪a, φ y⟫) x v = ⟪a, fderiv ℝ φ x v⟫ := by
    have h : HasFDerivAt (fun y ↦ ⟪a, φ y⟫) ((innerSL ℝ a) ∘L fderiv ℝ φ x) x :=
      (innerSL ℝ a).hasFDerivAt.comp x (hφ x).hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [HSHom.inner_eq_sum_sum (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [HSHom.inner_eval_transpose, HSHom.eval_ofCLM, HSHom.eval_ofCLM, e, e, real_inner_comm]

/-- `∫ ⟪∇φ, (∇φ)ᵀ⟫ = ∫ (div φ)²` for `C²` fields with compact support. -/
theorem integral_inner_transpose_fderiv (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪HSHom.ofCLM E E (fderiv ℝ φ x),
        HSHom.transpose (HSHom.ofCLM E E (fderiv ℝ φ x))⟫ ∂μ =
      ∫ x, HSHom.trace (HSHom.ofCLM E E (fderiv ℝ φ x)) ^ 2 ∂μ := by
  have hd := hφ.differentiable (by norm_num)
  set b := stdOrthonormalBasis ℝ E
  let f : Fin (finrank ℝ E) → E → ℝ := fun i y ↦ ⟪b i, φ y⟫
  have hf (i) : ContDiff ℝ 2 (f i) := contDiff_const.inner ℝ hφ
  have hfc (i) : HasCompactSupport (f i) :=
    hφc.comp_left (g := fun z ↦ ⟪b i, z⟫) (inner_zero_right _)
  have hi (i j : Fin (finrank ℝ E)) (v w : E) :
      Integrable (fun x ↦ fderiv ℝ (f i) x v * fderiv ℝ (f j) x w) μ :=
    ((((hf i).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      (((hf j).continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (((hfc i).fderiv_apply ℝ v).mul_right)
  have e (x : E) : HSHom.trace (HSHom.ofCLM E E (fderiv ℝ φ x)) ^ 2 =
      ∑ i, ∑ j, fderiv ℝ (f j) x (b j) * fderiv ℝ (f i) x (b i) := by
    have h (i) : fderiv ℝ (f i) x (b i) = ⟪b i, fderiv ℝ φ x (b i)⟫ := by
      have h : HasFDerivAt (f i) ((innerSL ℝ (b i)) ∘L fderiv ℝ φ x) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x (hd x).hasFDerivAt
      rw [h.fderiv]
      rfl
    rw [HSHom.trace_apply, sq, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [HSHom.eval_ofCLM, h]
    rfl
  simp only [inner_transpose_fderiv_eq hd, e]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi j i _ _,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi j i _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi j i _ _, integral_finsetSum _ fun j _ ↦ hi j i _ _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_fderiv_mul_fderiv_comm (hf j) (hf i) (hfc j) _ _

/-- **The identity behind Korn's inequality**: `∫ |sym ∇φ|² = (∫ |∇φ|² + ∫ (div φ)²) / 2` for `C²`
fields with compact support. -/
theorem integral_norm_sq_sym_fderiv (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ‖HSHom.sym (HSHom.ofCLM E E (fderiv ℝ φ x))‖ ^ 2 ∂μ =
      1 / 2 * ∫ x, ‖HSHom.ofCLM E E (fderiv ℝ φ x)‖ ^ 2 ∂μ +
        1 / 2 * ∫ x, HSHom.trace (HSHom.ofCLM E E (fderiv ℝ φ x)) ^ 2 ∂μ := by
  have hc : Continuous fun x ↦ HSHom.ofCLM E E (fderiv ℝ φ x) :=
    (HSHom.ofCLM E E).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have hs : HasCompactSupport fun x ↦ HSHom.ofCLM E E (fderiv ℝ φ x) :=
    (hφc.fderiv ℝ).comp_left (map_zero _)
  have h1 : Integrable (fun x ↦ ‖HSHom.ofCLM E E (fderiv ℝ φ x)‖ ^ 2) μ :=
    integrable_norm_sq_of_hasCompactSupport hc hs
  have h2 : Integrable (fun x ↦ ⟪HSHom.ofCLM E E (fderiv ℝ φ x),
      HSHom.transpose (HSHom.ofCLM E E (fderiv ℝ φ x))⟫) μ :=
    (hc.inner (HSHom.transpose.continuous.comp hc)).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun A ↦ ⟪A, HSHom.transpose A⟫) (by simp))
  simp only [HSHom.norm_sq_sym]
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_transpose_fderiv hφ hφc]

/-- **Korn's inequality** for `C²` fields with compact support: `∫ |∇φ|² ≤ 2 ∫ |sym ∇φ|²`. -/
theorem integral_norm_sq_fderiv_le (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ‖HSHom.ofCLM E E (fderiv ℝ φ x)‖ ^ 2 ∂μ ≤
      2 * ∫ x, ‖HSHom.sym (HSHom.ofCLM E E (fderiv ℝ φ x))‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_sym_fderiv hφ hφc]
  have : 0 ≤ ∫ x, HSHom.trace (HSHom.ofCLM E E (fderiv ℝ φ x)) ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  linarith

end Smooth

/-! ### Fields in `W₀^{1,2}` -/

/-- Korn's inequality in terms of `L²` norms, for test fields. -/
theorem eLpNorm_fderiv_testFunction_le (φ : 𝓓(Ω, E)) :
    eLpNorm (fun x ↦ HSHom.ofCLM E E (fderiv ℝ φ x)) 2 (μ.restrict Ω) ≤
      (NNReal.sqrt 2 : ℝ≥0∞) *
        eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (fderiv ℝ φ x))) 2 (μ.restrict Ω) := by
  have hφ : ContDiff ℝ 2 φ := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : Continuous fun x ↦ HSHom.ofCLM E E (fderiv ℝ φ x) :=
    (HSHom.ofCLM E E).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have hs : HasCompactSupport fun x ↦ HSHom.ofCLM E E (fderiv ℝ φ x) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  have hsup : Function.support (fun x ↦ HSHom.ofCLM E E (fderiv ℝ φ x)) ⊆ Ω := fun x hx ↦ by
    refine φ.tsupport_subset (support_fderiv_subset ℝ fun h ↦ hx ?_)
    simp only [h, map_zero]
  have hsup' : Function.support (fun x ↦ HSHom.sym (HSHom.ofCLM E E (fderiv ℝ φ x))) ⊆ Ω :=
    fun x hx ↦ hsup fun h ↦ hx (by simp only [h, map_zero])
  have hc' : Continuous fun x ↦ HSHom.sym (HSHom.ofCLM E E (fderiv ℝ φ x)) :=
    HSHom.sym.continuous.comp hc
  have hs' : HasCompactSupport fun x ↦ HSHom.sym (HSHom.ofCLM E E (fderiv ℝ φ x)) :=
    hs.comp_left (map_zero _)
  rw [eLpNorm_restrict_eq_of_support_subset hc.aestronglyMeasurable hsup,
    eLpNorm_restrict_eq_of_support_subset hc'.aestronglyMeasurable hsup']
  have e {g : E → HSHom E E} (hg : Continuous g) (hgs : HasCompactSupport g) :
      eLpNorm g 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hi : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := integrable_norm_sq_of_hasCompactSupport hg hgs
    rw [eLpNorm_two_sq hg.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, e hc hs, e hc' hs', ← ENNReal.coe_pow, NNReal.sq_sqrt]
  refine (ENNReal.ofReal_le_ofReal (integral_norm_sq_fderiv_le hφ φ.hasCompactSupport)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  simp

/-- **Korn's first inequality**: for `u ∈ W₀^{1,2}(Ω; E)` with weak differential `Du`,
`‖Du‖_{L²(Ω)} ≤ √2 ‖sym Du‖_{L²(Ω)}` for the Frobenius norms. The open set `Ω` is arbitrary. -/
theorem MemWkpZero.eLpNorm_fderiv_le {u : E → E} {Du : E → E →L[ℝ] E} (hu : MemWkpZero μ Ω 2 1 u)
    (hD : HasWeakFDeriv μ Ω u Du) :
    eLpNorm (fun x ↦ HSHom.ofCLM E E (Du x)) 2 (μ.restrict Ω) ≤
      (NNReal.sqrt 2 : ℝ≥0∞) *
        eLpNorm (fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x))) 2 (μ.restrict Ω) := by
  let J : (E [×1]→L[ℝ] E) →L[ℝ] HSHom E E := (HSHom.ofCLM E E : (E →L[ℝ] E) →L[ℝ] HSHom E E) ∘L
    ((continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv :
      (E [×1]→L[ℝ] E) →L[ℝ] E →L[ℝ] E)
  have hJ (φ : 𝓓(Ω, E)) (x : E) : J (iteratedFDeriv ℝ 1 φ x) = HSHom.ofCLM E E (fderiv ℝ φ x) := by
    refine congrArg (HSHom.ofCLM E E) (ContinuousLinearMap.ext fun v ↦ ?_)
    exact (continuousMultilinearCurryFin1_apply _ _).trans (iteratedFDeriv_one_apply _)
  have h := hu.eLpNorm_le_of_forall_testFunction (q := 2) (by norm_num)
    Measure.AbsolutelyContinuous.rfl le_rfl J (Finset.univ : Finset Unit) (j := fun _ ↦ 1)
      (fun _ _ ↦ le_rfl) (fun _ ↦ HSHom.sym ∘L J) (fun _ ↦ NNReal.sqrt 2) fun φ ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.comp_apply, hJ]
    exact eLpNorm_fderiv_testFunction_le φ
  simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.comp_apply] at h
  have e : (fun x ↦ J (weakIteratedFDeriv μ Ω 1 u x)) =ᵐ[μ.restrict Ω]
      fun x ↦ HSHom.ofCLM E E (Du x) := by
    filter_upwards [hD.weakFDeriv_ae_eq] with x hx
    rw [← hx]
    rfl
  have e' : (fun x ↦ HSHom.sym (J (weakIteratedFDeriv μ Ω 1 u x))) =ᵐ[μ.restrict Ω]
      fun x ↦ HSHom.sym (HSHom.ofCLM E E (Du x)) := e.fun_comp HSHom.sym
  rwa [eLpNorm_congr_ae e, eLpNorm_congr_ae e'] at h

end PDEResLib
