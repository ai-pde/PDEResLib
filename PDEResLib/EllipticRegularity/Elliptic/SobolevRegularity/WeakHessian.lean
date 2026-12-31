import PDEResLib.EllipticRegularity.Elliptic.Schauder.HessianTrace
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# The weak Hessian and equations in non-divergence form

For `u ∈ W^{2,2}` and a constant matrix `A₀` the function `u` is a weak solution of
`−∇·(A₀ ∇u) = −tr(A₀ D²u)`, and the derivative `∂_e u` is a weak solution of
`−∇·(A₀ ∇∂_e u) = −∇·(tr(A₀ D²u) e)`.

## Main definitions

* `weakHessian Ω u`: the weak second differential.

## Main results

* `isWeakSolution_hessianTrace`: the equation of `u`.
* `isWeakSolution_weakFDeriv_apply`: the equation of `∂_e u`.
* `norm_sq_le_sum_apply_sq`: a bilinear form is bounded by its values on an orthonormal basis.
-/

open MeasureTheory TopologicalSpace Set Module
open scoped ENNReal NNReal Distributions LineDeriv

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {u : E → ℝ}

/-- The **weak Hessian** of `u` on `Ω`: `weakHessian Ω u x v w` is `∂_v ∂_w u (x)`. -/
def weakHessian (Ω : Opens E) (u : E → ℝ) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  weakFDeriv volume Ω (weakFDeriv volume Ω u)

/-- The weak differentials of a function in `W^{2,p}`. -/
theorem hasWeakFDeriv_weakHessian {p : ℝ≥0∞} (hu : MemWkp volume Ω p 2 u) :
    HasWeakFDeriv volume Ω (weakFDeriv volume Ω u) (weakHessian Ω u) :=
  (MemWkp.weakFDeriv_memWkp (k := 1) hu).hasWeakFDeriv_weakFDeriv le_rfl

/-- The weak Hessian of a function in `W^{2,p}` is in `L^p`. -/
theorem memLp_weakHessian {p : ℝ≥0∞} (hu : MemWkp volume Ω p 2 u) :
    MemLp (weakHessian Ω u) p (volume.restrict Ω) :=
  (MemWkp.weakFDeriv_memWkp (k := 1) hu).memLp_weakFDeriv le_rfl

/-- The weak Hessians on `Ω` and on a smaller open set agree almost everywhere. -/
theorem weakHessian_ae_eq_of_le {p : ℝ≥0∞} (hu : MemWkp volume Ω p 2 u) (hΩ : Ω' ≤ Ω) :
    weakHessian Ω' u =ᵐ[volume.restrict (Ω' : Set E)] weakHessian Ω u := by
  have h1 : weakFDeriv volume Ω' u =ᵐ[volume.restrict (Ω' : Set E)] weakFDeriv volume Ω u :=
    ((hu.hasWeakFDeriv_weakFDeriv one_le_two).mono hΩ).weakFDeriv_ae_eq
  exact (weakFDeriv_congr_ae h1).trans ((hasWeakFDeriv_weakHessian hu).mono hΩ).weakFDeriv_ae_eq

/-- The derivative `∂_e u` of `u ∈ W^{2,p}` is in `W^{1,p}`, with the differential `v ↦ ∂_v ∂_e u`.
-/
theorem memWkp_weakFDeriv_apply {p : ℝ≥0∞} (hu : MemWkp volume Ω p 2 u) (e : E) :
    MemWkp volume Ω p 1 (fun x ↦ weakFDeriv volume Ω u x e) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ v,
        weakFDeriv volume Ω (fun x ↦ weakFDeriv volume Ω u x e) x v = weakHessian Ω u x v e := by
  refine ⟨(MemWkp.weakFDeriv_memWkp (k := 1) hu).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ e), ?_⟩
  have h1 := ((hasWeakFDeriv_weakHessian hu).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ e)).weakFDeriv_ae_eq
  filter_upwards [h1] with x hx v
  have h2 := congrArg (fun l : E →L[ℝ] ℝ ↦ l v) hx
  simpa using h2

/-- **Derivatives commute**, tested with a function: `∫ (∂_w φ) ∂_v f = ∫ (∂_v φ) ∂_w f`. -/
theorem integral_fderiv_smul_weakLineDeriv_comm {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure V} {U : Opens V} {f f₁ f₂ : V → F} {v w : V} (h₁ : HasWeakLineDeriv μ U f v f₁)
    (h₂ : HasWeakLineDeriv μ U f w f₂) (φ : 𝓓(U, ℝ)) :
    ∫ x in U, fderiv ℝ φ x w • f₁ x ∂μ = ∫ x in U, fderiv ℝ φ x v • f₂ x ∂μ := by
  have e1 := h₁.2.2 (∂_{w} φ)
  have e2 := h₂.2.2 (∂_{v} φ)
  simp only [testFunction_lineDerivOp_apply] at e1 e2
  simp only [fderiv_testFunction_lineDerivOp_comm φ w v] at e1
  rw [← neg_neg (∫ x in U, fderiv ℝ φ x w • f₁ x ∂μ), ← e1, e2, neg_neg]

/-- **Second derivatives commute**, tested with a function: `∫ φ ∂_v ∂_e u` is symmetric. -/
theorem integral_mul_weakHessian_comm {p : ℝ≥0∞} (hu : MemWkp volume Ω p 2 u) (φ : 𝓓(Ω, ℝ))
    (v e : E) :
    ∫ x in Ω, φ x * weakHessian Ω u x v e = ∫ x in Ω, φ x * weakHessian Ω u x e v := by
  have h1 : ∀ v e : E, ∫ x in Ω, φ x * weakHessian Ω u x v e =
      ∫ x in Ω, fderiv ℝ (∂_{v} φ : 𝓓(Ω, ℝ)) x e * u x := fun v e ↦ by
    have h2 := (((hasWeakFDeriv_weakHessian hu).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ e)).2 v).2.2 φ
    have h3 := ((hu.hasWeakFDeriv_weakFDeriv one_le_two).2 e).2.2 (∂_{v} φ)
    simp only [ContinuousLinearMap.apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      testFunction_lineDerivOp_apply] at h2 h3
    rw [h3, h2, neg_neg]
  rw [h1, h1]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [fderiv_testFunction_lineDerivOp_comm φ v e x])

/-- **Third derivatives commute**, tested with a function: `∫ (∂_v φ) ∂_a ∂_e u` is symmetric in
`v` and `e`. -/
theorem integral_fderiv_mul_weakHessian_comm {p : ℝ≥0∞} (hu : MemWkp volume Ω p 2 u)
    (φ : 𝓓(Ω, ℝ)) (a v e : E) :
    ∫ x in Ω, fderiv ℝ φ x v * weakHessian Ω u x a e =
      ∫ x in Ω, fderiv ℝ φ x e * weakHessian Ω u x a v := by
  have h1 : ∀ v e : E, ∫ x in Ω, fderiv ℝ φ x v * weakHessian Ω u x a e =
      ∫ x in Ω, fderiv ℝ (∂_{a} (∂_{v} φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) x e * u x := fun v e ↦ by
    have h2 := (((hasWeakFDeriv_weakHessian hu).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ e)).2 a).2.2 (∂_{v} φ)
    have h3 := ((hu.hasWeakFDeriv_weakFDeriv one_le_two).2 e).2.2 (∂_{a} (∂_{v} φ : 𝓓(Ω, ℝ)))
    simp only [ContinuousLinearMap.apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      testFunction_lineDerivOp_apply] at h2 h3
    rw [h3, h2, neg_neg]
  have h4 : ∀ v : E, (∂_{a} (∂_{v} φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) = ∂_{v} (∂_{a} φ : 𝓓(Ω, ℝ)) := fun v ↦ by
    ext x
    rw [testFunction_lineDerivOp_apply, testFunction_lineDerivOp_apply]
    exact fderiv_testFunction_lineDerivOp_comm φ v a x
  rw [h1, h1, h4, h4]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [fderiv_testFunction_lineDerivOp_comm (∂_{a} φ : 𝓓(Ω, ℝ)) v e x])

/-- The flux `A₀ ∇w` in an orthonormal basis. -/
theorem apply_weakGrad_eq_sum (A₀ : E →L[ℝ] E) (l : E →L[ℝ] ℝ) (w : E → ℝ) (x : E) :
    l (A₀ (weakGrad Ω w x)) = ∑ i, weakFDeriv volume Ω w x (stdOrthonormalBasis ℝ E i) *
      l (A₀ (stdOrthonormalBasis ℝ E i)) := by
  set e := stdOrthonormalBasis ℝ E
  conv_lhs => rw [← e.sum_repr' (weakGrad Ω w x)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_weakGrad]

/-- A test function multiplied by a function in `L²` is integrable. -/
theorem integrable_testFunction_mul {φ g : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : MemLp g 2 (volume.restrict (Ω : Set E))) :
    Integrable (fun x ↦ φ x * g x) (volume.restrict (Ω : Set E)) := by
  have h1 : MemLp φ 2 (volume.restrict (Ω : Set E)) :=
    (hφ.memLp_of_hasCompactSupport hφc).restrict _
  exact h1.integrable_mul hg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The values at a vector of an operator-valued function in `L^p` are in `L^p`. -/
theorem memLp_clm_apply {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ≥0∞} {ν : Measure X} {H : X → E →L[ℝ] G} (hH : MemLp H p ν) (v : E) :
    MemLp (fun x ↦ H x v) p ν := by
  have h1 : AEStronglyMeasurable (fun x ↦ H x v) ν :=
    (ContinuousLinearMap.apply ℝ G v).continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable
  have h2 : ∀ x, ‖H x v‖ ≤ ‖v‖ * ‖H x‖ := fun x ↦ by
    rw [mul_comm]
    exact (H x).le_opNorm v
  exact hH.of_le_mul h1 (ae_of_all _ h2)

/-- **The equation of `u ∈ W^{2,2}`** for a constant matrix: `−∇·(A₀ ∇u) = −tr(A₀ D²u)`. -/
theorem isWeakSolution_hessianTrace (hu : MemWkp volume Ω 2 2 u) (A₀ : E →L[ℝ] E) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 (fun x ↦ -hessianTrace A₀ (weakHessian Ω u x)) 0 u := by
  refine ⟨hu.of_le one_le_two, fun φ ↦ ?_⟩
  set e := stdOrthonormalBasis ℝ E with he
  have mH := fun v w ↦ memLp_clm_apply (memLp_clm_apply (memLp_weakHessian hu) v) w
  have mD : ∀ v, MemLp (fun x ↦ weakFDeriv volume Ω u x v) 2 (volume.restrict (Ω : Set E)) :=
    memLp_clm_apply (hu.memLp_weakFDeriv one_le_two)
  have iφ : ∀ v w, Integrable (fun x ↦ φ x * weakHessian Ω u x v w)
      (volume.restrict (Ω : Set E)) := fun v w ↦
    integrable_testFunction_mul φ.contDiff.continuous φ.hasCompactSupport (mH v w)
  have iD : ∀ v w, Integrable (fun x ↦ fderiv ℝ φ x w * weakFDeriv volume Ω u x v)
      (volume.restrict (Ω : Set E)) := fun v w ↦
    integrable_testFunction_mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const) (φ.hasCompactSupport.fderiv_apply ℝ w) (mD v)
  calc weakForm Ω (fun _ ↦ A₀) 0 u φ
      = ∫ x in Ω, ∑ i, fderiv ℝ φ x (A₀ (e i)) * weakFDeriv volume Ω u x (e i) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
        rw [apply_weakGrad_eq_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ i, ∫ x in Ω, fderiv ℝ φ x (A₀ (e i)) * weakFDeriv volume Ω u x (e i) :=
        integral_finsetSum _ fun i _ ↦ iD _ _
    _ = ∑ i, -∫ x in Ω, φ x * weakHessian Ω u x (e i) (A₀ (e i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_mul_weakHessian_comm hu]
        have h2 := (((hasWeakFDeriv_weakHessian hu).continuousLinearMap_comp
          (ContinuousLinearMap.apply ℝ ℝ (e i))).2 (A₀ (e i))).2.2 φ
        simpa only [ContinuousLinearMap.apply_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply] using h2
    _ = dataForm Ω (fun x ↦ -hessianTrace A₀ (weakHessian Ω u x)) 0 φ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ iφ _ _, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.zero_apply, map_zero, add_zero, hessianTrace, ← Finset.mul_sum]
        ring

/-- **The equation of `∂_e u`** for `u ∈ W^{2,2}` and a constant matrix:
`−∇·(A₀ ∇∂_e u) = −∇·(tr(A₀ D²u) e)`. -/
theorem isWeakSolution_weakFDeriv_apply (hu : MemWkp volume Ω 2 2 u) (A₀ : E →L[ℝ] E) (e : E) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 0 (fun x ↦ hessianTrace A₀ (weakHessian Ω u x) • e)
      (fun x ↦ weakFDeriv volume Ω u x e) := by
  obtain ⟨hw, hDw⟩ := memWkp_weakFDeriv_apply hu e
  refine ⟨hw, fun φ ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ E with hb
  have mH := fun v w ↦ memLp_clm_apply (memLp_clm_apply (memLp_weakHessian hu) v) w
  have iH : ∀ a v w, Integrable (fun x ↦ fderiv ℝ φ x a * weakHessian Ω u x v w)
      (volume.restrict (Ω : Set E)) := fun a v w ↦
    integrable_testFunction_mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const) (φ.hasCompactSupport.fderiv_apply ℝ a) (mH v w)
  calc weakForm Ω (fun _ ↦ A₀) 0 (fun x ↦ weakFDeriv volume Ω u x e) φ
      = ∫ x in Ω, ∑ i, fderiv ℝ φ x (A₀ (b i)) * weakHessian Ω u x (b i) e := by
        refine integral_congr_ae ?_
        filter_upwards [hDw] with x hx
        simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
        rw [apply_weakGrad_eq_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx, mul_comm]
    _ = ∑ i, ∫ x in Ω, fderiv ℝ φ x (A₀ (b i)) * weakHessian Ω u x (b i) e :=
        integral_finsetSum _ fun i _ ↦ iH _ _ _
    _ = ∑ i, ∫ x in Ω, fderiv ℝ φ x e * weakHessian Ω u x (b i) (A₀ (b i)) :=
        Finset.sum_congr rfl fun i _ ↦ integral_fderiv_mul_weakHessian_comm hu φ _ _ _
    _ = dataForm Ω 0 (fun x ↦ hessianTrace A₀ (weakHessian Ω u x) • e) φ := by
        rw [← integral_finsetSum _ fun i _ ↦ iH _ _ _]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.zero_apply, zero_mul, zero_add, hessianTrace, ← Finset.mul_sum, map_smul,
          smul_eq_mul]
        ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bilinear form is bounded by its values on an orthonormal basis: `‖B‖² ≤ ∑ ‖B(·, e_i)‖²`. -/
theorem norm_sq_le_sum_apply_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ‖B‖ ^ 2 ≤ ∑ i, ‖B.flip (b i)‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖B.flip (b i)‖ ^ 2 := by positivity
  suffices h : ‖B‖ ≤ √(∑ i, ‖B.flip (b i)‖ ^ 2) from
    (pow_le_pow_left₀ (norm_nonneg B) h 2).trans_eq (Real.sq_sqrt h0)
  refine B.opNorm_le_bound₂ (Real.sqrt_nonneg _) fun v w ↦ ?_
  have h1 : B v w = ∑ i, inner ℝ (b i) w * B.flip (b i) v := by
    conv_lhs => rw [← b.sum_repr' w]
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply]
  have h2 : ∑ i, ‖(inner ℝ (b i) w : ℝ)‖ ^ 2 = ‖w‖ ^ 2 := b.sum_sq_norm_inner_right w
  calc ‖B v w‖ ≤ ∑ i, ‖(inner ℝ (b i) w : ℝ)‖ * (‖B.flip (b i)‖ * ‖v‖) := by
        rw [h1]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul]
        gcongr
        exact (B.flip (b i)).le_opNorm v
    _ = (∑ i, ‖(inner ℝ (b i) w : ℝ)‖ * ‖B.flip (b i)‖) * ‖v‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (√(∑ i, ‖(inner ℝ (b i) w : ℝ)‖ ^ 2) * √(∑ i, ‖B.flip (b i)‖ ^ 2)) * ‖v‖ := by
        gcongr
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        rw [h2, Real.sqrt_sq (norm_nonneg w)]
        ring

/-! ### The trace with a nearby matrix -/

section Trace

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace of measurable functions is measurable. -/
theorem aestronglyMeasurable_hessianTrace {A : X → E →L[ℝ] E} {H : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hA : AEStronglyMeasurable A ν) (hH : AEStronglyMeasurable H ν) :
    AEStronglyMeasurable (fun x ↦ hessianTrace (A x) (H x)) ν := by
  have h1 : Continuous fun q : (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] ℝ) ↦ hessianTrace q.1 q.2 := by
    unfold hessianTrace
    fun_prop
  exact h1.comp_aestronglyMeasurable (hA.prodMk hH)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace of a constant matrix with a function in `L^p` is in `L^p`. -/
theorem memLp_hessianTrace {p : ℝ≥0∞} (A₀ : E →L[ℝ] E) {H : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hH : MemLp H p ν) : MemLp (fun x ↦ hessianTrace A₀ (H x)) p ν := by
  exact memLp_finsetSum _ fun i _ ↦ memLp_clm_apply (memLp_clm_apply hH _) _

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace of a bounded matrix with a function in `L^p` is in `L^p`. -/
theorem memLp_hessianTrace_of_norm_le {p : ℝ≥0∞} {A : X → E →L[ℝ] E} {H : X → E →L[ℝ] E →L[ℝ] ℝ}
    {M : ℝ} (hA : AEStronglyMeasurable A ν) (hM : ∀ᵐ x ∂ν, ‖A x‖ ≤ M) (hH : MemLp H p ν) :
    MemLp (fun x ↦ hessianTrace (A x) (H x)) p ν := by
  have h1 : ∀ᵐ x ∂ν, ‖hessianTrace (A x) (H x)‖ ≤ finrank ℝ E * M * ‖H x‖ := by
    filter_upwards [hM] with x hx
    have h2 : ‖A x‖ * ‖H x‖ ≤ M * ‖H x‖ :=
      mul_le_mul_of_nonneg_right hx (ContinuousLinearMap.opNorm_nonneg _)
    rw [mul_assoc]
    exact (abs_hessianTrace_le (A x) (H x)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact MemLp.of_le_mul (E := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) hH
    (aestronglyMeasurable_hessianTrace hA hH.aestronglyMeasurable) h1

omit [MeasurableSpace E] [BorelSpace E] in
/-- The difference of a number and the trace with a nearby matrix. -/
theorem enorm_sub_hessianTrace_le {A A₀ : E →L[ℝ] E} {ω : ℝ} (h : ‖A - A₀‖ ≤ ω) (t : ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖t - hessianTrace A₀ H‖ₑ ≤
      ‖t - hessianTrace A H‖ₑ + ENNReal.ofReal (finrank ℝ E * ω) * ‖H‖ₑ := by
  have hω : 0 ≤ ω := (norm_nonneg _).trans h
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := abs_hessianTrace_le (A - A₀) H
  rw [hessianTrace_sub_left] at h1
  have h2 : t - hessianTrace A₀ H =
      (t - hessianTrace A H) + (hessianTrace A H - hessianTrace A₀ H) := by ring
  calc ‖t - hessianTrace A₀ H‖
      ≤ ‖t - hessianTrace A H‖ + ‖hessianTrace A H - hessianTrace A₀ H‖ := by
        rw [h2]
        exact norm_add_le _ _
    _ ≤ ‖t - hessianTrace A H‖ + finrank ℝ E * (‖A - A₀‖ * ‖H‖) := by gcongr; exact h1
    _ ≤ ‖t - hessianTrace A H‖ + finrank ℝ E * (ω * ‖H‖) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace with a nearby matrix. -/
theorem enorm_hessianTrace_le {A A₀ : E →L[ℝ] E} {ω : ℝ} (h : ‖A - A₀‖ ≤ ω)
    (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖hessianTrace A₀ H‖ₑ ≤ ‖hessianTrace A H‖ₑ + ENNReal.ofReal (finrank ℝ E * ω) * ‖H‖ₑ := by
  simpa only [zero_sub, eNorm_neg] using enorm_sub_hessianTrace_le h 0 H

omit [MeasurableSpace E] [BorelSpace E] in
/-- The `L^p` norm of the difference of a function and the trace with a nearby matrix. -/
theorem eLpNorm_sub_hessianTrace_le {A : X → E →L[ℝ] E} {A₀ : E →L[ℝ] E} {g : X → ℝ}
    {H : X → E →L[ℝ] E →L[ℝ] ℝ} {ω : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : AEStronglyMeasurable g ν)
    (hA : AEStronglyMeasurable A ν) (hH : AEStronglyMeasurable H ν)
    (hω : ∀ᵐ x ∂ν, ‖A x - A₀‖ ≤ ω) :
    eLpNorm (fun x ↦ g x - hessianTrace A₀ (H x)) p ν ≤
      eLpNorm (fun x ↦ g x - hessianTrace (A x) (H x)) p ν +
        ENNReal.ofReal (finrank ℝ E * ω) * eLpNorm H p ν := by
  have m1 : AEStronglyMeasurable (fun x ↦ g x - hessianTrace (A x) (H x)) ν :=
    hg.sub (aestronglyMeasurable_hessianTrace hA hH)
  have m2 : AEStronglyMeasurable (fun x ↦ g x - hessianTrace A₀ (H x)) ν :=
    hg.sub (aestronglyMeasurable_hessianTrace (aestronglyMeasurable_const (b := A₀)) hH)
  have h1 : eLpNorm (fun x ↦ g x - hessianTrace A₀ (H x)) p ν ≤ eLpNorm
      ((fun x ↦ ‖g x - hessianTrace (A x) (H x)‖) + (finrank ℝ E * ω) • fun x ↦ ‖H x‖) p ν := by
    refine eLpNorm_mono_ae_real m2 ?_
    filter_upwards [hω] with x hx
    have h0 : 0 ≤ ω := (norm_nonneg _).trans hx
    have h2 := enorm_sub_hessianTrace_le hx (g x) (H x)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
    have h3 : 0 ≤ ‖g x - hessianTrace (A x) (H x)‖ + finrank ℝ E * ω * ‖H x‖ := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff h3).1 h2
  refine h1.trans ((eLpNorm_add_le hp).trans (add_le_add (eLpNorm_norm _ m1).le ?_))
  rw [eLpNorm_const_smul, eLpNorm_norm (F := E →L[ℝ] E →L[ℝ] ℝ) H hH, Real.eNorm_eq_ofReal_abs]
  rcases eq_or_ne ν 0 with rfl | h
  · simp
  · have := ae_neBot.2 h
    obtain ⟨x, hx⟩ := hω.exists
    have h0 : 0 ≤ ω := (norm_nonneg _).trans hx
    rw [abs_of_nonneg (by positivity)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The `L^p` norm of the trace with a nearby matrix. -/
theorem eLpNorm_hessianTrace_le {A : X → E →L[ℝ] E} {A₀ : E →L[ℝ] E}
    {H : X → E →L[ℝ] E →L[ℝ] ℝ} {ω : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hA : AEStronglyMeasurable A ν) (hH : AEStronglyMeasurable H ν)
    (hω : ∀ᵐ x ∂ν, ‖A x - A₀‖ ≤ ω) :
    eLpNorm (fun x ↦ hessianTrace A₀ (H x)) p ν ≤
      eLpNorm (fun x ↦ hessianTrace (A x) (H x)) p ν +
        ENNReal.ofReal (finrank ℝ E * ω) * eLpNorm H p ν := by
  have h1 := eLpNorm_sub_hessianTrace_le hp (aestronglyMeasurable_const (b := (0 : ℝ))) hA hH hω
  simp only [zero_sub] at h1
  have h2 : ∀ g : X → ℝ, eLpNorm (fun x ↦ -g x) p ν = eLpNorm g p ν := fun g ↦ eLpNorm_neg g p ν
  rwa [h2, h2] at h1

/-- A function which is bounded by a finite sum of norms has at most the sum of the `L^p` norms. -/
theorem eLpNorm_le_sum_of_norm_le {G G' ι : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G']
    [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) {h : X → G} {k : ι → X → G'} (hh : AEStronglyMeasurable h ν)
    (hk : ∀ i, AEStronglyMeasurable (k i) ν) (hle : ∀ᵐ x ∂ν, ‖h x‖ ≤ ∑ i, ‖k i x‖) :
    eLpNorm h p ν ≤ ∑ i, eLpNorm (k i) p ν := by
  have h1 : (fun x ↦ ∑ i, ‖k i x‖) = ∑ i, fun x ↦ ‖k i x‖ := by
    ext x
    rw [Finset.sum_apply]
  refine (eLpNorm_mono_ae_real hh hle).trans ?_
  rw [h1]
  exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ ↦ (eLpNorm_norm _ (hk i)).le)

/-- The square of the norm with values in `[0, ∞]`. -/
theorem enorm_sq_eq_ofReal {G : Type*} [NormedAddCommGroup G] (x : G) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bilinear form is bounded by the sum of its values on an orthonormal basis. -/
theorem norm_le_sum_flip_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ‖B‖ ≤ ∑ i, ‖B.flip (b i)‖ := by
  refine B.opNorm_le_bound₂ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun v w ↦ ?_
  have h1 : B v w = ∑ i, inner ℝ (b i) w * B.flip (b i) v := by
    conv_lhs => rw [← b.sum_repr' w]
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply]
  rw [h1, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h2 : ‖(inner ℝ (b i) w : ℝ)‖ ≤ ‖w‖ := by
    simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (b i) w
  calc ‖inner ℝ (b i) w * B.flip (b i) v‖ ≤ ‖w‖ * (‖B.flip (b i)‖ * ‖v‖) := by
        rw [norm_mul]
        gcongr
        exact (B.flip (b i)).le_opNorm v
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sum of the squares of the values on an orthonormal basis is comparable to the square of the
norm. -/
theorem enorm_sq_le_sum_and_sum_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖B‖ₑ ^ 2 ≤ ∑ i, ‖B.flip (b i)‖ₑ ^ 2 ∧
      ∑ i, ‖B.flip (b i)‖ₑ ^ 2 ≤ Fintype.card ι * ‖B‖ₑ ^ 2 := by
  constructor
  · calc ‖B‖ₑ ^ 2 = ENNReal.ofReal (‖B‖ ^ 2) := enorm_sq_eq_ofReal B
      _ ≤ ENNReal.ofReal (∑ i, ‖B.flip (b i)‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (norm_sq_le_sum_apply_sq b B)
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
          exact Finset.sum_congr rfl fun i _ ↦ (enorm_sq_eq_ofReal _).symm
  · have h1 : ∀ i, ‖B.flip (b i)‖ₑ ^ 2 ≤ ‖B‖ₑ ^ 2 := fun i ↦ by
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖B.flip (b i)‖ ≤ ‖B.flip‖ * ‖b i‖ := B.flip.le_opNorm _
        _ = ‖B‖ := by rw [b.norm_eq_one, mul_one, ContinuousLinearMap.opNorm_flip]
    calc ∑ i, ‖B.flip (b i)‖ₑ ^ 2 ≤ ∑ _i : ι, ‖B‖ₑ ^ 2 := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The data `(t − tr(A₀ H)) e_i` in terms of `t − tr(A H)` and `H`. -/
theorem sum_enorm_sub_hessianTrace_smul_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {A A₀ : E →L[ℝ] E} {ω : ℝ} (h : ‖A - A₀‖ ≤ ω) (t : ℝ) (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ i, ‖(t - hessianTrace A₀ H) • b i‖ₑ ^ 2 ≤
      2 * Fintype.card ι * ENNReal.ofReal (finrank ℝ E * ω) ^ 2 * ‖H‖ₑ ^ 2 +
        2 * Fintype.card ι * ‖t - hessianTrace A H‖ₑ ^ 2 := by
  have h2 : ∀ i, ‖(t - hessianTrace A₀ H) • b i‖ₑ = ‖t - hessianTrace A₀ H‖ₑ := fun i ↦ by
    rw [← ofReal_norm, norm_smul, b.norm_eq_one, mul_one, ofReal_norm]
  have h3 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖t - hessianTrace A H‖ₑ
    (ENNReal.ofReal (finrank ℝ E * ω) * ‖H‖ₑ) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h3
  simp only [ENNReal.rpow_two] at h3
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card ι : ℝ≥0∞) * ‖t - hessianTrace A₀ H‖ₑ ^ 2
      ≤ Fintype.card ι * (2 * (‖t - hessianTrace A H‖ₑ ^ 2 +
          (ENNReal.ofReal (finrank ℝ E * ω) * ‖H‖ₑ) ^ 2)) := by
        gcongr
        exact (pow_le_pow_left₀ zero_le (enorm_sub_hessianTrace_le h t H) 2).trans h3
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The data of the equations for the derivatives `∂_i u` in terms of `tr(A D²u)` and `D²u`. -/
theorem sum_enorm_hessianTrace_smul_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {A A₀ : E →L[ℝ] E} {ω : ℝ} (h : ‖A - A₀‖ ≤ ω) (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ i, ‖hessianTrace A₀ H • b i‖ₑ ^ 2 ≤
      2 * Fintype.card ι * ENNReal.ofReal (finrank ℝ E * ω) ^ 2 * ‖H‖ₑ ^ 2 +
        2 * Fintype.card ι * ‖hessianTrace A H‖ₑ ^ 2 := by
  simpa only [zero_sub, neg_smul, eNorm_neg] using sum_enorm_sub_hessianTrace_smul_le b h 0 H

/-- The `L^q` norm of the weak Hessian is at most the sum of those of the gradients of `∂_i u`. -/
theorem eLpNorm_weakHessian_le_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hu : MemWkp volume Ω p 2 u) {S : Set E} (hS : S ⊆ Ω) :
    eLpNorm (weakHessian Ω u) q (volume.restrict S) ≤ ∑ i, eLpNorm
      (weakFDeriv volume Ω fun x ↦ weakFDeriv volume Ω u x (b i)) q (volume.restrict S) := by
  have hr := Measure.restrict_mono hS (le_refl (volume : Measure E))
  have mH := (memLp_weakHessian hu).aestronglyMeasurable.mono_measure hr
  have hDw := fun i ↦ memWkp_weakFDeriv_apply hu (b i)
  refine eLpNorm_le_sum_of_norm_le (G := E →L[ℝ] E →L[ℝ] ℝ) hq mH
    (fun i ↦ ((hDw i).1.memLp_weakFDeriv le_rfl).aestronglyMeasurable.mono_measure hr) ?_
  filter_upwards [ae_all_iff.2 fun i ↦ ae_mono hr (hDw i).2] with x hx
  refine (norm_le_sum_flip_apply b (weakHessian Ω u x)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ congrArg norm ?_
  ext v
  exact (hx i v).symm

end Trace

end EllipticRegularity
