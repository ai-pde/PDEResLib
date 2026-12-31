import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Composition
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoints of pseudodifferential operators

The right quantization of a symbol `c ∈ S^m_{1,0}` is the pseudodifferential operator with the
symbol

`c^♯(x, ξ) = ∬ e^{−2πi y·η} c(x + y, ξ + η) dy dη ∈ S^m_{1,0}`,

and `c^♯ ∼ ∑_α (2πi)^{−|α|} (α!)⁻¹ ∂_ξ^α ∂_x^α c`. For `c(x, ξ) = a(x, ξ)*` this is the symbol of
the adjoint of `Op(a)`.

## Main definitions

* `symbolRight c`: the symbol `c^♯`.
* `symbolAdjoint a`: the symbol `a^* = (a(x, ξ)*)^♯` of the adjoint.

## Main results

* `pseudodiffOpRight_eq_pseudodiffOp`: `Op_R(c) = Op(c^♯)`.
* `IsSymbol.symbolRight_sub_sum`: the asymptotic expansion of `c^♯`.
* `integral_inner_pseudodiffOp`: **the adjoint of `Op(a)`** with respect to the pairing of `L²` is
  `Op(a^*)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.7.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace Real

noncomputable section

namespace PDEResLib

section Right

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {m : ℝ} {c : E × E → F →L[ℂ] G}

/-! ### The left symbol of the right quantization -/

/-- The function `c(x + y, ξ + η)` of `(x, ξ; y, η)` is a double symbol. -/
theorem isDoubleSymbol_add (hc : IsSymbol 1 0 m c) :
    IsDoubleSymbol m fun (_ : Unit) (z : (E × E) × (E × E)) ↦ c (z.1 + z.2) := by
  have h := isDoubleSymbol_comp (isSymbol_iff_family.1 hc) 1 (β := 1) (by simp)
  simp only [one_smul] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- The operator `T = (2πi)⁻¹ ∂_y·∂_η` applied to `c(x + y, ξ + η)`. -/
private theorem paramCrossDeriv_add (hc : ContDiff ℝ ∞ c) :
    (paramCrossDeriv fun z : (E × E) × (E × E) ↦ c (z.1 + z.2))
      = fun z ↦ crossDeriv c (z.1 + z.2) := by
  have h {f : E × E → F →L[ℂ] G} (hf : ContDiff ℝ ∞ f) (z : (E × E) × (E × E)) (u : E × E) :
      fderiv ℝ (fun z : (E × E) × (E × E) ↦ f (z.1 + z.2)) z (0, u) = fderiv ℝ f (z.1 + z.2) u := by
    have h1 : HasFDerivAt (fun z : (E × E) × (E × E) ↦ z.1 + z.2)
        (ContinuousLinearMap.fst ℝ (E × E) (E × E) + ContinuousLinearMap.snd ℝ (E × E) (E × E)) z :=
      hasFDerivAt_fst.add hasFDerivAt_snd
    have h2 : HasFDerivAt f (fderiv ℝ f (z.1 + z.2)) (z.1 + z.2) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have h3 := congrArg (fun T ↦ T (0, u)) (h2.comp z h1).fderiv
    refine h3.trans ?_
    simp
  ext z : 1
  simp only [paramCrossDeriv, crossDeriv, h hc, h (contDiff_fderiv_apply_const hc _)]

/-- The iterates of `T` applied to `c(x + y, ξ + η)`. -/
private theorem paramCrossDeriv_iterate_add (hc : ContDiff ℝ ∞ c) (k : ℕ) :
    paramCrossDeriv^[k] (fun z : (E × E) × (E × E) ↦ c (z.1 + z.2))
      = fun z ↦ crossDeriv^[k] c (z.1 + z.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, paramCrossDeriv_add (contDiff_crossDeriv_iterate hc k)]
    simp only [Function.iterate_succ_apply']

variable [MeasurableSpace E] [BorelSpace E]

/-- **The left symbol of a right quantization**: `c^♯(x, ξ) = ∬ e^{−2πi y·η} c(x + y, ξ + η) dy dη`,
as an oscillatory integral. -/
def symbolRight (c : E × E → F →L[ℂ] G) (p : E × E) : F →L[ℂ] G :=
  oscIntegral fun q ↦ c (p + q)

variable [CompleteSpace G]

/-- `c^♯` is a symbol of the same order as `c`. -/
theorem IsSymbol.symbolRight (hc : IsSymbol 1 0 m c) : IsSymbol 1 0 m (symbolRight c) :=
  (isDoubleSymbol_add hc).isSymbolFamily_oscIntegral.isSymbol ()

/-- **The asymptotic expansion of the left symbol** of a right quantization: the difference
`c^♯ − ∑_{k < N} (1/k!) ((2πi)⁻¹ ∂_x·∂_ξ)ᵏ c` has order `m − N`. -/
theorem IsSymbol.symbolRight_sub_sum (hc : IsSymbol 1 0 m c) (N : ℕ) :
    IsSymbol 1 0 (m - N) fun p ↦ PDEResLib.symbolRight c p
      - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • crossDeriv^[k] c p := by
  have h := ((isDoubleSymbol_add hc).isSymbolFamily_oscIntegral_sub_sum N).isSymbol ()
  simp only [paramCrossDeriv_iterate_add hc.contDiff, add_zero] at h
  exact h

/-- The leading term: `c^♯ − c` is a symbol of order `m − 1`. -/
theorem IsSymbol.symbolRight_sub (hc : IsSymbol 1 0 m c) :
    IsSymbol 1 0 (m - 1) fun p ↦ PDEResLib.symbolRight c p - c p := by
  simpa using hc.symbolRight_sub_sum 1

omit [CompleteSpace G] in
/-- The symbol `1` defines the identity operator. -/
theorem pseudodiffOp_id [CompleteSpace F] :
    pseudodiffOp (fun _ : E × E ↦ ContinuousLinearMap.id ℂ F)
      = ContinuousLinearMap.id ℂ 𝓢(E, F) := by
  ext f x
  have h1 : (𝓕⁻ (𝓕 f : 𝓢(E, F)) : 𝓢(E, F)) x = f x :=
    congrArg (fun g : 𝓢(E, F) ↦ g x) (FourierTransform.fourierInv_fourier_eq f)
  rw [pseudodiffOp_apply (isSymbol_const (ρ := 1) (δ := 0) _), ContinuousLinearMap.id_apply, ← h1,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [real_inner_comm ξ x]
  rfl

/-- **The right quantization is a pseudodifferential operator**: `Op_R(c) = Op(c^♯)`. -/
theorem pseudodiffOpRight_eq_pseudodiffOp [CompleteSpace F] (hc : IsSymbol 1 0 m c) :
    pseudodiffOpRight c = pseudodiffOp (symbolRight c) := by
  ext f x
  have h1 : pseudodiffOpRight c f x = pseudodiffOpRight c
      (pseudodiffOp (fun _ : E × E ↦ ContinuousLinearMap.id ℂ F) f) x := by
    rw [pseudodiffOp_id, ContinuousLinearMap.id_apply]
  obtain ⟨M, -, hP⟩ := (isDoubleSymbol_add hc).isParamAmplitude
  rw [h1, pseudodiffOpRight_pseudodiffOp_apply hc (isSymbol_const _),
    pseudodiffOp_apply hc.symbolRight]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h3 : IsAmplitude M fun _ : Unit ↦ fun q ↦ c ((x, ξ) + q) :=
    hP.isAmplitude (fun p ↦ bracket_rpow_nonneg _ _) (p := fun _ ↦ (x, ξ)) fun _ ↦ le_rfl
  have h4 := h3.oscIntegral_clm_comp (ContinuousLinearMap.apply ℂ G ((𝓕 f : 𝓢(E, F)) ξ)) ()
  exact congrArg ((𝐞 ⟪x, ξ⟫ : ℂ) • ·) h4

end Right

/-! ### Fubini's theorem for the pairing -/

section Pairing

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ δ m : ℝ}
  {a : E × E → F →L[ℂ] G}

/-- The function `a(x, ξ) f̂(ξ)`, paired with a Schwartz function of `x`, is integrable on the
product space. -/
theorem IsSymbol.integrable_prod_norm_mul_norm {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] (ha : IsSymbol ρ δ m a) (f : 𝓢(E, F)) (g : 𝓢(E, K)) :
    Integrable (fun z : E × E ↦ ‖g z.1‖ * ‖a z (𝓕 f z.2)‖) (volume.prod volume) := by
  let r : ℕ := Module.finrank ℝ E + 1
  obtain ⟨C, hC⟩ := (ha.hasRapidDecaySnd (𝓕 f : 𝓢(E, F)).isSchwartzFamily r).norm_le
  have hcont : Continuous fun z : E × E ↦ ‖g z.1‖ * ‖a z (𝓕 f z.2)‖ :=
    (g.continuous.comp continuous_fst).norm.mul (ha.contDiff.continuous.clm_apply
      ((𝓕 f : 𝓢(E, F)).continuous.comp continuous_snd)).norm
  refine ((g.integrable.norm.mul_prod (integrable_bracket_rpow (E := E) (r := -(r : ℝ))
    (by simp [r]))).const_mul C).mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h1 := hC () z
  rw [Real.rpow_zero, one_mul] at h1
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖g z.1‖ * ‖a z (𝓕 f z.2)‖ ≤ ‖g z.1‖ * (C * bracket z.2 ^ (-(r : ℝ))) := by gcongr
    _ = _ := by ring

end Pairing

/-! ### The adjoint -/

section Adjoint

open scoped InnerProductSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℝ} {a : E × E → F →L[ℂ] G}

/-- The adjoint of continuous linear maps as a real linear map. -/
def adjointRCLM (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] :
    (F →L[ℂ] G) →L[ℝ] G →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ContinuousLinearMap.adjoint T
      map_add' := fun S T ↦ map_add _ S T
      map_smul' := fun r T ↦ by
        rw [← Complex.coe_smul r T, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
        rfl } 1 fun T ↦ by
      rw [one_mul]
      exact (ContinuousLinearMap.adjoint.norm_map T).le

/-- The value of `adjointRCLM`. -/
theorem adjointRCLM_apply (T : F →L[ℂ] G) :
    adjointRCLM F G T = ContinuousLinearMap.adjoint T := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise adjoint of a symbol is a symbol. -/
theorem IsSymbol.adjoint {ρ δ : ℝ} (ha : IsSymbol ρ δ m a) :
    IsSymbol ρ δ m fun z ↦ ContinuousLinearMap.adjoint (a z) :=
  ha.clm_comp (adjointRCLM F G)

/-- **The symbol of the adjoint** of `Op(a)`: the oscillatory integral
`a^*(x, ξ) = ∬ e^{−2πi y·η} a(x + y, ξ + η)* dy dη`. -/
def symbolAdjoint (a : E × E → F →L[ℂ] G) : E × E → G →L[ℂ] F :=
  symbolRight fun z ↦ ContinuousLinearMap.adjoint (a z)

/-- `a^*` is a symbol of the same order as `a`. -/
theorem IsSymbol.symbolAdjoint (ha : IsSymbol 1 0 m a) : IsSymbol 1 0 m (symbolAdjoint a) :=
  ha.adjoint.symbolRight

/-- The leading term: `a^* − a(x, ξ)*` is a symbol of order `m − 1`. -/
theorem IsSymbol.symbolAdjoint_sub (ha : IsSymbol 1 0 m a) : IsSymbol 1 0 (m - 1)
    fun p ↦ PDEResLib.symbolAdjoint a p - ContinuousLinearMap.adjoint (a p) :=
  ha.adjoint.symbolRight_sub

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
/-- The inner product with a fixed vector on the right and integrals. -/
private theorem integral_inner_const {μ : Measure E} {h : E → F} (hh : Integrable h μ) (v : F) :
    ∫ x, ⟪h x, v⟫_ℂ ∂μ = ⟪∫ x, h x ∂μ, v⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hh v, ← integral_conj]
  simp only [inner_conj_symm]

/-- **The adjoint theorem**: with respect to the pairing `∫ ⟪f, g⟫` the adjoint of `Op(a)` is
`Op(a^*)`. -/
theorem integral_inner_pseudodiffOp (ha : IsSymbol 1 0 m a) (f : 𝓢(E, F)) (g : 𝓢(E, G)) :
    ∫ x, ⟪g x, pseudodiffOp a f x⟫_ℂ = ∫ x, ⟪pseudodiffOp (symbolAdjoint a) g x, f x⟫_ℂ := by
  have hc := ha.adjoint
  have h1 : pseudodiffOp (symbolAdjoint a) g
      = pseudodiffOpRight (fun z ↦ ContinuousLinearMap.adjoint (a z)) g := by
    rw [pseudodiffOpRight_eq_pseudodiffOp hc]
    rfl
  -- Plancherel's theorem on the right side.
  have h2 : ∫ x, ⟪pseudodiffOp (symbolAdjoint a) g x, f x⟫_ℂ
      = ∫ ξ, ⟪dualQuantizeCLM (fun z ↦ ContinuousLinearMap.adjoint (a z)) g ξ, 𝓕 f ξ⟫_ℂ := by
    rw [h1, ← fourier_pseudodiffOpRight]
    exact (SchwartzMap.integral_sesq_fourier_fourier _ f (innerSL ℂ)).symm
  have h3 (x : E) : ⟪g x, pseudodiffOp a f x⟫_ℂ
      = ∫ ξ, ⟪g x, (𝐞 ⟪x, ξ⟫_ℝ : ℂ) • a (x, ξ) (𝓕 f ξ)⟫_ℂ := by
    rw [pseudodiffOp_apply ha, integral_inner (ha.integrable_quantize f x)]
  have h4 (ξ : E) : ⟪dualQuantizeCLM (fun z ↦ ContinuousLinearMap.adjoint (a z)) g ξ, 𝓕 f ξ⟫_ℂ
      = ∫ x, ⟪g x, (𝐞 ⟪x, ξ⟫_ℝ : ℂ) • a (x, ξ) (𝓕 f ξ)⟫_ℂ := by
    rw [dualQuantizeCLM_apply hc, ← integral_inner_const (hc.integrable_dualQuantize g ξ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
    congr 1
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  rw [h2]
  simp only [h3, h4]
  refine integral_integral_swap ?_
  refine (ha.integrable_prod_norm_mul_norm f g).mono' ?_ (.of_forall fun z ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact (g.continuous.comp continuous_fst).inner ((contDiff_fourierChar.continuous.comp
      (continuous_fst.inner continuous_snd)).smul (ha.contDiff.continuous.clm_apply
        ((𝓕 f : 𝓢(E, F)).continuous.comp continuous_snd)))
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Circle.norm_coe, one_mul]

end Adjoint

end PDEResLib
