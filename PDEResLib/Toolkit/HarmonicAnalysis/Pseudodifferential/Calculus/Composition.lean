import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Expansion
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Reduction

/-!
# Products of pseudodifferential operators

For symbols `a ∈ S^{m₁}_{1,0}` and `b ∈ S^{m₂}_{1,0}` with operator values, the product
`Op(a) Op(b)` is the pseudodifferential operator with the symbol

`(a # b)(x, ξ) = ∬ e^{−2πi y·η} a(x, ξ + η) b(x + y, ξ) dy dη ∈ S^{m₁ + m₂}_{1,0}`,

and `a # b ∼ ∑_α (2πi)^{−|α|} (α!)⁻¹ ∂_ξ^α a ∂_x^α b`.

## Main definitions

* `symbolComp a b`: the symbol `a # b`.
* `symbolCompTerm k a b`: the function `∑_{|α| = k} (2πi)^{−k} (k!/α!) ∂_ξ^α a ∂_x^α b`, defined by
  recursion on `k`.

## Main results

* `IsSymbol.symbolComp`: `a # b` is a symbol of order `m₁ + m₂`.
* `pseudodiffOp_comp`: **the composition theorem** `Op(a) Op(b) = Op(a # b)`.
* `IsSymbol.symbolComp_sub_sum`: the asymptotic expansion of `a # b`.
* `IsSymbol.symbolComp_sub_mul`: `a # b − a b` is a symbol of order `m₁ + m₂ − 1`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.8.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace Real

noncomputable section

namespace PDEResLib

variable {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {m₁ m₂ : ℝ} {a : E × E → G →L[ℂ] H}
  {b : E × E → F →L[ℂ] G}

/-- The composition of continuous linear maps as a real bilinear map. -/
def compBilin (F G H : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (G →L[ℂ] H) →L[ℝ] (F →L[ℂ] G) →L[ℝ] F →L[ℂ] H :=
  (ContinuousLinearMap.compL ℂ F G H).bilinearRestrictScalars ℝ ℝ

/-- The value of `compBilin`. -/
theorem compBilin_apply (S : G →L[ℂ] H) (T : F →L[ℂ] G) : compBilin F G H S T = S ∘L T := rfl

/-! ### The integrand -/

/-- The function `a(x, ξ + η) b(x + y, ξ)` of `(x, ξ; y, η)`. -/
def compIntegrand (a : E × E → G →L[ℂ] H) (b : E × E → F →L[ℂ] G) (z : (E × E) × (E × E)) :
    F →L[ℂ] H :=
  a (z.1.1, z.1.2 + z.2.2) ∘L b (z.1.1 + z.2.1, z.1.2)

/-- The integrand is a double symbol. -/
theorem isDoubleSymbol_compIntegrand (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    IsDoubleSymbol (m₁ + m₂) fun _ : Unit ↦ compIntegrand a b := by
  have h1 := isDoubleSymbol_comp (isSymbol_iff_family.1 ha) 0 (β := 1) (by simp)
  have h2 := isDoubleSymbol_comp (isSymbol_iff_family.1 hb) 1 (β := 0) (by simp)
  have h3 := h1.bilinear (compBilin F G H) h2
  simp only [zero_smul, one_smul, add_zero] at h3
  exact h3

/-- The linear map `(x, ξ; y, η) ↦ (x, ξ + η)`. -/
private def leftArg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E × E) × (E × E) →L[ℝ] E × E :=
  ContinuousLinearMap.fst ℝ (E × E) (E × E) + (ContinuousLinearMap.inr ℝ E E).comp
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E)))

/-- The linear map `(x, ξ; y, η) ↦ (x + y, ξ)`. -/
private def rightArg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E × E) × (E × E) →L[ℝ] E × E :=
  ContinuousLinearMap.fst ℝ (E × E) (E × E) + (ContinuousLinearMap.inl ℝ E E).comp
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E)))

/-- The integrand in terms of the linear maps `leftArg` and `rightArg`. -/
private theorem compIntegrand_eq (a : E × E → G →L[ℂ] H) (b : E × E → F →L[ℂ] G) :
    compIntegrand a b = fun z ↦ compBilin F G H (a (leftArg E z)) (b (rightArg E z)) := by
  ext z : 1
  simp [compIntegrand, compBilin_apply, leftArg, rightArg, Prod.add_def]

/-- The integrand is smooth. -/
private theorem contDiff_compIntegrand (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (compIntegrand a b) := by
  rw [compIntegrand_eq]
  exact ((compBilin F G H).contDiff.comp (ha.comp (leftArg E).contDiff)).clm_apply
    (hb.comp (rightArg E).contDiff)

/-- The derivative of the integrand. -/
private theorem fderiv_compIntegrand (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (z u : (E × E) × (E × E)) : fderiv ℝ (compIntegrand a b) z u
      = a (leftArg E z) ∘L fderiv ℝ b (rightArg E z) (rightArg E u)
        + fderiv ℝ a (leftArg E z) (leftArg E u) ∘L b (rightArg E z) := by
  have h1 : HasFDerivAt (fun z ↦ a (leftArg E z)) ((fderiv ℝ a (leftArg E z)).comp (leftArg E)) z :=
    (ha.differentiable (by simp) _).hasFDerivAt.comp z (leftArg E).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ b (rightArg E z))
      ((fderiv ℝ b (rightArg E z)).comp (rightArg E)) z :=
    (hb.differentiable (by simp) _).hasFDerivAt.comp z (rightArg E).hasFDerivAt
  rw [compIntegrand_eq, ((compBilin F G H).hasFDerivAt_of_bilinear h1 h2).fderiv]
  rfl

variable [FiniteDimensional ℝ E]

/-- The operator `T = (2πi)⁻¹ ∂_y·∂_η` applied to the integrand. -/
private theorem paramCrossDeriv_compIntegrand (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    paramCrossDeriv (compIntegrand a b) = fun z ↦ (2 * π * Complex.I)⁻¹ • ∑ i, compIntegrand
      (fun w ↦ fderiv ℝ a w (0, stdOrthonormalBasis ℝ E i))
      (fun w ↦ fderiv ℝ b w (stdOrthonormalBasis ℝ E i, 0)) z := by
  have h1 (e : E) : leftArg E (0, (0, e)) = (0, e) := by simp [leftArg]
  have h2 (e : E) : rightArg E (0, (0, e)) = 0 := by simp [rightArg]
  have h3 (e : E) : leftArg E (0, (e, 0)) = 0 := by simp [leftArg]
  have h4 (e : E) : rightArg E (0, (e, 0)) = (e, 0) := by simp [rightArg]
  have h5 (e : E) : (fun w ↦ fderiv ℝ (compIntegrand a b) w (0, (0, e)))
      = compIntegrand (fun w ↦ fderiv ℝ a w (0, e)) b := by
    ext w : 1
    rw [fderiv_compIntegrand ha hb, h1, h2, map_zero, ContinuousLinearMap.comp_zero, zero_add,
      compIntegrand_eq]
    rfl
  ext z : 1
  simp only [paramCrossDeriv, h5]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_compIntegrand (contDiff_fderiv_apply_const ha _) hb, h3, h4, map_zero,
    ContinuousLinearMap.zero_comp, add_zero, compIntegrand_eq]
  rfl

/-! ### The symbol of the product -/

/-- The terms `∑_{|α| = k} (2πi)^{−k} (k!/α!) ∂_ξ^α a ∂_x^α b` of the expansion of `a # b`, without
the factor `1/k!`. The recursion applies `(2πi)⁻¹ ∑ᵢ ∂_{ξᵢ} ⊗ ∂_{xᵢ}` to the pair `(a, b)`. -/
def symbolCompTerm : ℕ → (E × E → G →L[ℂ] H) → (E × E → F →L[ℂ] G) → E × E → F →L[ℂ] H
  | 0, a, b => fun z ↦ a z ∘L b z
  | k + 1, a, b => fun z ↦ (2 * π * Complex.I)⁻¹ • ∑ i, symbolCompTerm k
      (fun w ↦ fderiv ℝ a w (0, stdOrthonormalBasis ℝ E i))
      (fun w ↦ fderiv ℝ b w (stdOrthonormalBasis ℝ E i, 0)) z

/-- The first term is the product of the symbols. -/
theorem symbolCompTerm_zero (a : E × E → G →L[ℂ] H) (b : E × E → F →L[ℂ] G) :
    symbolCompTerm 0 a b = fun z ↦ a z ∘L b z := rfl

/-- The second term is `(2πi)⁻¹ ∑ᵢ ∂_{ξᵢ} a ∂_{xᵢ} b`. -/
theorem symbolCompTerm_one (a : E × E → G →L[ℂ] H) (b : E × E → F →L[ℂ] G) :
    symbolCompTerm 1 a b = fun z ↦ (2 * π * Complex.I)⁻¹ • ∑ i,
      fderiv ℝ a z (0, stdOrthonormalBasis ℝ E i)
        ∘L fderiv ℝ b z (stdOrthonormalBasis ℝ E i, 0) := rfl

/-- The iterates of `T`, applied to the integrand, give the terms of the expansion. -/
private theorem paramCrossDeriv_iterate_compIntegrand (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (k : ℕ) (p : E × E) :
    paramCrossDeriv^[k] (compIntegrand a b) (p, 0) = symbolCompTerm k a b p := by
  induction k generalizing a b with
  | zero => simp [compIntegrand, symbolCompTerm]
  | succ k ih =>
    rw [Function.iterate_succ_apply, paramCrossDeriv_compIntegrand ha hb,
      paramCrossDeriv_iterate_smul_sum fun i ↦ contDiff_compIntegrand
        (contDiff_fderiv_apply_const ha _) (contDiff_fderiv_apply_const hb _)]
    simp only [symbolCompTerm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      ih (contDiff_fderiv_apply_const ha _) (contDiff_fderiv_apply_const hb _)

/-- The terms of the expansion are symbols of decreasing order. -/
theorem IsSymbol.symbolCompTerm (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) (k : ℕ) :
    IsSymbol 1 0 (m₁ + m₂ - k) (symbolCompTerm k a b) := by
  induction k generalizing a b m₁ m₂ with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    exact ha.bilinear (compBilin F G H) hb
  | succ k ih =>
    have h1 (i) := ih (ha.fderiv_snd (stdOrthonormalBasis ℝ E i))
      (hb.fderiv_fst (stdOrthonormalBasis ℝ E i))
    have h2 := (IsSymbol.sum fun i (_ : i ∈ Finset.univ) ↦ h1 i).clm_comp
      (((2 * π * Complex.I : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (F →L[ℂ] H)).restrictScalars ℝ)
    have h3 : m₁ + m₂ - (k + 1 : ℕ) = m₁ - 1 + (m₂ + 0) - k := by
      push_cast
      ring
    rw [h3]
    exact h2

variable [MeasurableSpace E] [BorelSpace E]

/-- **The symbol of a product**: `(a # b)(x, ξ) = ∬ e^{−2πi y·η} a(x, ξ + η) b(x + y, ξ) dy dη`,
as an oscillatory integral. -/
def symbolComp (a : E × E → G →L[ℂ] H) (b : E × E → F →L[ℂ] G) (p : E × E) : F →L[ℂ] H :=
  oscIntegral fun q ↦ compIntegrand a b (p, q)

variable [CompleteSpace H]

/-- `a # b` is a symbol of order `m₁ + m₂`. -/
theorem IsSymbol.symbolComp (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    IsSymbol 1 0 (m₁ + m₂) (symbolComp a b) :=
  (isDoubleSymbol_compIntegrand ha hb).isSymbolFamily_oscIntegral.isSymbol ()

/-- **The asymptotic expansion of the symbol of a product**:
`a # b − ∑_{k < N} ∑_{|α| = k} (2πi)^{−k} (α!)⁻¹ ∂_ξ^α a ∂_x^α b` has order `m₁ + m₂ − N`. -/
theorem IsSymbol.symbolComp_sub_sum (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) (N : ℕ) :
    IsSymbol 1 0 (m₁ + m₂ - N) fun p ↦ PDEResLib.symbolComp a b p
      - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • PDEResLib.symbolCompTerm k a b p := by
  have h := ((isDoubleSymbol_compIntegrand ha hb).isSymbolFamily_oscIntegral_sub_sum N).isSymbol ()
  simp only [paramCrossDeriv_iterate_compIntegrand ha.contDiff hb.contDiff] at h
  exact h

/-- The leading term: `a # b − a b` is a symbol of order `m₁ + m₂ − 1`. -/
theorem IsSymbol.symbolComp_sub_mul (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    IsSymbol 1 0 (m₁ + m₂ - 1) fun p ↦ PDEResLib.symbolComp a b p - a p ∘L b p := by
  simpa [symbolCompTerm_zero] using ha.symbolComp_sub_sum hb 1

/-! ### The composition theorem -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace H] in
/-- For fixed `x`, the function `(y, η) ↦ a(x, η)` is a symbol. -/
private theorem IsSymbol.freeze_fst (ha : IsSymbol 1 0 m₁ a) (x : E) :
    IsSymbol 1 0 m₁ fun z : E × E ↦ a (x, z.2) := by
  refine isSymbol_iff_family.2 ?_
  have h := (isSymbol_iff_family.1 ha).comp_add_clm (fun z ↦ bracket_rpow_nonneg _ _)
    (fun _ ↦ (x, 0)) (fun _ ↦ (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E))
    (w' := fun z ↦ bracket z.2 ^ m₁) (q := symbolSeminorm 1 0) (A := 1) (by simp) zero_le_one
    fun _ z v ↦ by
      rw [symbolSeminorm_one_zero, symbolSeminorm_one_zero]
      simp
  simpa using h

/-- **The composition theorem**: `Op(a) Op(b) = Op(a # b)`. -/
theorem pseudodiffOp_comp [CompleteSpace G] (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    (pseudodiffOp a).comp (pseudodiffOp b) = pseudodiffOp (symbolComp a b) := by
  ext f x
  have hc := ha.freeze_fst x
  -- At the point `x`, `Op(a)` agrees with a right quantization.
  have h1 : pseudodiffOp a (pseudodiffOp b f) x
      = pseudodiffOpRight (fun z : E × E ↦ a (x, z.2)) (pseudodiffOp b f) x := by
    rw [pseudodiffOp_apply ha, pseudodiffOpRight_apply hc]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have h2 : Integrable fun y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) • pseudodiffOp b f y :=
      (Real.fourierIntegral_convergent_iff ξ).2 (pseudodiffOp b f).integrable
    refine congrArg ((𝐞 ⟪x, ξ⟫ : ℂ) • ·) ?_
    simp only [← map_smul]
    rw [ContinuousLinearMap.integral_comp_comm _ h2, SchwartzMap.fourier_coe, Real.fourier_eq]
    rfl
  obtain ⟨M, -, hP⟩ := (isDoubleSymbol_compIntegrand ha hb).isParamAmplitude
  rw [ContinuousLinearMap.comp_apply, h1, pseudodiffOpRight_pseudodiffOp_apply hc hb,
    pseudodiffOp_apply (ha.symbolComp hb)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h3 : IsAmplitude M fun _ : Unit ↦ fun q ↦ compIntegrand a b ((x, ξ), q) :=
    hP.isAmplitude (fun p ↦ bracket_rpow_nonneg _ _) (p := fun _ ↦ (x, ξ)) fun _ ↦ le_rfl
  have h4 := h3.oscIntegral_clm_comp (ContinuousLinearMap.apply ℂ H ((𝓕 f : 𝓢(E, F)) ξ)) ()
  exact congrArg ((𝐞 ⟪x, ξ⟫ : ℂ) • ·) h4

end PDEResLib
