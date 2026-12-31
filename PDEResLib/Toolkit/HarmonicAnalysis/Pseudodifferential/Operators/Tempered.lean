import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Adjoint
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.TemperedDensity

/-!
# Pseudodifferential operators on tempered distributions

For a symbol `a ∈ S^m_{1,0}` with values in the operators between finite-dimensional spaces `F` and
`G`, the operator `Op(a)` extends to a continuous linear map between the spaces of tempered
distributions `𝓢'(E, F)` and `𝓢'(E, G)`. The extension is defined by the transpose of `Op(a)`.

## Main definitions

* `pseudodiffOpTranspose a`: the transpose `𝓢(E, ℂ) → 𝓢(E, F →L[ℂ] G)`.
* `pseudodiffOpDistrib a`: the operator `Op(a)` as a continuous linear map `𝓢'(E, F) → 𝓢'(E, G)`.

## Main results

* `integral_smul_pseudodiffOp`: `∫ φ Op(a) f = ∫ (ᵗOp(a) φ)(y) f(y) dy`.
* `pseudodiffOpDistrib_coe`: the extension agrees with `Op(a)` on Schwartz functions.
* `pseudodiffOpDistrib_comp`: `Op(a) Op(b) = Op(a # b)` on tempered distributions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {m m₁ m₂ : ℝ} {a b : E × E → F →L[ℂ] G}

/-! ### The transpose -/

/-- The symbol `w ↦ w • a(x, −ξ)` with values in the maps `ℂ → (F → G)`. -/
def transposeSymbol (a : E × E → F →L[ℂ] G) (z : E × E) : ℂ →L[ℂ] F →L[ℂ] G :=
  (ContinuousLinearMap.lsmul ℂ ℂ).flip (a (z.1, -z.2))

/-- The symbol of the transpose is a symbol of the same order. -/
theorem IsSymbol.transposeSymbol (ha : IsSymbol 1 0 m a) :
    IsSymbol 1 0 m (transposeSymbol a) := by
  let N : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (-ContinuousLinearMap.snd ℝ E E)
  have h1 : IsSymbol 1 0 m fun z : E × E ↦ a (z.1, -z.2) := by
    refine isSymbol_iff_family.2 (((isSymbol_iff_family.1 ha).comp_clm
      (fun z ↦ bracket_rpow_nonneg _ _) (fun _ ↦ N) (A := 1) (B := 1) (fun _ z ↦ ?_) zero_le_one
      fun _ z v ↦ ?_))
    · rw [one_mul, bracket_rpow_eq, bracket_rpow_eq]
      exact (congrArg (fun t ↦ (1 + t ^ 2) ^ (m / 2)) (norm_neg z.2)).le
    · rw [one_mul, symbolSeminorm_one_zero, symbolSeminorm_one_zero]
      simp only [N, bracket, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        neg_apply, ContinuousLinearMap.coe_snd', norm_neg, le_refl]
  let L : (F →L[ℂ] G) →L[ℝ] ℂ →L[ℂ] F →L[ℂ] G :=
    (ContinuousLinearMap.lsmul ℂ ℂ (E := F →L[ℂ] G)).flip.restrictScalars ℝ
  exact IsSymbol.clm_comp (G := ℂ →L[ℂ] F →L[ℂ] G) L h1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace G]

/-- **The transpose of `Op(a)`**, a continuous linear map from the scalar Schwartz functions to the
Schwartz functions with values in `F →L[ℂ] G`. -/
def pseudodiffOpTranspose (a : E × E → F →L[ℂ] G) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, F →L[ℂ] G) :=
  pseudodiffOpRight (transposeSymbol a)

variable [CompleteSpace F]

/-- The defining property of the transpose: `∫ φ Op(a) f = ∫ (ᵗOp(a) φ)(y) f(y) dy`. -/
theorem integral_smul_pseudodiffOp (ha : IsSymbol 1 0 m a) (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) :
    ∫ x, φ x • pseudodiffOp a f x = ∫ y, pseudodiffOpTranspose a φ y (f y) := by
  have hc := ha.transposeSymbol
  let M : (F →L[ℂ] G) →L[ℂ] F →L[ℂ] G := ContinuousLinearMap.id ℂ _
  let g := dualQuantizeCLM (PDEResLib.transposeSymbol a) φ
  have h1 : ∫ y, pseudodiffOpTranspose a φ y (f y) = ∫ ξ, g (-ξ) (𝓕 f ξ) := by
    refine (SchwartzMap.integral_bilin_fourierInv_eq g f M).trans ?_
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have h2 : (𝓕⁻ f : 𝓢(E, F)) (-ξ) = 𝓕 f ξ := by
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg,
        neg_neg]
    simp only [h2, M, ContinuousLinearMap.id_apply]
  have h2 (x : E) : φ x • pseudodiffOp a f x
      = ∫ ξ, φ x • (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) (𝓕 f ξ) := by
    rw [pseudodiffOp_apply ha, integral_smul]
  have h3 (ξ : E) : g (-ξ) (𝓕 f ξ) = ∫ x, φ x • (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) (𝓕 f ξ) := by
    rw [dualQuantizeCLM_apply hc, ContinuousLinearMap.integral_apply
      (hc.integrable_dualQuantize φ (-ξ))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [PDEResLib.transposeSymbol, inner_neg_right, neg_neg, smul_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    exact smul_comm _ _ _
  rw [h1]
  simp only [h2, h3]
  refine integral_integral_swap ?_
  refine (ha.integrable_prod_norm_mul_norm f φ).mono' ?_ (.of_forall fun z ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact (φ.continuous.comp continuous_fst).smul ((contDiff_fourierChar.continuous.comp
      (continuous_fst.inner continuous_snd)).smul (ha.contDiff.continuous.clm_apply
        ((𝓕 f : 𝓢(E, F)).continuous.comp continuous_snd)))
  · change ‖φ z.1 • (𝐞 ⟪z.1, z.2⟫ : ℂ) • a z (𝓕 f z.2)‖ ≤ _
    rw [norm_smul, norm_smul, Circle.norm_coe, one_mul]

/-! ### The extension to tempered distributions -/

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

/-- **The operator `Op(a)` on tempered distributions**. With a basis `Tₖ` of the space of linear
maps `F → G` and the coordinates `cₖ` it is `(Op(a) u)(φ) = ∑ₖ Tₖ (u (cₖ ∘ ᵗOp(a) φ))`. -/
def pseudodiffOpDistrib (a : E × E → F →L[ℂ] G) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, G) :=
  ∑ k, (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (Module.finBasis ℂ (F →L[ℂ] G) k)) ∘L
    (PointwiseConvergenceCLM.precomp F
      (SchwartzMap.postcompCLM (LinearMap.toContinuousLinearMap
        ((Module.finBasis ℂ (F →L[ℂ] G)).coord k)) ∘L pseudodiffOpTranspose a))

omit [CompleteSpace F] in
/-- The values of `Op(a) u` at test functions. -/
theorem pseudodiffOpDistrib_apply (a : E × E → F →L[ℂ] G) (u : 𝓢'(E, F)) (φ : 𝓢(E, ℂ)) :
    pseudodiffOpDistrib a u φ = ∑ k, Module.finBasis ℂ (F →L[ℂ] G) k
      (u (SchwartzMap.postcompCLM (LinearMap.toContinuousLinearMap
        ((Module.finBasis ℂ (F →L[ℂ] G)).coord k)) (pseudodiffOpTranspose a φ))) := by
  rw [pseudodiffOpDistrib, sum_apply, sum_apply]
  rfl

/-- The operator on tempered distributions agrees with `Op(a)` on Schwartz functions. -/
theorem pseudodiffOpDistrib_coe (ha : IsSymbol 1 0 m a) (f : 𝓢(E, F)) :
    pseudodiffOpDistrib a (f : 𝓢'(E, F)) = (pseudodiffOp a f : 𝓢'(E, G)) := by
  ext φ
  let b := Module.finBasis ℂ (F →L[ℂ] G)
  let c (k) : (F →L[ℂ] G) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord k)
  let ψ := pseudodiffOpTranspose a φ
  have hint (k) : Integrable fun y ↦ SchwartzMap.postcompCLM (c k) ψ y • f y :=
    (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) (SchwartzMap.postcompCLM (c k) ψ)
      f).integrable
  rw [pseudodiffOpDistrib_apply, SchwartzMap.coe_apply, integral_smul_pseudodiffOp ha]
  simp only [SchwartzMap.coe_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ ((b k).integral_comp_comm (hint k)).symm,
    ← integral_finsetSum _ fun k _ ↦ (b k).integrable_comp (hint k)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have h := congrArg (fun T : F →L[ℂ] G ↦ T (f y)) (b.sum_repr (ψ y))
  simp only [sum_apply, smul_apply] at h
  simp only [map_smul]
  exact h

/-- A continuous linear map on the tempered distributions that agrees with `Op(a)` on Schwartz
functions is the extension of `Op(a)`. -/
theorem eq_pseudodiffOpDistrib (ha : IsSymbol 1 0 m a) {T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, G)}
    (hT : ∀ f : 𝓢(E, F), T f = (pseudodiffOp a f : 𝓢'(E, G))) : T = pseudodiffOpDistrib a :=
  temperedDistribution_clm_ext fun f ↦ by rw [hT, pseudodiffOpDistrib_coe ha]

/-- `Op(a + b) = Op(a) + Op(b)` on tempered distributions. -/
theorem pseudodiffOpDistrib_add (ha : IsSymbol 1 0 m a) (hb : IsSymbol 1 0 m b) :
    pseudodiffOpDistrib (fun z ↦ a z + b z) = pseudodiffOpDistrib a + pseudodiffOpDistrib b :=
  temperedDistribution_clm_ext fun f ↦ by
    rw [add_apply, pseudodiffOpDistrib_coe ha, pseudodiffOpDistrib_coe hb,
      pseudodiffOpDistrib_coe (ha.add hb), pseudodiffOp_add ha hb, add_apply, map_add]

/-- `Op(a − b) = Op(a) − Op(b)` on tempered distributions. -/
theorem pseudodiffOpDistrib_sub (ha : IsSymbol 1 0 m a) (hb : IsSymbol 1 0 m b) :
    pseudodiffOpDistrib (fun z ↦ a z - b z) = pseudodiffOpDistrib a - pseudodiffOpDistrib b :=
  temperedDistribution_clm_ext fun f ↦ by
    rw [sub_apply, pseudodiffOpDistrib_coe ha, pseudodiffOpDistrib_coe hb,
      pseudodiffOpDistrib_coe (ha.sub hb), pseudodiffOp_sub ha hb, sub_apply, map_sub]

omit [CompleteSpace G] [FiniteDimensional ℂ G] in
/-- The operator with the symbol `1` is the identity on tempered distributions. -/
theorem pseudodiffOpDistrib_id :
    pseudodiffOpDistrib (fun _ : E × E ↦ ContinuousLinearMap.id ℂ F)
      = ContinuousLinearMap.id ℂ 𝓢'(E, F) :=
  temperedDistribution_clm_ext fun f ↦ by
    rw [pseudodiffOpDistrib_coe (isSymbol_const _), pseudodiffOp_id]
    rfl

/-- **The composition theorem on tempered distributions**: `Op(a) Op(b) = Op(a # b)`. -/
theorem pseudodiffOpDistrib_comp [CompleteSpace H] [FiniteDimensional ℂ H]
    {a : E × E → G →L[ℂ] H} {b : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 m₁ a)
    (hb : IsSymbol 1 0 m₂ b) :
    pseudodiffOpDistrib a ∘L pseudodiffOpDistrib b = pseudodiffOpDistrib (symbolComp a b) :=
  temperedDistribution_clm_ext fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, pseudodiffOpDistrib_coe hb, pseudodiffOpDistrib_coe ha,
      pseudodiffOpDistrib_coe (ha.symbolComp hb), ← pseudodiffOp_comp ha hb]
    rfl

end PDEResLib
