import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Mollification
import PDEResLib.Toolkit.FunctionSpaces.BV.Coarea.Formula
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Measure
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.GraphCoordinates

/-!
# Slicing of `BV` functions by lines

The variation `|D_v u|(E)` of `u ∈ L¹(E; F)` in a direction `v` is the integral, over the hyperplane
`ker ℓ` (`ℓ v = 1`), of the total variations of the restrictions `t ↦ u(y + t v)` of `u` to the
lines parallel to `v`. Hence `u ∈ BV(E)` iff the variations of the restrictions to the lines in the
directions of a basis are integrable.

## Main definitions

* `PDEResLib.lineVariation μ Ω u v`: the variation of `u` on `Ω` in the direction `v`.

## Main results

* `PDEResLib.lineVariation_le_variation`, `PDEResLib.variation_le_sum_lineVariation`: comparison
  with the total variation.
* `PDEResLib.lineVariation_eq_lintegral_slices`: **the slicing formula**.
* `PDEResLib.memBV_top_iff_lineVariation`: `BV` in terms of the directional variations.
* `PDEResLib.MemBV.ae_memBV_slice`: almost all slices of a `BV` function are in `BV(ℝ)`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {u : E → F} {v : E}

/-- The **variation of `u` in the direction `v`**: the supremum of `∫_Ω ⟪u, ∂_v ψ⟫` over the test
functions `ψ ∈ C_c^∞(Ω; F)` with `|ψ| ≤ 1`. -/
def lineVariation (μ : Measure E) (Ω : Opens E) (u : E → F) (v : E) : ℝ≥0∞ :=
  ⨆ (ψ : 𝓓(Ω, F)) (_ : ∀ x, ‖ψ x‖ ≤ 1), ENNReal.ofReal (∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ)

omit [FiniteDimensional ℝ E] in
/-- The variation in the direction `v` is at most `C` iff every admissible integral is. -/
theorem lineVariation_le_iff {C : ℝ≥0∞} : lineVariation μ Ω u v ≤ C ↔
    ∀ ψ : 𝓓(Ω, F), (∀ x, ‖ψ x‖ ≤ 1) →
      ENNReal.ofReal (∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ) ≤ C :=
  iSup₂_le_iff

omit [FiniteDimensional ℝ E] in
/-- Each admissible test function bounds the variation in the direction `v` from below. -/
theorem ofReal_integral_le_lineVariation (ψ : 𝓓(Ω, F)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ) ≤ lineVariation μ Ω u v :=
  le_iSup₂_of_le ψ hψ le_rfl

omit [MeasurableSpace E] in
/-- `v ⊗ 0 = 0`. -/
private theorem tensor_zero_aux (v : E) :
    HSHom.ofCLM E F ((innerSL ℝ v).smulRight (0 : F)) = 0 := by
  rw [ContinuousLinearMap.smulRight_zero, map_zero]

/-- The test field `v ⊗ ψ`. -/
def tensorTest (v : E) (ψ : 𝓓(Ω, F)) : 𝓓(Ω, HSHom E F) :=
  ⟨fun x ↦ HSHom.ofCLM E F ((innerSL ℝ v).smulRight (ψ x)),
    (HSHom.ofCLM E F).contDiff.comp
      ((StrongDual.smulRightL ℝ E F (innerSL ℝ v)).contDiff.comp ψ.contDiff),
    ψ.hasCompactSupport.comp_left
      (g := fun c ↦ HSHom.ofCLM E F ((innerSL ℝ v).smulRight c)) (tensor_zero_aux v),
    (closure_mono (Function.support_comp_subset
      (g := fun c ↦ HSHom.ofCLM E F ((innerSL ℝ v).smulRight c)) (tensor_zero_aux v) ψ)).trans
        ψ.tsupport_subset⟩

omit [MeasurableSpace E] in
/-- The value of the test field `v ⊗ ψ`. -/
theorem tensorTest_apply (v : E) (ψ : 𝓓(Ω, F)) (x : E) :
    tensorTest v ψ x = HSHom.tensor v (ψ x) := rfl

omit [MeasurableSpace E] in
/-- The divergence of `v ⊗ ψ` is `∂_v ψ`. -/
theorem fieldDiv_tensorTest (v : E) (ψ : 𝓓(Ω, F)) (x : E) :
    fieldDiv (tensorTest v ψ) x = fderiv ℝ ψ x v := by
  let b := stdOrthonormalBasis ℝ E
  have hψ : DifferentiableAt ℝ ψ x := ψ.contDiff.differentiable (by simp) x
  rw [fieldDiv_eq_sum_fderiv b ((tensorTest v ψ).contDiff.differentiable (by simp) x)]
  have h (i) : (fun y ↦ HSHom.eval (b i) (tensorTest v ψ y)) = fun y ↦ ⟪v, b i⟫ • ψ y :=
    funext fun y ↦ by rw [tensorTest_apply, HSHom.eval_tensor]
  simp only [h]
  conv_rhs => rw [← b.sum_repr' v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_const_smul hψ, map_smul, real_inner_comm]
  rfl

/-- `|D_v u|(Ω) ≤ |v| |Du|(Ω)`. -/
theorem lineVariation_le_variation : lineVariation μ Ω u v ≤ ‖v‖ₑ * variation μ Ω u := by
  refine lineVariation_le_iff.2 fun ψ hψ ↦ ?_
  have h := ofReal_abs_integral_inner_fieldDiv_le (u := u) (μ := μ) (C := ‖v‖) (tensorTest v ψ)
    fun x ↦ by
      rw [tensorTest_apply, HSHom.norm_tensor]
      exact mul_le_of_le_one_right (norm_nonneg _) (hψ x)
  simp only [fieldDiv_tensorTest, ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans h

/-- `|Du|(Ω) ≤ ∑ |D_{bᵢ} u|(Ω)` for an orthonormal basis `b`. -/
theorem variation_le_sum_lineVariation [OpensMeasurableSpace E] (hu : LocallyIntegrableOn u Ω μ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    variation μ Ω u ≤ ∑ i, lineVariation μ Ω u (b i) := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  let ψ : ι → 𝓓(Ω, F) := fun i ↦ TestFunction.postcompCLM (HSHom.eval (b i)) Φ
  have hψ (i : ι) (x : E) : ‖ψ i x‖ ≤ 1 := by
    refine (HSHom.norm_eval_le (b i) (Φ x)).trans ?_
    rw [b.norm_eq_one, mul_one]
    exact hΦ x
  have hi (i : ι) : Integrable (fun x ↦ ⟪u x, fderiv ℝ (ψ i) x (b i)⟫) (μ.restrict Ω) := by
    have h1 := (integrable_inner_fieldDiv hu (tensorTest (b i) (ψ i))).integrableOn
      (s := (Ω : Set E))
    simp only [fieldDiv_tensorTest] at h1
    exact h1
  have e (x : E) : ⟪u x, fieldDiv Φ x⟫ = ∑ i, ⟪u x, fderiv ℝ (ψ i) x (b i)⟫ := by
    rw [fieldDiv_eq_sum_fderiv b (Φ.contDiff.differentiable (by simp) x), inner_sum]
    rfl
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
    (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ofReal_integral_le_lineVariation (ψ i) (hψ i)

/-! ### Functions of one variable -/

/-- The Frobenius norm of a linear map `ℝ → F` is the norm of its value at `1`. -/
theorem HSHom.norm_ofCLM_of_real (A : ℝ →L[ℝ] F) : ‖HSHom.ofCLM ℝ F A‖ = ‖A 1‖ := by
  have h := HSHom.norm_sq_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ) (HSHom.ofCLM ℝ F A)
  simp only [OrthonormalBasis.singleton_apply, HSHom.eval_ofCLM, Finset.univ_unique,
    Finset.sum_const, Finset.card_singleton, one_smul] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The variation of a function of one variable bounds the integrals against derivatives. -/
theorem ofReal_integral_inner_deriv_le_variation {w : ℝ → F} {θ : ℝ → F}
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθ1 : ∀ t, ‖θ t‖ ≤ 1) :
    ENNReal.ofReal (∫ t, ⟪w t, fderiv ℝ θ t 1⟫) ≤ variation volume ⊤ w := by
  let ψ : 𝓓((⊤ : Opens ℝ), F) := ⟨θ, hθ, hθc, fun _ _ ↦ mem_univ _⟩
  have h := lineVariation_le_variation (μ := (volume : Measure ℝ)) (Ω := ⊤) (u := w) (v := 1)
  rw [eNorm_one, one_mul] at h
  refine le_trans ?_ ((ofReal_integral_le_lineVariation ψ hθ1).trans h)
  rw [Opens.coe_top, Measure.restrict_univ]
  rfl

/-! ### Mollification -/

section Mollify

variable [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]

/-- Mollification does not increase the variation in a direction: `∫ |∂_v (φ ⋆ u)| ≤ |D_v u|`. -/
theorem lintegral_eNorm_fderiv_normed_convolution_le (φ : ContDiffBump (0 : E))
    (hu : Integrable u μ) (v : E) :
    ∫⁻ x, ‖fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x v‖ₑ ∂μ ≤
      lineVariation μ ⊤ u v := by
  set g := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u with hgdef
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable
  have hDg := (hasWeakFDeriv_of_contDiffOn (μ := μ) (Ω := (⊤ : Opens E))
    (hg.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (m := 1) (by simp)).contDiffOn).2 v
  have h := lintegral_eNorm_le_of_forall_testFunction (Ω := (⊤ : Opens E)) (μ := μ)
    (g := fun x ↦ fderiv ℝ g x v) (C := lineVariation μ ⊤ u v) hDg.2.1 fun ψ hψ ↦ ?_
  · simpa using h
  · have hsub : cthickening φ.rOut (tsupport (-ψ : 𝓓((⊤ : Opens E), F))) ⊆ (⊤ : Opens E) :=
      fun _ _ ↦ mem_univ _
    let θ : 𝓓((⊤ : Opens E), F) := mollifyTest (μ := μ) φ (-ψ) hsub
    have hθ (x : E) : ‖θ x‖ ≤ 1 := by
      change ‖(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ⇑(-ψ)) x‖ ≤ 1
      rw [convolution_def, ← φ.integral_normed (μ := μ)]
      refine norm_integral_le_of_norm_le φ.integrable_normed (.of_forall fun t ↦ ?_)
      rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      refine mul_le_of_le_one_right (φ.nonneg_normed t) ?_
      rw [FunLike.coe_neg, Pi.neg_apply, norm_neg]
      exact hψ _
    have hψc : ContDiff ℝ 1 (-ψ : 𝓓((⊤ : Opens E), F)) :=
      (-ψ : 𝓓((⊤ : Opens E), F)).contDiff.of_le (by simp)
    have hd (x : E) : fderiv ℝ θ x v = (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        fun y ↦ fderiv ℝ (-ψ : 𝓓((⊤ : Opens E), F)) y v) x := by
      have h1 := (-ψ : 𝓓((⊤ : Opens E), F)).hasCompactSupport.hasFDerivAt_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (φ.integrable_normed (μ := μ)).locallyIntegrable hψc x
      have h2 : fderiv ℝ θ x = _ := h1.fderiv
      rw [h2]
      have hi := ((-ψ : 𝓓((⊤ : Opens E), F)).hasCompactSupport.fderiv ℝ).convolutionExists_right
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E)
        (φ.integrable_normed (μ := μ)).locallyIntegrable (hψc.continuous_fderiv one_ne_zero) x
      rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hi]
      rfl
    have hc := integral_inner_normed_convolution_comm φ hu
      (w := fun y ↦ fderiv ℝ (-ψ : 𝓓((⊤ : Opens E), F)) y v)
      ((hψc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((-ψ : 𝓓((⊤ : Opens E), F)).hasCompactSupport.fderiv_apply ℝ v)
    have hb := ofReal_integral_le_lineVariation (μ := μ) (u := u) (v := v) θ hθ
    simp only [hd, Opens.coe_top, Measure.restrict_univ] at hb
    rw [← hc] at hb
    have hw := hDg.setIntegral_inner_fderiv_eq_neg (-ψ)
    simp only [Opens.coe_top, Measure.restrict_univ, FunLike.coe_neg, Pi.neg_apply,
      inner_neg_right, integral_neg, neg_neg] at hw
    rw [Opens.coe_top, Measure.restrict_univ, ← hw]
    simpa only [FunLike.coe_neg] using hb

/-! ### The slicing formula -/

variable {ℓ : E →L[ℝ] ℝ} {ν : Measure (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))} [SFinite ν] {c : ℝ≥0}

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- One half of the slicing formula. -/
private theorem lineVariation_le_lintegral_slices (hv : ℓ v = 1)
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) [IsFiniteMeasureOnCompacts μ]
    (hu : Integrable u μ) :
    lineVariation μ ⊤ u v ≤
      c * ∫⁻ y, variation volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v)) ∂ν := by
  refine lineVariation_le_iff.2 fun ψ hψ ↦ ?_
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hi : Integrable (fun x ↦ ⟪u x, fderiv ℝ ψ x v⟫) μ := by
    simpa only [fieldDiv_tensorTest] using
      integrable_inner_fieldDiv (hu.locallyIntegrable.locallyIntegrableOn _) (tensorTest v ψ)
  rw [Opens.coe_top, Measure.restrict_univ, integral_eq_integral_integral_of_map_eq hv h hi,
    NNReal.smul_def, smul_eq_mul, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  gcongr
  refine (ofReal_integral_le_lintegral_ofReal _).trans (lintegral_mono fun y ↦ ?_)
  -- the restriction of the test function to a line
  have hd (t : ℝ) : HasFDerivAt (fun t : ℝ ↦ (y : E) + t • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.const_add _
  have e (t : ℝ) : fderiv ℝ ψ ((y : E) + t • v) v =
      fderiv ℝ (fun t : ℝ ↦ ψ ((y : E) + t • v)) t 1 := by
    have h1 := ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp t (hd t)).fderiv
    have h2 : fderiv ℝ (fun t : ℝ ↦ ψ ((y : E) + t • v)) t = _ := h1
    rw [h2]
    simp
  simp only [e]
  refine ofReal_integral_inner_deriv_le_variation ?_ ?_ fun t ↦ hψ _
  · exact ψ.contDiff.comp (by fun_prop)
  · have hce : IsClosedEmbedding fun t : ℝ ↦ (y : E) + t • v :=
      (Homeomorph.addLeft (y : E)).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv0)
    exact ψ.hasCompactSupport.comp_isClosedEmbedding hce

/-- The other half of the slicing formula: the variations of the slices have a measurable upper
bound whose integral is at most the directional variation. -/
private theorem exists_measurable_slices_le (hv : ℓ v = 1)
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) (hc : c ≠ 0)
    (hu : Integrable u μ) :
    ∃ G : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ᵐ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ∂ν,
        variation volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v)) ≤ G y) ∧
      c * ∫⁻ y, G y ∂ν ≤ lineVariation μ ⊤ u v ∧
      ∀ᵐ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ∂ν, Integrable fun t : ℝ ↦ u ((y : E) + t • v) := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  -- mollifications converging fast
  let g : ContDiffBump (0 : E) → E → F := fun φ ↦
    φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have hgs (φ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g φ) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable
  have hlim := tendsto_eLpNorm_normed_convolution_sub (μ := μ) (tendsto_bumpOfRadius_rOut E) le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 hu)
  have hsub : ∀ k : ℕ, ∃ φ : ContDiffBump (0 : E), eLpNorm (g φ - u) 1 μ < 2⁻¹ ^ k := fun k ↦ by
    have h2 : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
    obtain ⟨ε, hε⟩ := (hlim.eventually_lt_const h2).exists
    exact ⟨_, hε⟩
  choose φ hφ using hsub
  have hgm (k) : AEStronglyMeasurable (g (φ k) - u) μ :=
    (hgs _).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable
  let T := (kerProdEquivAlong ℓ hv).symm
  have hT := measurePreserving_kerProdEquivAlong_symm hv h
  have hae {p : E → Prop} (hp : ∀ᵐ x ∂μ, p x) :
      ∀ᵐ q ∂ν.prod (volume : Measure ℝ), p (T q) := by
    have h1 := hT.quasiMeasurePreserving.ae hp
    change ∀ᵐ q ∂((c : ℝ≥0∞) • ν.prod (volume : Measure ℝ)), p (T q) at h1
    rwa [Measure.ae_ennreal_smul_measure_iff hc'] at h1
  have hslice {w : E → ℝ≥0∞} (hw : AEMeasurable w μ) :
      AEMeasurable (fun q ↦ w (T q)) (ν.prod (volume : Measure ℝ)) := by
    obtain ⟨w', hw', hww'⟩ := hw
    exact ⟨fun q ↦ w' (T q), hw'.comp hT.measurable, hae hww'⟩
  -- convergence on almost all lines
  let d : ℕ → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ≥0∞ := fun k y ↦
    ∫⁻ t : ℝ, ‖(g (φ k) - u) ((y : E) + t • v)‖ₑ
  have hdm (k) : AEMeasurable (d k) ν := (hslice (hgm k).eNorm).lintegral_prod_right'
  have hdt : ∀ᵐ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ∂ν, Tendsto (fun k ↦ d k y) atTop (𝓝 0) := by
    have h1 : ∫⁻ y, ∑' k, d k y ∂ν ≠ ∞ := by
      rw [lintegral_tsum hdm]
      have h2 (k) : ∫⁻ y, d k y ∂ν ≤ (c : ℝ≥0∞)⁻¹ * 2⁻¹ ^ k := by
        have h3 := lintegral_eq_lintegral_lintegral_of_map_eq hv h (hgm k).eNorm
        rw [← eLpNorm_one_eq_lintegral_eNorm (hgm k)] at h3
        rw [← ENNReal.mul_le_iff_le_inv hc' ENNReal.coe_ne_top]
        exact h3.symm.trans_le (hφ k).le
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (c : ℝ≥0∞)⁻¹ * 2⁻¹ ^ k) ?_ (tsum_le_tsum h2)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc') ENNReal.ofNat_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hdm) h1] with y hy
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hui : ∀ᵐ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ∂ν,
      Integrable fun t : ℝ ↦ u ((y : E) + t • v) := by
    have h1 : Integrable (fun q ↦ u (T q)) (ν.prod (volume : Measure ℝ)) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨u', hu', huu'⟩ := hu.aestronglyMeasurable
        exact ⟨fun q ↦ u' (T q), hu'.comp_measurable hT.measurable, hae huu'⟩
      · have h2 := lintegral_eq_lintegral_lintegral_of_map_eq hv h hu.aestronglyMeasurable.eNorm
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ (hslice hu.aestronglyMeasurable.eNorm)]
        have h3 : (c : ℝ≥0∞) * ∫⁻ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ),
            (∫⁻ t : ℝ, ‖u ((y : E) + t • v)‖ₑ) ∂ν < ∞ :=
          h2.symm.trans_lt hu.2
        exact ENNReal.lt_top_of_mul_ne_top_right h3.ne hc'
    exact h1.prod_right_ae
  -- the variation of a smooth function on a line
  have hsm (k) (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
      variation volume ⊤ (fun t : ℝ ↦ g (φ k) ((y : E) + t • v)) =
        ∫⁻ t : ℝ, ‖fderiv ℝ (g (φ k)) ((y : E) + t • v) v‖ₑ := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : ℝ ↦ g (φ k) ((y : E) + t • v) :=
      (hgs (φ k)).comp (by fun_prop)
    rw [variation_eq_of_contDiffOn (h1.of_le (by simp)).contDiffOn, Opens.coe_top,
      Measure.restrict_univ]
    refine lintegral_congr fun t ↦ ?_
    have hd : HasFDerivAt (fun t : ℝ ↦ (y : E) + t • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.const_add _
    have h2 : fderiv ℝ (fun t : ℝ ↦ g (φ k) ((y : E) + t • v)) t = _ :=
      (((hgs (φ k)).differentiable (by simp) _).hasFDerivAt.comp t hd).fderiv
    rw [← ofReal_norm, HSHom.norm_ofCLM_of_real, ofReal_norm, h2]
    simp
  have hlsc : ∀ᵐ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ∂ν,
      variation volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v)) ≤
      liminf (fun k ↦ ∫⁻ t : ℝ, ‖fderiv ℝ (g (φ k)) ((y : E) + t • v) v‖ₑ) atTop := by
    filter_upwards [hdt, hui] with y hy huy
    simp only [← hsm]
    have hgy (k) : Continuous fun t : ℝ ↦ g (φ k) ((y : E) + t • v) :=
      (hgs _).continuous.comp (by fun_prop)
    refine variation_le_liminf (fun k ↦ (hgy k).locallyIntegrable.locallyIntegrableOn _)
      (huy.locallyIntegrable.locallyIntegrableOn _) fun K _ _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun _ ↦ zero_le)
      fun k ↦ ?_
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm ((hgy k).aestronglyMeasurable.sub
      huy.aestronglyMeasurable).restrict]
    exact setLIntegral_le_lintegral _ _
  have hDm (k) : Measurable fun x ↦ ‖fderiv ℝ (g (φ k)) x v‖ₑ :=
    (((hgs (φ k)).continuous_fderiv (by simp)).clm_apply continuous_const).eNorm.measurable
  have hGm (k) : Measurable fun y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦
      ∫⁻ t : ℝ, ‖fderiv ℝ (g (φ k)) ((y : E) + t • v) v‖ₑ :=
    ((hDm k).comp hT.measurable).lintegral_prod_right'
  refine ⟨_, Measurable.liminf hGm, hlsc, ?_, hui⟩
  calc (c : ℝ≥0∞) * ∫⁻ y, liminf (fun k ↦
        ∫⁻ t : ℝ, ‖fderiv ℝ (g (φ k)) ((y : E) + t • v) v‖ₑ) atTop ∂ν
      ≤ c * liminf (fun k ↦ ∫⁻ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ),
          (∫⁻ t : ℝ, ‖fderiv ℝ (g (φ k)) ((y : E) + t • v) v‖ₑ) ∂ν) atTop := by
        gcongr
        exact lintegral_liminf_le hGm
    _ ≤ lineVariation μ ⊤ u v := by
        rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hc') (.inl ENNReal.coe_ne_top)]
        refine liminf_le_of_frequently_le' (.of_forall fun k ↦ ?_)
        rw [ENNReal.le_div_iff_mul_le (.inl hc') (.inl ENNReal.coe_ne_top), mul_comm,
          ← lintegral_eq_lintegral_lintegral_of_map_eq hv h (hDm k).aemeasurable]
        exact lintegral_eNorm_fderiv_normed_convolution_le (φ k) hu v

/-- **The slicing formula**: if the coordinates `x = y + t v`, `y ∈ ker ℓ`, `t ∈ ℝ`, transform `μ`
into `c ν ⊗ dt`, then `|D_v u|(E) = c ∫ |D u(y + · v)|(ℝ) dν(y)` for `u ∈ L¹(E; F)`. -/
theorem lineVariation_eq_lintegral_slices (hv : ℓ v = 1)
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) (hc : c ≠ 0)
    (hu : Integrable u μ) :
    lineVariation μ ⊤ u v =
      c * ∫⁻ y, variation volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v)) ∂ν := by
  obtain ⟨G, -, hG, hGle, -⟩ := exists_measurable_slices_le hv h hc hu
  refine (lineVariation_le_lintegral_slices hv h hu).antisymm (le_trans ?_ hGle)
  gcongr 1
  exact lintegral_mono_ae hG

/-- If `|D_v u|(E) < ∞`, the variation of the restriction of `u` to the line `y + ℝ v` is an a.e.
measurable function of `y`. -/
theorem aemeasurable_variation_slice (hv : ℓ v = 1)
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) (hc : c ≠ 0)
    (hu : Integrable u μ) (hfin : lineVariation μ ⊤ u v ≠ ∞) :
    AEMeasurable (fun y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦
      variation volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v))) ν := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  obtain ⟨G, hGm, hG, hGle, -⟩ := exists_measurable_slices_le hv h hc hu
  obtain ⟨w, hwm, hw, hwe⟩ := exists_measurable_le_lintegral_eq ν
    fun y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦
    variation volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v))
  have h1 : ∫⁻ y, G y ∂ν ≤ ∫⁻ y, w y ∂ν := by
    rw [← hwe, ← ENNReal.mul_le_mul_iff_right hc' ENNReal.coe_ne_top]
    exact hGle.trans (lineVariation_le_lintegral_slices hv h hu)
  have hGfin : ∫⁻ y, G y ∂ν ≠ ∞ := fun h0 ↦ hfin <| top_le_iff.1 <| by
    rwa [h0, ENNReal.mul_top hc'] at hGle
  have hwG : w ≤ᵐ[ν] G := hG.mono fun y hy ↦ (hw y).trans hy
  have he := ae_eq_of_ae_le_of_lintegral_le hwG
    (ne_top_of_le_ne_top hGfin (lintegral_mono_ae hwG)) hGm.aemeasurable h1
  refine ⟨G, hGm, ?_⟩
  filter_upwards [he, hG] with y hy1 hy2
  exact hy2.antisymm (hy1.symm.le.trans (hw y))

/-- **Slices of `BV` functions**: for `u ∈ BV(E; F)`, the restriction of `u` to almost every line
parallel to `v` is in `BV(ℝ; F)`. -/
theorem MemBV.ae_memBV_slice (hu : MemBV μ ⊤ u) (hv : ℓ v = 1)
    (h : μ.map (kerProdEquivAlong ℓ hv) = c • ν.prod volume) (hc : c ≠ 0) :
    ∀ᵐ y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ∂ν,
      MemBV volume ⊤ (fun t : ℝ ↦ u ((y : E) + t • v)) := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  have hui : Integrable u μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using memLp_one_iff_integrable.1 hu.1
  obtain ⟨G, hGm, hG, hGle, hi⟩ := exists_measurable_slices_le hv h hc hui
  have hfin : lineVariation μ ⊤ u v < ∞ :=
    lineVariation_le_variation.trans_lt (ENNReal.mul_lt_top eNorm_lt_top hu.2)
  have hGfin : ∫⁻ y, G y ∂ν ≠ ∞ := fun h0 ↦ hfin.ne <| top_le_iff.1 <| by
    rwa [h0, ENNReal.mul_top hc'] at hGle
  filter_upwards [hG, hi, ae_lt_top hGm hGfin] with y h1 h2 h3
  exact ⟨by simpa only [Opens.coe_top, Measure.restrict_univ] using
    memLp_one_iff_integrable.2 h2, h1.trans_lt h3⟩

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- A function `u ∈ L¹(E; F)` is in `BV(E; F)` iff its variations in the directions of an
orthonormal basis are finite. By `lineVariation_eq_lintegral_slices` these are integrals over lines.
-/
theorem memBV_top_iff_lineVariation (hu : Integrable u μ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : MemBV μ ⊤ u ↔ ∀ i, lineVariation μ ⊤ u (b i) < ∞ := by
  refine ⟨fun h i ↦ lineVariation_le_variation.trans_lt (ENNReal.mul_lt_top eNorm_lt_top h.2),
    fun h ↦ ⟨?_, ?_⟩⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using memLp_one_iff_integrable.2 hu
  · exact (variation_le_sum_lineVariation (hu.locallyIntegrable.locallyIntegrableOn _) b).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ ↦ h i)

end Mollify

end PDEResLib
