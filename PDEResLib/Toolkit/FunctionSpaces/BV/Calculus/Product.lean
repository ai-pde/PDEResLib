import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Convergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lipschitz
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Products of `BV` functions and Lipschitz functions

For `u ∈ BV(Ω; F)` and `f : E → ℝ` Lipschitz the product rule `D(f u) = f Du + ∇f ⊗ u dx` holds, in
the form `∫_Ω ⟪f u, div Φ⟫ = -(∫ f ⟪σ, Φ⟫ d|Du| + ∫_Ω ⟪∇f ⊗ u, Φ⟫ dx)`.

## Main results

* `PDEResLib.integral_inner_eq_of_forall_testFunction`: two vector measures which agree on test
  functions agree on continuous functions with compact support in `Ω`.
* `PDEResLib.MemBV.setIntegral_inner_smul_fieldDiv`: **the product rule**.
* `PDEResLib.MemBV.variation_smul_le`: `|D(f u)|(Ω) ≤ ∫ |f| d|Du| + ∫_Ω |∇f| |u| dx`.
* `PDEResLib.MemBV.smul_of_lipschitzWith`: `f u ∈ BV(Ω)` for `f` bounded and Lipschitz.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

noncomputable section

namespace PDEResLib

/-- Integrals against a bounded function converge along sequences converging in `L¹`. -/
theorem tendsto_integral_inner_of_tendsto_eLpNorm {X F ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ν : Measure X} {l : Filter ι}
    {w : ι → X → F} {u k : X → F} (hw : ∀ i, Integrable (w i) ν) (hu : Integrable u ν)
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 ν) l (𝓝 0)) (hk : AEStronglyMeasurable k ν) {C : ℝ}
    (hC : ∀ᵐ x ∂ν, ‖k x‖ ≤ C) :
    Tendsto (fun i ↦ ∫ x, ⟪w i x, k x⟫ ∂ν) l (𝓝 (∫ x, ⟪u x, k x⟫ ∂ν)) := by
  have hi {f : X → F} (hf : Integrable f ν) : Integrable (fun x ↦ ⟪f x, k x⟫) ν := by
    refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.inner hk) (hC.mono fun x hx ↦ ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr)
  refine tendsto_integral_of_L1 _ (hi hu).aestronglyMeasurable (.of_forall fun i ↦ hi (hw i)) ?_
  have h0 : Tendsto (fun i ↦ ENNReal.ofReal C * eLpNorm (w i - u) 1 ν) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun i ↦ ?_
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm ((hw i).sub hu).aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hC.mono fun x hx ↦ ?_)
  rw [← inner_sub_left, mul_comm, Pi.sub_apply]
  refine (eNorm_inner_le_eNorm _ _).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product of a continuous function and a continuous function with compact support in `U` has
the same properties. -/
theorem continuous_smul_hasCompactSupport {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set E} {f : E → ℝ} {k : E → H} (hf : Continuous f) (hk : Continuous k)
    (hkc : HasCompactSupport k) (hkU : tsupport k ⊆ U) :
    Continuous (fun x ↦ f x • k x) ∧ HasCompactSupport (fun x ↦ f x • k x) ∧
      tsupport (fun x ↦ f x • k x) ⊆ U :=
  ⟨hf.smul hk, hkc.smul_left, (closure_mono (Function.support_smul_subset_right f k)).trans hkU⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two vector measures `s₁ ν₁`, `s₂ ν₂` which agree on the test functions on `Ω` agree on the
continuous functions with compact support in `Ω`. -/
theorem integral_inner_eq_of_forall_testFunction [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Opens E} {ν₁ ν₂ : Measure E} {s₁ s₂ : E → H}
    (h₁ : Integrable s₁ ν₁) (h₂ : Integrable s₂ ν₂)
    (h : ∀ Φ : 𝓓(Ω, H), ∫ x, ⟪s₁ x, Φ x⟫ ∂ν₁ = ∫ x, ⟪s₂ x, Φ x⟫ ∂ν₂) {f : E → H}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfΩ : tsupport f ⊆ Ω) :
    ∫ x, ⟪s₁ x, f x⟫ ∂ν₁ = ∫ x, ⟪s₂ x, f x⟫ ∂ν₂ := by
  -- the error of the approximation
  have key {ν : Measure E} {s : E → H} (hs : Integrable s ν) {ε : ℝ} {Φ : 𝓓(Ω, H)}
      (hΦ : ∀ x, ‖Φ x - f x‖ ≤ ε) :
      |∫ x, ⟪s x, Φ x⟫ ∂ν - ∫ x, ⟪s x, f x⟫ ∂ν| ≤ ε * ∫ x, ‖s x‖ ∂ν := by
    have hi {g : E → H} (hg : Continuous g) (hgc : HasCompactSupport g) :
        Integrable (fun x ↦ ⟪s x, g x⟫) ν := by
      obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
      refine (hs.norm.mul_const C).mono' (hs.aestronglyMeasurable.inner
        hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr; exact hC x)
    rw [← integral_sub (hi Φ.continuous Φ.hasCompactSupport) (hi hf hfc), ← Real.norm_eq_abs,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hs.norm.const_mul ε) (.of_forall fun x ↦ ?_)
    rw [← inner_sub_right, mul_comm]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr; exact hΦ x)
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  set M := ∫ x, ‖s₁ x‖ ∂ν₁ + ∫ x, ‖s₂ x‖ ∂ν₂
  have hM : 0 ≤ M := by positivity
  obtain ⟨Φ, hΦ⟩ := exists_testFunction_dist_le hf hfc hfΩ (ε := δ / (M + 1)) (by positivity)
  have k1 := key h₁ hΦ
  have k2 := key h₂ hΦ
  rw [h Φ] at k1
  have k3 : δ / (M + 1) * ∫ x, ‖s₁ x‖ ∂ν₁ + δ / (M + 1) * ∫ x, ‖s₂ x‖ ∂ν₂ ≤ δ := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → F} {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The linear map `w ↦ ℓ(w) c` as a Hilbert–Schmidt map of rank one. -/
theorem HSHom.ofCLM_smulRight (ℓ : E →L[ℝ] ℝ) (c : F) :
    HSHom.ofCLM E F (ℓ.smulRight c) = HSHom.tensor ((InnerProductSpace.toDual ℝ E).symm ℓ) c := by
  refine HSHom.ext_eval fun v ↦ ?_
  rw [HSHom.eval_ofCLM, HSHom.eval_tensor, InnerProductSpace.toDual_symm_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The value `A v` of a linear map depends continuously on `(v, A)`. -/
theorem HSHom.continuous_eval_uncurry : Continuous fun p : E × HSHom E F ↦ HSHom.eval p.1 p.2 := by
  have h : (fun p : E × HSHom E F ↦ HSHom.eval p.1 p.2) =
      fun p ↦ (HSHom.ofCLM E F).symm p.2 p.1 :=
    funext fun p ↦ (HSHom.ofCLM_symm_apply p.2 p.1).symm
  rw [h]
  exact ((HSHom.ofCLM E F).symm.continuous.comp continuous_snd).clm_apply continuous_fst

/-- The gradient of a function is a Borel function. -/
theorem measurable_gradient (f : E → ℝ) : Measurable (∇ f) := by
  have h1 : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
  have h2 : Measurable fun ℓ : E →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ E).symm ℓ :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable
  have h3 : Measurable fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := h2.comp h1
  exact h3

omit [FiniteDimensional ℝ F] in
/-- The contraction of a test field with the gradient of a Lipschitz function is measurable and
bounded. -/
private theorem aestronglyMeasurable_eval_gradient {ν : Measure E} (f : E → ℝ)
    (Φ : 𝓓(Ω, HSHom E F)) :
    AEStronglyMeasurable (fun x ↦ HSHom.eval (∇ f x) (Φ x)) ν := by
  have h1 : AEStronglyMeasurable (∇ f) ν := (measurable_gradient f).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun x ↦ Φ x) ν := Φ.continuous.aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun x ↦ (∇ f x, Φ x)) ν := h1.prodMk h2
  exact (HSHom.continuous_eval_uncurry (E := E) (F := F)).comp_aestronglyMeasurable
    (f := fun x ↦ (∇ f x, Φ x)) h3

/-- The product rule for `C¹` functions with integrable gradient. -/
private theorem setIntegral_inner_smul_fieldDiv_of_contDiffOn {g : E → F}
    (hg : ContDiffOn ℝ 1 g Ω) (hgV : MemBV μ Ω g) {L : ℝ≥0} (hf : LipschitzWith L f)
    (Φ : 𝓓(Ω, HSHom E F)) :
    ∫ x in Ω, ⟪g x, f x • fieldDiv Φ x⟫ ∂μ =
      -(∫ x, ⟪gradDensity μ Ω g x, f x • Φ x⟫ ∂variationMeasure μ Ω g +
        ∫ x in Ω, ⟪g x, HSHom.eval (∇ f x) (Φ x)⟫ ∂μ) := by
  have hfΦ := continuous_smul_hasCompactSupport hf.continuous Φ.continuous Φ.hasCompactSupport
    Φ.tsupport_subset
  have hDg : HasWeakFDeriv μ Ω g (fderiv ℝ g) := hasWeakFDeriv_of_contDiffOn hg
  have hDgi : IntegrableOn (fderiv ℝ g) Ω μ :=
    memLp_one_iff_integrable.1 ((hDg.memBV_iff hgV.1).1 hgV)
  have hDf : HasWeakFDeriv μ Ω f (fderiv ℝ f) :=
    hasWeakFDeriv_fderiv_of_lipschitzOnWith hf.lipschitzOnWith
  have hfin := hgV.isFiniteMeasure_variationMeasure
  have h := (hDf.bilin_of_contDiffOn (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
    hg).setIntegral_inner_fieldDiv_eq_neg Φ
  have e1 : ∫ x, ⟪gradDensity μ Ω g x, f x • Φ x⟫ ∂variationMeasure μ Ω g =
      ∫ x in Ω, ⟪HSHom.ofCLM E F (fderiv ℝ g x), f x • Φ x⟫ ∂μ := by
    refine integral_inner_eq_of_forall_testFunction (Ω := Ω) hgV.integrable_gradDensity
      ((HSHom.ofCLM E F).toContinuousLinearMap.integrable_comp hDgi) (fun Ψ ↦ ?_)
      hfΦ.1 hfΦ.2.1 hfΦ.2.2
    have h1 := hgV.integral_inner_fieldDiv_eq Ψ
    rw [hDg.setIntegral_inner_fieldDiv_eq_neg, neg_inj] at h1
    exact h1.symm
  obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  have hfd (x : E) : ‖∇ f x‖ ≤ L := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hf
  have hmΦ := aestronglyMeasurable_eval_gradient (ν := μ.restrict Ω) f Φ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have i2 : Integrable (fun x ↦ ⟪g x, HSHom.eval (∇ f x) (Φ x)⟫) (μ.restrict Ω) := by
    refine (hgV.integrableOn.norm.mul_const (C * L)).mono'
      (hgV.integrableOn.aestronglyMeasurable.inner hmΦ) (.of_forall fun x ↦ ?_)
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    gcongr
    exact (HSHom.norm_eval_le _ _).trans (by gcongr; exacts [hC x, hfd x])
  have i1 : Integrable (fun x ↦ ⟪HSHom.ofCLM E F (fderiv ℝ g x), f x • Φ x⟫) (μ.restrict Ω) := by
    obtain ⟨C', hC'⟩ := hfΦ.2.1.exists_bound_of_continuous hfΦ.1
    have hD := (HSHom.ofCLM E F).toContinuousLinearMap.integrable_comp hDgi
    refine (hD.norm.mul_const C').mono' (hD.aestronglyMeasurable.inner
      hfΦ.1.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_left (hC' x) (norm_nonneg _))
  rw [e1, ← integral_add i1 i2]
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [real_inner_smul_left, real_inner_smul_right]
  · rw [neg_inj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have e2 : ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip (g x)).comp
        (fderiv ℝ f x) = (fderiv ℝ f x).smulRight (g x) := by
      ext v
      simp
    have e3 : ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip.flip (f x)).comp
        (fderiv ℝ g x) = f x • fderiv ℝ g x := by
      ext v
      simp
    dsimp only
    rw [e2, e3, map_add, map_smul, HSHom.ofCLM_smulRight, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, add_comm, real_inner_comm (Φ x) (HSHom.tensor _ _),
      HSHom.inner_tensor, real_inner_comm (g x)]
    rfl

namespace MemBV

/-- **The product rule in `BV`**: for `u ∈ BV(Ω)` and `f` Lipschitz,
`∫_Ω ⟪f u, div Φ⟫ = -(∫ f ⟪σ, Φ⟫ d|Du| + ∫_Ω ⟪∇f ⊗ u, Φ⟫ dx)`, that is
`D(f u) = f Du + ∇f ⊗ u dx`. -/
theorem setIntegral_inner_smul_fieldDiv (hu : MemBV μ Ω u) {L : ℝ≥0} (hf : LipschitzWith L f)
    (Φ : 𝓓(Ω, HSHom E F)) :
    ∫ x in Ω, ⟪f x • u x, fieldDiv Φ x⟫ ∂μ =
      -(∫ x, f x * ⟪gradDensity μ Ω u x, Φ x⟫ ∂variationMeasure μ Ω u +
        ∫ x in Ω, ⟪HSHom.tensor (∇ f x) (u x), Φ x⟫ ∂μ) := by
  obtain ⟨g, hg, hgW, h1, hv⟩ := hu.exists_memWkp_tendsto_variation
  have hK (K : Set E) (hK : K ⊆ Ω) (_ : IsCompact K) := tendsto_eLpNorm_restrict_of_subset h1 hK
  obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  have hfd (x : E) : ‖∇ f x‖ ≤ L := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd := continuous_smul_hasCompactSupport hf.continuous (divTest Φ).continuous
    (divTest Φ).hasCompactSupport (divTest Φ).tsupport_subset
  simp only [divTest_apply] at hd
  obtain ⟨C', hC'⟩ := hd.2.1.exists_bound_of_continuous hd.1
  have hfΦ := continuous_smul_hasCompactSupport hf.continuous Φ.continuous Φ.hasCompactSupport
    Φ.tsupport_subset
  have l1 := tendsto_integral_inner_of_tendsto_eLpNorm (fun n ↦ (hgW n).memBV.integrableOn)
    hu.integrableOn h1 hd.1.aestronglyMeasurable (.of_forall hC')
  have l3 := tendsto_integral_inner_of_tendsto_eLpNorm (fun n ↦ (hgW n).memBV.integrableOn)
    hu.integrableOn h1 (aestronglyMeasurable_eval_gradient f Φ) (C := C * L)
      (.of_forall fun x ↦ (HSHom.norm_eval_le _ _).trans (by gcongr; exacts [hC x, hfd x]))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n, variation μ Ω (g n) ≤ ENNReal.ofReal M := by
    have hbdd : BddAbove (range fun n ↦ (variation μ Ω (g n)).toReal) :=
      ((ENNReal.tendsto_toReal hu.2.ne).comp hv).bddAbove_range
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun n ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hgW n).memBV.2.ne]
    exact ENNReal.ofReal_le_ofReal (hM ⟨n, rfl⟩)
  have l2 := tendsto_integral_inner_gradDensity (fun n ↦ (hgW n).memBV.locallyIntegrableOn)
    hu.locallyIntegrableOn hK hM hfΦ.1 hfΦ.2.1 hfΦ.2.2
  simp only [setIntegral_inner_smul_fieldDiv_of_contDiffOn ((hg _).of_le (by simp))
    (hgW _).memBV hf Φ] at l1
  have h := tendsto_nhds_unique l1 (l2.add l3).neg
  simp only [real_inner_smul_right] at h
  have e (x : E) : ⟪HSHom.tensor (∇ f x) (u x), Φ x⟫ = ⟪u x, HSHom.eval (∇ f x) (Φ x)⟫ := by
    rw [real_inner_comm, HSHom.inner_tensor, real_inner_comm]
  simp only [real_inner_smul_left, e]
  exact h

/-- **The variation of a product**: `|D(f u)|(Ω) ≤ ∫ |f| d|Du| + ∫_Ω |∇f| |u| dx`. -/
theorem variation_smul_le (hu : MemBV μ Ω u) {L : ℝ≥0} (hf : LipschitzWith L f) :
    variation μ Ω (fun x ↦ f x • u x) ≤ ∫⁻ x, ‖f x‖ₑ ∂variationMeasure μ Ω u +
      ∫⁻ x in Ω, ‖fderiv ℝ f x‖ₑ * ‖u x‖ₑ ∂μ := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have hΦ' (x : E) : ‖Φ x‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hΦ x)
  rw [hu.setIntegral_inner_smul_fieldDiv hf]
  refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hu.norm_gradDensity] with x hx
    rw [eNorm_mul]
    refine mul_le_of_le_one_right zero_le ((eNorm_inner_le_eNorm _ _).trans ?_)
    rw [← ofReal_norm, hx, ENNReal.ofReal_one, one_mul]
    exact hΦ' x
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    refine (eNorm_inner_le_eNorm _ _).trans ((mul_le_of_le_one_right zero_le (hΦ' x)).trans ?_)
    rw [← ofReal_norm, HSHom.norm_tensor, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm, gradient, LinearIsometryEquiv.eNorm_map]

/-- **`f u ∈ BV(Ω)`** for `u ∈ BV(Ω)` and `f` bounded on `Ω` and Lipschitz. -/
theorem smul_of_lipschitzWith (hu : MemBV μ Ω u) {L : ℝ≥0} (hf : LipschitzWith L f) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖f x‖ ≤ C) : MemBV μ Ω (fun x ↦ f x • u x) := by
  have hfin := hu.isFiniteMeasure_variationMeasure
  refine ⟨memLp_one_iff_integrable.2 (hu.integrableOn.bdd_smul C
    hf.continuous.aestronglyMeasurable ((ae_restrict_iff' Ω.isOpen.measurableSet).2
      (.of_forall hC))), (hu.variation_smul_le hf).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)⟩
  · refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal C) ?_).trans_lt ?_
    · filter_upwards [mem_ae_iff.2 (variationMeasure_compl (μ := μ) (Ω := Ω) (u := u))] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC x hx)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · refine (lintegral_mono (g := fun x ↦ (L : ℝ≥0∞) * ‖u x‖ₑ) fun x ↦ ?_).trans_lt ?_
    · refine mul_le_mul_left ?_ _
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hf)
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hu.integrableOn.2

end MemBV

end PDEResLib
