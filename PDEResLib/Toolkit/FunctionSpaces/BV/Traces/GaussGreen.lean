import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Product
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Decomposition
import PDEResLib.Toolkit.FunctionSpaces.BV.Traces.Operator

/-!
# The Gauss–Green formula for functions of bounded variation

On a bounded domain `Ω` with `C¹` boundary, for `u ∈ BV(Ω; F)` with trace `T ∈ L¹(∂Ω; F)` and a
field `Φ` of class `C¹`,

  `∫_Ω ⟪u, div Φ⟫ dx = ∫_{∂Ω} ⟪T, Φ ν⟫ dσ - ∫_Ω ⟪Φ, dDu⟫`

(Evans–Gariepy §5.3, Theorem 1). The formula determines the trace.

## Main results

* `PDEResLib.integral_inner_gradDensity_eq_of_hasWeakFDeriv`: the pairing with `Du` for a function
  with an integrable weak gradient.
* `PDEResLib.tendsto_integral_inner_gradDensity_of_tendsto_variation`: under strict convergence the
  gradient measures converge against bounded continuous fields which need not vanish at `∂Ω`.
* `PDEResLib.IsBVTrace.setIntegral_inner_fieldDiv_eq`: **the Gauss–Green formula**.
* `PDEResLib.IsBVTrace.ae_eq_of_forall_setIntegral_eq`: the formula determines the trace.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Bornology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The tensor `v ⊗ c` depends continuously on `(v, c)`. -/
theorem HSHom.continuous_tensor : Continuous fun p : E × F ↦ HSHom.tensor p.1 p.2 := by
  have h : (fun p : E × F ↦ HSHom.tensor p.1 p.2) = fun p ↦
      HSHom.ofCLM E F (StrongDual.smulRightL ℝ E F (innerSL ℝ p.1) p.2) := rfl
  rw [h]
  fun_prop

/-- If `u` has an integrable weak gradient `Du`, then `∫ ⟪f, dDu⟫ = ∫_Ω ⟪Du, f⟫ dx` for every
field `f`. -/
theorem integral_inner_gradDensity_eq_of_hasWeakFDeriv {u : E → F} (hu : MemBV μ Ω u)
    {Du : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω u Du) (f : E → HSHom E F) :
    ∫ x, ⟪gradDensity μ Ω u x, f x⟫ ∂variationMeasure μ Ω u =
      ∫ x in Ω, ⟪HSHom.ofCLM E F (Du x), f x⟫ ∂μ := by
  have hm : Measurable fun x ↦ ‖HSHom.ofCLM E F (acGradient μ Ω u x)‖ₑ :=
    ((HSHom.ofCLM E F).continuous.comp_stronglyMeasurable
      stronglyMeasurable_acGradient).eNorm
  have hv := hu.variationMeasure_eq_add
  rw [hu.singularVariation_eq_zero h, zero_add] at hv
  conv_lhs => rw [hv]
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hu.acGradient_ae_eq h, ae_restrict_of_ae hu.eNorm_ofCLM_acGradient] with x h1 h2
  rw [← h1, h2, smul_eq_mul, ← real_inner_smul_left, ofCLM_acGradient]

/-! ### Convergence against fields which do not vanish at the boundary -/

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- Cutting off a bounded field changes its pairing with `Dz` by at most `M |Dz|(Ω \ K)`, if the
cut-off function is `1` on `K`. -/
private theorem abs_integral_inner_sub_cutoff_le [CompleteSpace F] {z : E → F} (hz : MemBV μ Ω z)
    {f : E → HSHom E F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x ∈ Ω, ‖f x‖ ≤ M)
    {χ : E → ℝ} (hχ : Continuous χ) (hχ1 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {K : Set E}
    (hK : MeasurableSet K) (hχK : EqOn χ 1 K) :
    |∫ x, ⟪gradDensity μ Ω z x, f x⟫ ∂variationMeasure μ Ω z -
      ∫ x, ⟪gradDensity μ Ω z x, χ x • f x⟫ ∂variationMeasure μ Ω z| ≤
        M * (variationMeasure μ Ω z Kᶜ).toReal := by
  have := hz.isFiniteMeasure_variationMeasure
  have hΩ : ∀ᵐ x ∂variationMeasure μ Ω z, x ∈ (Ω : Set E) := by
    rw [ae_iff]
    exact variationMeasure_compl
  have hmeas {g : E → HSHom E F} (hg : Continuous g) : AEStronglyMeasurable
      (fun x ↦ ⟪gradDensity μ Ω z x, g x⟫) (variationMeasure μ Ω z) :=
    stronglyMeasurable_gradDensity.aestronglyMeasurable.inner hg.aestronglyMeasurable
  have hi1 : Integrable (fun x ↦ ⟪gradDensity μ Ω z x, f x⟫) (variationMeasure μ Ω z) := by
    refine .of_bound (hmeas hf) M ?_
    filter_upwards [hz.norm_gradDensity, hΩ] with x h1 h2
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h1, one_mul]
    exact hfM x h2
  have hi2 : Integrable (fun x ↦ ⟪gradDensity μ Ω z x, χ x • f x⟫) (variationMeasure μ Ω z) := by
    refine .of_bound (hmeas (hχ.smul hf)) M ?_
    filter_upwards [hz.norm_gradDensity, hΩ] with x h1 h2
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h1, one_mul, norm_smul, Real.norm_of_nonneg (hχ1 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x).2).trans (hfM x h2)
  rw [← integral_sub hi1 hi2]
  have h : ∫ x, Kᶜ.indicator (fun _ ↦ M) x ∂variationMeasure μ Ω z =
      M * (variationMeasure μ Ω z Kᶜ).toReal := by
    rw [integral_indicator hK.compl, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rw [← h, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const M).indicator hK.compl) ?_
  filter_upwards [hz.norm_gradDensity, hΩ] with x h1 h2
  rw [← inner_sub_right]
  by_cases hx : x ∈ K
  · rw [hχK hx, Pi.one_apply, one_smul, sub_self, inner_zero_right, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ hM) x
  · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h1, one_mul, show f x - χ x • f x = (1 - χ x) • f x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (by linarith [(hχ1 x).2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ1 x).1])).trans (hfM x h2)

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- **Strict convergence implies narrow convergence of the gradients**: if `wₙ → u` in `L¹(Ω)` and
`|Dwₙ|(Ω) → |Du|(Ω)`, then `∫ ⟪f, dDwₙ⟫ → ∫ ⟪f, dDu⟫` for every continuous `f` bounded on `Ω`. -/
theorem tendsto_integral_inner_gradDensity_of_tendsto_variation [CompleteSpace F]
    {w : ℕ → E → F} {u : E → F} (hw : ∀ n, MemBV μ Ω (w n)) (hu : MemBV μ Ω u)
    (h : Tendsto (fun n ↦ eLpNorm (w n - u) 1 (μ.restrict Ω)) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ variation μ Ω (w n)) atTop (𝓝 (variation μ Ω u)))
    {f : E → HSHom E F} (hf : Continuous f) {M : ℝ} (hfM : ∀ x ∈ Ω, ‖f x‖ ≤ M) :
    Tendsto (fun n ↦ ∫ x, ⟪gradDensity μ Ω (w n) x, f x⟫ ∂variationMeasure μ Ω (w n)) atTop
      (𝓝 (∫ x, ⟪gradDensity μ Ω u x, f x⟫ ∂variationMeasure μ Ω u)) := by
  wlog hM : 0 ≤ M generalizing M
  · exact this (fun x hx ↦ (hfM x hx).trans (le_max_left M 0)) (le_max_right M 0)
  -- the variations are bounded from some index on
  obtain ⟨R, hR⟩ : ∃ R : ℝ, variation μ Ω u < ENNReal.ofReal R :=
    ⟨(variation μ Ω u).toReal + 1, by
      conv_lhs => rw [← ENNReal.ofReal_toReal hu.2.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually_lt_const hR)
  have htight : BoundaryTight μ Ω atTop w := boundaryTight_of_tendsto_variation hw hu h hv
  have htu : BoundaryTight μ Ω (atTop : Filter ℕ) fun _ ↦ u :=
    boundaryTight_of_tendsto_variation (fun _ ↦ hu) hu (by simp)
      tendsto_const_nhds
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  let η : ℝ := ε / (4 * (M + 1))
  have hη : 0 < η := by positivity
  have hMη : M * η < ε / 3 := by
    have h1 : (M + 1) * η = ε / 4 := by simp only [η]; field_simp
    nlinarith
  obtain ⟨K₁, hK₁, hK₁c, h1⟩ := htight (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  obtain ⟨K₂, hK₂, hK₂c, h2⟩ := htu (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  have hK := hK₁c.union hK₂c
  obtain ⟨χ, hχ1, hχ2, hχ3, hχ4, hχ5⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK Ω.isOpen (union_subset hK₁ hK₂)
  have hcut := tendsto_integral_inner_gradDensity (μ := μ) (Ω := Ω) (l := atTop)
    (w := fun n ↦ w (n + N)) (fun n ↦ (hw _).locallyIntegrableOn) hu.locallyIntegrableOn
    (fun K' hK' _ ↦ (tendsto_eLpNorm_restrict_of_subset h hK').comp (tendsto_add_atTop_nat N))
    (fun n ↦ (hN _ (Nat.le_add_left N n)).le) (hχ1.continuous.smul hf)
    (hχ2.smul_right (f' := f)) ((tsupport_smul_subset_left χ f).trans hχ3)
  have hcut' : Tendsto (fun n ↦ ∫ x, ⟪gradDensity μ Ω (w n) x, χ x • f x⟫
      ∂variationMeasure μ Ω (w n)) atTop
      (𝓝 (∫ x, ⟪gradDensity μ Ω u x, χ x • f x⟫ ∂variationMeasure μ Ω u)) :=
    (tendsto_add_atTop_iff_nat (f := fun n ↦ ∫ x, ⟪gradDensity μ Ω (w n) x,
      χ x • f x⟫ ∂variationMeasure μ Ω (w n)) N).1 hcut
  have hbound {z : E → F} (hz : MemBV μ Ω z) {K : Set E} (hKK : K ⊆ K₁ ∪ K₂)
      (hzK : variationMeasure μ Ω z Kᶜ ≤ ENNReal.ofReal η) :
      M * (variationMeasure μ Ω z (K₁ ∪ K₂)ᶜ).toReal < ε / 3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hM) hMη
    exact ENNReal.toReal_le_of_le_ofReal hη.le
      ((measure_mono (compl_subset_compl.2 hKK)).trans hzK)
  obtain ⟨N', hN'⟩ := eventually_atTop.1
    (h1.and (h2.and (Metric.tendsto_nhds.1 hcut' (ε / 3) (by positivity))))
  refine ⟨N', fun n hn ↦ ?_⟩
  obtain ⟨h3, h4, h5⟩ := hN' n hn.le
  have h6 := abs_integral_inner_sub_cutoff_le (hw n) hf hM hfM hχ1.continuous hχ5
    hK.measurableSet hχ4
  have h7 := abs_integral_inner_sub_cutoff_le hu hf hM hfM hχ1.continuous hχ5 hK.measurableSet hχ4
  have h8 := hbound (hw n) subset_union_left h3
  have h9 := hbound hu subset_union_right h4
  rw [Real.dist_eq] at h5 ⊢
  rw [abs_le] at h6 h7
  rw [abs_lt] at h5 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h5.1, h5.2]

/-! ### The Gauss–Green formula -/

/-- The pairing of an integrable function with a bounded measurable function is integrable. -/
private theorem integrable_inner_of_bound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {f g : X → G}
    (hf : Integrable f ν) (hg : AEStronglyMeasurable g ν)
    {M : ℝ} (hM : ∀ᵐ x ∂ν, ‖g x‖ ≤ M) : Integrable (fun x ↦ ⟪f x, g x⟫) ν := by
  refine (hf.norm.const_mul M).mono' (hf.aestronglyMeasurable.inner hg) (hM.mono fun x hx ↦ ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

omit [FiniteDimensional ℝ F] in
/-- A continuous function is bounded and measurable on `Ω` and on `∂Ω`, for bounded `Ω`. -/
private theorem exists_bound_of_continuous (hb : IsBounded (Ω : Set E)) {G : Type*}
    [NormedAddCommGroup G] {g : E → G} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ Ω, ‖g x‖ ≤ M) ∧ (∀ᵐ x ∂volume.restrict (Ω : Set E), ‖g x‖ ≤ M) ∧
      ∀ᵐ x ∂boundaryMeasure (Ω : Set E), ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x (subset_closure hx)).trans (le_max_left _ _),
    ?_, ?_⟩
  · exact ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
      (hM x (subset_closure hx)).trans (le_max_left _ _)
  · filter_upwards [ae_mem_frontier_boundaryMeasure] with x hx
    exact (hM x (frontier_subset_closure hx)).trans (le_max_left _ _)

/-- The Gauss–Green formula for `w ∈ W^{1,1}(Ω; F)` and a field `Φ` of class `C¹`. -/
theorem HasCkBoundary.setIntegral_inner_fieldDiv_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (w : WkpSpace volume Ω 1 1 F) {Φ : E → HSHom E F}
    (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in Ω, ⟪w x, fieldDiv Φ x⟫ =
      ∫ x, ⟪trace volume Ω 1 F w x, HSHom.eval (outwardNormal (Ω : Set E) x) (Φ x)⟫
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, ⟪HSHom.ofCLM E F (weakFDeriv volume Ω w x), Φ x⟫ := by
  let b := stdOrthonormalBasis ℝ E
  have hg (i) : ContDiff ℝ 1 fun x ↦ HSHom.eval (b i) (Φ x) :=
    (HSHom.eval (b i) : HSHom E F →L[ℝ] F).contDiff.comp hΦ
  have hgD (i) : Continuous fun x ↦ fderiv ℝ (fun x ↦ HSHom.eval (b i) (Φ x)) x (b i) :=
    ((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwi : Integrable w (volume.restrict (Ω : Set E)) :=
    memLp_one_iff_integrable.1 w.memWkp.memLp
  have hDi : Integrable (weakFDeriv volume Ω w) (volume.restrict (Ω : Set E)) :=
    (L1.integrable_coeFn (WkpSpace.fderivLpCLM volume Ω 1 F le_rfl w)).congr
      (WkpSpace.coeFn_fderivLpCLM le_rfl w)
  have hTi : Integrable (trace volume Ω 1 F w) (boundaryMeasure (Ω : Set E)) :=
    L1.integrable_coeFn _
  -- integrability of the three families of integrands
  have hi1 (i) : Integrable (fun x ↦ ⟪w x, fderiv ℝ (fun x ↦ HSHom.eval (b i) (Φ x)) x (b i)⟫)
      (volume.restrict (Ω : Set E)) := by
    obtain ⟨M, -, -, hM, -⟩ := exists_bound_of_continuous hb (hgD i)
    exact integrable_inner_of_bound hwi (hgD i).aestronglyMeasurable hM
  have hi2 (i) : Integrable (fun x ↦ ⟪weakFDeriv volume Ω w x (b i), HSHom.eval (b i) (Φ x)⟫)
      (volume.restrict (Ω : Set E)) := by
    obtain ⟨M, -, -, hM, -⟩ := exists_bound_of_continuous hb (hg i).continuous
    exact integrable_inner_of_bound (hDi.apply_continuousLinearMap (b i))
      (hg i).continuous.aestronglyMeasurable hM
  have hi3 (i) : Integrable (fun x ↦ ⟪b i, outwardNormal (Ω : Set E) x⟫ •
      ⟪trace volume Ω 1 F w x, HSHom.eval (b i) (Φ x)⟫) (boundaryMeasure (Ω : Set E)) := by
    obtain ⟨M, -, -, -, hM⟩ := exists_bound_of_continuous hb (hg i).continuous
    have hνm : AEStronglyMeasurable (fun x ↦ ⟪b i, outwardNormal (Ω : Set E) x⟫)
        (boundaryMeasure (Ω : Set E)) := aestronglyMeasurable_const.inner
      (hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable
    refine (integrable_inner_of_bound hTi (hg i).continuous.aestronglyMeasurable hM).bdd_smul 1
      hνm (.of_forall fun x ↦ ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one, one_mul]
    exact norm_outwardNormal_le_one x
  have key (i) := hΩ.setIntegral_bilinear_weakFDeriv_field_eq hb (p := 1) ENNReal.one_ne_top
    (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) isOpen_univ (subset_univ _) (hg i).contDiffOn
    (contDiffOn_const (c := b i)) w
  have e0 (i) (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun _ : E ↦ b i) x : E →ₗ[ℝ] E) = 0 := by
    rw [fderiv_fun_const]
    exact map_zero _
  simp only [e0, zero_smul, add_zero] at key
  have e1 : ∫ x in Ω, ⟪w x, fieldDiv Φ x⟫ =
      ∑ i, ∫ x in Ω, ⟪w x, fderiv ℝ (fun x ↦ HSHom.eval (b i) (Φ x)) x (b i)⟫ := by
    rw [← integral_finsetSum _ fun i _ ↦ hi1 i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [fieldDiv_eq_sum_fderiv b (hΦ.differentiable one_ne_zero x), inner_sum]
  have e2 : ∫ x in Ω, ⟪HSHom.ofCLM E F (weakFDeriv volume Ω w x), Φ x⟫ =
      ∑ i, ∫ x in Ω, ⟪weakFDeriv volume Ω w x (b i), HSHom.eval (b i) (Φ x)⟫ := by
    rw [← integral_finsetSum _ fun i _ ↦ hi2 i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [HSHom.inner_eq_sum b]
    simp only [HSHom.eval_ofCLM]
  have e3 : ∫ x, ⟪trace volume Ω 1 F w x, HSHom.eval (outwardNormal (Ω : Set E) x) (Φ x)⟫
      ∂boundaryMeasure (Ω : Set E) = ∑ i, ∫ x, ⟪b i, outwardNormal (Ω : Set E) x⟫ •
        ⟪trace volume Ω 1 F w x, HSHom.eval (b i) (Φ x)⟫ ∂boundaryMeasure (Ω : Set E) := by
    rw [← integral_finsetSum _ fun i _ ↦ hi3 i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    conv_lhs => rw [← b.sum_repr' (outwardNormal (Ω : Set E) x), HSHom.eval_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [HSHom.eval_smul, real_inner_smul_right, smul_eq_mul]
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have key' : ∫ x in Ω, ⟪weakFDeriv volume Ω w x (b i), HSHom.eval (b i) (Φ x)⟫ =
      ∫ x, ⟪b i, outwardNormal (Ω : Set E) x⟫ •
        ⟪trace volume Ω 1 F w x, HSHom.eval (b i) (Φ x)⟫ ∂boundaryMeasure (Ω : Set E) -
      ∫ x in Ω, ⟪w x, fderiv ℝ (fun x ↦ HSHom.eval (b i) (Φ x)) x (b i)⟫ := key i
  rw [key', sub_sub_cancel]

/-- The normal component `Φ ν` of a continuous field is measurable on `∂Ω`. -/
theorem HasCkBoundary.aestronglyMeasurable_eval_outwardNormal (hΩ : HasCkBoundary 1 (Ω : Set E))
    {Φ : E → HSHom E F} (hΦ : Continuous Φ) :
    AEStronglyMeasurable (fun x ↦ HSHom.eval (outwardNormal (Ω : Set E) x) (Φ x))
      (boundaryMeasure (Ω : Set E)) := by
  have h : Continuous fun x ↦ (HSHom.ofCLM E F).symm (Φ x) :=
    (HSHom.ofCLM E F).symm.continuous.comp hΦ
  have h' : AEStronglyMeasurable (outwardNormal (Ω : Set E)) (boundaryMeasure (Ω : Set E)) :=
    (hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable
  exact (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
    h.aestronglyMeasurable h'

omit [FiniteDimensional ℝ F] in
/-- `R ⊗ ν` is integrable on `∂Ω` if `R` is. -/
theorem HasCkBoundary.integrable_tensor_outwardNormal (hΩ : HasCkBoundary 1 (Ω : Set E))
    {R : E → F} (hR : Integrable R (boundaryMeasure (Ω : Set E))) :
    Integrable (fun x ↦ HSHom.tensor (outwardNormal (Ω : Set E) x) (R x))
      (boundaryMeasure (Ω : Set E)) := by
  have h : AEStronglyMeasurable (fun x ↦ (outwardNormal (Ω : Set E) x, R x))
      (boundaryMeasure (Ω : Set E)) :=
    (hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable.prodMk hR.aestronglyMeasurable
  have h' := (HSHom.continuous_tensor (E := E) (F := F)).comp_aestronglyMeasurable h
  refine hR.norm.mono' h' (.of_forall fun x ↦ ?_)
  rw [HSHom.norm_tensor]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_outwardNormal_le_one x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- `⟪c ⊗ v, A⟫ = ⟪c, A v⟫`. -/
theorem HSHom.inner_tensor_left (v : E) (c : F) (A : HSHom E F) :
    ⟪HSHom.tensor v c, A⟫ = ⟪c, HSHom.eval v A⟫ := by
  rw [real_inner_comm, HSHom.inner_tensor, real_inner_comm]

/-- **The Gauss–Green formula in `BV`**: on a bounded domain with `C¹` boundary, if `T` is the trace
of `u ∈ BV(Ω; F)`, then
`∫_Ω ⟪u, div Φ⟫ dx = ∫_{∂Ω} ⟪T, Φ ν⟫ dσ - ∫ ⟪Φ, dDu⟫` for every field `Φ` of class `C¹`. -/
theorem IsBVTrace.setIntegral_inner_fieldDiv_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} (hu : MemBV volume Ω u)
    {T : Lp F 1 (boundaryMeasure (Ω : Set E))} (hT : IsBVTrace volume Ω u T) {Φ : E → HSHom E F}
    (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ =
      ∫ x, ⟪T x, HSHom.eval (outwardNormal (Ω : Set E) x) (Φ x)⟫
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x, ⟪gradDensity volume Ω u x, Φ x⟫ ∂variationMeasure volume Ω u := by
  obtain ⟨g, h1, h2, h3⟩ := hu.exists_wkpSpace_approx
  have hdiv : Continuous (fieldDiv Φ) :=
    (contraction E F).continuous.comp (hΦ.continuous_fderiv one_ne_zero)
  obtain ⟨M, -, -, hM, -⟩ := exists_bound_of_continuous hb hdiv
  obtain ⟨M', hM'0, hM', -, hM'σ⟩ := exists_bound_of_continuous hb hΦ.continuous
  have hνm := hΩ.aestronglyMeasurable_eval_outwardNormal hΦ.continuous
  have hνM : ∀ᵐ x ∂boundaryMeasure (Ω : Set E),
      ‖HSHom.eval (outwardNormal (Ω : Set E) x) (Φ x)‖ ≤ M' := hM'σ.mono fun x hx ↦ by
    refine (HSHom.norm_eval_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_outwardNormal_le_one x)).trans hx
  have t1 := tendsto_integral_inner_of_tendsto_eLpNorm (ν := volume.restrict (Ω : Set E))
    (fun n ↦ memLp_one_iff_integrable.1 (g n).memWkp.memLp) hu.integrableOn h1
    hdiv.aestronglyMeasurable hM
  have t2 := tendsto_integral_inner_of_tendsto_eLpNorm (ν := boundaryMeasure (Ω : Set E))
    (fun n ↦ L1.integrable_coeFn (trace volume Ω 1 F (g n))) (L1.integrable_coeFn T)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hT g h1 h3)) hνm hνM
  have t3 := tendsto_integral_inner_gradDensity_of_tendsto_variation
    (fun n ↦ (g n).memWkp.memBV) hu h1 h2 hΦ.continuous hM'
  refine tendsto_nhds_unique t1 ((t2.sub t3).congr fun n ↦ ?_)
  rw [hΩ.setIntegral_inner_fieldDiv_eq hb (g n) hΦ, integral_inner_gradDensity_eq_of_hasWeakFDeriv
    (g n).memWkp.memBV ((g n).memWkp.hasWeakFDeriv_weakFDeriv le_rfl)]

/-- **The Gauss–Green formula determines the trace**: if `S ∈ L¹(∂Ω; F)` satisfies the formula for
all test fields on `E`, then `S` is a.e. the trace of `u`. -/
theorem IsBVTrace.ae_eq_of_forall_setIntegral_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} (hu : MemBV volume Ω u)
    {T : Lp F 1 (boundaryMeasure (Ω : Set E))} (hT : IsBVTrace volume Ω u T) {S : E → F}
    (hS : Integrable S (boundaryMeasure (Ω : Set E)))
    (h : ∀ Φ : 𝓓((⊤ : Opens E), HSHom E F), ∫ x in Ω, ⟪u x, fieldDiv Φ x⟫ =
      ∫ x, ⟪S x, HSHom.eval (outwardNormal (Ω : Set E) x) (Φ x)⟫
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x, ⟪gradDensity volume Ω u x, Φ x⟫ ∂variationMeasure volume Ω u) :
    S =ᵐ[boundaryMeasure (Ω : Set E)] T := by
  have := (hΩ.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  have hT' : Integrable T (boundaryMeasure (Ω : Set E)) := L1.integrable_coeFn T
  have h1 := ae_eq_of_forall_integral_inner_testFunction (Ω := (⊤ : Opens E))
    (hΩ.integrable_tensor_outwardNormal hS).integrableOn
    (hΩ.integrable_tensor_outwardNormal hT').integrableOn fun Φ ↦ by
      simp only [Opens.coe_top, Measure.restrict_univ, HSHom.inner_tensor_left]
      have h2 := hT.setIntegral_inner_fieldDiv_eq hΩ hb hu (Φ.contDiff.of_le (by simp))
      rw [h Φ] at h2
      linarith
  rw [Opens.coe_top, Measure.restrict_univ] at h1
  filter_upwards [h1, ae_mem_frontier_boundaryMeasure] with x hx hxf
  have h3 := congrArg (HSHom.eval (outwardNormal (Ω : Set E) x)) hx
  simpa only [HSHom.eval_tensor, real_inner_self_eq_norm_sq, hΩ.norm_outwardNormal le_rfl hxf,
    one_pow, one_smul] using h3

end PDEResLib
