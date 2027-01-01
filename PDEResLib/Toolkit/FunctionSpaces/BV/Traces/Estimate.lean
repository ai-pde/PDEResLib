import PDEResLib.Toolkit.FunctionSpaces.BV.Coarea.Formula
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Convergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts

/-!
# The trace inequality near the boundary

The trace of `w ∈ W^{1,1}(Ω; F)` only depends on `w` near `∂Ω`. On a bounded Lipschitz domain there
is `C` such that for every compact `K ⊆ Ω` there is `M` with
`‖trace w‖_{L¹(∂Ω)} ≤ M ‖w‖_{L¹(Ω)} + C |Dw|(Ω \ K)`. Hence the traces of functions `wᵢ` tend to `0`
in `L¹(∂Ω)` if `wᵢ → 0` in `L¹(Ω)` and the gradients do not concentrate at `∂Ω`. This is the
estimate behind the trace of a function of bounded variation, whose smooth approximations do not
converge in `W^{1,1}(Ω)`.

## Main definitions

* `PDEResLib.BoundaryTight μ Ω l w`: the variations `|Dwᵢ|` do not concentrate at `∂Ω` along the
  filter `l`.

## Main results

* `PDEResLib.exists_enorm_trace_le_of_isCompact`: the trace inequality near the boundary.
* `PDEResLib.tendsto_trace_zero_of_boundaryTight`: convergence of traces to `0`.
* `PDEResLib.boundaryTight_of_tendsto_variation`: strictly convergent sequences do not concentrate
  at the boundary.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Bornology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {ι : Type*} {l : Filter ι}

/-- For a measurable weight `|k| ≤ 1`, the map `f ↦ ∫ k ‖f‖` is continuous on `L¹`. -/
theorem continuous_integral_mul_norm {X G : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup G] {k : X → ℝ} (hk : AEStronglyMeasurable k ν) (hk1 : ∀ x, |k x| ≤ 1) :
    Continuous fun f : Lp G 1 ν ↦ ∫ x, k x * ‖f x‖ ∂ν := by
  have hi (f : Lp G 1 ν) : Integrable (fun x ↦ k x * ‖f x‖) ν :=
    (L1.integrable_coeFn f).norm.bdd_mul hk (.of_forall hk1)
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, L1.norm_eq_integral_norm,
    ← integral_sub (hi f) (hi g)]
  refine norm_integral_le_of_norm_le (L1.integrable_coeFn (f - g)).norm ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hk1 x)).trans (abs_norm_sub_norm_le _ _)

variable [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- A function with `‖f‖ ≤ g` has `‖f‖_{L¹} ≤ ∫ g`. -/
private theorem eLpNorm_one_le_ofReal_integral {f : E → F} {g : E → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ) (hfg : ∀ x, ‖f x‖ ≤ g x) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf,
    ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun x ↦ (norm_nonneg _).trans (hfg x))]
  exact lintegral_mono fun x ↦ ofReal_norm (f x) ▸ ENNReal.ofReal_le_ofReal (hfg x)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- `‖(1 - χ) φ‖_{L¹} + ‖D((1 - χ) φ)‖_{L¹} ≤ (1 + M) ∫ ‖φ‖ + ∫ (1 - χ) ‖Dφ‖` for `0 ≤ χ ≤ 1` with
`‖Dχ‖ ≤ M` and `φ` of class `C¹` with compact support. -/
private theorem eLpNorm_cutoff_smul_add_eLpNorm_fderiv_le [NormedSpace ℝ F]
    [IsFiniteMeasureOnCompacts μ] {χ : E → ℝ} (hχ1 : ContDiff ℝ 1 χ)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M) {φ : E → F}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    eLpNorm (fun x ↦ (1 - χ x) • φ x) 1 μ + eLpNorm (fderiv ℝ fun x ↦ (1 - χ x) • φ x) 1 μ ≤
      ENNReal.ofReal ((1 + M) * ∫ x, ‖φ x‖ ∂μ + ∫ x, (1 - χ x) * ‖fderiv ℝ φ x‖ ∂μ) := by
  have hk0 (x : E) : 0 ≤ 1 - χ x := sub_nonneg.2 (hχ x).2
  have hk1 (x : E) : ‖1 - χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hk0 x)]
    linarith [(hχ x).1]
  have hψ : ContDiff ℝ 1 fun x ↦ (1 - χ x) • φ x := (contDiff_const.sub hχ1).smul hφ
  have hDψ (x : E) : ‖fderiv ℝ (fun x ↦ (1 - χ x) • φ x) x‖ ≤
      M * ‖φ x‖ + (1 - χ x) * ‖fderiv ℝ φ x‖ := by
    rw [fderiv_fun_smul ((contDiff_const.sub hχ1).differentiable one_ne_zero x)
      (hφ.differentiable one_ne_zero x), fderiv_const_sub, add_comm (M * _)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hk0 x)]
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hiφ : Integrable (fun x ↦ ‖φ x‖) μ :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).norm
  have hik : Integrable (fun x ↦ (1 - χ x) * ‖fderiv ℝ φ x‖) μ :=
    ((hφ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (hφc.fderiv ℝ)).norm.bdd_mul (continuous_const.sub hχ1.continuous).aestronglyMeasurable
        (.of_forall hk1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0 : 0 ≤ ∫ x, ‖φ x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have h0' : 0 ≤ ∫ x, (1 - χ x) * ‖fderiv ℝ φ x‖ ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hk0 x) (norm_nonneg _)
  rw [add_mul, one_mul, add_assoc, ENNReal.ofReal_add h0 (by positivity), ← integral_const_mul,
    ← integral_add (hiφ.const_mul M) hik]
  exact add_le_add (eLpNorm_one_le_ofReal_integral hψ.continuous.aestronglyMeasurable hiφ fun x ↦
    (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (hk1 x)))
    (eLpNorm_one_le_ofReal_integral (hψ.continuous_fderiv one_ne_zero).aestronglyMeasurable
      ((hiφ.const_mul M).add hik) hDψ)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The trace inequality with a cut-off function: `C` does not depend on the test function `χ`. -/
theorem exists_norm_trace_le_cutoff [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ χ : 𝓓(Ω, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) → ∀ M : ℝ, (∀ x, ‖fderiv ℝ χ x‖ ≤ M) →
      ∀ w : WkpSpace μ Ω 1 1 F, ‖trace μ Ω 1 F w‖ ≤
        C * ((1 + M) * ∫ x in Ω, ‖w x‖ ∂μ +
          ∫ x in Ω, (1 - χ x) * ‖weakFDeriv μ Ω w x‖ ∂μ) := by
  obtain ⟨C, hC⟩ := hΩ.exists_eLpNorm_boundaryMeasure_le (F := F) hb μ le_rfl ENNReal.one_ne_top
  refine ⟨C, fun χ hχ M hM w ↦ ?_⟩
  have hk0 (x : E) : 0 ≤ 1 - χ x := sub_nonneg.2 (hχ x).2
  have hk1 (x : E) : |1 - χ x| ≤ 1 := by
    rw [abs_of_nonneg (hk0 x)]
    linarith [(hχ x).1]
  have hkc : Continuous fun x ↦ 1 - χ x := continuous_const.sub χ.continuous
  -- both sides are continuous in `w`
  have hc1 : Continuous fun w : WkpSpace μ Ω 1 1 F ↦ ∫ x in Ω, ‖w x‖ ∂μ :=
    (continuous_norm.comp (WkpSpace.toLpCLM ℝ μ Ω 1 1 F).continuous).congr fun w ↦
      L1.norm_eq_integral_norm _
  have hc2 : Continuous fun w : WkpSpace μ Ω 1 1 F ↦
      ∫ x in Ω, (1 - χ x) * ‖weakFDeriv μ Ω w x‖ ∂μ :=
    ((continuous_integral_mul_norm hkc.aestronglyMeasurable hk1).comp
      (WkpSpace.fderivLpCLM μ Ω 1 F le_rfl).continuous).congr fun w ↦
        integral_congr_ae ((WkpSpace.coeFn_fderivLpCLM le_rfl w).mono fun x hx ↦ by simp only [hx])
  refine (isClosed_le (continuous_norm.comp (trace μ Ω 1 F).continuous)
    (continuous_const.mul ((continuous_const.mul hc1).add hc2))).closure_subset_iff.2 ?_
    (WkpSpace.dense_setOf_testFunction_of_segmentCondition (μ := μ) (F := F) (k := 1)
      (p := 1) ENNReal.one_ne_top hΩ.hasSegmentCondition w)
  rintro w ⟨φ, hφ⟩
  change ‖trace μ Ω 1 F w‖ ≤ C * ((1 + M) * ∫ x in Ω, ‖w x‖ ∂μ +
    ∫ x in Ω, (1 - χ x) * ‖weakFDeriv μ Ω w x‖ ∂μ)
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff.of_le (by simp)
  have hD : weakFDeriv μ Ω w =ᵐ[μ.restrict Ω] fderiv ℝ φ :=
    (weakFDeriv_congr_ae hφ).trans (weakFDeriv_ae_eq_fderiv hφ1.contDiffOn)
  let ψ : E → F := fun x ↦ (1 - χ x) • φ x
  have hψ : ContDiff ℝ 1 ψ := (contDiff_const.sub hχ1).smul hφ1
  have hψT : trace μ Ω 1 F w =ᵐ[boundaryMeasure (Ω : Set E)] ψ := by
    filter_upwards [isTrace_trace (μ := μ) (F := F) hΩ hb ENNReal.one_ne_top φ w hφ,
      ae_mem_frontier_boundaryMeasure] with x hx hxf
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      (disjoint_left.1 (disjoint_frontier_iff_isOpen.2 Ω.isOpen).symm (χ.tsupport_subset h)) hxf
    simp [hx, ψ, h0]
  have e1 : (fun x ↦ ‖w x‖) =ᵐ[μ.restrict Ω] fun x ↦ ‖φ x‖ := hφ.fun_comp _
  have e2 : (fun x ↦ (1 - χ x) * ‖weakFDeriv μ Ω w x‖) =ᵐ[μ.restrict Ω]
      fun x ↦ (1 - χ x) * ‖fderiv ℝ φ x‖ := hD.mono fun x hx ↦ by simp only [hx]
  rw [integral_congr_ae e1, integral_congr_ae e2, ← ENNReal.ofReal_le_ofReal_iff (by
      have := (norm_nonneg _).trans (hM 0)
      have := integral_nonneg (μ := μ.restrict Ω) fun x ↦ mul_nonneg (hk0 x)
        (norm_nonneg (fderiv ℝ φ x))
      positivity),
    ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hψT, ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  exact (hC ψ hψ).trans (mul_le_mul_right (eLpNorm_cutoff_smul_add_eLpNorm_fderiv_le hχ1 hχ hM
    hφ1 φ.hasCompactSupport) _)

/-- **The trace inequality near the boundary**: on a bounded Lipschitz domain there is `C` such
that for every compact `K ⊆ Ω` there is `M` with
`‖trace w‖_{L¹(∂Ω)} ≤ M ‖w‖_{L¹(Ω)} + C |Dw|(Ω \ K)` for `w ∈ W^{1,1}(Ω; F)`. -/
theorem exists_enorm_trace_le_of_isCompact (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ M : ℝ≥0, ∀ w : WkpSpace μ Ω 1 1 F,
      ‖trace μ Ω 1 F w‖ₑ ≤
        M * eLpNorm w 1 (μ.restrict Ω) + C * variationMeasure μ Ω w Kᶜ := by
  obtain ⟨C, hC⟩ := exists_norm_trace_le_cutoff (F := F) hΩ hb μ
  refine ⟨C, fun K hKΩ hK ↦ ?_⟩
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK Ω.isOpen hKΩ
  obtain ⟨M, hM⟩ := (h2.fderiv ℝ).exists_bound_of_continuous (h1.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨C * (1 + M.toNNReal), fun w ↦ ?_⟩
  have h := hC ⟨χ, h1, h2, h3⟩ h5 M hM w
  have hw := w.memWkp.hasWeakFDeriv_weakFDeriv le_rfl
  have hwL : Integrable w (μ.restrict Ω) := memLp_one_iff_integrable.1 w.memWkp.memLp
  have hDi : IntegrableOn (weakFDeriv μ Ω w) Ω μ :=
    (L1.integrable_coeFn (WkpSpace.fderivLpCLM μ Ω 1 F le_rfl w)).congr
      (WkpSpace.coeFn_fderivLpCLM le_rfl w)
  have hv : ENNReal.ofReal (∫ x in Ω, (1 - χ x) * ‖weakFDeriv μ Ω w x‖ ∂μ) ≤
      variationMeasure μ Ω w Kᶜ := by
    rw [hw.variationMeasure_eq hDi, withDensity_apply _ hK.measurableSet.compl,
      ← lintegral_indicator hK.measurableSet.compl]
    refine (ofReal_integral_le_lintegral_ofReal _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [h4 hx]
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _)
        (by linarith [(h5 x).1])).trans ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simpa only [HSHom.eval_ofCLM] using
        HSHom.norm_eval_le v (HSHom.ofCLM E F (weakFDeriv μ Ω w x))
  have hwn : ENNReal.ofReal (∫ x in Ω, ‖w x‖ ∂μ) = eLpNorm w 1 (μ.restrict Ω) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hwL,
      eLpNorm_one_eq_lintegral_eNorm hwL.aestronglyMeasurable]
  have h0 : 0 ≤ ∫ x in Ω, ‖w x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine (mul_le_mul_right ENNReal.ofReal_add_le _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), hwn, ENNReal.ofReal_add zero_le_one hM0,
    ENNReal.ofReal_one, mul_add, ← mul_assoc]
  push_cast
  gcongr
  · exact le_rfl
  · exact hv

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
variable (μ Ω l) in
/-- The variations of the functions `wᵢ` **do not concentrate at `∂Ω`** along the filter `l`: for
every `ε > 0` there is a compact `K ⊆ Ω` with `|Dwᵢ|(Ω \ K) ≤ ε` eventually. -/
def BoundaryTight (w : ι → E → F) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K ⊆ (Ω : Set E), IsCompact K ∧
    ∀ᶠ i in l, variationMeasure μ Ω (w i) Kᶜ ≤ ε

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- The sum of two families which do not concentrate at `∂Ω` does not concentrate at `∂Ω`. -/
theorem BoundaryTight.add {w z : ι → E → F} (hw : BoundaryTight μ Ω l w)
    (hz : BoundaryTight μ Ω l z) (hw' : ∀ i, MemBV μ Ω (w i)) (hz' : ∀ i, MemBV μ Ω (z i)) :
    BoundaryTight μ Ω l fun i ↦ w i + z i := fun ε hε ↦ by
  obtain ⟨K, hK, hKc, h1⟩ := hw (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K', hK', hKc', h2⟩ := hz (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ∪ K', union_subset hK hK', hKc.union hKc', ?_⟩
  filter_upwards [h1, h2] with i hi1 hi2
  refine (variationMeasure_add_le (hw' i) (hz' i) _).trans ?_
  rw [add_apply, ← ENNReal.add_halves ε]
  exact add_le_add ((measure_mono (compl_subset_compl.2 subset_union_left)).trans hi1)
    ((measure_mono (compl_subset_compl.2 subset_union_right)).trans hi2)

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- A multiple of a family which does not concentrate at `∂Ω` does not concentrate at `∂Ω`. -/
theorem BoundaryTight.const_smul {w : ι → E → F} (hw : BoundaryTight μ Ω l w)
    (hw' : ∀ i, MemBV μ Ω (w i)) (c : ℝ) : BoundaryTight μ Ω l fun i ↦ c • w i := fun ε hε ↦ by
  obtain ⟨K, hK, hKc, h1⟩ := hw (ε / ‖c‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top)
  refine ⟨K, hK, hKc, h1.mono fun i hi ↦ ?_⟩
  rw [variationMeasure_const_smul (hw' i), smul_apply, smul_eq_mul]
  exact (mul_le_mul_right hi _).trans ENNReal.mul_div_le

/-- **Convergence of traces**: if `wᵢ → 0` in `L¹(Ω)` and the variations `|Dwᵢ|` do not concentrate
at `∂Ω`, then `trace wᵢ → 0` in `L¹(∂Ω)`. -/
theorem tendsto_trace_zero_of_boundaryTight (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {w : ι → WkpSpace μ Ω 1 1 F}
    (hw : Tendsto (fun i ↦ eLpNorm (w i) 1 (μ.restrict Ω)) l (𝓝 0))
    (ht : BoundaryTight μ Ω l fun i ↦ (w i : E → F)) :
    Tendsto (fun i ↦ trace μ Ω 1 F (w i)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_enorm_trace_le_of_isCompact (F := F) hΩ hb μ
  rw [tendsto_zero_iff_eNorm_tendsto_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, hKc, h1⟩ := ht (ε / 2 / C) (ENNReal.div_pos hε2.ne' ENNReal.coe_ne_top)
  obtain ⟨M, hM⟩ := hC K hK hKc
  have h2 : Tendsto (fun i ↦ (M : ℝ≥0∞) * eLpNorm (w i) 1 (μ.restrict Ω)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hw (.inr (ENNReal.coe_ne_top (r := M)))
  filter_upwards [h1, ENNReal.tendsto_nhds_zero.1 h2 _ hε2] with i hi1 hi2
  refine (hM (w i)).trans ?_
  rw [← ENNReal.add_halves ε]
  exact add_le_add hi2 ((mul_le_mul_right hi1 _).trans ENNReal.mul_div_le)

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- A single function of bounded variation does not concentrate at `∂Ω`: for every `ε ≠ 0` there
are an open `V` and a compact `K` with `V ⊆ K ⊆ Ω` and `|Du|(Ω \ V) ≤ ε`. -/
theorem MemBV.exists_isOpen_variationMeasure_compl_le {u : E → F} (hu : MemBV μ Ω u) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ (V : Opens E) (K : Set E), (V : Set E) ⊆ K ∧ K ⊆ Ω ∧ IsCompact K ∧
      variationMeasure μ Ω u (V : Set E)ᶜ ≤ ε := by
  have := hu.isFiniteMeasure_variationMeasure
  obtain ⟨K₀, hK₀, hK₀c, h⟩ := Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top (variationMeasure μ Ω u) _) hε
  obtain ⟨K, hK, h1, h2⟩ := exists_compact_between hK₀c Ω.isOpen hK₀
  refine ⟨⟨interior K, isOpen_interior⟩, K, interior_subset, h2, hK, ?_⟩
  refine (measure_mono (compl_subset_compl.2 h1)).trans ?_
  have h3 : K₀ᶜ ⊆ (Ω \ K₀ : Set E) ∪ (Ω : Set E)ᶜ := fun x hx ↦ by
    by_cases hxΩ : x ∈ (Ω : Set E)
    · exact .inl ⟨hxΩ, hx⟩
    · exact .inr hxΩ
  refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
  rw [variationMeasure_compl, add_zero]
  exact h.le

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- `BoundaryTight` only depends on the functions up to null sets. -/
theorem BoundaryTight.congr_ae {w z : ι → E → F} (hw : BoundaryTight μ Ω l w)
    (h : ∀ i, w i =ᵐ[μ.restrict Ω] z i) : BoundaryTight μ Ω l z := fun ε hε ↦ by
  obtain ⟨K, hK, hKc, h1⟩ := hw ε hε
  refine ⟨K, hK, hKc, h1.mono fun i hi ↦ ?_⟩
  rwa [← variationMeasure_congr_ae (h i)]

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- `BoundaryTight` is preserved by reparametrisation. -/
theorem BoundaryTight.comp {κ : Type*} {l' : Filter κ} {w : ι → E → F}
    (hw : BoundaryTight μ Ω l w) {f : κ → ι} (hf : Tendsto f l' l) :
    BoundaryTight μ Ω l' fun k ↦ w (f k) := fun ε hε ↦ by
  obtain ⟨K, hK, hKc, h1⟩ := hw ε hε
  exact ⟨K, hK, hKc, hf.eventually h1⟩

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- **Upper semicontinuity on closed sets under strict convergence**: if `wᵢ → u` in `L¹(Ω)` and
`|Dwᵢ|(Ω) → |Du|(Ω) < ∞`, and `|Du|(Ω \ V) < a` for an open `V ⊆ Ω`, then `|Dwᵢ|(Ω \ V) < a`
eventually. -/
theorem eventually_variationMeasure_compl_lt {w : ι → E → F} {u : E → F}
    (hw : ∀ i, MemBV μ Ω (w i)) (hu : MemBV μ Ω u)
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0))
    (hv : Tendsto (fun i ↦ variation μ Ω (w i)) l (𝓝 (variation μ Ω u))) {V : Opens E}
    (hVΩ : V ≤ Ω) {a : ℝ≥0∞} (ha : variationMeasure μ Ω u (V : Set E)ᶜ < a) :
    ∀ᶠ i in l, variationMeasure μ Ω (w i) (V : Set E)ᶜ < a := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hsplit {z : E → F} (hz : MemBV μ Ω z) :
      variation μ V z + variationMeasure μ Ω z (V : Set E)ᶜ = variation μ Ω z := by
    rw [← variationMeasure_apply_opens hz.locallyIntegrableOn V hVΩ,
      measure_add_measure_compl V.isOpen.measurableSet,
      variationMeasure_univ hz.locallyIntegrableOn]
  have hlsc : variation μ V u ≤ liminf (fun i ↦ variation μ V (w i)) l :=
    variation_le_liminf (fun i ↦ ((hw i).locallyIntegrableOn).mono_set hVΩ)
      (hu.locallyIntegrableOn.mono_set hVΩ) fun K' hK' _ ↦
        tendsto_eLpNorm_restrict_of_subset h (hK'.trans hVΩ)
  have hVfin : variation μ V u ≠ ∞ := ((variation_mono hVΩ).trans_lt hu.2).ne
  rcases eq_or_ne (variation μ V u) 0 with h0 | h0
  · have h1 : variation μ Ω u < a := by rwa [← hsplit hu, h0, zero_add]
    filter_upwards [hv.eventually_lt_const h1] with i hi
    exact (le_add_self.trans_eq (hsplit (hw i))).trans_lt hi
  · have h1 : variation μ Ω u < variation μ V u + a := by
      rw [← hsplit hu]
      exact ENNReal.add_lt_add_left hVfin ha
    obtain ⟨b, hb1, hb2⟩ : ∃ b < variation μ V u, variation μ Ω u < b + a := by
      have hc : Tendsto (fun b : ℝ≥0∞ ↦ b + a) (𝓝[<] variation μ V u)
          (𝓝 (variation μ V u + a)) :=
        ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      have : (𝓝[<] variation μ V u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      obtain ⟨b, hb, hb'⟩ := ((hc.eventually_const_lt h1).and self_mem_nhdsWithin).exists
      exact ⟨b, hb', hb⟩
    filter_upwards [hv.eventually_lt_const hb2,
      eventually_lt_of_lt_liminf (hb1.trans_le hlsc)] with i hi1 hi2
    by_contra hcon
    refine absurd (hsplit (hw i)).symm (ne_of_lt (hi1.trans_le ?_))
    exact add_le_add hi2.le (not_lt.1 hcon)

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- **Strictly convergent families do not concentrate at the boundary**: if `wᵢ → u` in `L¹(Ω)` and
`|Dwᵢ|(Ω) → |Du|(Ω) < ∞`, then `|Dwᵢ|(Ω \ K)` is small uniformly for large compact `K ⊆ Ω`. -/
theorem boundaryTight_of_tendsto_variation {w : ι → E → F} {u : E → F}
    (hw : ∀ i, MemBV μ Ω (w i)) (hu : MemBV μ Ω u)
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0))
    (hv : Tendsto (fun i ↦ variation μ Ω (w i)) l (𝓝 (variation μ Ω u))) :
    BoundaryTight μ Ω l w := fun ε hε ↦ by
  obtain ⟨δ, hδ0, hδ⟩ := exists_between hε
  obtain ⟨V, K, hVK, hKΩ, hK, hV⟩ := hu.exists_isOpen_variationMeasure_compl_le hδ0.ne'
  refine ⟨K, hKΩ, hK, ?_⟩
  filter_upwards [eventually_variationMeasure_compl_lt hw hu h hv (hVK.trans hKΩ)
    (hV.trans_lt hδ)] with i hi
  exact (measure_mono (compl_subset_compl.2 hVK)).trans hi.le

end PDEResLib
