import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.ChartInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.SegmentCondition

/-!
# The trace operator on bounded Lipschitz domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `1 ≤ p < ∞`, and `Ω ⊆ E` a bounded open set with Lipschitz boundary. The boundary
measure is `σ = boundaryMeasure Ω` (`Domains/Boundary/Measure.lean`). This file proves the
**trace theorem** (Evans §5.5, Theorem 1, here on Lipschitz instead of `C¹` domains, for every
dimension and Banach-valued functions): there is a unique bounded linear operator
`W^{1,p}(Ω; F) → Lᵖ(∂Ω, σ; F)` restricting test functions to `∂Ω`, and it restricts every function
continuous on `closure Ω`.

## Main definitions

* `PDEResLib.IsTrace μ Ω p T`: the continuous linear map `T : W^{1,p}(Ω; F) → Lᵖ(σ; F)` maps the
  restriction to `Ω` of every test function `φ` on `E` to the restriction of `φ` to `∂Ω`.
* `PDEResLib.trace μ Ω p F`: the trace operator, a choice of a continuous linear map with
  `IsTrace` (the junk value `0` if there is none).

## Main results

* `HasLipschitzBoundary.exists_lintegral_boundaryMeasure_le`,
  `HasLipschitzBoundary.exists_eLpNorm_boundaryMeasure_le`: the **trace inequality** for `C¹`
  functions on `E`, `‖u‖_{Lᵖ(σ)} ≤ C (‖u‖_{Lᵖ(Ω)} + ‖Du‖_{Lᵖ(Ω)})` (no compact support), and its
  atlas form `LipschitzAtlas.exists_lintegral_boundaryMeasure_le`;
  `HasLipschitzBoundary.exists_eLpNorm_boundaryMeasure_le_enorm`: the bundled form
  `‖φ‖_{Lᵖ(σ)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for restrictions `u` of test functions `φ`.
* `HasLipschitzBoundary.exists_isTrace`, `PDEResLib.isTrace_trace`: on a bounded Lipschitz domain
  a trace operator exists, and `trace` is one (`trace_ae_eq_of_ae_eq_testFunction`).
* `IsTrace.ext`, `IsTrace.eq_trace`: uniqueness (density under the segment condition).
* `IsTrace.ae_eq_of_continuousOn`, `trace_ae_eq_of_continuousOn`: the **restriction property**: if
  `u = v` a.e. in `Ω` with `v` continuous on `closure Ω`, then the trace of `u` is `v` σ-a.e.;
  `isTrace_iff_forall_continuousOn`: this characterises traces.
* `IsTrace.apply_eq_zero_of_mem_WkpZero`, `trace_apply_eq_zero_of_mem_WkpZero`: traces vanish on
  `W₀^{1,p}(Ω; F)` (no hypothesis on `Ω`).
* `inner_trace_trace`, `norm_trace_apply_sq`, `enorm_trace_apply_eq`: for continuous
  representatives, the `L²(σ)` inner product and the `Lᵖ(σ)` norm of traces are the boundary
  integrals.
* `HasLipschitzBoundary.norm_toLp_boundaryMeasure_sq`, `inner_toLp_boundaryMeasure`: the same
  formulas for restrictions of continuous functions to `∂Ω` as elements of `Lᵖ(σ)`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D2 and wave T1a. As for
  `fderiv`, `trace` is a total definition without proof arguments; its properties hold under
  hypotheses on `Ω`. Statements about "any `T` with `IsTrace`" are stated for `IsTrace`, a weaker
  hypothesis than the restriction property for all continuous functions (they are equivalent on
  bounded Lipschitz domains, `isTrace_iff_forall_continuousOn`).
* The trace inequality covers `∂Ω` by the half-size cylinders of a Lipschitz atlas and applies the
  chart inequality of `Traces/ChartInequality.lean` in each; it needs no partition of unity, no
  normal and no compact support. The operator is the extension by continuity
  (`LinearMap.extendOfNorm`) from the dense subspace of restrictions of test functions
  (`Calculus/Approximation/SegmentCondition.lean`). The restriction property uses approximants which
  also converge uniformly on `closure Ω`.
* The bundled Sobolev norm needs an inner product on `E` (`Basic/Space.lean`); the trace inequality
  for `C¹` functions holds on every finite-dimensional normed `E`.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology TopologicalSpace
  Distributions
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The trace inequality for `C¹` functions -/

section Inequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Set E}

/-- **Trace inequality on an atlas**: for a Lipschitz atlas of `Ω`, an additive Haar measure `μ` and
`1 ≤ p`, there is `C` with `∫_{∂Ω} ‖u‖ᵖ dσ ≤ C ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ) dμ` for every `C¹` function `u`
on `E`. The constant is the sum over the charts of the constants of the chart inequality. -/
theorem LipschitzAtlas.exists_lintegral_boundaryMeasure_le (A : LipschitzAtlas Ω)
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u →
      ∫⁻ x, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω ≤
        C * ∫⁻ x in Ω, (‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p) ∂μ := by
  haveI := A.fintype
  have hr : A.r / 2 ≤ A.r := by linarith [A.r_pos]
  have hh : A.h / 2 ≤ A.h := by linarith [A.h_pos]
  have key : ∀ i, ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u →
      ∫⁻ x in (A.chart i).cylinder (A.r / 2) (A.h / 2), ‖u x‖ₑ ^ p ∂boundaryMeasure Ω ≤
        C * ∫⁻ x in Ω ∩ (A.chart i).cylinder (A.r / 2) (A.h / 2),
          (‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p) ∂μ := fun i =>
    (A.lipschitzChart i).exists_lintegral_boundaryMeasure_le μ hp
      (by change A.r / 2 ≤ (A.chart i).r; rw [A.chart_r]; exact hr)
      (half_pos A.h_pos) (by change A.h / 2 ≤ (A.chart i).h; rw [A.chart_h]; exact hh)
  choose C hC using key
  refine ⟨∑ i, C i, fun u hu => ?_⟩
  set G : E → ℝ≥0∞ := fun x => ‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p
  set U := ⋃ i, (A.chart i).cylinder (A.r / 2) (A.h / 2)
  have hU : (boundaryMeasure Ω).restrict U = boundaryMeasure Ω :=
    restrict_eq_self_of_ae_mem (ae_mem_frontier_boundaryMeasure.mono fun x hx =>
      A.frontier_subset hx)
  calc ∫⁻ x, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω = ∫⁻ x in U, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω := by
        rw [hU]
    _ ≤ ∑ i, ∫⁻ x in (A.chart i).cylinder (A.r / 2) (A.h / 2), ‖u x‖ₑ ^ p ∂boundaryMeasure Ω :=
        (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
    _ ≤ ∑ i, C i * ∫⁻ x in Ω ∩ (A.chart i).cylinder (A.r / 2) (A.h / 2), G x ∂μ :=
        Finset.sum_le_sum fun i _ => hC i u hu
    _ ≤ ∑ i, C i * ∫⁻ x in Ω, G x ∂μ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (lintegral_mono_set inter_subset_left) _
    _ = _ := by rw [← Finset.sum_mul]; push_cast; rfl

/-- **Trace inequality** for `C¹` functions on a bounded Lipschitz domain, integral form: for an
additive Haar measure `μ` and `1 ≤ p` there is `C` with
`∫_{∂Ω} ‖u‖ᵖ dσ ≤ C ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ) dμ` for every `C¹` function `u` on `E` (no compact support
is needed). -/
theorem HasLipschitzBoundary.exists_lintegral_boundaryMeasure_le (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u →
      ∫⁻ x, ‖u x‖ₑ ^ p ∂boundaryMeasure Ω ≤
        C * ∫⁻ x in Ω, (‖u x‖ₑ ^ p + ‖fderiv ℝ u x‖ₑ ^ p) ∂μ :=
  (h.nonempty_atlas hb).some.exists_lintegral_boundaryMeasure_le μ hp

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- From the integral form to the norm form of an inequality `∫ ‖u‖ᵖ dσ ≤ C ∫_Ω (‖u‖ᵖ + ‖Du‖ᵖ)`,
with the constant `C^{1/p}`. -/
private theorem eLpNorm_le_of_lintegral_le {μ : Measure E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {C : ℝ≥0} {u : E → F} {D : E → E →L[ℝ] F}
    (h : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂boundaryMeasure Ω ≤
      C * ∫⁻ x in Ω, (‖u x‖ₑ ^ p.toReal + ‖D x‖ₑ ^ p.toReal) ∂μ)
    (hu : AEMeasurable (fun x => ‖u x‖ₑ ^ p.toReal) (μ.restrict Ω)) :
    eLpNormWithoutMeasurability u p (boundaryMeasure Ω) ≤
      ((C ^ (1 / p.toReal) : ℝ≥0) : ℝ≥0∞) * (eLpNormWithoutMeasurability u p (μ.restrict Ω) +
        eLpNormWithoutMeasurability D p (μ.restrict Ω)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq1
  have hr0 : 0 ≤ 1 / p.toReal := by positivity
  have hr1 : 1 / p.toReal ≤ 1 := by rw [div_le_one hq0]; exact hq1
  have hpow : ∀ a : ℝ≥0∞, (a ^ p.toReal) ^ (1 / p.toReal) = a := fun a => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hpow' : ∀ a : ℝ≥0∞, (a ^ (1 / p.toReal)) ^ p.toReal = a := fun a => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp',
    ENNReal.coe_rpow_of_nonneg _ hr0]
  calc (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂boundaryMeasure Ω) ^ (1 / p.toReal)
      ≤ ((C : ℝ≥0∞) * (eLpNormWithoutMeasurability u p (μ.restrict Ω) ^ p.toReal +
          eLpNormWithoutMeasurability D p (μ.restrict Ω) ^ p.toReal)) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (h.trans_eq ?_) hr0
        rw [lintegral_add_left' hu,
          eLpNormWithoutMeasurability_eq_lintegral hp0 hp',
          eLpNormWithoutMeasurability_eq_lintegral hp0 hp', hpow', hpow']
    _ = (C : ℝ≥0∞) ^ (1 / p.toReal) * (eLpNormWithoutMeasurability u p (μ.restrict Ω) ^ p.toReal +
          eLpNormWithoutMeasurability D p (μ.restrict Ω) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ hr0
    _ ≤ _ := by
        refine mul_le_mul_right ((ENNReal.rpow_add_le_add_rpow _ _ hr0 hr1).trans_eq ?_) _
        rw [hpow, hpow]

/-- **Trace inequality** for `C¹` functions on a bounded Lipschitz domain (Evans §5.5, Theorem 1,
for Lipschitz domains): for an additive Haar measure `μ` and `1 ≤ p < ∞` there is `C` with
`‖u‖_{Lᵖ(∂Ω, σ)} ≤ C (‖u‖_{Lᵖ(Ω)} + ‖Du‖_{Lᵖ(Ω)})` for every `C¹` function `u` on `E`. -/
theorem HasLipschitzBoundary.exists_eLpNorm_boundaryMeasure_le (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u →
      eLpNorm u p (boundaryMeasure Ω) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm (fderiv ℝ u) p (μ.restrict Ω)) := by
  have hq1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  obtain ⟨C, hC⟩ := h.exists_lintegral_boundaryMeasure_le (F := F) hb μ hq1
  refine ⟨C ^ (1 / p.toReal), fun u hu => ?_⟩
  have h := eLpNorm_le_of_lintegral_le hp hp' (hC u hu)
    (hu.continuous.enorm.measurable.pow_const _).aemeasurable
  simpa only [eLpNormWithoutMeasurability_eq hu.continuous.aestronglyMeasurable,
    eLpNormWithoutMeasurability_eq
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable] using h

end Inequality

/-! ### Restrictions of test functions -/

section TestRestrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ Ω p F) in
/-- The restriction to `Ω` of test functions on `E`, as a linear map into `W^{1,p}(Ω; F)`. -/
private def testRestrict : 𝓓((⊤ : Opens E), F) →ₗ[ℝ] WkpSpace μ Ω p 1 F :=
  (WkpSpace.restrict p 1 F (le_top : Ω ≤ ⊤)).toLinearMap ∘ₗ testFunctionToWkpSpace μ ⊤ p 1 F

private theorem coeFn_testRestrict (φ : 𝓓((⊤ : Opens E), F)) :
    (testRestrict μ Ω p F φ : E → F) =ᵐ[μ.restrict Ω] φ := by
  refine (WkpSpace.coeFn_restrict (le_top : Ω ≤ ⊤)
    (testFunctionToWkpSpace μ ⊤ p 1 F φ)).trans (ae_restrict_of_ae ?_)
  have h := coeFn_testFunctionToWkpSpace (μ := μ) (p := p) (k := 1) φ
  exact ((ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1 h).mono fun x hx => hx trivial

private theorem eq_testRestrict {φ : 𝓓((⊤ : Opens E), F)} {u : WkpSpace μ Ω p 1 F}
    (h : (u : E → F) =ᵐ[μ.restrict Ω] φ) : u = testRestrict μ Ω p F φ :=
  WkpSpace.ext (Lp.ext (h.trans (coeFn_testRestrict φ).symm))

/-- The weak differential of the restriction of a test function is its differential. -/
private theorem enorm_weakFDeriv_testRestrict (φ : 𝓓((⊤ : Opens E), F)) :
    ∀ᵐ x ∂μ.restrict Ω, ‖fderiv ℝ φ x‖ =
      ‖weakIteratedFDeriv μ Ω 1 (testRestrict μ Ω p F φ) x‖ := by
  filter_upwards [weakIteratedFDeriv_congr_ae (j := 1) (coeFn_testRestrict (p := p) φ),
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω)
      ((φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn : ContDiffOn ℝ (1 : ℕ) φ Ω)
      le_rfl] with x h1 h2
  rw [h1, h2, norm_iteratedFDeriv_one]

/-- The restrictions of test functions on `E` are dense in `W^{1,p}(Ω; F)` under the segment
condition. -/
private theorem denseRange_testRestrict (hΩ : HasSegmentCondition (Ω : Set E)) (hp : p ≠ ⊤) :
    DenseRange (testRestrict μ Ω p F) :=
  Dense.mono (s₁ := {u : WkpSpace μ Ω p 1 F | ∃ φ : 𝓓((⊤ : Opens E), F),
      (u : E → F) =ᵐ[μ.restrict Ω] φ}) (fun _ ⟨_, hφ⟩ => ⟨_, (eq_testRestrict hφ).symm⟩)
    (WkpSpace.dense_setOf_testFunction_of_segmentCondition hp hΩ)

/-- Approximants converging in `W^{1,p}(Ω; F)` in the sense of the weak differentials converge in
the norm of `W^{1,p}(Ω; F)`. -/
private theorem tendsto_testRestrict {φ : ℕ → 𝓓((⊤ : Opens E), F)} {u : WkpSpace μ Ω p 1 F}
    (h : ∀ j ≤ 1, Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
      weakIteratedFDeriv μ Ω j u x) p (μ.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => testRestrict μ Ω p F (φ n)) atTop (𝓝 u) := by
  refine WkpSpace.tendsto_iff_eLpNorm.2 fun j hj => (h j hj).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_testRestrict (p := p) (φ n)),
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω)
      (((φ n).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn : ContDiffOn ℝ (1 : ℕ) (φ n) Ω)
      hj] with x h1 h2
  rw [h1, h2]

end TestRestrict

/-! ### The trace operator -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Trace inequality**, bundled form: on a bounded Lipschitz domain, for `1 ≤ p < ∞`, there is
`C` with `‖φ‖_{Lᵖ(∂Ω, σ)} ≤ C ‖u‖_{W^{1,p}(Ω)}` whenever `u = φ` a.e. in `Ω`, `φ` a test function
on `E`. -/
theorem HasLipschitzBoundary.exists_eLpNorm_boundaryMeasure_le_enorm
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (μ : Measure E)
    [μ.IsAddHaarMeasure] (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (φ : 𝓓((⊤ : Opens E), F)) (u : WkpSpace μ Ω p 1 F),
      (u : E → F) =ᵐ[μ.restrict Ω] φ → eLpNorm φ p (boundaryMeasure (Ω : Set E)) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := hΩ.exists_eLpNorm_boundaryMeasure_le (F := F) (p := p) hb μ Fact.out hp
  refine ⟨2 * C, fun φ u hu => ?_⟩
  obtain rfl := eq_testRestrict hu
  set w := testRestrict μ Ω p F φ
  have h1 : eLpNorm φ p (μ.restrict Ω) ≤ ‖w‖ₑ := by
    rw [← eLpNorm_congr_ae (coeFn_testRestrict (p := p) φ), ← Lp.enorm_def,
      enorm_le_iff_norm_le]
    exact WkpSpace.norm_toLp_le w
  have h2 : eLpNorm (fderiv ℝ φ) p (μ.restrict Ω) ≤ ‖w‖ₑ := by
    have hm := w.memWkp.memLp_weakIteratedFDeriv (j := 1) le_rfl
    have hfin := hm.eLpNorm_ne_top
    rw [eLpNorm_congr_norm_ae ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      hm.aestronglyMeasurable (enorm_weakFDeriv_testRestrict (p := p) φ), ← ofReal_norm,
      ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (WkpSpace.toReal_eLpNorm_le_norm w le_rfl)
  calc eLpNorm φ p (boundaryMeasure (Ω : Set E))
      ≤ C * (eLpNorm φ p (μ.restrict Ω) + eLpNorm (fderiv ℝ φ) p (μ.restrict Ω)) :=
        hC φ (φ.contDiff.of_le (by exact_mod_cast le_top))
    _ ≤ C * (‖w‖ₑ + ‖w‖ₑ) := by gcongr
    _ = _ := by push_cast; ring

variable (μ Ω p) in
/-- `T : W^{1,p}(Ω; F) → Lᵖ(∂Ω, σ; F)` is a **trace operator**: it maps the restriction to `Ω` of
every test function `φ` on `E` to the restriction of `φ` to `∂Ω`. -/
def IsTrace (T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))) : Prop :=
  ∀ (φ : 𝓓((⊤ : Opens E), F)) (u : WkpSpace μ Ω p 1 F),
    (u : E → F) =ᵐ[μ.restrict Ω] φ → (T u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)] φ

open Classical in
variable (μ Ω p F) in
/-- The **trace operator** `W^{1,p}(Ω; F) → Lᵖ(∂Ω, σ; F)`: a continuous linear map with
`IsTrace`, chosen when one exists (`0` otherwise). On a bounded Lipschitz domain and for
`1 ≤ p < ∞` it exists (`isTrace_trace`) and is unique (`IsTrace.eq_trace`). -/
def trace : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E)) :=
  if h : ∃ T, IsTrace μ Ω p T then h.choose else 0

/-- If a trace operator exists, `trace` is one. -/
theorem isTrace_trace_of_exists (h : ∃ T, IsTrace μ Ω p (F := F) T) :
    IsTrace μ Ω p (trace μ Ω p F) := by
  rw [trace, dif_pos h]
  exact h.choose_spec

variable [μ.IsAddHaarMeasure]

/-- **Existence of the trace operator** on a bounded Lipschitz domain, `1 ≤ p < ∞`. -/
theorem HasLipschitzBoundary.exists_isTrace (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) : ∃ T, IsTrace μ Ω p (F := F) T := by
  have hmem : ∀ φ : 𝓓((⊤ : Opens E), F), MemLp φ p (boundaryMeasure (Ω : Set E)) := fun φ =>
    hΩ.memLp_boundaryMeasure hb φ.continuous.continuousOn p
  let f : 𝓓((⊤ : Opens E), F) →ₗ[ℝ] Lp F p (boundaryMeasure (Ω : Set E)) :=
    { toFun := fun φ => (hmem φ).toLp φ
      map_add' := fun φ ψ => (MemLp.toLp_congr _ ((hmem φ).add (hmem ψ))
        (ae_of_all _ fun _ => rfl)).trans (MemLp.toLp_add _ _)
      map_smul' := fun c φ => (MemLp.toLp_congr _ ((hmem φ).const_smul c)
        (ae_of_all _ fun _ => rfl)).trans (MemLp.toLp_const_smul _ _) }
  obtain ⟨C, hC⟩ := hΩ.exists_eLpNorm_boundaryMeasure_le_enorm (F := F) hb μ hp
  have hbound : ∀ φ, ‖f φ‖ ≤ C * ‖testRestrict μ Ω p F φ‖ := fun φ => by
    have h := hC φ _ (coeFn_testRestrict φ)
    rw [← eLpNorm_congr_ae (hmem φ).coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm,
      ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hd := denseRange_testRestrict (μ := μ) (F := F) hΩ.hasSegmentCondition hp
  refine ⟨f.extendOfNorm (testRestrict μ Ω p F), fun φ u hu => ?_⟩
  obtain rfl := eq_testRestrict hu
  rw [LinearMap.extendOfNorm_eq hd ⟨C, hbound⟩]
  exact (hmem φ).coeFn_toLp

/-- **The trace operator** on a bounded Lipschitz domain, `1 ≤ p < ∞`, is a trace operator: it
restricts test functions to `∂Ω`. -/
theorem isTrace_trace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (hp : p ≠ ⊤) : IsTrace μ Ω p (trace μ Ω p F) :=
  isTrace_trace_of_exists (hΩ.exists_isTrace hb hp)

/-- **Uniqueness of traces**: under the segment condition (e.g. for a Lipschitz boundary) and for
`p < ∞`, two trace operators are equal. -/
theorem IsTrace.ext (hΩ : HasSegmentCondition (Ω : Set E)) (hp : p ≠ ⊤)
    {T T' : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))}
    (hT : IsTrace μ Ω p T) (hT' : IsTrace μ Ω p T') : T = T' :=
  DFunLike.coe_injective (Continuous.ext_on (WkpSpace.dense_setOf_testFunction_of_segmentCondition
    (k := 1) hp hΩ) T.continuous T'.continuous fun u ⟨φ, hφ⟩ =>
      Lp.ext ((hT φ u hφ).trans (hT' φ u hφ).symm))

/-- On a bounded Lipschitz domain, every trace operator is `trace` (`1 ≤ p < ∞`). -/
theorem IsTrace.eq_trace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (hp : p ≠ ⊤) {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))}
    (hT : IsTrace μ Ω p T) : T = trace μ Ω p F :=
  hT.ext hΩ.hasSegmentCondition hp (isTrace_trace hΩ hb hp)

/-- On a bounded Lipschitz domain, `trace` restricts test functions to `∂Ω`. -/
theorem trace_ae_eq_of_ae_eq_testFunction (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {φ : 𝓓((⊤ : Opens E), F)}
    {u : WkpSpace μ Ω p 1 F} (hu : (u : E → F) =ᵐ[μ.restrict Ω] φ) :
    (trace μ Ω p F u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)] φ :=
  isTrace_trace hΩ hb hp φ u hu

/-- **Restriction property**: on a bounded Lipschitz domain (`1 ≤ p < ∞`), a trace operator maps
`u ∈ W^{1,p}(Ω; F)` with a representative `v` continuous on `closure Ω` to the restriction of `v`
to `∂Ω`. -/
theorem IsTrace.ae_eq_of_continuousOn (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))} (hT : IsTrace μ Ω p T)
    {u : WkpSpace μ Ω p 1 F} {v : E → F} (hv : ContinuousOn v (closure (Ω : Set E)))
    (huv : (u : E → F) =ᵐ[μ.restrict Ω] v) :
    (T u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)] v := by
  haveI := hΩ.isFiniteMeasure_boundaryMeasure hb
  obtain ⟨φ, hlim, hunif⟩ :=
    u.memWkp.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_hasLipschitzBoundary Fact.out hp
      hΩ hb hv huv
  have hmv : MemLp v p (boundaryMeasure (Ω : Set E)) :=
    hΩ.memLp_boundaryMeasure hb (hv.mono frontier_subset_closure) p
  have h1 : Tendsto (fun n => T (testRestrict μ Ω p F (φ n))) atTop (𝓝 (T u)) :=
    (T.continuous.tendsto u).comp (tendsto_testRestrict hlim)
  have h2 : Tendsto (fun n => T (testRestrict μ Ω p F (φ n))) atTop (𝓝 (hmv.toLp v)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm', ENNReal.tendsto_nhds_zero]
    intro ε hε
    set M := boundaryMeasure (Ω : Set E) univ ^ p.toReal⁻¹
    have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (measure_ne_top _ univ)
    have hδ : ∀ᶠ δ in 𝓝 (0 : ℝ), M * ENNReal.ofReal δ < ε := by
      have ht : Tendsto (fun δ : ℝ => M * ENNReal.ofReal δ) (𝓝 0) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 0)))
          (Or.inr hM)
      exact ht.eventually (gt_mem_nhds hε)
    obtain ⟨δ, hδε, hδ0⟩ := ((hδ.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ0] with n hn
    refine (eLpNorm_le_of_ae_bound (C := δ)
      ((Lp.aestronglyMeasurable (T (testRestrict μ Ω p F (φ n)))).sub
        (Lp.aestronglyMeasurable (hmv.toLp v))) ?_).trans hδε.le
    filter_upwards [hT (φ n) _ (coeFn_testRestrict (φ n)), hmv.coeFn_toLp,
      ae_mem_frontier_boundaryMeasure] with x h1 h2 h3
    rw [Pi.sub_apply, h1, h2, ← dist_eq_norm, dist_comm]
    exact (hn x (frontier_subset_closure h3)).le
  rw [tendsto_nhds_unique h1 h2]
  exact hmv.coeFn_toLp

/-- **Restriction property of `trace`** on a bounded Lipschitz domain (`1 ≤ p < ∞`): if `u = v`
a.e. in `Ω` with `v` continuous on `closure Ω`, then `trace u = v` σ-a.e. on `∂Ω`. -/
theorem trace_ae_eq_of_continuousOn (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {u : WkpSpace μ Ω p 1 F} {v : E → F}
    (hv : ContinuousOn v (closure (Ω : Set E))) (huv : (u : E → F) =ᵐ[μ.restrict Ω] v) :
    (trace μ Ω p F u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)] v :=
  (isTrace_trace hΩ hb hp).ae_eq_of_continuousOn hΩ hb hp hv huv

/-- On a bounded Lipschitz domain, the trace operators are exactly the continuous linear maps with
the restriction property for all functions continuous on `closure Ω`. -/
theorem isTrace_iff_forall_continuousOn (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))} :
    IsTrace μ Ω p T ↔ ∀ (u : WkpSpace μ Ω p 1 F) (v : E → F),
      ContinuousOn v (closure (Ω : Set E)) → (u : E → F) =ᵐ[μ.restrict Ω] v →
        (T u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)] v :=
  ⟨fun hT _ _ hv huv => hT.ae_eq_of_continuousOn hΩ hb hp hv huv,
    fun h φ u hu => h u φ φ.continuous.continuousOn hu⟩

/-- **Traces vanish on `W₀^{1,p}(Ω; F)`**, for every open `Ω`. -/
theorem IsTrace.apply_eq_zero_of_mem_WkpZero
    {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))} (hT : IsTrace μ Ω p T)
    {u : WkpSpace μ Ω p 1 F} (hu : u ∈ WkpZero μ Ω p 1 F) : T u = 0 := by
  have hle : LinearMap.range (testFunctionToWkpSpace μ Ω p 1 F) ≤
      LinearMap.ker (T : WkpSpace μ Ω p 1 F →ₗ[ℝ] Lp F p (boundaryMeasure (Ω : Set E))) := by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    let φ : 𝓓((⊤ : Opens E), F) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [hT φ _ (coeFn_testFunctionToWkpSpace ψ), ae_mem_frontier_boundaryMeasure]
      with x h1 h2
    rw [h1, Pi.zero_apply]
    refine image_eq_zero_of_notMem_tsupport fun hx => ?_
    rw [Ω.isOpen.frontier_eq] at h2
    exact h2.2 (ψ.tsupport_subset hx)
  have h := Submodule.topologicalClosure_minimal _ hle T.isClosed_ker
  rw [← WkpZero_eq_topologicalClosure] at h
  exact h hu

/-- **`trace` vanishes on `W₀^{1,p}(Ω; F)`**, for every open `Ω`. -/
theorem trace_apply_eq_zero_of_mem_WkpZero {u : WkpSpace μ Ω p 1 F}
    (hu : u ∈ WkpZero μ Ω p 1 F) : trace μ Ω p F u = 0 := by
  by_cases h : ∃ T, IsTrace μ Ω p (F := F) T
  · exact (isTrace_trace_of_exists h).apply_eq_zero_of_mem_WkpZero hu
  · rw [trace, dif_neg h]
    rfl

/-- The `Lᵖ(σ)` norm of the trace of a function with a representative `v` continuous on
`closure Ω` is the `Lᵖ(σ)` norm of `v`. -/
theorem enorm_trace_apply_eq (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {u : WkpSpace μ Ω p 1 F} {v : E → F}
    (hv : ContinuousOn v (closure (Ω : Set E))) (huv : (u : E → F) =ᵐ[μ.restrict Ω] v) :
    ‖trace μ Ω p F u‖ₑ = eLpNorm v p (boundaryMeasure (Ω : Set E)) := by
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (trace_ae_eq_of_continuousOn hΩ hb hp hv huv)

end Operator

/-! ### Restrictions of continuous functions in `L²(σ)` -/

section ContinuousRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The `L²(σ)` inner product of the restrictions to `∂Ω` of two functions continuous on `∂Ω`
(bounded Lipschitz `Ω`) is `∫_{∂Ω} ⟪u, v⟫ dσ`. -/
theorem HasLipschitzBoundary.inner_toLp_boundaryMeasure {Ω : Set E} (hΩ : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) {u v : E → F} (hu : ContinuousOn u (frontier Ω))
    (hv : ContinuousOn v (frontier Ω)) :
    ⟪(hΩ.memLp_boundaryMeasure hb hu 2).toLp u, (hΩ.memLp_boundaryMeasure hb hv 2).toLp v⟫ =
      ∫ x, ⟪u x, v x⟫ ∂boundaryMeasure Ω := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hΩ.memLp_boundaryMeasure hb hu 2).coeFn_toLp,
    (hΩ.memLp_boundaryMeasure hb hv 2).coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The squared `L²(σ)` norm of the restriction to `∂Ω` of a function continuous on `∂Ω` (bounded
Lipschitz `Ω`) is `∫_{∂Ω} ‖u‖² dσ`. -/
theorem HasLipschitzBoundary.norm_toLp_boundaryMeasure_sq {Ω : Set E}
    (hΩ : HasLipschitzBoundary Ω) (hb : IsBounded Ω) {u : E → F}
    (hu : ContinuousOn u (frontier Ω)) :
    ‖(hΩ.memLp_boundaryMeasure hb hu 2).toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure Ω := by
  rw [← real_inner_self_eq_norm_sq, hΩ.inner_toLp_boundaryMeasure hb hu hu]
  simp_rw [real_inner_self_eq_norm_sq]

end ContinuousRestriction

/-! ### The case `p = 2` -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The `L²(σ)` inner product of the traces of two `W^{1,2}` functions with representatives `v`,
`v'` continuous on `closure Ω` is `∫_{∂Ω} ⟪v, v'⟫ dσ`. -/
theorem inner_trace_trace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {u w : WkpSpace μ Ω 2 1 F} {v v' : E → F} (hv : ContinuousOn v (closure (Ω : Set E)))
    (hv' : ContinuousOn v' (closure (Ω : Set E))) (huv : (u : E → F) =ᵐ[μ.restrict Ω] v)
    (hwv : (w : E → F) =ᵐ[μ.restrict Ω] v') :
    ⟪trace μ Ω 2 F u, trace μ Ω 2 F w⟫ = ∫ x, ⟪v x, v' x⟫ ∂boundaryMeasure (Ω : Set E) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [trace_ae_eq_of_continuousOn hΩ hb ENNReal.ofNat_ne_top hv huv,
    trace_ae_eq_of_continuousOn hΩ hb ENNReal.ofNat_ne_top hv' hwv] with x h1 h2
  rw [h1, h2]

/-- The squared `L²(σ)` norm of the trace of a `W^{1,2}` function with a representative `v`
continuous on `closure Ω` is `∫_{∂Ω} ‖v‖² dσ`. -/
theorem norm_trace_apply_sq (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {u : WkpSpace μ Ω 2 1 F} {v : E → F} (hv : ContinuousOn v (closure (Ω : Set E)))
    (huv : (u : E → F) =ᵐ[μ.restrict Ω] v) :
    ‖trace μ Ω 2 F u‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) := by
  rw [← real_inner_self_eq_norm_sq, inner_trace_trace hΩ hb hv hv huv huv]
  simp_rw [real_inner_self_eq_norm_sq]

end Hilbert

end PDEResLib
