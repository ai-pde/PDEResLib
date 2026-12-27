import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.Operator
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.GaussGreenBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.SegmentConditionZero

/-!
# `W₀^{1,p}` is the kernel of the trace

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`, `F` a
real Banach space, `1 ≤ p < ∞` and `Ω ⊆ E` a bounded open set with Lipschitz boundary. This file
proves **`W₀^{1,p}(Ω; F) = ker trace`** (Evans §5.5, Theorem 2, here on Lipschitz instead of `C¹`
domains, in every dimension and for Banach-valued functions): `u ∈ W^{1,p}(Ω; F)` lies in
`W₀^{1,p}(Ω; F)` if and only if its trace on `∂Ω` vanishes.

## Main results

* `PDEResLib.setIntegral_fderiv_apply_smul_eq_neg_of_trace_eq_zero`: **integration by parts with
  zero trace**: if `trace u = 0`, then `∫_Ω ∂_v ψ • u = -∫_Ω ψ • ∂_v u` for every compactly
  supported `C¹` function `ψ : E → ℝ` (no support condition inside `Ω`).
* `PDEResLib.hasWeakFDeriv_indicator_of_trace_eq_zero`,
  `PDEResLib.memWkp_indicator_of_trace_eq_zero`: if `trace u = 0`, the extension of `u` by zero
  is in `W^{1,p}(E; F)`, with weak differential the extension by zero of `Du`.
* `PDEResLib.trace_apply_eq_zero_iff`, `PDEResLib.ker_trace`: **`trace u = 0 ↔ u ∈ W₀^{1,p}`**,
  i.e. `ker trace = W₀^{1,p}(Ω; F)`; `PDEResLib.IsTrace.apply_eq_zero_iff`,
  `PDEResLib.IsTrace.ker_eq`: the same for every trace operator.
* `PDEResLib.MemWkp.memWkpZero_iff_trace_eq_zero`: the unbundled form for `u : E → F`.
* `PDEResLib.MemWkp.memWkpZero_of_continuousOn`: a function of `W^{1,p}(Ω; F)` with a
  representative continuous on `closure Ω` and vanishing `σ`-a.e. on `∂Ω` is in `W₀^{1,p}`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D4 and wave T2a.
* (⇒) is `trace_apply_eq_zero_of_mem_WkpZero` (`Traces/Operator.lean`). For (⇐), step A: take
  test functions `φₙ` on `E` whose restrictions converge to `u` in `W^{1,p}(Ω)`. By the
  Gauss–Green inequality (`Domains/Boundary/GaussGreenBound.lean`) applied to `ψ φₙ`,
  `‖∫_Ω (∂_v ψ • φₙ + ψ • ∂_v φₙ)‖ ≤ C ‖v‖ ‖ψ‖_∞ ∫_{∂Ω} ‖φₙ‖ dσ`, and the right-hand side tends to
  `0` because `φₙ = trace φₙ → trace u = 0` in `Lᵖ(σ)`, hence in `L¹(σ)` (`σ` is finite). So the
  zero extension of `u` has the zero extension of `Du` as weak differential on `E`. Step B
  (`HasSegmentCondition.memWkpZero_of_memWkp_indicator`,
  `Calculus/Approximation/SegmentConditionZero.lean`) then gives `u ∈ W₀^{1,p}(Ω)`. No integration
  by parts with traces and no normal is used.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology TopologicalSpace
  Distributions
open scoped NNReal ENNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### Approximation by test functions -/

/-- Approximation up to the boundary, bundled: on a Lipschitz domain and for `p < ∞` there are
test functions `φₙ` on `E` whose restrictions `wₙ` converge to `u` in `W^{1,p}(Ω; F)`; moreover
`∂_v φₙ → ∂_v u` in `Lᵖ(Ω)` for every direction `v`. -/
private theorem exists_testFunction_tendsto (hΩ : HasLipschitzBoundary (Ω : Set E)) (hp : p ≠ ⊤)
    (u : WkpSpace μ Ω p 1 F) :
    ∃ (φ : ℕ → 𝓓((⊤ : Opens E), F)) (w : ℕ → WkpSpace μ Ω p 1 F),
      (∀ n, (w n : E → F) =ᵐ[μ.restrict Ω] φ n) ∧ Tendsto w atTop (𝓝 u) ∧
      ∀ v : E, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x v - weakFDeriv μ Ω u x v) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨φ, hlim⟩ := u.memWkp.exists_testFunction_tendsto_of_hasLipschitzBoundary Fact.out hp hΩ
  have hφ1 : ∀ n, ContDiffOn ℝ (1 : ℕ) (φ n) Ω := fun n =>
    (φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top)
  have hφ : ∀ n, MemWkp μ Ω p 1 (φ n) := fun n =>
    memWkp_of_contDiffOn (hφ1 n) fun j _ =>
      (memLp_iteratedFDeriv_testFunction (μ := μ) (φ n) j).restrict _
  refine ⟨φ, fun n => WkpSpace.ofMemWkp (hφ n), fun n => WkpSpace.coeFn_ofMemWkp _, ?_, fun v => ?_⟩
  · rw [WkpSpace.tendsto_iff_eLpNorm]
    intro j hj
    refine (hlim j hj).congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (WkpSpace.coeFn_ofMemWkp (hφ n)),
      weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (hφ1 n) hj] with x h1 h2
    rw [h1, h2]
  · have h := ENNReal.Tendsto.const_mul (hlim 1 le_rfl)
      (Or.inr (ENNReal.ofReal_ne_top (r := ‖v‖)))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) p
    · have hφd : Continuous (fderiv ℝ (φ n)) := (φ n).contDiff.continuous_fderiv (by simp)
      have hu : AEStronglyMeasurable (weakFDeriv μ Ω (u : E → F)) (μ.restrict Ω) :=
        (u.memWkp.memLp_weakFDeriv le_rfl).aestronglyMeasurable
      exact (hφd.clm_apply continuous_const).aestronglyMeasurable.sub
        ((ContinuousLinearMap.apply ℝ F v).continuous.comp_aestronglyMeasurable hu)
    · have h1 := (iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ Ω 1 u x).le_opNorm fun _ => v
      simpa [iteratedFDeriv_one_apply, weakFDeriv_apply, mul_comm] using h1

/-! ### Integration by parts with zero trace -/

/-- **Integration by parts with zero trace**: on a bounded Lipschitz domain, `1 ≤ p < ∞`, if the
trace of `u ∈ W^{1,p}(Ω; F)` vanishes, then `∫_Ω ∂_v ψ • u dμ = -∫_Ω ψ • ∂_v u dμ` for every
compactly supported `C¹` function `ψ : E → ℝ` and every `v : E` (`ψ` need not vanish near `∂Ω`). -/
theorem setIntegral_fderiv_apply_smul_eq_neg_of_trace_eq_zero
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {u : WkpSpace μ Ω p 1 F} (hu : trace μ Ω p F u = 0) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (v : E) :
    ∫ x in Ω, fderiv ℝ ψ x v • u x ∂μ = -∫ x in Ω, ψ x • weakFDeriv μ Ω u x v ∂μ := by
  haveI := hΩ.isFiniteMeasure_boundaryMeasure hb
  set σ := boundaryMeasure (Ω : Set E)
  obtain ⟨φ, w, hwφ, hw, hDφ⟩ := exists_testFunction_tendsto (μ := μ) hΩ hp u
  have hφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (φ n).contDiff.of_le (by exact_mod_cast le_top)
  have hψ' : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ'c : HasCompactSupport fun x => fderiv ℝ ψ x v := hψc.fderiv_apply ℝ v
  -- the first term: `∫_Ω ∂_v ψ • φₙ → ∫_Ω ∂_v ψ • u`
  have hA : Tendsto (fun n => ∫ x in Ω, fderiv ℝ ψ x v • φ n x ∂μ) atTop
      (𝓝 (∫ x in Ω, fderiv ℝ ψ x v • u x ∂μ)) := by
    have h := tendsto_setIntegral_smul_of_tendsto_Lp (Ω := Ω) hψ' hψ'c
      (((WkpSpace.toLpCLM ℝ μ Ω p 1 F).continuous.tendsto u).comp hw)
    refine h.congr fun n => integral_congr_ae ?_
    filter_upwards [hwφ n] with x hx
    simp only [Function.comp_apply, WkpSpace.toLpCLM_apply, hx]
  -- the second term: `∫_Ω ψ • ∂_v φₙ → ∫_Ω ψ • ∂_v u`
  have hDu : MemLp (fun x => weakFDeriv μ Ω u x v) p (μ.restrict Ω) :=
    (ContinuousLinearMap.apply ℝ F v).comp_memLp' (u.memWkp.memLp_weakFDeriv le_rfl)
  have hDφm : ∀ n, MemLp (fun x => fderiv ℝ (φ n) x v) p (μ.restrict Ω) := fun n =>
    (((hφ1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((φ n).hasCompactSupport.fderiv_apply ℝ v) |>.restrict _
  have hB : Tendsto (fun n => ∫ x in Ω, ψ x • fderiv ℝ (φ n) x v ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x • weakFDeriv μ Ω u x v ∂μ)) := by
    have hL : Tendsto (fun n => (hDφm n).toLp _) atTop (𝓝 (hDu.toLp _)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine (hDφ v).congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [(hDφm n).coeFn_toLp, hDu.coeFn_toLp] with x h1 h2
      rw [Pi.sub_apply, h1, h2]
    have h := tendsto_setIntegral_smul_of_tendsto_Lp (Ω := Ω) hψ.continuous hψc hL
    refine (h.congr fun n => integral_congr_ae ?_).trans ?_
    · filter_upwards [(hDφm n).coeFn_toLp] with x hx
      rw [hx]
    · refine le_of_eq (congrArg 𝓝 (integral_congr_ae ?_))
      filter_upwards [hDu.coeFn_toLp] with x hx
      rw [hx]
  -- the sum of both terms tends to `0` by the Gauss–Green inequality
  obtain ⟨C, hC⟩ := hΩ.exists_enorm_setIntegral_fderiv_apply_le (F := F) μ hb
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hsplit : ∀ n, ∫ x in Ω, fderiv ℝ (fun y => ψ y • φ n y) x v ∂μ =
      ∫ x in Ω, fderiv ℝ ψ x v • φ n x ∂μ + ∫ x in Ω, ψ x • fderiv ℝ (φ n) x v ∂μ := by
    intro n
    rw [← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h := ((hψ.differentiable one_ne_zero x).hasFDerivAt.smul
        ((hφ1 n).differentiable one_ne_zero x).hasFDerivAt).fderiv
      change fderiv ℝ (ψ • ⇑(φ n)) x v = fderiv ℝ ψ x v • φ n x + ψ x • fderiv ℝ (φ n) x v
      rw [h]
      simp [add_comm]
    · exact (hψ'.smul (φ n).continuous).integrable_of_hasCompactSupport
        (hψ'c.smul_right) |>.integrableOn
    · exact (hψ.continuous.smul (((hφ1 n).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hψc.smul_right) |>.integrableOn
  have hT : Tendsto (fun n => ‖trace μ Ω p F (w n)‖ₑ) atTop (𝓝 0) := by
    have h := (continuous_enorm.tendsto _).comp
      (((trace μ Ω p F).continuous.tendsto u).comp hw)
    rwa [Function.comp_def, hu, enorm_zero] at h
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hbound : ∀ n, ‖∫ x in Ω, fderiv ℝ (fun y => ψ y • φ n y) x v ∂μ‖ₑ ≤
      C * ‖v‖ₑ * (‖M‖ₑ * (‖trace μ Ω p F (w n)‖ₑ * σ univ ^ (1 / (1 : ℝ≥0∞).toReal -
        1 / p.toReal))) := by
    intro n
    refine (hC _ ((hψ.of_le le_rfl).smul (hφ1 n)) v).trans ?_
    gcongr
    calc ∫⁻ x, ‖ψ x • φ n x‖ₑ ∂σ ≤ ∫⁻ x, ‖M‖ₑ * ‖φ n x‖ₑ ∂σ := by
          refine lintegral_mono fun x => ?_
          rw [enorm_smul]
          gcongr
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_abs_self M))
      _ = ‖M‖ₑ * eLpNorm (φ n) 1 σ := by
          rw [lintegral_const_mul' _ _ enorm_ne_top, eLpNorm_one_eq_lintegral_eNorm (φ n).continuous.aestronglyMeasurable]
      _ ≤ _ := by
          gcongr
          refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
            (φ n).continuous.aestronglyMeasurable).trans_eq ?_
          rw [Lp.enorm_def, eLpNorm_congr_ae ((isTrace_trace hΩ hb hp) (φ n) (w n) (hwφ n))]
  have h0 : Tendsto (fun n => ∫ x in Ω, fderiv ℝ (fun y => ψ y • φ n y) x v ∂μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => C * ‖v‖ₑ * (‖M‖ₑ * (‖trace μ Ω p F (w n)‖ₑ *
        σ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)))) atTop (𝓝 0) := by
      have hσ : σ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
        refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
        have : 1 / p.toReal ≤ 1 := by
          rcases eq_or_ne p.toReal 0 with h | h
          · rw [h]; simp
          · rw [div_le_one (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp)]
            rw [← ENNReal.toReal_one]
            exact ENNReal.toReal_mono hp hp1
        simpa using this
      have h1 := ENNReal.Tendsto.mul_const hT (Or.inr hσ)
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (enorm_ne_top : ‖M‖ₑ ≠ ⊤))
      have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (by finiteness : (C : ℝ≥0∞) * ‖v‖ₑ ≠ ⊤))
      simpa using h3
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hbound
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Function.comp_def, toReal_enorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hsum := hA.add hB
  rw [← funext hsplit] at hsum
  rw [eq_neg_iff_add_eq_zero]
  exact tendsto_nhds_unique hsum h0

/-! ### The zero extension -/

/-- **Zero extension of a function with zero trace**: on a bounded Lipschitz domain,
`1 ≤ p < ∞`, if `trace u = 0`, then the extension of `u` by zero has the extension of `Du` by
zero as weak differential on `E`. -/
theorem hasWeakFDeriv_indicator_of_trace_eq_zero (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {u : WkpSpace μ Ω p 1 F}
    (hu : trace μ Ω p F u = 0) :
    HasWeakFDeriv μ ⊤ ((Ω : Set E).indicator (u : E → F))
      ((Ω : Set E).indicator (weakFDeriv μ Ω (u : E → F))) := by
  have hmΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hu1 := locallyIntegrableOn_of_memLp_restrict
    (memLp_indicator_of_le (le_top : Ω ≤ ⊤) u.memWkp.memLp) Fact.out
  have hDu := locallyIntegrableOn_of_memLp_restrict
    (memLp_indicator_of_le (le_top : Ω ≤ ⊤) (u.memWkp.memLp_weakFDeriv le_rfl)) Fact.out
  refine ⟨hDu, fun v => ⟨hu1, (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDu,
    fun φ => ?_⟩⟩
  have e1 : (fun x => fderiv ℝ φ x v • (Ω : Set E).indicator (u : E → F) x) =
      (Ω : Set E).indicator (fun x => fderiv ℝ φ x v • u x) := funext fun x => by
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
  have e2 : (fun x => φ x • (Ω : Set E).indicator (weakFDeriv μ Ω (u : E → F)) x v) =
      (Ω : Set E).indicator (fun x => φ x • weakFDeriv μ Ω u x v) := funext fun x => by
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
  rw [Opens.coe_top, Measure.restrict_univ, e1, e2, integral_indicator hmΩ,
    integral_indicator hmΩ]
  exact setIntegral_fderiv_apply_smul_eq_neg_of_trace_eq_zero hΩ hb hp hu
    (φ.contDiff.of_le (by exact_mod_cast le_top)) φ.hasCompactSupport v

/-- **Zero extension in `W^{1,p}(E)`**: on a bounded Lipschitz domain, `1 ≤ p < ∞`, if
`trace u = 0`, then the extension of `u` by zero lies in `W^{1,p}(E; F)`. -/
theorem memWkp_indicator_of_trace_eq_zero (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {u : WkpSpace μ Ω p 1 F}
    (hu : trace μ Ω p F u = 0) : MemWkp μ ⊤ p 1 ((Ω : Set E).indicator (u : E → F)) :=
  memWkp_one_iff.2 ⟨memLp_indicator_of_le (le_top : Ω ≤ ⊤) u.memWkp.memLp, _,
    hasWeakFDeriv_indicator_of_trace_eq_zero hΩ hb hp hu,
    memLp_indicator_of_le (le_top : Ω ≤ ⊤) (u.memWkp.memLp_weakFDeriv le_rfl)⟩

/-! ### `W₀^{1,p} = ker trace` -/

/-- **`W₀^{1,p} = ker trace`** (Evans §5.5, Theorem 2, on Lipschitz domains): on a bounded
Lipschitz domain and for `1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω; F)` has zero trace iff
`u ∈ W₀^{1,p}(Ω; F)`. -/
theorem trace_apply_eq_zero_iff (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {u : WkpSpace μ Ω p 1 F} :
    trace μ Ω p F u = 0 ↔ u ∈ WkpZero μ Ω p 1 F :=
  ⟨fun h => mem_WkpZero_iff.2 (hΩ.memWkpZero_of_memWkp_indicator Fact.out hp
    (memWkp_indicator_of_trace_eq_zero hΩ hb hp h)), trace_apply_eq_zero_of_mem_WkpZero⟩

/-- **`W₀^{1,p} = ker trace`**, submodule form: on a bounded Lipschitz domain and for
`1 ≤ p < ∞`, `W₀^{1,p}(Ω; F)` is the kernel of the trace operator. -/
theorem WkpZero_eq_ker_trace (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) :
    WkpZero μ Ω p 1 F = LinearMap.ker
      (trace μ Ω p F : WkpSpace μ Ω p 1 F →ₗ[ℝ] Lp F p (boundaryMeasure (Ω : Set E))) :=
  Submodule.ext fun _ => (trace_apply_eq_zero_iff hΩ hb hp).symm

/-- **Zero trace iff zero extension in `W^{1,p}(E)`**: on a bounded Lipschitz domain and for
`1 ≤ p < ∞`, `trace u = 0` iff the extension of `u` by zero lies in `W^{1,p}(E; F)`. -/
theorem trace_apply_eq_zero_iff_memWkp_indicator (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {u : WkpSpace μ Ω p 1 F} :
    trace μ Ω p F u = 0 ↔ MemWkp μ ⊤ p 1 ((Ω : Set E).indicator (u : E → F)) := by
  rw [trace_apply_eq_zero_iff hΩ hb hp, mem_WkpZero_iff,
    hΩ.hasSegmentCondition.memWkpZero_iff_memWkp_indicator Fact.out hp]

/-- **`W₀^{1,p} = ker T`** for every trace operator `T` on a bounded Lipschitz domain,
`1 ≤ p < ∞`. -/
theorem IsTrace.apply_eq_zero_iff (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))} (hT : IsTrace μ Ω p T)
    {u : WkpSpace μ Ω p 1 F} : T u = 0 ↔ u ∈ WkpZero μ Ω p 1 F := by
  rw [hT.eq_trace hΩ hb hp]
  exact trace_apply_eq_zero_iff hΩ hb hp

/-- **`W₀^{1,p} = ker T`**, submodule form, for every trace operator `T` on a bounded Lipschitz
domain, `1 ≤ p < ∞`. -/
theorem IsTrace.WkpZero_eq_ker (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))}
    (hT : IsTrace μ Ω p T) : WkpZero μ Ω p 1 F =
      LinearMap.ker (T : WkpSpace μ Ω p 1 F →ₗ[ℝ] Lp F p (boundaryMeasure (Ω : Set E))) :=
  Submodule.ext fun _ => (hT.apply_eq_zero_iff hΩ hb hp).symm

/-- **`W₀^{1,p} = ker trace`**, unbundled form: on a bounded Lipschitz domain and for
`1 ≤ p < ∞`, `f ∈ W^{1,p}(Ω; F)` lies in `W₀^{1,p}(Ω; F)` iff its trace vanishes. -/
theorem MemWkp.memWkpZero_iff_trace_eq_zero (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {f : E → F} (hf : MemWkp μ Ω p 1 f) :
    MemWkpZero μ Ω p 1 f ↔ trace μ Ω p F (WkpSpace.ofMemWkp hf) = 0 := by
  rw [trace_apply_eq_zero_iff hΩ hb hp, mem_WkpZero_iff,
    memWkpZero_congr_ae (WkpSpace.coeFn_ofMemWkp hf)]

/-- **Continuous functions vanishing on the boundary are in `W₀^{1,p}`**: on a bounded Lipschitz
domain and for `1 ≤ p < ∞`, if `f ∈ W^{1,p}(Ω; F)` agrees a.e. in `Ω` with a function `v`
continuous on `closure Ω` which vanishes `σ`-a.e. on `∂Ω`, then `f ∈ W₀^{1,p}(Ω; F)`. -/
theorem MemWkp.memWkpZero_of_continuousOn (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {f : E → F} (hf : MemWkp μ Ω p 1 f) {v : E → F}
    (hv : ContinuousOn v (closure (Ω : Set E))) (hfv : f =ᵐ[μ.restrict Ω] v)
    (hv0 : v =ᵐ[boundaryMeasure (Ω : Set E)] 0) : MemWkpZero μ Ω p 1 f := by
  refine (hf.memWkpZero_iff_trace_eq_zero hΩ hb hp).2 (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
  exact (trace_ae_eq_of_continuousOn hΩ hb hp hv
    ((WkpSpace.coeFn_ofMemWkp hf).trans hfv)).trans hv0

end PDEResLib
