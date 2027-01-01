import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts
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
* `PDEResLib.trace_apply_eq_zero_iff`, `PDEResLib.WkpZero_eq_ker_trace`:
  **`trace u = 0 ↔ u ∈ W₀^{1,p}`**, i.e. `ker trace = W₀^{1,p}(Ω; F)`;
  `PDEResLib.IsTrace.apply_eq_zero_iff`, `PDEResLib.IsTrace.WkpZero_eq_ker`: the same for every
  trace operator.
* `PDEResLib.MemWkp.memWkpZero_iff_trace_eq_zero`: the unbundled form for `u : E → F`.
* `PDEResLib.MemWkp.memWkpZero_of_continuousOn`: a function of `W^{1,p}(Ω; F)` with a
  representative continuous on `closure Ω` and vanishing `σ`-a.e. on `∂Ω` is in `W₀^{1,p}`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D4 and wave T2a.
* (⇒) is `trace_apply_eq_zero_of_mem_WkpZero` (`Traces/Operator.lean`). For (⇐), step A: by the
  Gauss–Green inequality (`Domains/Boundary/GaussGreenBound.lean`) applied to `ψ φ`, for test
  functions `φ`, and by density of their restrictions in `W^{1,p}(Ω)` and continuity of both
  sides, `‖∫_Ω (∂_v ψ • u + ψ • ∂_v u)‖ ≤ C ‖v‖ ‖ψ‖_{L^q(∂Ω)} ‖trace u‖_{Lᵖ(∂Ω)}` for every
  `u ∈ W^{1,p}(Ω; F)` (`exists_enorm_setIntegral_fderiv_smul_add_le_trace`). So for `trace u = 0`
  the zero extension of `u` has the zero extension of `Du` as weak differential on `E`. Step B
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

/-! ### Integration by parts with zero trace -/

/-- **Gauss–Green inequality with traces**: on a bounded Lipschitz domain, for `1 ≤ p < ∞` and `q`
Hölder conjugate to `p`, there is `C` such that
`‖∫_Ω (∂_v ψ • u + ψ • ∂_v u) dμ‖ ≤ C ‖v‖ ‖ψ‖_{L^q(∂Ω)} ‖trace u‖_{Lᵖ(∂Ω)}` for every compactly
supported `C¹` function `ψ : E → ℝ`, every `v : E` and every `u ∈ W^{1,p}(Ω; F)`. -/
theorem exists_enorm_setIntegral_fderiv_smul_add_le_trace
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ (v : E)
      (u : WkpSpace μ Ω p 1 F),
      ‖(∫ x in Ω, fderiv ℝ ψ x v • u x ∂μ) + ∫ x in Ω, ψ x • weakFDeriv μ Ω u x v ∂μ‖ₑ ≤
        C * ‖v‖ₑ * eLpNorm ψ q (boundaryMeasure (Ω : Set E)) * ‖trace μ Ω p F u‖ₑ := by
  obtain ⟨C, hC⟩ := hΩ.exists_enorm_setIntegral_fderiv_apply_le (F := F) μ hb
  refine ⟨C, fun ψ hψ hψc v u ↦ ?_⟩
  have hDψ : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDψc : HasCompactSupport fun x ↦ fderiv ℝ ψ x v :=
    (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v) rfl
  -- both sides are continuous in `u ∈ W^{1,p}`
  have hm₁ : MemLp (fun x ↦ fderiv ℝ ψ x v) q μ := hDψ.memLp_of_hasCompactSupport hDψc
  have hm₂ : MemLp ψ q μ := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hc₁ : Continuous fun u : WkpSpace μ Ω p 1 F ↦ ∫ x in Ω, fderiv ℝ ψ x v • u x ∂μ :=
    ((continuous_integral_smul_of_memLp (hm₁.restrict Ω)).comp
      (WkpSpace.toLpCLM ℝ μ Ω p 1 F).continuous).congr fun u ↦ by simp
  have hc₂ : Continuous fun u : WkpSpace μ Ω p 1 F ↦
      ∫ x in Ω, ψ x • weakFDeriv μ Ω u x v ∂μ := by
    refine ((continuous_integral_smul_of_memLp (hm₂.restrict Ω)).comp
        (((ContinuousLinearMap.apply ℝ F v).compLpL p (μ.restrict Ω)).comp
          (WkpSpace.fderivLpCLM μ Ω p F le_rfl)).continuous).congr fun u ↦ integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.apply ℝ F v).coeFn_compLpL
      (WkpSpace.fderivLpCLM μ Ω p F le_rfl u), WkpSpace.coeFn_fderivLpCLM le_rfl u] with x h1 h2
    simp only [ContinuousLinearMap.comp_apply, h1, h2, ContinuousLinearMap.apply_apply]
  have hψq := hΩ.memLp_boundaryMeasure hb hψ.continuous.continuousOn q
  have hc₃ : Continuous fun u : WkpSpace μ Ω p 1 F ↦
      C * ‖v‖ₑ * eLpNorm ψ q (boundaryMeasure (Ω : Set E)) * ‖trace μ Ω p F u‖ₑ :=
    (ENNReal.continuous_const_mul (ENNReal.mul_ne_top (by finiteness) hψq.eLpNorm_ne_top)).comp
      (continuous_eNorm.comp (trace μ Ω p F).continuous)
  -- for restrictions of test functions this is the Gauss–Green inequality for `ψ • φ`
  refine (isClosed_le (continuous_eNorm.comp (hc₁.add hc₂)) hc₃).closure_subset_iff.2 ?_
    (WkpSpace.dense_setOf_testFunction_of_segmentCondition hp hΩ.hasSegmentCondition u)
  rintro u ⟨φ, hφ⟩
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast le_top)
  have hD : weakFDeriv μ Ω (u : E → F) =ᵐ[μ.restrict Ω] fderiv ℝ φ :=
    (weakFDeriv_congr_ae hφ).trans (weakFDeriv_ae_eq_fderiv hφ1.contDiffOn)
  have hi₁ : Integrable (fun x ↦ fderiv ℝ ψ x v • φ x) μ :=
    (hDψ.smul φ.continuous).integrable_of_hasCompactSupport hDψc.smul_right
  have hi₂ : Integrable (fun x ↦ ψ x • fderiv ℝ φ x v) μ :=
    (hψ.continuous.smul ((hφ1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hψc.smul_right
  have h := hC _ (hψ.smul hφ1) v
  have e (x : E) : fderiv ℝ (ψ • ⇑φ) x v = fderiv ℝ ψ x v • φ x + ψ x • fderiv ℝ φ x v := by
    rw [((hψ.differentiable one_ne_zero x).hasFDerivAt.smul
      (hφ1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [add_comm]
  simp only [e] at h
  rw [integral_add hi₁.integrableOn hi₂.integrableOn] at h
  simp only [mem_ofPred_eq, Function.comp_apply, Pi.add_apply]
  rw [integral_congr_ae (hφ.mono fun x hx ↦ congrArg (fderiv ℝ ψ x v • ·) hx),
    integral_congr_ae (hD.mono fun x hx ↦ congrArg (fun A : E →L[ℝ] F ↦ ψ x • A v) hx)]
  refine h.trans ?_
  rw [mul_assoc _ (eLpNorm _ _ _), Lp.eNorm_def,
    eLpNorm_congr_ae (trace_ae_eq_of_ae_eq_testFunction hΩ hb hp hφ),
    ← eLpNorm_one_eq_lintegral_eNorm (hψ.continuous.smul φ.continuous).aestronglyMeasurable]
  have : ENNReal.HolderConjugate q p := .symm
  exact mul_le_mul' le_rfl (eLpNorm_smul_le_mul_eLpNorm hψ.continuous.aestronglyMeasurable
    φ.continuous.aestronglyMeasurable)

/-- **Integration by parts with zero trace**: on a bounded Lipschitz domain, `1 ≤ p < ∞`, if the
trace of `u ∈ W^{1,p}(Ω; F)` vanishes, then `∫_Ω ∂_v ψ • u dμ = -∫_Ω ψ • ∂_v u dμ` for every
compactly supported `C¹` function `ψ : E → ℝ` and every `v : E` (`ψ` need not vanish near `∂Ω`). -/
theorem setIntegral_fderiv_apply_smul_eq_neg_of_trace_eq_zero
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {u : WkpSpace μ Ω p 1 F} (hu : trace μ Ω p F u = 0) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (v : E) :
    ∫ x in Ω, fderiv ℝ ψ x v • u x ∂μ = -∫ x in Ω, ψ x • weakFDeriv μ Ω u x v ∂μ := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_fderiv_smul_add_le_trace (μ := μ) (F := F)
    (q := p.conjExponent) hΩ hb hp
  have h := hC ψ hψ hψc v u
  rwa [hu, eNorm_zero, mul_zero, nonpos_iff_eq_zero, eNorm_eq_zero,
    ← eq_neg_iff_add_eq_zero] at h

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
  refine ⟨hDu, fun v ↦ ⟨hu1, (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDu,
    fun φ ↦ ?_⟩⟩
  have e1 : (fun x ↦ fderiv ℝ φ x v • (Ω : Set E).indicator (u : E → F) x) =
      (Ω : Set E).indicator (fun x ↦ fderiv ℝ φ x v • u x) := funext fun x ↦ by
    by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
  have e2 : (fun x ↦ φ x • (Ω : Set E).indicator (weakFDeriv μ Ω (u : E → F)) x v) =
      (Ω : Set E).indicator (fun x ↦ φ x • weakFDeriv μ Ω u x v) := funext fun x ↦ by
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
  ⟨fun h ↦ mem_WkpZero_iff.2 (hΩ.memWkpZero_of_memWkp_indicator Fact.out hp
    (memWkp_indicator_of_trace_eq_zero hΩ hb hp h)), trace_apply_eq_zero_of_mem_WkpZero⟩

/-- **`W₀^{1,p} = ker trace`**, submodule form: on a bounded Lipschitz domain and for
`1 ≤ p < ∞`, `W₀^{1,p}(Ω; F)` is the kernel of the trace operator. -/
theorem WkpZero_eq_ker_trace (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) :
    WkpZero μ Ω p 1 F = LinearMap.ker
      (trace μ Ω p F : WkpSpace μ Ω p 1 F →ₗ[ℝ] Lp F p (boundaryMeasure (Ω : Set E))) :=
  Submodule.ext fun _ ↦ (trace_apply_eq_zero_iff hΩ hb hp).symm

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
  Submodule.ext fun _ ↦ (hT.apply_eq_zero_iff hΩ hb hp).symm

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
