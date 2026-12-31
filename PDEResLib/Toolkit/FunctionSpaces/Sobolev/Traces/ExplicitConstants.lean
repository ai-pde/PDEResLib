import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.ContDiffOnClosure
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Ball
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Trace inequalities with explicit constants

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 1` with Lebesgue
measure, `Ω ⊆ E` a bounded open set with `C¹` boundary, outward unit normal `ν` and surface
measure `σ`. The divergence identity applied to `‖u‖² (x - x₀)` gives the **trace Poincaré
inequality with explicit constants**: if `‖x - x₀‖ ≤ R` on `closure Ω`, then

  `∫_Ω ‖u‖² ≤ (2R/n) ∫_{∂Ω} ‖trace u‖² dσ + (4R²/n²) ∫_Ω ‖Du‖²`

for every `u ∈ W^{1,2}(Ω; H)`, `H` a Hilbert space (no connectedness and no compactness argument).
With zero boundary values this is the Dirichlet Poincaré inequality with constant `4R²/n²`.

## Main results

* `HasCkBoundary.finrank_mul_setIntegral_norm_sq_eq`: the identity
  `n ∫_Ω ‖u‖² = ∫_{∂Ω} ⟪x - x₀, ν⟫ ‖trace u‖² dσ - 2 ∫_Ω ⟪u, Du(x - x₀)⟫`, `u ∈ W^{1,2}(Ω; H)`;
  `HasCkBoundary.finrank_mul_setIntegral_norm_sq_eq_of_contDiffOn`: the same for `u` of class
  `C¹` near `closure Ω`.
* `HasCkBoundary.setIntegral_norm_sq_le_trace`: the trace Poincaré inequality above;
  `HasCkBoundary.setIntegral_norm_sq_le_of_contDiffOn`: its classical form;
  `HasCkBoundary.exists_setIntegral_norm_sq_le_of_contDiffOn`: the existence form.
* `HasCkBoundary.setIntegral_norm_sq_le_of_contDiffOn_of_eqOn_zero`: the Dirichlet Poincaré
  inequality `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²` for `u` of class `C¹` near `closure Ω` vanishing on
  `∂Ω`; `HasCkBoundary.exists_setIntegral_norm_sq_le_of_eqOn_zero`: the existence form.
* `HasCkBoundary.integral_abs_rpow_le_of_transversal`: **the trace inequality from a transversal
  field** (Evans, Chapter 5, Problem 7): if `⟪α, ν⟫ ≥ 1` on `∂Ω`, `‖α‖ ≤ A` and `|div α| ≤ D` on
  `Ω`, then `∫_{∂Ω} |u|^p dσ ≤ (p A + D) ∫_Ω (‖Du‖^p + |u|^p)` for `p ≥ 1` and real `u` of class
  `C¹` near `closure Ω` (such `α` exist: `HasCkBoundary.exists_transversal_field`).
* `setIntegral_sphere_norm_sq_eq`, `setIntegral_sphere_norm_sq_le`: on balls,
  `∫_{∂B} ‖u‖² dσ = r⁻¹ (n ∫_B ‖u‖² + 2 ∫_B ⟪u, Du(x - c)⟫)` and
  `∫_{∂B} ‖u‖² dσ ≤ (n/r + 1) ∫_B ‖u‖² + ∫_B ‖Du‖²` (`n + 1` on the unit ball).
* `mul_rpow_sub_one_mul_le`: Young's inequality `p a^{p-1} b ≤ (p - 1) a^p + b^p`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d, decision 7 (the old explicit
  constants, ported as corollaries). The old statements were for real-valued `C¹(Ω̄)` functions
  in `ℝⁿ`, `n ≥ 2`; here `H` is any Hilbert space, `n ≥ 1`, and the Sobolev forms use `trace`.
* For `p = 1`, `|u|` is not `C¹`; the transversal inequality uses integration by parts with traces
  in `W^{1,1}` (`HasCkBoundary.setIntegral_weakFDeriv_field_eq`) for `|u| ∈ W^{1,1}(Ω)` instead
  of the old smoothing `√(u² + ε²) - ε`.
* The Sobolev identity is integration by parts with traces
  (`HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_eq_trace`) for the inner product and
  `V x = x - x₀`, whose divergence is `n`. The inequality follows from
  `|⟪x - x₀, ν⟫| ≤ R` on `∂Ω` and `2 R a b ≤ (n/2) a² + (2R²/n) b²`.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology ENNReal TopologicalSpace
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### The identity -/

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The divergence of `x ↦ x - x₀` is the dimension. -/
private theorem trace_fderiv_sub_const [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x₀ x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ y - x₀) x : E →ₗ[ℝ] E) = finrank ℝ E := by
  rw [fderiv_sub_const, fderiv_fun_id]
  exact LinearMap.trace_id ℝ E

omit [InnerProductSpace ℝ H] in
/-- `x ↦ Du(x) (x - x₀)` is in `L²(Ω)` for `u ∈ W^{1,2}(Ω; H)`, `Ω` bounded. -/
private theorem memLp_weakFDeriv_apply_sub [NormedSpace ℝ H] (hb : IsBounded (Ω : Set E)) (x₀ : E)
    (u : WkpSpace volume Ω 2 1 H) :
    MemLp (fun x ↦ weakFDeriv volume Ω u x (x - x₀)) 2 (volume.restrict (Ω : Set E)) := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (f := fun x : E ↦ x - x₀) (by fun_prop)
  exact memLp_bilin_of_bound_right (ContinuousLinearMap.apply ℝ H).flip
    (u.memWkp.memLp_weakFDeriv le_rfl)
    (by fun_prop : Continuous fun x : E ↦ x - x₀).aestronglyMeasurable
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hM x (subset_closure hx))

/-- **The trace Poincaré identity**: on a bounded open set with `C¹` boundary, for
`u ∈ W^{1,2}(Ω; H)` and `x₀ : E`, with `n = dim E`,
`n ∫_Ω ‖u‖² = ∫_{∂Ω} ⟪x - x₀, ν⟫ ‖trace u‖² dσ - 2 ∫_Ω ⟪u, Du(x - x₀)⟫`. -/
theorem HasCkBoundary.finrank_mul_setIntegral_norm_sq_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (x₀ : E) (u : WkpSpace volume Ω 2 1 H) :
    (finrank ℝ E : ℝ) * ∫ x in Ω, ‖u x‖ ^ 2 =
      ∫ x, ⟪x - x₀, outwardNormal (Ω : Set E) x⟫ * ‖trace volume Ω 2 H u x‖ ^ 2
          ∂boundaryMeasure (Ω : Set E) -
        2 * ∫ x in Ω, ⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫ := by
  have h : ∫ x in Ω, ⟪weakFDeriv volume Ω u x (x - x₀), u x⟫ =
      ∫ x, ⟪x - x₀, outwardNormal (Ω : Set E) x⟫ * ⟪trace volume Ω 2 H u x, trace volume Ω 2 H u x⟫
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, (⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫ +
          LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ y - x₀) x : E →ₗ[ℝ] E) * ⟪u x, u x⟫) :=
    hΩ.setIntegral_bilinear_weakFDeriv_field_eq_trace hb ofNat_ne_top ofNat_ne_top
      (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) isOpen_univ (subset_univ _)
      (contDiffOn_id.sub contDiffOn_const) u u
  have hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) (volume.restrict (Ω : Set E)) :=
    (memLp_two_iff_integrable_sq_norm u.memWkp.memLp.aestronglyMeasurable).1 u.memWkp.memLp
  have hI : Integrable (fun x ↦ ⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫)
      (volume.restrict (Ω : Set E)) :=
    integrable_apply_of_memLp (p := 2) (q := 2) (K := fun x ↦ innerSL ℝ (u x))
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp_memLp' u.memWkp.memLp)
      (memLp_weakFDeriv_apply_sub hb x₀ u)
  simp only [trace_fderiv_sub_const, real_inner_self_eq_norm_sq] at h
  rw [integral_add hI (hu2.const_mul _), integral_const_mul] at h
  have hc : ∫ x in Ω, ⟪weakFDeriv volume Ω u x (x - x₀), u x⟫ =
      ∫ x in Ω, ⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  rw [hc] at h
  linarith

/-! ### The trace Poincaré inequality -/

/-- **The trace Poincaré inequality with explicit constants**: on a bounded open set with `C¹`
boundary in a space of dimension `n ≥ 1`, if `‖x - x₀‖ ≤ R` on `closure Ω`, then for every
`u ∈ W^{1,2}(Ω; H)`,
`∫_Ω ‖u‖² ≤ (2R/n) ∫_{∂Ω} ‖trace u‖² dσ + (4R²/n²) ∫_Ω ‖Du‖²`. -/
theorem HasCkBoundary.setIntegral_norm_sq_le_trace [Nontrivial E]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {x₀ : E} {R : ℝ}
    (hR : ∀ x ∈ closure (Ω : Set E), ‖x - x₀‖ ≤ R) (u : WkpSpace volume Ω 2 1 H) :
    ∫ x in Ω, ‖u x‖ ^ 2 ≤
      2 * R / finrank ℝ E * ∫ x, ‖trace volume Ω 2 H u x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) +
        4 * R ^ 2 / (finrank ℝ E) ^ 2 * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast finrank_pos
  have := (hΩ.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  have hid := hΩ.finrank_mul_setIntegral_norm_sq_eq hb x₀ u
  rw [← hn_def] at hid
  set T := trace volume Ω 2 H u
  have hT2 : Integrable (fun x ↦ ‖T x‖ ^ 2) (boundaryMeasure (Ω : Set E)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp T).aestronglyMeasurable).1 (Lp.memLp T)
  have hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) (volume.restrict (Ω : Set E)) :=
    (memLp_two_iff_integrable_sq_norm u.memWkp.memLp.aestronglyMeasurable).1 u.memWkp.memLp
  have hDu := u.memWkp.memLp_weakFDeriv le_rfl
  have hD2 : Integrable (fun x ↦ ‖weakFDeriv volume Ω u x‖ ^ 2) (volume.restrict (Ω : Set E)) :=
    (memLp_two_iff_integrable_sq_norm hDu.aestronglyMeasurable).1 hDu
  have hfr : frontier (Ω : Set E) ⊆ closure Ω := frontier_subset_closure
  -- the boundary term
  have hB : ∫ x, ⟪x - x₀, outwardNormal (Ω : Set E) x⟫ * ‖T x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) ≤
      R * ∫ x, ‖T x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) := by
    rw [← integral_const_mul]
    have hbd : ∀ᵐ x ∂boundaryMeasure (Ω : Set E),
        ‖⟪x - x₀, outwardNormal (Ω : Set E) x⟫‖ ≤ R := ae_mem_frontier_boundaryMeasure.mono
      fun x hx ↦ (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_outwardNormal_le_one x)).trans (hR x (hfr hx)))
    refine integral_mono_ae (hT2.bdd_mul ?_ hbd) (hT2.const_mul R) (hbd.mono fun x hx ↦ ?_)
    · exact ((continuous_id.sub continuous_const).aestronglyMeasurable.inner
        ((hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable))
    · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hx))
        (sq_nonneg _)
  -- the volume term
  have hI : -∫ x in Ω, ⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫ ≤
      n / 4 * (∫ x in Ω, ‖u x‖ ^ 2) + R ^ 2 / n * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu2.const_mul _)
      (hD2.const_mul _), ← integral_neg]
    have hI' : Integrable (fun x ↦ ⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫)
        (volume.restrict (Ω : Set E)) :=
      integrable_apply_of_memLp (p := 2) (q := 2) (K := fun x ↦ innerSL ℝ (u x))
        ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp_memLp' u.memWkp.memLp)
        (memLp_weakFDeriv_apply_sub hb x₀ u)
    refine integral_mono_ae hI'.neg ((hu2.const_mul _).add (hD2.const_mul _))
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)
    set a := ‖u x‖
    set b := ‖weakFDeriv volume Ω u x‖
    have h1 : -⟪u x, weakFDeriv volume Ω u x (x - x₀)⟫ ≤ a * (b * R) := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      gcongr
      exact ((weakFDeriv volume Ω u x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hR x (subset_closure hx)) (norm_nonneg _))
    have h2 : R * (a * b) ≤ n / 4 * a ^ 2 + R ^ 2 / n * b ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_nonneg]
      have : 0 ≤ (n * a - 2 * R * b) ^ 2 / (4 * n) := by positivity
      convert this using 1
      field_simp
      ring
    dsimp only
    linarith
  -- conclusion
  have key : n * ∫ x in Ω, ‖u x‖ ^ 2 ≤ R * ∫ x, ‖T x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) +
      2 * (n / 4 * (∫ x in Ω, ‖u x‖ ^ 2) +
        R ^ 2 / n * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2) := by
    rw [hid]
    linarith [hB, hI]
  have key' : n / 2 * (∫ x in Ω, ‖u x‖ ^ 2) ≤ R * ∫ x, ‖T x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) +
      2 * R ^ 2 / n * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2 := by
    have e : 2 * (n / 4 * (∫ x in Ω, ‖u x‖ ^ 2) +
        R ^ 2 / n * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2) = n / 2 * (∫ x in Ω, ‖u x‖ ^ 2) +
        2 * R ^ 2 / n * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2 := by ring
    rw [e] at key
    linarith
  have hG : 0 ≤ ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg _
  calc ∫ x in Ω, ‖u x‖ ^ 2 = 2 / n * (n / 2 * ∫ x in Ω, ‖u x‖ ^ 2) := by
        field_simp
    _ ≤ 2 / n * (R * ∫ x, ‖T x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) +
        2 * R ^ 2 / n * ∫ x in Ω, ‖weakFDeriv volume Ω u x‖ ^ 2) := by
        gcongr
    _ = _ := by
        field_simp
        ring

omit [InnerProductSpace ℝ H] in
/-- The element of `W^{1,2}(Ω; H)` of a function of class `C¹` near `closure Ω`, with its weak
differential and its trace. -/
private theorem exists_wkpSpace_of_contDiffOn [NormedSpace ℝ H] (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hΩO : closure (Ω : Set E) ⊆ O)
    {u : E → H} (hu : ContDiffOn ℝ 1 u O) :
    ∃ w : WkpSpace volume Ω 2 1 H, (w : E → H) =ᵐ[volume.restrict Ω] u ∧
      weakFDeriv volume Ω (w : E → H) =ᵐ[volume.restrict Ω] fderiv ℝ u ∧
      (trace volume Ω 2 H w : E → H) =ᵐ[boundaryMeasure (Ω : Set E)] u := by
  have hm : MemWkp volume Ω 2 1 u :=
    memWkp_of_contDiffOn_closure hb.isCompact_closure (hu.mono hΩO)
  refine ⟨WkpSpace.ofMemWkp hm, WkpSpace.coeFn_ofMemWkp hm, ?_, ?_⟩
  · exact (weakFDeriv_congr_ae (WkpSpace.coeFn_ofMemWkp hm)).trans
      (weakFDeriv_ae_eq_fderiv (hu.mono (subset_closure.trans hΩO)))
  · exact trace_ae_eq_of_continuousOn (hΩ.hasLipschitzBoundary le_rfl) hb ofNat_ne_top
      (hu.continuousOn.mono hΩO) (WkpSpace.coeFn_ofMemWkp hm)

/-- **The trace Poincaré identity**, classical form: for `u` of class `C¹` on a set
containing `closure Ω`, `n ∫_Ω ‖u‖² = ∫_{∂Ω} ⟪x - x₀, ν⟫ ‖u‖² dσ - 2 ∫_Ω ⟪u, Du(x - x₀)⟫`. -/
theorem HasCkBoundary.finrank_mul_setIntegral_norm_sq_eq_of_contDiffOn
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (x₀ : E) {O : Set E}
    (hΩO : closure (Ω : Set E) ⊆ O) {u : E → H} (hu : ContDiffOn ℝ 1 u O) :
    (finrank ℝ E : ℝ) * ∫ x in Ω, ‖u x‖ ^ 2 =
      ∫ x, ⟪x - x₀, outwardNormal (Ω : Set E) x⟫ * ‖u x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) -
        2 * ∫ x in Ω, ⟪u x, fderiv ℝ u x (x - x₀)⟫ := by
  obtain ⟨w, h1, h2, h3⟩ := exists_wkpSpace_of_contDiffOn hΩ hb hΩO hu
  have h := hΩ.finrank_mul_setIntegral_norm_sq_eq hb x₀ w
  have e₁ : ∫ x in Ω, ‖w x‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 :=
    integral_congr_ae (h1.mono fun x hx ↦ by simp only [hx])
  have e₂ : ∫ x, ⟪x - x₀, outwardNormal (Ω : Set E) x⟫ * ‖trace volume Ω 2 H w x‖ ^ 2
      ∂boundaryMeasure (Ω : Set E) =
      ∫ x, ⟪x - x₀, outwardNormal (Ω : Set E) x⟫ * ‖u x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) :=
    integral_congr_ae (h3.mono fun x hx ↦ by simp only [hx])
  have e₃ : ∫ x in Ω, ⟪w x, weakFDeriv volume Ω w x (x - x₀)⟫ =
      ∫ x in Ω, ⟪u x, fderiv ℝ u x (x - x₀)⟫ :=
    integral_congr_ae ((h1.and h2).mono fun x hx ↦ by simp only [hx.1, hx.2])
  rwa [e₁, e₂, e₃] at h

/-- **The trace Poincaré inequality with explicit constants**, classical form: for `u` of class
`C¹` on a set containing `closure Ω` and `‖x - x₀‖ ≤ R` on `closure Ω`,
`∫_Ω ‖u‖² ≤ (2R/n) ∫_{∂Ω} ‖u‖² dσ + (4R²/n²) ∫_Ω ‖Du‖²`. -/
theorem HasCkBoundary.setIntegral_norm_sq_le_of_contDiffOn [Nontrivial E]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {x₀ : E} {R : ℝ}
    (hR : ∀ x ∈ closure (Ω : Set E), ‖x - x₀‖ ≤ R) {O : Set E}
    (hΩO : closure (Ω : Set E) ⊆ O) {u : E → H} (hu : ContDiffOn ℝ 1 u O) :
    ∫ x in Ω, ‖u x‖ ^ 2 ≤
      2 * R / finrank ℝ E * ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) +
        4 * R ^ 2 / (finrank ℝ E) ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 := by
  obtain ⟨w, h1, h2, h3⟩ := exists_wkpSpace_of_contDiffOn hΩ hb hΩO hu
  have h := hΩ.setIntegral_norm_sq_le_trace hb hR w
  have e₁ : ∫ x in Ω, ‖w x‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 :=
    integral_congr_ae (h1.mono fun x hx ↦ by simp only [hx])
  have e₂ : ∫ x, ‖trace volume Ω 2 H w x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) =
      ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) :=
    integral_congr_ae (h3.mono fun x hx ↦ by simp only [hx])
  have e₃ : ∫ x in Ω, ‖weakFDeriv volume Ω w x‖ ^ 2 = ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 :=
    integral_congr_ae (h2.mono fun x hx ↦ by simp only [hx])
  rwa [e₁, e₂, e₃] at h

/-- **The trace Poincaré inequality**, existence form: on a bounded open set with `C¹` boundary
there is `C ≥ 0`, depending only on `Ω`, with `∫_Ω ‖u‖² ≤ C (∫_{∂Ω} ‖u‖² dσ + ∫_Ω ‖Du‖²)` for
every `u` of class `C¹` on a set containing `closure Ω`. -/
theorem HasCkBoundary.exists_setIntegral_norm_sq_le_of_contDiffOn [Nontrivial E]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → H) (O : Set E), closure (Ω : Set E) ⊆ O →
      ContDiffOn ℝ 1 u O → ∫ x in Ω, ‖u x‖ ^ 2 ≤
        C * (∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (Ω : Set E) + ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2) := by
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall (0 : E)
  set R' := max R 0
  have hR' : ∀ x ∈ closure (Ω : Set E), ‖x - 0‖ ≤ R' := fun x hx ↦ by
    rw [sub_zero, ← dist_zero_right]
    exact (hR hx).trans (le_max_left _ _)
  refine ⟨max (2 * R' / finrank ℝ E) (4 * R' ^ 2 / (finrank ℝ E) ^ 2),
    le_max_of_le_right (by positivity), fun u O hΩO hu ↦ ?_⟩
  refine (hΩ.setIntegral_norm_sq_le_of_contDiffOn hb hR' hΩO hu).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (integral_nonneg fun x ↦ sq_nonneg _)) (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (integral_nonneg fun x ↦ sq_nonneg _))

/-- **The Dirichlet Poincaré inequality with the explicit constant `4R²/n²`**, classical form:
for `u` of class `C¹` on a set containing `closure Ω`, vanishing on `∂Ω`, and
`‖x - x₀‖ ≤ R` on `closure Ω`, `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²`. -/
theorem HasCkBoundary.setIntegral_norm_sq_le_of_contDiffOn_of_eqOn_zero [Nontrivial E]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {x₀ : E} {R : ℝ}
    (hR : ∀ x ∈ closure (Ω : Set E), ‖x - x₀‖ ≤ R) {O : Set E}
    (hΩO : closure (Ω : Set E) ⊆ O) {u : E → H} (hu : ContDiffOn ℝ 1 u O)
    (hu0 : ∀ x ∈ frontier (Ω : Set E), u x = 0) :
    ∫ x in Ω, ‖u x‖ ^ 2 ≤ 4 * R ^ 2 / (finrank ℝ E) ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 := by
  have h := hΩ.setIntegral_norm_sq_le_of_contDiffOn hb hR hΩO hu
  rwa [integral_eq_zero_of_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ by
    simp [hu0 x hx]), mul_zero, zero_add] at h

/-- **The Dirichlet Poincaré inequality**, existence form: on a bounded open set with `C¹`
boundary there is `C > 0`, depending only on `Ω`, with `∫_Ω ‖u‖² ≤ C ∫_Ω ‖Du‖²` for every `u` of
class `C¹` on a set containing `closure Ω` vanishing on `∂Ω`. -/
theorem HasCkBoundary.exists_setIntegral_norm_sq_le_of_eqOn_zero [Nontrivial E]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → H) (O : Set E), closure (Ω : Set E) ⊆ O →
      ContDiffOn ℝ 1 u O → (∀ x ∈ frontier (Ω : Set E), u x = 0) →
        ∫ x in Ω, ‖u x‖ ^ 2 ≤ C * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall (0 : E)
  set R' := max R 1
  have hR' : ∀ x ∈ closure (Ω : Set E), ‖x - 0‖ ≤ R' := fun x hx ↦ by
    rw [sub_zero, ← dist_zero_right]
    exact (hR hx).trans (le_max_left _ _)
  have hR0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  exact ⟨4 * R' ^ 2 / (finrank ℝ E) ^ 2, by positivity, fun u O hΩO hu hu0 ↦
    hΩ.setIntegral_norm_sq_le_of_contDiffOn_of_eqOn_zero hb hR' hΩO hu hu0⟩

/-! ### The trace inequality from a transversal field -/

/-- **Young's inequality** in the form used for traces: `p a^{p-1} b ≤ (p - 1) a^p + b^p` for
`a, b ≥ 0` and `p ≥ 1`. -/
theorem mul_rpow_sub_one_mul_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    p * a ^ (p - 1) * b ≤ (p - 1) * a ^ p + b ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
    (p₁ := a ^ p) (p₂ := b ^ p) (div_nonneg (by linarith) hp0.le) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  rw [← Real.rpow_mul ha, show p * ((p - 1) / p) = p - 1 by field_simp, one_div,
    Real.rpow_rpow_inv hb hp0.ne'] at h
  have := mul_le_mul_of_nonneg_left h hp0.le
  calc p * a ^ (p - 1) * b = p * (a ^ (p - 1) * b) := by ring
    _ ≤ p * ((p - 1) / p * a ^ p + p⁻¹ * b ^ p) := this
    _ = (p - 1) * a ^ p + b ^ p := by field_simp

/-- **The divergence identity for `W^{1,1}` functions continuous up to the boundary**: for
`w ∈ W^{1,1}(Ω)` continuous on `closure Ω` and a vector field `α` of class `C¹` near
`closure Ω`, `∫_{∂Ω} ⟪α, ν⟫ w dσ = ∫_Ω Dw(α) + ∫_Ω div α · w`. -/
private theorem setIntegral_inner_mul_eq_of_memWkp (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O)
    {α : E → E} (hα : ContDiffOn ℝ 1 α O) {w : E → ℝ} (hw : MemWkp volume Ω 1 1 w)
    (hwc : ContinuousOn w (closure (Ω : Set E))) :
    ∫ x, ⟪α x, outwardNormal (Ω : Set E) x⟫ * w x ∂boundaryMeasure (Ω : Set E) =
      (∫ x in Ω, weakFDeriv volume Ω w x (α x)) +
        ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * w x := by
  have h := hΩ.setIntegral_weakFDeriv_field_eq hb one_ne_top hO hΩO hα (WkpSpace.ofMemWkp hw)
  have hT := trace_ae_eq_of_continuousOn (hΩ.hasLipschitzBoundary le_rfl) hb one_ne_top hwc
    (WkpSpace.coeFn_ofMemWkp hw)
  have e₁ : ∫ x in Ω, weakFDeriv volume Ω (WkpSpace.ofMemWkp hw) x (α x) =
      ∫ x in Ω, weakFDeriv volume Ω w x (α x) :=
    integral_congr_ae ((weakFDeriv_congr_ae (WkpSpace.coeFn_ofMemWkp hw)).mono fun x hx ↦ by
      simp only [hx])
  have e₂ : ∫ x, ⟪α x, outwardNormal (Ω : Set E) x⟫ • trace volume Ω 1 ℝ (WkpSpace.ofMemWkp hw) x
      ∂boundaryMeasure (Ω : Set E) =
      ∫ x, ⟪α x, outwardNormal (Ω : Set E) x⟫ * w x ∂boundaryMeasure (Ω : Set E) :=
    integral_congr_ae (hT.mono fun x hx ↦ by simp only [hx, smul_eq_mul])
  have e₃ : ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) • WkpSpace.ofMemWkp hw x =
      ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * w x :=
    integral_congr_ae ((WkpSpace.coeFn_ofMemWkp hw).mono fun x hx ↦ by
      simp only [hx, smul_eq_mul])
  rw [e₁, e₂, e₃] at h
  linarith

/-- The pointwise bound for the weak differential of `|u|^p`, `u` of class `C¹` near
`closure Ω`, `p ≥ 1`: `|u|^p ∈ W^{1,1}(Ω)` and `‖D|u|^p‖ ≤ p |u|^{p-1} ‖Du‖` a.e. on `Ω`. -/
private theorem memWkp_abs_rpow (hb : IsBounded (Ω : Set E)) {O : Set E} (hO : IsOpen O)
    (hΩO : closure (Ω : Set E) ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u O) {p : ℝ}
    (hp : 1 ≤ p) : MemWkp volume Ω 1 1 (fun x ↦ |u x| ^ p) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖weakFDeriv volume Ω (fun x ↦ |u x| ^ p) x‖ ≤
        p * |u x| ^ (p - 1) * ‖fderiv ℝ u x‖ := by
  have hΩO' : (Ω : Set E) ⊆ O := subset_closure.trans hΩO
  have hu1 : MemWkp volume Ω 1 1 u := memWkp_of_contDiffOn_closure hb.isCompact_closure
    (hu.mono hΩO)
  have hDu := weakFDeriv_ae_eq_fderiv (μ := volume) (Ω := Ω) (hu.mono hΩO')
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    refine ⟨hu1.abs, ?_⟩
    filter_upwards [hu1.weakFDeriv_abs, hDu] with x h1 h2
    rw [h1, h2, norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs]
    rcases Real.sign_apply_eq (u x) with h | h | h <;> simp [h]
  · have hG : ContDiff ℝ 1 (fun t : ℝ ↦ ‖t‖ ^ p) := contDiff_norm_rpow hp1
    have hw : ContDiffOn ℝ 1 (fun x ↦ |u x| ^ p) O := by
      simpa [Real.norm_eq_abs, Function.comp_def] using hG.comp_contDiffOn hu
    refine ⟨memWkp_of_contDiffOn_closure hb.isCompact_closure (hw.mono hΩO), ?_⟩
    filter_upwards [weakFDeriv_ae_eq_fderiv (μ := volume) (Ω := Ω) (hw.mono hΩO'),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 hx
    rw [h1]
    have hux : HasFDerivAt u (fderiv ℝ u x) x :=
      ((hu.contDiffAt (hO.mem_nhds (hΩO' hx))).differentiableAt one_ne_zero).hasFDerivAt
    have hc : HasFDerivAt (fun x ↦ |u x| ^ p)
        ((fderiv ℝ (fun t : ℝ ↦ ‖t‖ ^ p) (u x)).comp (fderiv ℝ u x)) x := by
      have := ((hG.differentiable one_ne_zero) (u x)).hasFDerivAt.comp x hux
      simpa [Function.comp_def, Real.norm_eq_abs] using this
    rw [hc.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_fderiv_norm_id_rpow _ hp1, Real.norm_eq_abs]

/-- **The trace inequality from a transversal field, with explicit constant** (Evans, Chapter 5,
Problem 7): on a bounded open set with `C¹` boundary, let `α` be a vector field of class `C¹` on
an open set containing `closure Ω` with `⟪α, ν⟫ ≥ 1` on `∂Ω`, `‖α‖ ≤ A` and `|div α| ≤ D` on `Ω`.
Then for `1 ≤ p` and every real `u` of class `C¹` near `closure Ω`,
`∫_{∂Ω} |u|^p dσ ≤ (p A + D) ∫_Ω (‖Du‖^p + |u|^p)`. -/
theorem HasCkBoundary.integral_abs_rpow_le_of_transversal (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O)
    {α : E → E} (hα : ContDiffOn ℝ 1 α O)
    (hαν : ∀ x ∈ frontier (Ω : Set E), 1 ≤ ⟪α x, outwardNormal (Ω : Set E) x⟫) {A D : ℝ}
    (hA : ∀ x ∈ (Ω : Set E), ‖α x‖ ≤ A)
    (hD : ∀ x ∈ (Ω : Set E), |LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E)| ≤ D) {p : ℝ}
    (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u O) :
    ∫ x, |u x| ^ p ∂boundaryMeasure (Ω : Set E) ≤
      (p * A + D) * ∫ x in Ω, (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
  have := (hΩ.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hΩO' : (Ω : Set E) ⊆ O := subset_closure.trans hΩO
  have hfr : frontier (Ω : Set E) ⊆ O := frontier_subset_closure.trans hΩO
  obtain ⟨hw, hDw⟩ := memWkp_abs_rpow hb hO hΩO hu hp
  have hwc : ContinuousOn (fun x ↦ |u x| ^ p) O :=
    (hu.continuousOn.abs).rpow_const fun _ _ ↦ Or.inr hp0.le
  have hid := setIntegral_inner_mul_eq_of_memWkp hΩ hb hO hΩO hα hw (hwc.mono hΩO)
  have htr : Continuous fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) :=
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hint : ∀ {k : E → ℝ}, ContinuousOn k O → IntegrableOn k (Ω : Set E) := fun hk ↦
    ((hk.mono hΩO).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hL := hΩ.hasLipschitzBoundary le_rfl
  have hfrm := isClosed_frontier (s := (Ω : Set E)).measurableSet
  -- the boundary side
  have hB : ∫ x, |u x| ^ p ∂boundaryMeasure (Ω : Set E) ≤
      ∫ x, ⟪α x, outwardNormal (Ω : Set E) x⟫ * |u x| ^ p ∂boundaryMeasure (Ω : Set E) := by
    refine integral_mono_ae (memLp_one_iff_integrable.1 (hL.memLp_boundaryMeasure hb
      (hwc.mono hfr) 1)) ?_ (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦
        le_mul_of_one_le_left (by positivity) (hαν x hx))
    refine (memLp_one_iff_integrable.1 (hL.memLp_boundaryMeasure hb
      ((hα.continuousOn.mono hfr).norm.mul (hwc.mono hfr)) 1)).mono' ?_
      (Eventually.of_forall fun x ↦ ?_)
    · exact (((hα.continuousOn.mono hfr).aestronglyMeasurable hfrm).inner
        (hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable).mul
        ((hwc.mono hfr).aestronglyMeasurable hfrm)
    · rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ |u x| ^ p)]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_outwardNormal_le_one x))) (by positivity)
  -- the volume side
  have hi₁ : Integrable (fun x ↦ weakFDeriv volume Ω (fun x ↦ |u x| ^ p) x (α x))
      (volume.restrict (Ω : Set E)) := by
    refine memLp_one_iff_integrable.1 (memLp_bilin_of_bound_right
      (ContinuousLinearMap.apply ℝ ℝ).flip (hw.memLp_weakFDeriv le_rfl)
      ((hα.continuousOn.mono hΩO').aestronglyMeasurable Ω.isOpen.measurableSet) (M := A)
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hA))
  have hi₂ : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * |u x| ^ p)
      (Ω : Set E) :=
    hint ((htr.comp_continuousOn (hα.continuousOn_fderiv_of_isOpen hO le_rfl)).mul hwc)
  have hi₃ : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ p + |u x| ^ p) (Ω : Set E) :=
    hint (((hu.continuousOn_fderiv_of_isOpen hO le_rfl).norm.rpow_const fun _ _ ↦
      Or.inr hp0.le).add hwc)
  have hV : (∫ x in Ω, weakFDeriv volume Ω (fun x ↦ |u x| ^ p) x (α x)) +
      ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * |u x| ^ p ≤
      (p * A + D) * ∫ x in Ω, (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
    rw [← integral_add hi₁ hi₂, ← integral_const_mul]
    refine integral_mono_ae (hi₁.add hi₂) (hi₃.const_mul _) ?_
    filter_upwards [hDw, ae_restrict_mem Ω.isOpen.measurableSet] with x h1 hx
    set a := |u x|
    set b := ‖fderiv ℝ u x‖
    have ha : 0 ≤ a := abs_nonneg _
    have hb' : 0 ≤ b := norm_nonneg _
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x hx)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD x hx)
    have h2 : weakFDeriv volume Ω (fun x ↦ |u x| ^ p) x (α x) ≤
        A * ((p - 1) * a ^ p + b ^ p) := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine ((weakFDeriv volume Ω _ x).le_opNorm _).trans ?_
      calc ‖weakFDeriv volume Ω (fun x ↦ |u x| ^ p) x‖ * ‖α x‖ ≤ (p * a ^ (p - 1) * b) * A :=
            mul_le_mul h1 (hA x hx) (norm_nonneg _) (by positivity)
        _ ≤ ((p - 1) * a ^ p + b ^ p) * A :=
            mul_le_mul_of_nonneg_right (mul_rpow_sub_one_mul_le ha hb' hp) hA0
        _ = _ := mul_comm _ _
    have h3 : LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * a ^ p ≤ D * a ^ p :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hD x hx)) (by positivity)
    have hap : 0 ≤ a ^ p := by positivity
    have hbp : 0 ≤ b ^ p := by positivity
    have hp1 : 0 ≤ p - 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hp1 hA0) hbp, mul_nonneg hA0 hap, mul_nonneg hD0 hbp]
  linarith [hB, hid, hV]

/-! ### Spheres -/

/-- **The sphere identity**: for `u` of class `C¹` on a set containing `closedBall c r`,
`r > 0`, `∫_{∂B} ‖u‖² dσ = r⁻¹ (n ∫_B ‖u‖² + 2 ∫_B ⟪u, Du(x - c)⟫)`, `B = ball c r`. -/
theorem setIntegral_sphere_norm_sq_eq {c : E} {r : ℝ} (hr : 0 < r) {O : Set E}
    (hBO : closedBall c r ⊆ O) {u : E → H} (hu : ContDiffOn ℝ 1 u O) :
    ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball c r) =
      r⁻¹ * ((finrank ℝ E : ℝ) * (∫ x in ball c r, ‖u x‖ ^ 2) +
        2 * ∫ x in ball c r, ⟪u x, fderiv ℝ u x (x - c)⟫) := by
  have h := HasCkBoundary.finrank_mul_setIntegral_norm_sq_eq_of_contDiffOn
    (Ω := ⟨ball c r, isOpen_ball⟩) (hasCkBoundary_ball c r 1) isBounded_ball c
    (by rwa [Opens.coe_mk, closure_ball c hr.ne']) hu
  have hb : ∫ x, ⟪x - c, outwardNormal (ball c r) x⟫ * ‖u x‖ ^ 2 ∂boundaryMeasure (ball c r) =
      r * ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball c r) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
    rw [frontier_ball c hr.ne'] at hx
    have hxc : ‖x - c‖ = r := by rwa [mem_sphere, dist_eq_norm] at hx
    simp only [outwardNormal_ball hr hx, inner_smul_right, real_inner_self_eq_norm_sq, hxc]
    field_simp
  simp only [Opens.coe_mk] at h
  rw [hb] at h
  field_simp
  linarith

/-- **The trace inequality on spheres**: for `u` of class `C¹` on an open set containing
`closedBall c r`, `r > 0`, `∫_{∂B} ‖u‖² dσ ≤ (n / r + 1) ∫_B ‖u‖² + ∫_B ‖Du‖²`; on the unit
ball, `∫_{∂B} ‖u‖² dσ ≤ (n + 1) ∫_B (‖u‖² + ‖Du‖²)`. -/
theorem setIntegral_sphere_norm_sq_le {c : E} {r : ℝ} (hr : 0 < r) {O : Set E} (hO : IsOpen O)
    (hBO : closedBall c r ⊆ O) {u : E → H} (hu : ContDiffOn ℝ 1 u O) :
    ∫ x, ‖u x‖ ^ 2 ∂boundaryMeasure (ball c r) ≤
      ((finrank ℝ E : ℝ) / r + 1) * (∫ x in ball c r, ‖u x‖ ^ 2) +
        ∫ x in ball c r, ‖fderiv ℝ u x‖ ^ 2 := by
  rw [setIntegral_sphere_norm_sq_eq hr hBO hu]
  have hint : ∀ {k : E → ℝ}, ContinuousOn k O → IntegrableOn k (ball c r) := fun hk ↦
    ((hk.mono hBO).integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hDu := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  have hu2 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (ball c r) := hint (hu.continuousOn.norm.pow 2)
  have hD2 : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (ball c r) := hint (hDu.norm.pow 2)
  have hI : IntegrableOn (fun x ↦ ⟪u x, fderiv ℝ u x (x - c)⟫) (ball c r) :=
    hint (hu.continuousOn.inner (hDu.clm_apply (continuousOn_id.sub continuousOn_const)))
  have hJ : 2 * ∫ x in ball c r, ⟪u x, fderiv ℝ u x (x - c)⟫ ≤
      r * ((∫ x in ball c r, ‖u x‖ ^ 2) + ∫ x in ball c r, ‖fderiv ℝ u x‖ ^ 2) := by
    rw [← integral_add hu2 hD2, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (hI.const_mul 2) ((hu2.add hD2).const_mul r)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
    have hxc : ‖x - c‖ ≤ r := by
      rw [mem_ball, dist_eq_norm] at hx
      exact hx.le
    have h1 : ⟪u x, fderiv ℝ u x (x - c)⟫ ≤ ‖u x‖ * (‖fderiv ℝ u x‖ * r) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (((fderiv ℝ u x).le_opNorm
        _).trans (mul_le_mul_of_nonneg_left hxc (norm_nonneg _))) (norm_nonneg _))
    nlinarith [sq_nonneg (‖u x‖ - ‖fderiv ℝ u x‖), norm_nonneg (u x),
      norm_nonneg (fderiv ℝ u x)]
  rw [mul_add, ← mul_assoc, inv_mul_eq_div]
  have hr' : r⁻¹ * (2 * ∫ x in ball c r, ⟪u x, fderiv ℝ u x (x - c)⟫) ≤
      (∫ x in ball c r, ‖u x‖ ^ 2) + ∫ x in ball c r, ‖fderiv ℝ u x‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hr]
    exact hJ
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith [hr']

end PDEResLib
