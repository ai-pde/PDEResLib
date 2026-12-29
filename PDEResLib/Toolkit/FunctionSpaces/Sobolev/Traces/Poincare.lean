import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.Kernel
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Poincare

/-!
# Poincaré inequalities with traces

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`,
`n = dim E ≥ 1`, `1 ≤ p < ∞`, and `Ω ⊆ E` a bounded set with Lipschitz boundary and boundary
measure `σ = boundaryMeasure Ω`. This file proves the Poincaré inequalities involving boundary
values. Statements about `W^{1,p}(Ω; F)` and traces take `E` an inner-product space, as the
bundled Sobolev spaces do.

## Main results

* `PDEResLib.HasLipschitzBoundary.finrank_mul_setIntegral_norm_sq_eq`: the identity
  `n ∫_Ω ‖u‖² = -2 ∫_Ω ⟪u, Du (x - x₀)⟫` for `C¹` functions `u` with values in an inner-product
  space vanishing on `∂Ω` (the divergence of `‖u‖² (x - x₀)` integrates to `0`).
* `PDEResLib.HasLipschitzBoundary.setIntegral_norm_sq_le_of_eq_zero`,
  `PDEResLib.HasLipschitzBoundary.setIntegral_norm_sq_le_of_contDiffOn`: the **Dirichlet Poincaré
  inequality with the constant `4R²/n²`**: `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²` for `Ω ⊆ closedBall x₀ R`
  and `u` `C¹` near `closure Ω` vanishing on `∂Ω`;
  `PDEResLib.HasLipschitzBoundary.exists_setIntegral_norm_sq_le_of_contDiffOn`: existence form.
* `PDEResLib.MemWkpZero.eLpNorm_two_le_of_subset_closedBall`: the same constant on
  `W₀^{1,2}(Ω; F)` for every open `Ω ⊆ closedBall x₀ R`, `‖f‖_{L²} ≤ (2R/n) ‖Df‖_{L²}`;
  `PDEResLib.HasLipschitzBoundary.eLpNorm_two_le_of_trace_eq_zero`: for zero trace.
* `PDEResLib.HasLipschitzBoundary.exists_norm_toLp_le_derivLp_add_trace`,
  `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv_add_trace`: the
  **trace Poincaré inequality** `‖u‖_{Lᵖ(Ω)} ≤ C (‖Du‖_{Lᵖ(Ω)} + ‖trace u‖_{Lᵖ(σ)})` on
  `W^{1,p}(Ω; F)`, `F` finite-dimensional, on every bounded Lipschitz domain (connected or not);
  `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_of_contDiffOn`: its form for `C¹` functions.
* `PDEResLib.HasLipschitzBoundary.exists_norm_sq_le_derivLp_sq_add_trace_sq`,
  `PDEResLib.HasLipschitzBoundary.exists_norm_toLp_sq_le_derivLp_sq_add_trace_sq`: the `H¹` forms
  `‖u‖²_{H¹} ≤ C (‖Du‖²_{L²} + ‖trace u‖²_{L²(σ)})` (coercivity for Robin and Neumann problems).
* `PDEResLib.WkpSpace.toLp_eq_zero_of_trace_eq_zero_of_derivLp_eq_zero`: zero trace and zero
  differential force `u = 0` (any Banach space `F`, no connectedness).
* `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_of_trace_ae_eq_zero`,
  `PDEResLib.IsTrace.exists_eLpNorm_le_of_ae_eq_zero`: **Poincaré inequality with zero trace on a
  part `Γ` of the boundary** of positive boundary measure, on bounded connected Lipschitz domains.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D4 and wave T2b.
* The Dirichlet constant: `V = ‖u‖² (x - x₀)` is `C¹` and vanishes on `∂Ω`, so `∫_Ω div V = 0`
  by the Gauss–Green inequality (`HasLipschitzBoundary.setIntegral_divergence_eq_zero`), and
  `div V = n ‖u‖² + 2 ⟪u, Du (x - x₀)⟫`; then `2 ab R ≤ (n/2) a² + (2R²/n) b²`. No normal is used.
* The trace Poincaré inequality is proved by compactness (Rellich–Kondrachov on Lipschitz
  domains, so `F` is finite-dimensional): a normalized sequence with `Du → 0` and `trace u → 0`
  has a subsequence converging in `W^{1,p}(Ω)` to some `w` with `Dw = 0` and `trace w = 0`. By
  `W₀^{1,p} = ker trace` (`Traces/Kernel.lean`) the zero extension of `w` has zero weak
  differential on `E`, so it is constant on `E`; it vanishes outside the bounded `Ω`, hence
  `w = 0`. No connectedness of `Ω` is needed.
* The `W₀^{1,2}` form of the Dirichlet constant applies the identity on a ball containing `Ω` to
  test functions of `Ω` and extends by density
  (`MemWkpZero.eLpNorm_le_of_forall_testFunction_fderiv`); no regularity of `∂Ω` is needed.
* The zero-trace Poincaré inequality is the Poincaré inequality on the closed subspace
  `{u | trace u = 0 σ-a.e. on Γ}`
  (`WkpSpace.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed`): a constant in it is `0` by
  the restriction property and `σ(Γ) > 0`.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology TopologicalSpace
  Distributions
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The Dirichlet Poincaré inequality with the constant `4R²/n²` -/

section Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The divergence of `‖u‖² (x - x₀)` is `n ‖u‖² + 2 ⟪u, Du (x - x₀)⟫`. -/
private theorem trace_fderiv_norm_sq_smul {u : E → F} {x : E} (hu : DifferentiableAt ℝ u x)
    (x₀ : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ‖u y‖ ^ 2 • (y - x₀)) x : E →ₗ[ℝ] E) =
      finrank ℝ E * ‖u x‖ ^ 2 + 2 * ⟪u x, fderiv ℝ u x (x - x₀)⟫ := by
  have h := hu.hasFDerivAt.norm_sq.smul ((hasFDerivAt_id x).sub_const x₀)
  rw [show (fun y ↦ ‖u y‖ ^ 2 • (y - x₀)) = ((fun x ↦ ‖u x‖ ^ 2) • fun x ↦ id x - x₀) from
    rfl, h.fderiv]
  simp [LinearMap.trace_id, LinearMap.trace_smulRight, mul_comm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A property holding on `closure Ω` holds a.e. on `Ω`. -/
private theorem ae_restrict_of_forall_mem_closure {P : E → Prop}
    (h : ∀ x ∈ closure Ω, P x) : ∀ᵐ x ∂μ.restrict Ω, P x :=
  ae_restrict_of_ae_restrict_of_subset subset_closure
    ((ae_restrict_iff' isClosed_closure.measurableSet).2 (Eventually.of_forall h))

omit [μ.IsAddHaarMeasure] in
/-- A continuous function is integrable on a bounded set. -/
private theorem integrable_of_continuous [IsFiniteMeasureOnCompacts μ]
    (hb : IsBounded Ω) {g : E → ℝ} (hg : Continuous g) :
    Integrable g (μ.restrict Ω) :=
  (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- **The `L²` identity for functions vanishing on the boundary**: on a bounded Lipschitz domain,
`n ∫_Ω ‖u‖² = -2 ∫_Ω ⟪u, Du (x - x₀)⟫` for every `C¹` function `u` with values in a real
inner-product space vanishing on `∂Ω`, and every `x₀`. -/
theorem HasLipschitzBoundary.finrank_mul_setIntegral_norm_sq_eq (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) {u : E → F} (hu : ContDiff ℝ 1 u) (hu0 : ∀ x ∈ frontier Ω, u x = 0)
    (x₀ : E) :
    finrank ℝ E * ∫ x in Ω, ‖u x‖ ^ 2 ∂μ = -(2 * ∫ x in Ω, ⟪u x, fderiv ℝ u x (x - x₀)⟫ ∂μ) := by
  set V : E → E := fun y ↦ ‖u y‖ ^ 2 • (y - x₀)
  have hV : ContDiff ℝ 1 V := (hu.norm_sq ℝ).smul (contDiff_id.sub contDiff_const)
  have hU : Continuous fun x ↦ ‖u x‖ ^ 2 := (hu.continuous.norm.pow 2 :)
  have h0 := h.setIntegral_divergence_eq_zero μ hb hV fun x hx ↦ by simp [V, hu0 x hx]
  have hDu : Continuous fun x ↦ ⟪u x, fderiv ℝ u x (x - x₀)⟫ :=
    hu.continuous.inner (((hu.continuous_fderiv one_ne_zero).clm_apply
      (continuous_id.sub continuous_const)))
  rw [integral_congr_ae (Eventually.of_forall fun x ↦
    trace_fderiv_norm_sq_smul (hu.differentiable one_ne_zero x) x₀),
    integral_add ((integrable_of_continuous μ hb (hU)).const_mul _)
      ((integrable_of_continuous μ hb hDu).const_mul _), integral_const_mul,
    integral_const_mul] at h0
  linarith

/-- The Dirichlet Poincaré inequality, assuming `‖x - x₀‖ ≤ R` only where `u x ≠ 0`. -/
private theorem HasLipschitzBoundary.setIntegral_norm_sq_le_aux [Nontrivial E]
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) {u : E → F} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ x ∈ frontier Ω, u x = 0) {x₀ : E} {R : ℝ}
    (hR : ∀ x ∈ closure Ω, u x ≠ 0 → ‖x - x₀‖ ≤ R) :
    ∫ x in Ω, ‖u x‖ ^ 2 ∂μ ≤
      4 * R ^ 2 / (finrank ℝ E : ℝ) ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 finrank_pos
  have hid := h.finrank_mul_setIntegral_norm_sq_eq μ hb hu hu0 x₀
  have hDu : Continuous fun x ↦ ⟪u x, fderiv ℝ u x (x - x₀)⟫ :=
    hu.continuous.inner (((hu.continuous_fderiv one_ne_zero).clm_apply
      (continuous_id.sub continuous_const)))
  have hD : Continuous fun x ↦ ‖fderiv ℝ u x‖ := (hu.continuous_fderiv one_ne_zero).norm
  have hU : Continuous fun x ↦ ‖u x‖ ^ 2 := (hu.continuous.norm.pow 2 :)
  have hD2 : Continuous fun x ↦ ‖fderiv ℝ u x‖ ^ 2 := (hD.pow 2 :)
  -- `-2 ⟪u, Du (x - x₀)⟫ ≤ (n/2) ‖u‖² + (2R²/n) ‖Du‖²` on `closure Ω`
  have hpt : ∀ᵐ x ∂μ.restrict Ω, -(2 * ⟪u x, fderiv ℝ u x (x - x₀)⟫) ≤
      n / 2 * ‖u x‖ ^ 2 + 2 * R ^ 2 / n * ‖fderiv ℝ u x‖ ^ 2 := by
    refine ae_restrict_of_forall_mem_closure μ fun x hx ↦ ?_
    by_cases hux : u x = 0
    · simp only [hux, inner_zero_left, mul_zero, neg_zero, norm_zero]
      positivity
    have h1 : |⟪u x, fderiv ℝ u x (x - x₀)⟫| ≤ ‖u x‖ * (‖fderiv ℝ u x‖ * R) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR x hx hux)
          (norm_nonneg _))) (norm_nonneg _))
    have h2 : 0 ≤ (n * ‖u x‖ - 2 * R * ‖fderiv ℝ u x‖) ^ 2 / (2 * n) := by positivity
    have h3 : n / 2 * ‖u x‖ ^ 2 + 2 * R ^ 2 / n * ‖fderiv ℝ u x‖ ^ 2 -
        2 * (‖u x‖ * (‖fderiv ℝ u x‖ * R)) =
        (n * ‖u x‖ - 2 * R * ‖fderiv ℝ u x‖) ^ 2 / (2 * n) := by
      field_simp
      ring
    linarith [neg_abs_le ⟪u x, fderiv ℝ u x (x - x₀)⟫]
  have hint := integral_mono_ae ((integrable_of_continuous μ hb hDu).const_mul 2).neg
    (((integrable_of_continuous μ hb (hU)).const_mul _).add
      ((integrable_of_continuous μ hb hD2).const_mul _)) hpt
  simp only [Pi.neg_apply, Pi.add_apply] at hint
  rw [integral_neg, integral_const_mul, integral_add
    ((integrable_of_continuous μ hb (hU)).const_mul _)
    ((integrable_of_continuous μ hb hD2).const_mul _), integral_const_mul,
    integral_const_mul, ← hid] at hint
  set A := ∫ x in Ω, ‖u x‖ ^ 2 ∂μ
  set B := ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂μ
  have hle : n / 2 * A ≤ 2 * R ^ 2 / n * B := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have e1 : A * n ^ 2 = n / 2 * A * (2 * n) := by field_simp
  have e2 : 2 * R ^ 2 / n * B * (2 * n) = 4 * R ^ 2 * B := by field_simp; ring
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- **Dirichlet Poincaré inequality with the constant `4R²/n²`**: on a bounded Lipschitz domain
`Ω ⊆ closedBall x₀ R` in `E`, `n = dim E ≥ 1`, `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²` for every `C¹`
function `u` with values in a real inner-product space vanishing on `∂Ω`. -/
theorem HasLipschitzBoundary.setIntegral_norm_sq_le_of_eq_zero [Nontrivial E]
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) {u : E → F} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ x ∈ frontier Ω, u x = 0) {x₀ : E} {R : ℝ} (hR : Ω ⊆ closedBall x₀ R) :
    ∫ x in Ω, ‖u x‖ ^ 2 ∂μ ≤
      4 * R ^ 2 / (finrank ℝ E : ℝ) ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
  h.setIntegral_norm_sq_le_aux μ hb hu hu0 fun _ hx _ ↦
    mem_closedBall_iff_norm.1 (closure_minimal hR isClosed_closedBall hx)

/-- **Dirichlet Poincaré inequality with the constant `4R²/n²`** for functions `C¹` on a
neighbourhood `O` of `closure Ω` (bounded Lipschitz `Ω ⊆ closedBall x₀ R`, `n = dim E ≥ 1`): if
`u` vanishes on `∂Ω`, then `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²`. -/
theorem HasLipschitzBoundary.setIntegral_norm_sq_le_of_contDiffOn [Nontrivial E]
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → F} (hu : ContDiffOn ℝ 1 u O)
    (hu0 : ∀ x ∈ frontier Ω, u x = 0) {x₀ : E} {R : ℝ} (hR : Ω ⊆ closedBall x₀ R) :
    ∫ x in Ω, ‖u x‖ ^ 2 ∂μ ≤
      4 * R ^ 2 / (finrank ℝ E : ℝ) ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  -- cut `u` off outside a neighbourhood of `closure Ω`
  obtain ⟨δ, hδ, hsub⟩ := hb.isCompact_closure.exists_cthickening_subset_open hO hΩO
  have hKO : cthickening (δ / 2) (closure Ω) ⊆ O :=
    (cthickening_mono (by linarith) _).trans hsub
  obtain ⟨χ, hχ, -, hχO, hχ1⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset hb.isCompact_closure.cthickening hO hKO
  set u' : E → F := fun x ↦ χ x • u x
  have hu' : ContDiff ℝ 1 u' := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ O
    · exact (hχ.of_le (by exact_mod_cast le_top)).contDiffAt.smul (hu.contDiffAt (hO.mem_nhds hx))
    · refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hx (hχO h')] with y hy
      simp [u', hy]
  have heq : ∀ x ∈ closure Ω, u' =ᶠ[𝓝 x] u := fun x hx ↦ by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (half_pos hδ) _ hx)]
      with y hy
    simp [u', hχ1 (thickening_subset_cthickening _ _ hy)]
  have h' := h.setIntegral_norm_sq_le_of_eq_zero μ hb hu' (fun x hx ↦ by
    rw [(heq x (frontier_subset_closure hx)).eq_of_nhds, hu0 x hx]) hR
  have e1 : ∫ x in Ω, ‖u' x‖ ^ 2 ∂μ = ∫ x in Ω, ‖u x‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_restrict_of_forall_mem_closure μ fun x hx ↦ by
      simp only [(heq x hx).eq_of_nhds])
  have e2 : ∫ x in Ω, ‖fderiv ℝ u' x‖ ^ 2 ∂μ = ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_restrict_of_forall_mem_closure μ fun x hx ↦ by
      simp only [(heq x hx).fderiv_eq])
  rwa [e1, e2] at h'

/-- **Dirichlet Poincaré inequality**, existence form (bounded Lipschitz `Ω`, `dim E ≥ 1`): there
is `C > 0` with `∫_Ω ‖u‖² ≤ C ∫_Ω ‖Du‖²` for every `u` with values in a real inner-product space
which is `C¹` on a neighbourhood of `closure Ω` and vanishes on `∂Ω`. -/
theorem HasLipschitzBoundary.exists_setIntegral_norm_sq_le_of_contDiffOn [Nontrivial E]
    (h : HasLipschitzBoundary Ω) (hb : IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → F) (O : Set E), IsOpen O → closure Ω ⊆ O →
      ContDiffOn ℝ 1 u O → (∀ x ∈ frontier Ω, u x = 0) →
        ∫ x in Ω, ‖u x‖ ^ 2 ∂μ ≤ C * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨4 * max R 1 ^ 2 / (finrank ℝ E : ℝ) ^ 2, div_pos (mul_pos four_pos
    (pow_pos (lt_max_of_lt_right one_pos) 2)) (pow_pos (Nat.cast_pos.2 finrank_pos) 2),
    fun u O hO hΩO hu hu0 ↦ h.setIntegral_norm_sq_le_of_contDiffOn μ hb hO hΩO hu hu0
      (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩

/-- The Dirichlet Poincaré inequality for test functions, `L²` form with the constant `2R/n`. -/
private theorem eLpNorm_testFunction_le [Nontrivial E] {Ω : Opens E} {x₀ : E} {R : ℝ}
    (hR : (Ω : Set E) ⊆ closedBall x₀ R) (hR0 : 0 ≤ R) (φ : 𝓓(Ω, F)) :
    eLpNorm φ 2 (μ.restrict Ω) ≤ ENNReal.ofReal (2 * R / finrank ℝ E) *
      eLpNorm (fderiv ℝ φ) 2 (μ.restrict Ω) := by
  set B := ball x₀ (R + 1)
  have hΩB : (Ω : Set E) ⊆ B := hR.trans (closedBall_subset_ball (by linarith))
  have hB : HasLipschitzBoundary B := (convex_ball x₀ _).hasLipschitzBoundary
    (by rw [isOpen_ball.interior_eq]; exact nonempty_ball.2 (by linarith))
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast le_top)
  have hφΩ : ∀ x, φ x ≠ 0 → x ∈ (Ω : Set E) := fun x hx ↦
    φ.tsupport_subset (subset_tsupport _ hx)
  have hmain := hB.setIntegral_norm_sq_le_aux μ isBounded_ball hφ (fun x hx ↦ by
      by_contra h0
      rw [isOpen_ball.frontier_eq] at hx
      exact hx.2 (hΩB (hφΩ x h0))) (x₀ := x₀) (R := R) fun x _ hx ↦
    mem_closedBall_iff_norm.1 (hR (hφΩ x hx))
  -- the integrals over `B` are integrals over `Ω`
  have e1 : ∫ x in B, ‖φ x‖ ^ 2 ∂μ = ∫ x in Ω, ‖φ x‖ ^ 2 ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hΩB fun x hx ↦ by
      have : φ x = 0 := by_contra fun h0 ↦ hx.2 (hφΩ x h0)
      simp [this]
  have e2 : ∫ x in B, ‖fderiv ℝ φ x‖ ^ 2 ∂μ = ∫ x in Ω, ‖fderiv ℝ φ x‖ ^ 2 ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hΩB fun x hx ↦ by
      have : fderiv ℝ φ x = 0 := Function.notMem_support.1 fun h0 ↦
        hx.2 (φ.tsupport_subset (support_fderiv_subset ℝ h0))
      simp [this]
  rw [e1, e2] at hmain
  -- to `L²` norms
  have hm1 : MemLp φ 2 (μ.restrict Ω) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hm2 : MemLp (fderiv ℝ φ) 2 (μ.restrict Ω) :=
    ((hφ.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).restrict _
  rw [hm1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hm2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : 0 ≤ ∫ x in Ω, ‖φ x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hB' : 0 ≤ ∫ x in Ω, ‖fderiv ℝ φ x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq (by positivity : 0 ≤ 2 * R / (finrank ℝ E : ℝ)), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt (hmain.trans_eq ?_)
  ring

/-- **Dirichlet Poincaré inequality on `W₀^{1,2}` with the constant `2R/n`**: if
`Ω ⊆ closedBall x₀ R` is open in `E`, `n = dim E ≥ 1`, then `‖f‖_{L²(Ω)} ≤ (2R/n) ‖Df‖_{L²(Ω)}`
for every `f ∈ W₀^{1,2}(Ω; F)`, `F` a real Hilbert space (`‖Df‖` the operator norm); i.e.
`∫_Ω ‖f‖² ≤ (4R²/n²) ∫_Ω ‖Df‖²`. -/
theorem MemWkpZero.eLpNorm_two_le_of_subset_closedBall [Nontrivial E] [CompleteSpace F]
    {Ω : Opens E} {f : E → F} (hf : MemWkpZero μ Ω 2 1 f) {x₀ : E} {R : ℝ}
    (hR : (Ω : Set E) ⊆ closedBall x₀ R) :
    eLpNorm f 2 (μ.restrict Ω) ≤ ENNReal.ofReal (2 * R / finrank ℝ E) *
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) 2 (μ.restrict Ω) := by
  rcases (Ω : Set E).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · simp [he]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (mem_closedBall_iff_norm.1 (hR hy))
  exact hf.eLpNorm_le_of_forall_testFunction_fderiv one_le_two
    (Measure.AbsolutelyContinuous.refl _) (Real.toNNReal (2 * R / finrank ℝ E))
    (eLpNorm_testFunction_le μ hR hR0)

end Dirichlet

/-! ### The trace Poincaré inequality -/

section TracePoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [μ.IsAddHaarMeasure] in
/-- The norm of `W^{1,p}` is at most `‖u‖_{Lᵖ} + ‖Du‖_{Lᵖ}`. -/
private theorem WkpSpace.norm_le_norm_toLp_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (u : WkpSpace μ Ω p 1 F) :
    ‖u‖ ≤ ‖u.toLp‖ + ‖WkpSpace.derivLp 1 le_rfl u‖ := by
  refine (PiLp.norm_le_sum_norm (WkpSpace.toPiLp μ Ω p 1 F u)).trans_eq ?_
  rw [Fin.sum_univ_two, WkpSpace.toPiLp_apply, WkpSpace.toPiLp_apply]
  exact congrArg₂ (· + ·) (WkpSpace.norm_derivLp_zero u) rfl

/-- **A function with zero trace and zero differential vanishes** (bounded Lipschitz `Ω`,
`dim E ≥ 1`, `1 ≤ p < ∞`, any Banach space `F`): its zero extension has zero weak differential
on `E`, so it is constant, and it vanishes outside the bounded set `Ω`. -/
theorem WkpSpace.toLp_eq_zero_of_trace_eq_zero_of_derivLp_eq_zero [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {w : WkpSpace μ Ω p 1 F} (ht : trace μ Ω p F w = 0)
    (hd : WkpSpace.derivLp 1 le_rfl w = 0) : w.toLp = 0 := by
  have hmΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  -- the weak differential vanishes
  have hD : ∀ᵐ x ∂μ.restrict Ω, weakFDeriv μ Ω (w : E → F) x = 0 := by
    filter_upwards [WkpSpace.coeFn_derivLp 1 le_rfl w, Lp.coeFn_zero
      (FrobeniusMultilinear E F 1) p (μ.restrict Ω)] with x h1 h2
    rw [hd, h2] at h1
    have h3 : weakIteratedFDeriv μ Ω 1 (w : E → F) x = 0 := by
      rw [← FrobeniusMultilinear.ofFrobenius_toFrobenius (weakIteratedFDeriv μ Ω 1 _ x), ← h1]
      rfl
    simp [weakFDeriv, h3]
  have h0 : HasWeakFDeriv μ ⊤ ((Ω : Set E).indicator (w : E → F)) 0 := by
    refine (hasWeakFDeriv_indicator_of_trace_eq_zero hΩ hb hp ht).congr_ae
      (ae_eq_refl _) ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' hmΩ).1 hD] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp [hxΩ, hx hxΩ]
    · simp [hxΩ]
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_hasWeakFDeriv_zero
    (by simpa using isPreconnected_univ) h0
  rw [Opens.coe_top, Measure.restrict_univ] at hc
  -- the constant is `0`, since `Ωᶜ` has positive measure
  have hc0 : c = 0 := by
    have hpos : μ (Ω : Set E)ᶜ ≠ 0 := fun h0 ↦ by
      have h1 := measure_univ_of_isAddLeftInvariant μ
      have h2 : μ univ ≤ μ (Ω : Set E) + μ (Ω : Set E)ᶜ := by
        rw [← measure_union disjoint_compl_right hmΩ.compl, union_compl_self]
      rw [h0, add_zero, h1] at h2
      exact (hb.measure_lt_top (μ := μ)).ne (top_le_iff.1 h2)
    have : (ae (μ.restrict (Ω : Set E)ᶜ)).NeBot := ae_neBot.2 (by simpa using hpos)
    obtain ⟨x, hx1, hx2⟩ := ((ae_restrict_mem hmΩ.compl).and (ae_restrict_of_ae hc)).exists
    rw [indicator_of_notMem hx1] at hx2
    exact hx2.symm
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [ae_restrict_of_ae (s := (Ω : Set E)) hc, ae_restrict_mem hmΩ] with x hx hxΩ
  rw [indicator_of_mem hxΩ, hc0] at hx
  exact hx

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [μ.IsAddHaarMeasure] in
/-- `u ↦ Du`, `W^{1,p}(Ω; F) → Lᵖ(Ω)`, is continuous. -/
private theorem WkpSpace.continuous_derivLp_one :
    Continuous (WkpSpace.derivLp 1 le_rfl : WkpSpace μ Ω p 1 F → _) :=
  AddMonoidHomClass.continuous_of_bound (WkpSpace.derivLpₗ μ Ω p 1 F 1 le_rfl) 1 fun u ↦ by
    simpa using WkpSpace.norm_derivLp_le 1 le_rfl u

/-- **Trace Poincaré inequality** on a bounded Lipschitz domain (connected or not), `dim E ≥ 1`,
`1 ≤ p < ∞`, `F` finite-dimensional: there is `C > 0` with
`‖u‖_{Lᵖ(Ω)} ≤ C (‖Du‖_{Lᵖ(Ω)} + ‖trace u‖_{Lᵖ(∂Ω, σ)})` for every `u ∈ W^{1,p}(Ω; F)`, with `Du`
measured pointwise in the Frobenius norm (as in the norm of `W^{1,p}`). -/
theorem HasLipschitzBoundary.exists_norm_toLp_le_derivLp_add_trace [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω p 1 F,
      ‖u.toLp‖ ≤ C * (‖WkpSpace.derivLp 1 le_rfl u‖ + ‖trace μ Ω p F u‖) := by
  by_contra hcon
  push Not at hcon
  choose u hu using fun n : ℕ ↦ hcon ((n : ℝ) + 1) (by positivity)
  set d : WkpSpace μ Ω p 1 F → ℝ := fun v ↦ ‖WkpSpace.derivLp 1 le_rfl v‖
  set t : WkpSpace μ Ω p 1 F → ℝ := fun v ↦ ‖trace μ Ω p F v‖
  have hapos : ∀ n, 0 < ‖(u n).toLp‖ := fun n ↦
    (mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt (hu n)
  -- normalize: `‖vₙ‖_{Lᵖ} = 1` and `‖Dvₙ‖ + ‖trace vₙ‖ < 1 / (n + 1)`
  set v : ℕ → WkpSpace μ Ω p 1 F := fun n ↦ ‖(u n).toLp‖⁻¹ • u n
  have hva : ∀ n, ‖(v n).toLp‖ = 1 := fun n ↦ by
    rw [WkpSpace.toLp_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hapos n).ne']
  have hvdt : ∀ n, d (v n) + t (v n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hd : d (v n) = ‖(u n).toLp‖⁻¹ * d (u n) := by
      simp only [d, v, WkpSpace.derivLp_smul, norm_smul, norm_inv, norm_norm]
    have ht : t (v n) = ‖(u n).toLp‖⁻¹ * t (u n) := by
      simp only [t, v, map_smul, norm_smul, norm_inv, norm_norm]
    rw [hd, ht, ← mul_add, inv_mul_lt_iff₀ (hapos n), mul_one_div,
      lt_div_iff₀ (by positivity)]
    linarith [hu n]
  have hvd : ∀ n, d (v n) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    linarith [hvdt n, norm_nonneg (trace μ Ω p F (v n))]
  have hvt : ∀ n, t (v n) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    linarith [hvdt n, norm_nonneg (WkpSpace.derivLp 1 le_rfl (v n))]
  have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hvb : ∀ n, ‖v n‖ ≤ 2 := fun n ↦
    (WkpSpace.norm_le_norm_toLp_add (v n)).trans (by rw [hva n]; linarith [hvd n, hle1 n])
  -- a subsequence converges in `Lᵖ` (Rellich–Kondrachov), hence in `W^{1,p}`
  obtain ⟨φ, a, hφ, ha⟩ := WkpSpace.exists_subseq_tendsto_toLp_of_hasLipschitzBoundary hΩ hb v hvb
  have hsmall : ∀ f : WkpSpace μ Ω p 1 F → ℝ, (∀ n, 0 ≤ f (v n)) →
      (∀ n, f (v n) ≤ 1 / ((n : ℝ) + 1)) → Tendsto (fun k ↦ f (v (φ k))) atTop (𝓝 0) := by
    intro f hf0 hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k ↦ hf0 _) fun k ↦
        (hf (φ k)).trans (one_div_le_one_div_of_le (by positivity) ?_)
    gcongr
    exact_mod_cast hφ.id_le k
  have hd0 := hsmall d (fun _ ↦ norm_nonneg _) hvd
  have ht0 := hsmall t (fun _ ↦ norm_nonneg _) hvt
  have hcau : CauchySeq fun k ↦ v (φ k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hd0.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε / 3)))
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖v (φ m) - v (φ n)‖
        ≤ ‖(v (φ m) - v (φ n)).toLp‖ + d (v (φ m) - v (φ n)) :=
          WkpSpace.norm_le_norm_toLp_add _
      _ ≤ dist (v (φ m)).toLp (v (φ n)).toLp + (d (v (φ m)) + d (v (φ n))) := by
          rw [WkpSpace.toLp_sub, ← dist_eq_norm]
          gcongr
          simp only [d, WkpSpace.derivLp_sub]
          exact norm_sub_le _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          gcongr
          · exact hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
          · exact hN₂ m (le_of_max_le_right hm)
          · exact hN₂ n (le_of_max_le_right hn)
      _ = ε := by ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit has norm `1`, zero differential and zero trace
  have hwa : ‖w.toLp‖ = 1 := by
    have h := (((WkpSpace.toLpCLM ℝ μ Ω p 1 F).continuous.tendsto w).comp hw).norm
    simp only [Function.comp_def, WkpSpace.toLpCLM_apply, hva] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hwd : WkpSpace.derivLp 1 le_rfl w = 0 := by
    have h := ((WkpSpace.continuous_derivLp_one.tendsto w).comp hw).norm
    exact norm_eq_zero.1 (tendsto_nhds_unique h hd0)
  have hwt : trace μ Ω p F w = 0 := by
    have h := (((trace μ Ω p F).continuous.tendsto w).comp hw).norm
    exact norm_eq_zero.1 (tendsto_nhds_unique h ht0)
  have h0 := WkpSpace.toLp_eq_zero_of_trace_eq_zero_of_derivLp_eq_zero hΩ hb hp hwt hwd
  rw [h0, norm_zero] at hwa
  exact zero_ne_one hwa

/-- **Trace Poincaré inequality**, operator-norm form: on a bounded Lipschitz domain, `dim E ≥ 1`,
`1 ≤ p < ∞`, `F` finite-dimensional, there is `C > 0` with
`‖u‖_{Lᵖ(Ω)} ≤ C (‖Du‖_{Lᵖ(Ω)} + ‖trace u‖_{Lᵖ(∂Ω, σ)})` for every `u ∈ W^{1,p}(Ω; F)`, with `Du`
measured pointwise in the operator norm. -/
theorem HasLipschitzBoundary.exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv_add_trace
    [Nontrivial E] (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω p 1 F, eLpNorm u p (μ.restrict Ω) ≤
      ENNReal.ofReal C * (eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) +
        ‖trace μ Ω p F u‖ₑ) := by
  obtain ⟨C, hC, h⟩ := hΩ.exists_norm_toLp_le_derivLp_add_trace (μ := μ) (F := F) hb hp
  set s : ℝ := √((finrank ℝ E : ℝ) ^ 1)
  refine ⟨C * (s + 1), by positivity, fun u ↦ ?_⟩
  have hD : ‖WkpSpace.derivLp 1 le_rfl u‖ₑ ≤
      ENNReal.ofReal s * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) := by
    rw [WkpSpace.enorm_derivLp]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        (u.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_) p
    have h1 := FrobeniusMultilinear.norm_le_sqrt_finrank_pow_mul
      (FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω 1 (u : E → F) x))
    rwa [FrobeniusMultilinear.ofFrobenius_toFrobenius] at h1
  have hu := h u
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
    ofReal_norm] at hu
  calc eLpNorm u p (μ.restrict Ω) = ‖u.toLp‖ₑ := (Lp.eNorm_def _).symm
    _ ≤ ENNReal.ofReal C * (‖WkpSpace.derivLp 1 le_rfl u‖ₑ + ‖trace μ Ω p F u‖ₑ) := hu
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (s + 1) *
          eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) +
          ENNReal.ofReal (s + 1) * ‖trace μ Ω p F u‖ₑ) := by
        gcongr
        · exact hD.trans (by gcongr; linarith)
        · refine le_mul_of_one_le_left zero_le ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg ((finrank ℝ E : ℝ) ^ 1)])
    _ = _ := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC.le]

/-- **Trace Poincaré inequality for `C¹` functions** on a bounded Lipschitz domain, `dim E ≥ 1`,
`1 ≤ p < ∞`, `F` finite-dimensional: there is `C > 0` with
`‖u‖_{Lᵖ(Ω)} ≤ C (‖Du‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(∂Ω, σ)})` for every `u` which is `C¹` on a
neighbourhood `O` of `closure Ω`. -/
theorem HasLipschitzBoundary.exists_eLpNorm_le_of_contDiffOn [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → F) (O : Set E), IsOpen O → closure (Ω : Set E) ⊆ O →
      ContDiffOn ℝ 1 u O → eLpNorm u p (μ.restrict Ω) ≤ ENNReal.ofReal C *
        (eLpNorm (fderiv ℝ u) p (μ.restrict Ω) + eLpNorm u p (boundaryMeasure (Ω : Set E))) := by
  obtain ⟨C, hC, h⟩ :=
    hΩ.exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv_add_trace (μ := μ) (F := F) hb hp
  refine ⟨C, hC, fun u O hO hΩO hu ↦ ?_⟩
  have hu1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) u O := by exact_mod_cast hu
  have hW : MemWkp μ Ω p 1 u := memWkp_of_contDiffOn_of_isCompact (Ω := ⟨O, hO⟩) hu1
    hb.isCompact_closure subset_closure hΩO
  set w := WkpSpace.ofMemWkp hW
  have hwu : (w : E → F) =ᵐ[μ.restrict Ω] u := WkpSpace.coeFn_ofMemWkp hW
  have h1 := h w
  rw [eLpNorm_congr_ae hwu, enorm_trace_apply_eq hΩ hb hp
    (hu.continuousOn.mono hΩO) hwu] at h1
  refine h1.trans_eq ?_
  congr 2
  refine eLpNorm_congr_norm_ae (w.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    (((hu.continuousOn_fderiv_of_isOpen hO le_rfl).mono
      (subset_closure.trans hΩO)).aestronglyMeasurable Ω.isOpen.measurableSet) ?_
  filter_upwards [weakIteratedFDeriv_congr_ae (j := 1) hwu,
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω)
      (hu1.mono (subset_closure.trans hΩO)) le_rfl] with x h2 h3
  rw [h2, h3, norm_iteratedFDeriv_one]

/-- **Trace Poincaré inequality in `H¹`**: on a bounded Lipschitz domain, `dim E ≥ 1`, `F`
finite-dimensional, there is `C > 0` with `‖u‖²_{H¹(Ω)} ≤ C (‖Du‖²_{L²(Ω)} + ‖trace u‖²_{L²(σ)})`
for every `u ∈ H¹(Ω; F)` (the coercivity estimate of Robin and Neumann problems). -/
theorem HasLipschitzBoundary.exists_norm_sq_le_derivLp_sq_add_trace_sq [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω 2 1 F,
      ‖u‖ ^ 2 ≤ C * (‖WkpSpace.derivLp 1 le_rfl u‖ ^ 2 + ‖trace μ Ω 2 F u‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := hΩ.exists_norm_toLp_le_derivLp_add_trace (μ := μ) (F := F) (p := 2) hb
    ENNReal.ofNat_ne_top
  refine ⟨2 * C ^ 2 + 1, by positivity, fun u ↦ ?_⟩
  have hn : ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖WkpSpace.derivLp 1 le_rfl u‖ ^ 2 := by
    rw [WkpSpace.norm_sq_eq_sum, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (by rw [← WkpSpace.norm_derivLp_zero u]; rfl) rfl
  have ha := h u
  have hd := norm_nonneg (WkpSpace.derivLp 1 le_rfl u)
  have ht := norm_nonneg (trace μ Ω 2 F u)
  have ha0 := norm_nonneg u.toLp
  rw [hn]
  nlinarith [sq_nonneg (‖WkpSpace.derivLp 1 le_rfl u‖ - ‖trace μ Ω 2 F u‖),
    mul_le_mul ha ha ha0 (by positivity)]

/-- **Trace Poincaré inequality in `L²`**: on a bounded Lipschitz domain, `dim E ≥ 1`, `F`
finite-dimensional, there is `C > 0` with `‖u‖²_{L²(Ω)} ≤ C (‖Du‖²_{L²(Ω)} + ‖trace u‖²_{L²(σ)})`
for every `u ∈ H¹(Ω; F)`. -/
theorem HasLipschitzBoundary.exists_norm_toLp_sq_le_derivLp_sq_add_trace_sq [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω 2 1 F,
      ‖u.toLp‖ ^ 2 ≤ C * (‖WkpSpace.derivLp 1 le_rfl u‖ ^ 2 + ‖trace μ Ω 2 F u‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := hΩ.exists_norm_sq_le_derivLp_sq_add_trace_sq (μ := μ) (F := F) hb
  exact ⟨C, hC, fun u ↦ (pow_le_pow_left₀ (norm_nonneg _) (WkpSpace.norm_toLp_le u) 2).trans
    (h u)⟩

end TracePoincare

/-! ### Poincaré inequality with zero trace on a part of the boundary -/

section ZeroTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Poincaré inequality with zero trace on a part `Γ` of the boundary**: on a bounded connected
Lipschitz domain, `1 ≤ p < ∞`, `F` finite-dimensional, and for `Γ ⊆ E` with `σ(Γ) > 0`, there is
`C > 0` with `‖u‖_{Lᵖ(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` for every `u ∈ W^{1,p}(Ω; F)` whose trace vanishes
`σ`-a.e. on `Γ`. -/
theorem HasLipschitzBoundary.exists_eLpNorm_le_of_trace_ae_eq_zero
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (hc : IsPreconnected (Ω : Set E)) (hp : p ≠ ⊤) {Γ : Set E}
    (hΓ : boundaryMeasure (Ω : Set E) Γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω p 1 F,
      (trace μ Ω p F u : E → F) =ᵐ[(boundaryMeasure (Ω : Set E)).restrict Γ] 0 →
        eLpNorm u p (μ.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) := by
  set σ := boundaryMeasure (Ω : Set E)
  let L : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (σ.restrict Γ) :=
    (LpToLpRestrictCLM E F ℝ σ p Γ).comp (trace μ Ω p F)
  set V := LinearMap.ker (L : WkpSpace μ Ω p 1 F →ₗ[ℝ] Lp F p (σ.restrict Γ))
  have hmem : ∀ u, u ∈ V ↔ (trace μ Ω p F u : E → F) =ᵐ[σ.restrict Γ] 0 := fun u ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.eq_zero_iff_ae_eq_zero]
    have h := LpToLpRestrictCLM_coeFn ℝ Γ (trace μ Ω p F u)
    exact ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩
  -- a constant with zero trace on `Γ` is `0`
  have hconst : ∀ u ∈ V, ∀ c : F, (u : E → F) =ᵐ[μ.restrict Ω] (fun _ ↦ c) → u = 0 := by
    intro u hu c huc
    have h1 := trace_ae_eq_of_continuousOn hΩ hb hp continuousOn_const huc
    have hc0 : c = 0 := by
      have : (ae (σ.restrict Γ)).NeBot := ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
      obtain ⟨x, hx1, hx2⟩ := ((ae_restrict_of_ae h1).and ((hmem u).1 hu)).exists
      rw [hx1] at hx2
      exact hx2
    refine WkpSpace.ext (Lp.eq_zero_iff_ae_eq_zero.2 (huc.trans ?_))
    rw [hc0]
    rfl
  obtain ⟨C, -, hC⟩ := WkpSpace.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed hΩ hb hc
    V L.isClosed_ker hconst
  exact ⟨max C 1, one_pos.trans_le (le_max_right _ _), fun u hu ↦ (hC u ((hmem u).2 hu)).trans
    (by gcongr; exact le_max_left _ _)⟩

/-- **Poincaré inequality with zero boundary values on a part `Γ` of the boundary**, for any trace
operator `T` (bounded connected Lipschitz domain, `1 ≤ p < ∞`, `F` finite-dimensional,
`σ(Γ) > 0`): there is `C > 0` with `‖u‖_{Lᵖ(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` whenever `T u = 0` `σ`-a.e. on
`Γ`. -/
theorem IsTrace.exists_eLpNorm_le_of_ae_eq_zero
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (hc : IsPreconnected (Ω : Set E)) (hp : p ≠ ⊤) {Γ : Set E}
    (hΓ : boundaryMeasure (Ω : Set E) Γ ≠ 0)
    {T : WkpSpace μ Ω p 1 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E))}
    (hT : IsTrace μ Ω p T) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω p 1 F,
      (T u : E → F) =ᵐ[(boundaryMeasure (Ω : Set E)).restrict Γ] 0 →
        eLpNorm u p (μ.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) := by
  rw [hT.eq_trace hΩ hb hp]
  exact hΩ.exists_eLpNorm_le_of_trace_ae_eq_zero hb hc hp hΓ

end ZeroTrace

/-! ### Zero trace in `H¹` -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Dirichlet Poincaré inequality for functions with zero trace, constant `2R/n`**: on a
Lipschitz domain `Ω ⊆ closedBall x₀ R`, `n = dim E ≥ 1`, every `u ∈ H¹(Ω; F)` with zero trace
satisfies `‖u‖_{L²(Ω)} ≤ (2R/n) ‖Du‖_{L²(Ω)}`, i.e. `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²`. -/
theorem HasLipschitzBoundary.eLpNorm_two_le_of_trace_eq_zero [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) {x₀ : E} {R : ℝ}
    (hR : (Ω : Set E) ⊆ closedBall x₀ R) {u : WkpSpace μ Ω 2 1 F}
    (hu : trace μ Ω 2 F u = 0) :
    eLpNorm u 2 (μ.restrict Ω) ≤ ENNReal.ofReal (2 * R / finrank ℝ E) *
      eLpNorm (weakIteratedFDeriv μ Ω 1 u) 2 (μ.restrict Ω) :=
  (mem_WkpZero_iff.1 ((trace_apply_eq_zero_iff (p := 2) hΩ (isBounded_closedBall.subset hR)
    ENNReal.ofNat_ne_top).1 hu)).eLpNorm_two_le_of_subset_closedBall μ hR

end Hilbert

end PDEResLib
