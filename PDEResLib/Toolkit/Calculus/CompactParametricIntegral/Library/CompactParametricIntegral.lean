import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! ## L152: Parametric integrals over compact sets and with integrable weights on bounded sets: continuity, differentiation and smoothness under the integral sign -/

/-!
# Parametric integrals over a compact set

Let `E` be a real inner product space, `K ⊆ E` compact and `σ` a measure with `σ K < ∞` (the
model case: `K = S^{n−1}` the unit sphere and `σ` its surface measure). For a `C^m` profile
`g : ℝ → V` and a continuous family of operators `T : E → (V →L[ℝ] G)` the parametric integral
`Φ(x) = ∫_K T ω (g ⟪ω, x⟫) dσ(ω)` (for `T ω = id`, `g(s) = e^{ics}` the superposition of plane
waves `∫_{S^{n−1}} e^{ic⟪x,ω⟫} dσ(ω)`) is continuous (`continuous_integral`), `C^m`
(`contDiff_integral`), and its derivatives and Laplacian are computed under the integral sign
(`hasFDerivAt_integral`, `fderiv_integral`, `iteratedFDeriv_two_integral`, `laplacian_integral`).
For a jointly `C¹`/`Cⁿ` integrand `G : P × X → F` (`P` finite-dimensional) the integral
`p ↦ ∫_K G(p, ω) dσ` has the partial derivative under the integral sign
(`hasFDerivAt_setIntegral_of_contDiff`) and is `Cⁿ` (`contDiff_setIntegral_of_contDiff`).

Adapted from `PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`.
-/


namespace Library

section
open MeasureTheory Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Laplacian

set_option linter.unusedSectionVars false

namespace CompactParametricIntegral

universe uE uV uG

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {σ : Measure E} {K : Set E}

/-- A continuous function is integrable on a compact set of finite measure.
Reference: `CompactParametricIntegral.integrableOn_of_continuous` (`PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`). -/
theorem integrableOn_of_continuous (hK : IsCompact K) (hσ : σ K ≠ ⊤) {f : E → G}
    (hf : Continuous f) : IntegrableOn f K σ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Measure.integrableOn_of_bounded hσ hf.aestronglyMeasurable (M := M) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
  exact hM w hw

/-- The integrand `w ↦ T w (g ⟪w, x⟫)` is continuous in `w`.
Reference: `CompactParametricIntegral.continuous_integrand` (`PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`). -/
theorem continuous_integrand {g : ℝ → V} (hg : Continuous g) {T : E → V →L[ℝ] G}
    (hT : Continuous T) (x : E) : Continuous fun w => T w (g ⟪w, x⟫) :=
  hT.clm_apply (hg.comp (continuous_id.inner continuous_const))

/-- The derivative integrand `w ↦ (innerSL w).smulRight (T w (g' ⟪w, x⟫))` is continuous.
Reference: `CompactParametricIntegral.continuous_deriv_integrand` (`PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`). -/
theorem continuous_deriv_integrand {g' : ℝ → V} (hg' : Continuous g') {T : E → V →L[ℝ] G}
    (hT : Continuous T) (x : E) :
    Continuous fun w => (innerSL ℝ w).smulRight (T w (g' ⟪w, x⟫)) :=
  ((ContinuousLinearMap.smulRightL ℝ E G).continuous.comp (innerSL ℝ).continuous).clm_apply
    (continuous_integrand hg' hT x)

/-- Pointwise derivative in `x` of `x ↦ T w (g ⟪w, x⟫)`.
Reference: `CompactParametricIntegral.hasFDerivAt_integrand` (`PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`). -/
theorem hasFDerivAt_integrand {g : ℝ → V} (hg : Differentiable ℝ g) (T : E → V →L[ℝ] G)
    (w x : E) :
    HasFDerivAt (fun y => T w (g ⟪w, y⟫)) ((innerSL ℝ w).smulRight (T w (deriv g ⟪w, x⟫))) x := by
  have h1 : HasFDerivAt (fun y : E => ⟪w, y⟫) (innerSL ℝ w) x := (innerSL ℝ w).hasFDerivAt
  have h2 := (hg ⟪w, x⟫).hasDerivAt.hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (fun y => T w (g ⟪w, y⟫))
      ((T w).comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g ⟪w, x⟫)).comp (innerSL ℝ w))) x :=
    (T w).hasFDerivAt.comp x h2
  refine h3.congr_fderiv ?_
  ext v
  simp

/-- **Differentiation under the integral sign** over a compact set of finite measure:
`D_x ∫_K T w (g ⟪w, x⟫) dσ = ∫_K (innerSL w).smulRight (T w (g' ⟪w, x⟫)) dσ`.
Reference: `CompactParametricIntegral.hasFDerivAt_integral` (`PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`). -/
theorem hasFDerivAt_integral (hK : IsCompact K) (hσ : σ K ≠ ⊤) {g : ℝ → V}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) {T : E → V →L[ℝ] G}
    (hT : Continuous T) (x₀ : E) :
    HasFDerivAt (fun x => ∫ w in K, T w (g ⟪w, x⟫) ∂σ)
      (∫ w in K, (innerSL ℝ w).smulRight (T w (deriv g ⟪w, x₀⟫)) ∂σ) x₀ := by
  -- bounds on the compact set
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hT.continuousOn
  set R : ℝ := max R₀ 0 with hRdef
  set CT : ℝ := max C₀ 0 with hCTdef
  set M : ℝ := R * (‖x₀‖ + 1) with hM
  obtain ⟨Cg₀, hCg₀⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg'.continuousOn
  set Cg : ℝ := max Cg₀ 0 with hCgdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hCT0 : 0 ≤ CT := le_max_right _ _
  have hCg0 : 0 ≤ Cg := le_max_right _ _
  have hR : ∀ w ∈ K, ‖w‖ ≤ R := fun w hw => (hR₀ w hw).trans (le_max_left _ _)
  have hCT : ∀ w ∈ K, ‖T w‖ ≤ CT := fun w hw => (hC₀ w hw).trans (le_max_left _ _)
  have hCg : ∀ s ∈ Set.Icc (-M) M, ‖deriv g s‖ ≤ Cg := fun s hs =>
    (hCg₀ s hs).trans (le_max_left _ _)
  have key : ∀ w ∈ K, ∀ x ∈ ball x₀ 1,
      ‖(innerSL ℝ w).smulRight (T w (deriv g ⟪w, x⟫))‖ ≤ R * (CT * Cg) := by
    intro w hw x hx
    have hxn : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := mem_ball_iff_norm.mp hx
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := by linarith
    have hinner : ⟪w, x⟫ ∈ Set.Icc (-M) M := by
      have h1 : |⟪w, x⟫| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
      have h2 : ‖w‖ * ‖x‖ ≤ R * (‖x₀‖ + 1) :=
        mul_le_mul (hR w hw) hxn (norm_nonneg _) hR0
      exact abs_le.mp (h1.trans h2)
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    calc ‖w‖ * ‖T w (deriv g ⟪w, x⟫)‖ ≤ ‖w‖ * (‖T w‖ * ‖deriv g ⟪w, x⟫‖) :=
          mul_le_mul_of_nonneg_left ((T w).le_opNorm _) (norm_nonneg _)
      _ ≤ R * (CT * Cg) := by
          apply mul_le_mul (hR w hw) _ (by positivity) hR0
          exact mul_le_mul (hCT w hw) (hCg _ hinner) (norm_nonneg _) hCT0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x w => T w (g ⟪w, x⟫))
    (F' := fun x w => (innerSL ℝ w).smulRight (T w (deriv g ⟪w, x⟫)))
    (bound := fun _ => R * (CT * Cg)) (ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (continuous_integrand hg.continuous hT x).aestronglyMeasurable
  · exact integrableOn_of_continuous hK hσ (continuous_integrand hg.continuous hT x₀)
  · exact (continuous_deriv_integrand hg' hT x₀).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    exact fun x hx => key w hw x hx
  · exact integrableOn_const (C := R * (CT * Cg)) hσ
  · exact Eventually.of_forall fun w x _ => hasFDerivAt_integrand hg T w x

/-- The derivative of the parametric integral, as a function.
Reference: `CompactParametricIntegral.fderiv_integral` (`PDE/Background/CalculusMeasureTheory/CompactParametricIntegral.lean`). -/
theorem fderiv_integral (hK : IsCompact K) (hσ : σ K ≠ ⊤) {g : ℝ → V}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) {T : E → V →L[ℝ] G}
    (hT : Continuous T) :
    fderiv ℝ (fun x => ∫ w in K, T w (g ⟪w, x⟫) ∂σ) =
      fun x => ∫ w in K, (innerSL ℝ w).smulRight (T w (deriv g ⟪w, x⟫)) ∂σ :=
  funext fun x => (hasFDerivAt_integral hK hσ hg hg' hT x).fderiv

end CompactParametricIntegral

end

end Library

namespace Library

section
open MeasureTheory Metric Filter Topology

namespace CompactParametricIntegral

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {σ : Measure X} {K : Set X}

end CompactParametricIntegral

end

end Library

namespace Library

/-! Ported from `PDE/Background/CalculusMeasureTheory/WeightedParametricIntegral.lean` (reference snapshot). -/
section

/-!
# Differentiation under the integral sign with an integrable weight on a bounded set

Let `B ⊆ E` be a bounded measurable set in a finite-dimensional space, `w : E → ℝ` an integrable
weight on `B` (possibly unbounded, e.g. `w(z) = 1/√(1 − |z|²)` on the unit disk) and
`Φ : P × E → F` a jointly `C^k` integrand on `P × E` (`P` finite-dimensional). Because `Φ` and
its derivatives are bounded on `closedBall q₀ 1 ×ˢ closure B` (compact), the parametric integral

  `I(q) = ∫_B w(z) • Φ(q, z) dμ(z)`

is `C^k`, with `DI(q) = ∫_B w(z) • DΦ(q, z) ∘ inl dμ(z)`. This is the regularity statement behind
the scaled Poisson pairings `(s,t) ↦ ∫_{|z|<1} φ(s z, t)/√(1 − |z|²) dz` of the two-dimensional
wave equation.

Main declarations:

* `WeightedParametricIntegral.integrableOn_smul` — `w • Ψ` is integrable on `B` for continuous `Ψ`;
* `WeightedParametricIntegral.continuous_integral` — continuity of `I` for continuous `Φ`;
* `WeightedParametricIntegral.hasFDerivAt_integral` — `DI(q₀) = ∫_B w • (DΦ(q₀, ·) ∘ inl)`;
* `WeightedParametricIntegral.contDiff_integral`, `contDiff_infty_integral` — `I ∈ C^k` / `C^∞`;
* `WeightedParametricIntegral.hasDerivAt_integral` — the one-dimensional parameter case
  `d/dt ∫_B w(z) • Φ(t, z) = ∫_B w(z) • ∂ₜΦ(t, z)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace WeightedParametricIntegral

universe uP uE uF

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
variable {μ : Measure E} {B : Set E} {w : E → ℝ}

section Bounds

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator norm of the left inclusion `inl : P → P × E` is at most `1`. -/
theorem norm_inl_le_one : ‖ContinuousLinearMap.inl ℝ P E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, one_mul]
    exact max_le le_rfl (norm_nonneg v)

/-- A continuous function on `P × E` is bounded on `closedBall q₀ 1 ×ˢ B` for bounded `B`. -/
theorem exists_bound_prod (hB : Bornology.IsBounded B) {Ψ : P × E → F} (hΨ : Continuous Ψ)
    (q₀ : P) : ∃ M, 0 ≤ M ∧ ∀ q ∈ closedBall q₀ 1, ∀ z ∈ B, ‖Ψ (q, z)‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall q₀ 1).prod hB.isCompact_closure).exists_bound_of_continuousOn
    hΨ.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun q hq z hz => ?_⟩
  exact (hM₀ (q, z) ⟨hq, subset_closure hz⟩).trans (le_max_left _ _)

/-- For an integrable weight `w` on a bounded measurable set `B` and a continuous `Ψ`, the product
`w • Ψ` is integrable on `B`. -/
theorem integrableOn_smul (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (hw : IntegrableOn w B μ) {Ψ : E → F} (hΨ : Continuous Ψ) :
    IntegrableOn (fun z => w z • Ψ z) B μ := by
  obtain ⟨M, hM⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hΨ.continuousOn
  refine (hw.norm.mul_const M).mono' (hw.aestronglyMeasurable.smul hΨ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hBm] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM z (subset_closure hz)) (norm_nonneg _)

end Bounds

section Derivative

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Differentiation under the integral sign** with an integrable weight:
`D_q ∫_B w(z) • Φ(q, z) dμ = ∫_B w(z) • (DΦ(q₀, z) ∘ inl) dμ` for `Φ ∈ C¹`. -/
theorem hasFDerivAt_integral (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (hw : IntegrableOn w B μ) {Φ : P × E → F} (hΦ : ContDiff ℝ 1 Φ) (q₀ : P) :
    HasFDerivAt (fun q => ∫ z in B, w z • Φ (q, z) ∂μ)
      (∫ z in B, w z • (fderiv ℝ Φ (q₀, z)).comp (ContinuousLinearMap.inl ℝ P E) ∂μ) q₀ := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hΦ' : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨M, hM0, hM⟩ := exists_bound_prod hB hΦ' q₀
  have hcont : ∀ q, Continuous fun z => Φ (q, z) := fun q =>
    hΦ.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont' : Continuous fun z => (fderiv ℝ Φ (q₀, z)).comp (ContinuousLinearMap.inl ℝ P E) :=
    (hΦ'.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q z => w z • Φ (q, z))
    (F' := fun q z => w z • (fderiv ℝ Φ (q, z)).comp (ContinuousLinearMap.inl ℝ P E))
    (bound := fun z => ‖w z‖ * M) (closedBall_mem_nhds q₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q => hw.aestronglyMeasurable.smul (hcont q).aestronglyMeasurable
  · exact integrableOn_smul hB hBm hw (hcont q₀)
  · exact hw.aestronglyMeasurable.smul hcont'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hBm] with z hz q hq
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖(fderiv ℝ Φ (q, z)).comp (ContinuousLinearMap.inl ℝ P E)‖
        ≤ ‖fderiv ℝ Φ (q, z)‖ * ‖ContinuousLinearMap.inl ℝ P E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * 1 := mul_le_mul (hM q hq z hz) norm_inl_le_one (norm_nonneg _) hM0
      _ = M := mul_one M
  · exact hw.norm.mul_const M
  · refine Eventually.of_forall fun z q _ => ?_
    exact ((hΦd (q, z)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q z)).const_smul (w z)

/-- **One-dimensional parameter**: `d/dt ∫_B w(z) • Φ(t, z) dμ = ∫_B w(z) • ∂ₜΦ(t, z) dμ`. -/
theorem hasDerivAt_integral (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (hw : IntegrableOn w B μ) {Φ : ℝ × E → F} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) :
    HasDerivAt (fun τ => ∫ z in B, w z • Φ (τ, z) ∂μ)
      (∫ z in B, w z • deriv (fun τ => Φ (τ, z)) t ∂μ) t := by
  have h := (hasFDerivAt_integral hB hBm hw hΦ t).hasDerivAt
  have hcont' : Continuous fun z => (fderiv ℝ Φ (t, z)).comp (ContinuousLinearMap.inl ℝ ℝ E) :=
    ((hΦ.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  rw [ContinuousLinearMap.integral_apply (integrableOn_smul hB hBm hw hcont')] at h
  refine h.congr_deriv (integral_congr_ae (Eventually.of_forall fun z => ?_))
  have hd : HasDerivAt (fun τ => Φ (τ, z)) (fderiv ℝ Φ (t, z) ((1 : ℝ), (0 : E))) t :=
    (hΦ.differentiable one_ne_zero (t, z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, hd.deriv]

end Derivative

end WeightedParametricIntegral

end

end Library

namespace Library

section
open Set Filter Topology MeasureTheory
open scoped Laplacian

/-- **Joint regularity of partial iterated derivatives**: if `G : P × X → F` is jointly `Cⁿ` and
`k ≤ n`, then `(q, x) ↦ D^k_q G(q, x)` (the `k`-th derivative in the first variable only) is
jointly `C^{n−k}`.
Reuse rationale: fills a Mathlib gap (Mathlib has `ContDiff.fderiv` for one parametric derivative
and `ContDiff.iteratedFDeriv_right` for full derivatives, but not iterated partial derivatives);
it is the integrability/continuity input whenever partial derivatives of a parametric family are
integrated in the parameter (differentiation under the integral, Duhamel's principle). [uses: ] -/
theorem contDiff_iteratedFDeriv_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n k : ℕ} {G : P × X → F} (hG : ContDiff ℝ n G) (hk : k ≤ n) :
    ContDiff ℝ (n - k : ℕ) fun z : P × X => iteratedFDeriv ℝ k (fun q => G (q, z.2)) z.1 := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Nat.sub_zero]
    exact (continuousMultilinearCurryFin0 ℝ P F).symm.contDiff.comp hG
  | succ k ih =>
    have hreg := ih (by omega)
    set Φ : P × X → ContinuousMultilinearMap ℝ (fun _ : Fin k => P) F :=
      fun z => iteratedFDeriv ℝ k (fun q => G (q, z.2)) z.1 with hΦ
    have hslice : ∀ s, iteratedFDeriv ℝ k (fun q => G (q, s)) = fun q => Φ (q, s) :=
      fun s => rfl
    have h1 : ContDiff ℝ (n - (k + 1) : ℕ)
        fun z : P × X => fderiv ℝ (fun q => Φ (q, z.2)) z.1 :=
      ContDiff.fderiv (f := fun z : P × X => fun q => Φ (q, z.2)) (g := fun z => z.1)
        (hreg.comp (by fun_prop)) contDiff_fst
        (by exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k))
    have h2 :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => P) F).symm.contDiff.comp h1
    convert h2 using 1
    funext z
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hslice]

end

end Library
