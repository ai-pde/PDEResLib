import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Product.Sobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv

/-!
# Integration by parts for Sobolev functions on the whole space

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `F` a real
Banach space. For `u ∈ W^{1,p}(E)` and `v ∈ W^{1,q}(E; F)` with `1/p + 1/q = 1` and every
direction `w`,

`∫_E u • ∂_w v = -∫_E ∂_w u • v`,

where `∂_w` is the weak derivative along `w` (for `p = q = 2`: integration by parts in `H¹(ℝⁿ)`).
No density hypothesis is needed: the product `u • v` lies in `W^{1,1}(E; F)` by the product rule
(`Sobolev/Calculus/Product/Sobolev.lean`), and a weak derivative on the whole space has
integral `0`.

## Main results

* `PDEResLib.HasWeakLineDeriv.integral_eq_zero`: `∫_E ∂_w f = 0` when `f` and its weak derivative
  `∂_w f` along `w` on `E` are integrable.
* `PDEResLib.MemWkp.integral_smul_weakFDeriv_apply_eq_neg`: **integration by parts**
  `∫ u • ∂_w v = -∫ ∂_w u • v` for `u ∈ W^{1,p}(E)`, `v ∈ W^{1,q}(E; F)`, `1/p + 1/q = 1`.
* `PDEResLib.integral_mul_eq_neg_of_forall_contDiff`: the one-dimensional elementary form: if
  `u, u' ∈ Lᵖ(ℝ)`, `v, v' ∈ L^q(ℝ)` satisfy `∫ u φ' = -∫ u' φ` and `∫ v φ' = -∫ v' φ` for every
  `φ ∈ C_c^∞(ℝ)`, then `∫ u v' = -∫ u' v`.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped ContDiff ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Weak derivatives on the whole space have integral zero**: if `g` is a weak derivative of `f`
along `w` on `E` and `f`, `g` are integrable, then `∫ g = 0`. -/
theorem HasWeakLineDeriv.integral_eq_zero {f g : E → F} {w : E} (h : HasWeakLineDeriv μ ⊤ f w g)
    (hf : Integrable f μ) (hg : Integrable g μ) : ∫ x, g x ∂μ = 0 := by
  have h1 := h.integral_fderiv_smul_eq_neg_of_integrable (φ := fun _ : E => (1 : ℝ))
    contDiff_const (by simpa using hf) (by simpa using hg) (by simp)
  simpa using h1.symm

variable [μ.IsAddHaarMeasure] {u : E → ℝ} {v : E → F} {p q : ℝ≥0∞}

/-- **Integration by parts in `W^{1,p}(E) × W^{1,q}(E; F)`**: for `u ∈ W^{1,p}(E)`,
`v ∈ W^{1,q}(E; F)` with `1/p + 1/q = 1` and every direction `w`,
`∫ u • ∂_w v = -∫ ∂_w u • v`. -/
theorem MemWkp.integral_smul_weakFDeriv_apply_eq_neg [p.HolderConjugate q]
    (hu : MemWkp μ ⊤ p 1 u) (hv : MemWkp μ ⊤ q 1 v) (w : E) :
    ∫ x, u x • weakFDeriv μ ⊤ v x w ∂μ = -∫ x, weakFDeriv μ ⊤ u x w • v x ∂μ := by
  have hD := (hu.hasWeakFDeriv_smul hv).hasWeakLineDeriv w
  have hu' := hu.memLp
  have hv' := hv.memLp
  have hDu := (ContinuousLinearMap.apply ℝ ℝ w).comp_memLp' (hu.memLp_weakFDeriv le_rfl)
  have hDv := (ContinuousLinearMap.apply ℝ F w).comp_memLp' (hv.memLp_weakFDeriv le_rfl)
  simp only [Measure.restrict_univ, Opens.coe_top] at hu' hv' hDu hDv
  have i1 : Integrable (fun x => u x • weakFDeriv μ ⊤ v x w) μ :=
    memLp_one_iff_integrable.1 (hDv.smul (r := 1) hu')
  have i2 : Integrable (fun x => weakFDeriv μ ⊤ u x w • v x) μ :=
    memLp_one_iff_integrable.1 (hv'.smul (r := 1) hDu)
  have h0 := hD.integral_eq_zero (memLp_one_iff_integrable.1 (hv'.smul (r := 1) hu'))
    ((i1.add i2).congr (ae_of_all _ fun x => by simp))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h0
  rw [integral_add i1 i2] at h0
  exact eq_neg_of_add_eq_zero_left h0

omit [μ.IsAddHaarMeasure] in
/-- The one-dimensional elementary weak derivative as a weak differential. -/
private theorem hasWeakFDeriv_of_forall_contDiff {μ : Measure ℝ} {f f' : ℝ → ℝ}
    (hf : LocallyIntegrable f μ) (hf' : LocallyIntegrable f' μ)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * deriv φ x ∂μ = -∫ x, f' x * φ x ∂μ) :
    HasWeakFDeriv μ ⊤ f (fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (f' x)) := by
  have hl : HasWeakLineDeriv μ ⊤ f 1 f' := by
    refine hasWeakLineDeriv_iff.2 ⟨hf.locallyIntegrableOn _, hf'.locallyIntegrableOn _,
      fun φ hφ hc _ => ?_⟩
    simp only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul, fderiv_eq_smul_deriv,
      one_mul]
    have h1 := h φ hφ hc
    simp only [mul_comm (f _), mul_comm (f' _)] at h1
    exact h1
  refine ⟨(ContinuousLinearMap.smulRightL ℝ ℝ ℝ
    (ContinuousLinearMap.id ℝ ℝ)).locallyIntegrableOn_comp (hf'.locallyIntegrableOn _),
    fun w => ?_⟩
  have := hl.smul_direction w
  simp only [smul_eq_mul, mul_one] at this
  convert this using 1
  funext x
  simp [smul_eq_mul]

/-- **Integration by parts on the line**, elementary form: if `u, u' ∈ Lᵖ(ℝ)` and
`v, v' ∈ L^q(ℝ)`, `1/p + 1/q = 1`, satisfy `∫ u φ' = -∫ u' φ` and `∫ v φ' = -∫ v' φ` for every
`φ ∈ C_c^∞(ℝ)`, then `∫ u v' = -∫ u' v`. -/
theorem integral_mul_eq_neg_of_forall_contDiff [p.HolderConjugate q] {u u' v v' : ℝ → ℝ}
    (hu : MemLp u p volume) (hu' : MemLp u' p volume) (hv : MemLp v q volume)
    (hv' : MemLp v' q volume)
    (hwu : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, u x * deriv φ x = -∫ x, u' x * φ x)
    (hwv : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, v x * deriv φ x = -∫ x, v' x * φ x) :
    ∫ x, u x * v' x = -∫ x, u' x * v x := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  set L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hDu := hasWeakFDeriv_of_forall_contDiff (hu.locallyIntegrable hp1)
    (hu'.locallyIntegrable hp1) hwu
  have hDv := hasWeakFDeriv_of_forall_contDiff (hv.locallyIntegrable hq1)
    (hv'.locallyIntegrable hq1) hwv
  have hWu : MemWkp volume ⊤ p 1 u := memWkp_one_iff.2 ⟨by simpa using hu, _, hDu,
    by rw [Opens.coe_top, Measure.restrict_univ]; exact L.comp_memLp' hu'⟩
  have hWv : MemWkp volume ⊤ q 1 v := memWkp_one_iff.2 ⟨by simpa using hv, _, hDv,
    by rw [Opens.coe_top, Measure.restrict_univ]; exact L.comp_memLp' hv'⟩
  have h := hWu.integral_smul_weakFDeriv_apply_eq_neg hWv 1
  have eu := hDu.weakFDeriv_ae_eq
  have ev := hDv.weakFDeriv_ae_eq
  simp only [Opens.coe_top, Measure.restrict_univ] at eu ev
  calc ∫ x, u x * v' x = ∫ x, u x • weakFDeriv volume ⊤ v x 1 :=
        integral_congr_ae (ev.mono fun x hx => by simp [hx])
    _ = -∫ x, weakFDeriv volume ⊤ u x 1 • v x := h
    _ = -∫ x, u' x * v x := by
        congr 1
        exact integral_congr_ae (eu.mono fun x hx => by simp [hx])

end PDEResLib
