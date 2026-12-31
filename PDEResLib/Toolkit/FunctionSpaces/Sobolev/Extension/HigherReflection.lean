import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.GraphCoordinates
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lp
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Scaled reflections across a hyperplane

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`,
`ℓ : E →L[ℝ] ℝ` and `v` with `ℓ v = 1`. For `a > 0` the **scaled reflection**
`Rₐ x = x - ((1 + a) ℓ x) • v` (`flatScale`) fixes `ker ℓ` and maps the half-space `{ℓ < 0}` onto
`{ℓ > 0}`, scaling the distance to the hyperplane by `a` (`ℓ (Rₐ x) = -a ℓ x`); no inner product
is needed (the reflection is oblique). For an open `U` with `Rₐ U ⊆ U`, the **scaled extension**
of `f` from `U₊ = U ∩ {ℓ > 0}` is `f` on `{ℓ > 0}` and `f ∘ Rₐ` elsewhere (`scaledExtension`).
This file proves that it maps `W^{1,p}(U₊)` to `W^{1,p}(U)` (`1 ≤ p ≤ ∞`, values in a Banach
space).

This is the base file of the reflection extensions of `Sobolev/Extension/`:
* `R₁` is the flat (even) reflection, and `Sobolev/Extension/HalfSpace.lean` (the even
  extension, Evans §5.4, Thm 1, step 1; Brezis, Lemma 9.2) is the case `a = 1` of this file;
* linear combinations of scaled extensions with suitable coefficients are the higher-order
  (Babich–Hestenes) reflections of `Sobolev/Extension/HigherOrder.lean`.

## Main definitions

* `PDEResLib.openHalfSpace ℓ`: the open half-space `{ℓ > 0}`; `PDEResLib.halfSpaceCutoff ℓ k` and
  `PDEResLib.cutoffTestFunction`: the cut-offs `χₖ = η (k ℓ - 1)` near the hyperplane.
* `PDEResLib.flatScale ℓ v a`, `PDEResLib.scaledFold ℓ v a`, `PDEResLib.scaledExtension ℓ v a f`
  and `PDEResLib.scaledExtensionDeriv ℓ v a Df`.

## Main results

* `PDEResLib.addHaar_setOf_apply_eq_zero`: the hyperplane `ker ℓ` is a null set.
* `PDEResLib.map_flatScale`: `μ.map Rₐ = a⁻¹ • μ` (`det Rₐ = -a`), and the change of variables
  `PDEResLib.integral_comp_flatScale`.
* `PDEResLib.HasWeakFDeriv.scaledExtension`: if `Df` is a weak differential of `f` on `U₊` and the
  scaled extensions of `f` and `Df` are locally integrable on `U`, then
  `scaledExtensionDeriv ℓ v a Df` (`Df` on `{ℓ > 0}`, `Df (Rₐ ·) ∘ Rₐ` elsewhere) is a weak
  differential of `scaledExtension ℓ v a f` on `U`.
* `PDEResLib.map_scaledFold_le`, `MeasureTheory.MemLp.scaledExtension`,
  `MeasureTheory.MemLp.scaledExtensionDeriv`: the scaled fold pushes `μ|U` forward to at most
  `(1 + a⁻¹) μ|U₊`, so scaled extensions preserve `Lᵖ`.
* `PDEResLib.MemWkp.scaledExtension`: `f ∈ W^{1,p}(U₊)` implies
  `scaledExtension ℓ v a f ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`).

## Proof

Test against `φ ∈ 𝓓(U)`. The change of variables `x = R_{a⁻¹} y` folds the lower half-space onto
the upper one with Jacobian `a⁻¹`, so both sides of the identity become integrals over
`{ℓ > 0}` involving `φ` and `φ' = a⁻¹ φ ∘ R_{a⁻¹}`. Multiply `φ` and `φ'` by the cut-offs
`χₖ = η (k ℓ - 1)` (`η` the smooth transition), which are test functions on `U₊`, and apply the
weak derivative on `U₊` in the directions `w` and `Rₐ w`. The terms with `Dχₖ` add up to
`k η'(k ℓ - 1) ℓ(w) (φ - φ ∘ R_{a⁻¹})`, which is bounded (`φ` is Lipschitz and
`|x - R_{a⁻¹} x| ≤ (1 + a⁻¹) ℓ x ‖v‖`, with `k ℓ ≤ 2` on the support of `η'(k ℓ - 1)`), supported
in a strip that shrinks to the hyperplane, and vanishes for large `k` at each point; dominated
convergence concludes. No trace and no density argument is needed, and `p = ∞` is included.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-! ### Half-spaces and cut-offs near the hyperplane -/

variable (ℓ) in
/-- The open half-space `{ℓ > 0}`. -/
def openHalfSpace : Opens E :=
  ⟨{x | 0 < ℓ x}, isOpen_lt continuous_const ℓ.continuous⟩

/-- `(openHalfSpace ℓ : Set E)` equals `{x | 0 < ℓ x}`. -/
@[simp]
theorem coe_openHalfSpace : (openHalfSpace ℓ : Set E) = {x | 0 < ℓ x} :=
  rfl

section Cutoff

/-- The derivative of the smooth transition vanishes off `[0, 1]`. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds ht).mono fun s hs ↦ Real.smoothTransition.zero_of_nonpos hs.le
    rw [h.deriv_eq, deriv_const]
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      (eventually_gt_nhds ht).mono fun s hs ↦ Real.smoothTransition.one_of_one_le hs.le
    rw [h.deriv_eq, deriv_const]

/-- The derivative of the smooth transition is bounded. -/
theorem exists_abs_deriv_smoothTransition_le : ∃ C, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc fun t ht ↦ deriv_smoothTransition_eq_zero (by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact ht)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun t ↦ by simpa [Real.norm_eq_abs] using hC t⟩

variable (ℓ) in
/-- The cut-off `χₖ = η (k ℓ - 1)`, `η` the smooth transition: `0` on `{k ℓ ≤ 1}` and `1` on
`{k ℓ ≥ 2}`. -/
def halfSpaceCutoff (k : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (k * ℓ x - 1)

/-- `halfSpaceCutoff ℓ k` is smooth. -/
theorem contDiff_halfSpaceCutoff (k : ℕ) : ContDiff ℝ ∞ (halfSpaceCutoff ℓ k) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul ℓ.contDiff).sub contDiff_const)

/-- If `k * ℓ x ≤ 1`, then `halfSpaceCutoff ℓ k x` vanishes. -/
theorem halfSpaceCutoff_eq_zero {k : ℕ} {x : E} (h : k * ℓ x ≤ 1) : halfSpaceCutoff ℓ k x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The half-space cutoff equals `1` where `ℓ x ≥ 2 / k`. -/
theorem halfSpaceCutoff_eq_one {k : ℕ} {x : E} (h : 2 ≤ k * ℓ x) : halfSpaceCutoff ℓ k x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The half-space cutoff is bounded by `1` in absolute value. -/
theorem abs_halfSpaceCutoff_le_one (k : ℕ) (x : E) : |halfSpaceCutoff ℓ k x| ≤ 1 := by
  rw [halfSpaceCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The derivative of the half-space cutoff. -/
theorem fderiv_halfSpaceCutoff_apply (k : ℕ) (x w : E) :
    fderiv ℝ (halfSpaceCutoff ℓ k) x w =
      deriv Real.smoothTransition (k * ℓ x - 1) * (k * ℓ w) := by
  have h₁ : HasFDerivAt (fun y ↦ (k : ℝ) * ℓ y - 1) ((k : ℝ) • ℓ) x :=
    (ℓ.hasFDerivAt.const_mul (k : ℝ)).sub_const 1
  have h₂ := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (k * ℓ x - 1)).hasDerivAt.comp_hasFDerivAt x h₁
  rw [show halfSpaceCutoff ℓ k = Real.smoothTransition ∘ fun y ↦ (k : ℝ) * ℓ y - 1 from rfl,
    h₂.fderiv]
  simp

/-- The topological support of `halfSpaceCutoff ℓ k` is contained in `{x | 1 ≤ k * ℓ x}`. -/
theorem tsupport_halfSpaceCutoff_subset (k : ℕ) :
    tsupport (halfSpaceCutoff ℓ k) ⊆ {x | 1 ≤ k * ℓ x} :=
  closure_minimal (fun _ hx ↦ not_lt.1 fun h ↦ hx (halfSpaceCutoff_eq_zero h.le))
    (isClosed_le continuous_const (continuous_const.mul ℓ.continuous))

/-- The product of a compactly supported smooth function on `U` with the cut-off `χ_{k+1}`, as a
test function on `U ∩ {ℓ > 0}`. -/
def cutoffTestFunction {U : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (k : ℕ) :
    𝓓(U ⊓ openHalfSpace ℓ, ℝ) :=
  ⟨fun x ↦ ψ x * halfSpaceCutoff ℓ (k + 1) x, hψ.mul (contDiff_halfSpaceCutoff _),
    hψc.mul_right, fun x hx ↦ by
      refine ⟨hψU (tsupport_mul_subset_left hx), ?_⟩
      have h := tsupport_halfSpaceCutoff_subset (ℓ := ℓ) (k + 1) (tsupport_mul_subset_right hx)
      change 0 < ℓ x
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      by_contra h'
      have : ((k + 1 : ℕ) : ℝ) * ℓ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 h')
      exact absurd (mem_ofPred_eq ▸ h) (by linarith)⟩

/-- The cut-off test function is the product of `ψ` and the half-space cutoff. -/
theorem cutoffTestFunction_apply {U : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (k : ℕ) (x : E) :
    cutoffTestFunction (ℓ := ℓ) hψ hψc hψU k x = ψ x * halfSpaceCutoff ℓ (k + 1) x :=
  rfl

/-- The derivative of the cut-off test function, by the product rule. -/
theorem fderiv_cutoffTestFunction_apply {U : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (k : ℕ) (x w : E) :
    fderiv ℝ (cutoffTestFunction (ℓ := ℓ) hψ hψc hψU k) x w =
      fderiv ℝ ψ x w * halfSpaceCutoff ℓ (k + 1) x + ψ x *
        (deriv Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) * ((k + 1 : ℕ) * ℓ w)) := by
  have h₁ : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)) x
  have h₂ : DifferentiableAt ℝ (halfSpaceCutoff ℓ (k + 1)) x :=
    ((contDiff_halfSpaceCutoff (k + 1)).differentiable (by simp)) x
  rw [show (cutoffTestFunction (ℓ := ℓ) hψ hψc hψU k : E → ℝ) =
    fun x ↦ ψ x * halfSpaceCutoff ℓ (k + 1) x from rfl, fderiv_fun_mul h₁ h₂,
    ← fderiv_halfSpaceCutoff_apply]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end Cutoff

/-! ### The scaled reflection -/

section Scale

variable (ℓ v) in
/-- The **scaled reflection** `x ↦ x - ((1 + a) ℓ x) • v`: it fixes `ker ℓ` and maps `ℓ` to
`-a ℓ`. -/
def flatScale (a : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (1 + a) • ℓ.smulRight v

/-- `flatScale ℓ v a x` equals `x - ((1 + a) * ℓ x) • v`. -/
theorem flatScale_apply (a : ℝ) (x : E) : flatScale ℓ v a x = x - ((1 + a) * ℓ x) • v := by
  simp [flatScale, mul_smul]

variable (hv : ℓ v = 1)
include hv

/-- The scaled reflection maps `ℓ` to `-a ℓ`. -/
theorem apply_flatScale (a : ℝ) (x : E) : ℓ (flatScale ℓ v a x) = -(a * ℓ x) := by
  simp [flatScale_apply, hv]
  ring

/-- `R_{a⁻¹}` inverts `Rₐ`. -/
theorem flatScale_inv_flatScale {a : ℝ} (ha : a ≠ 0) (x : E) :
    flatScale ℓ v a⁻¹ (flatScale ℓ v a x) = x := by
  rw [flatScale_apply (a⁻¹), apply_flatScale hv, flatScale_apply]
  have : (1 + a⁻¹) * -(a * ℓ x) = -((1 + a) * ℓ x) := by field_simp; ring
  rw [this]
  module

/-- `Rₐ` inverts `R_{a⁻¹}`. -/
theorem flatScale_flatScale_inv {a : ℝ} (ha : a ≠ 0) (x : E) :
    flatScale ℓ v a (flatScale ℓ v a⁻¹ x) = x := by
  simpa using flatScale_inv_flatScale hv (inv_ne_zero ha) x

/-- The scaled reflection does not change `π`. -/
theorem kerProjAlong_flatScale (a : ℝ) (x : E) :
    kerProjAlong ℓ hv (flatScale ℓ v a x) = kerProjAlong ℓ hv x := by
  ext
  simp [flatScale_apply]

/-- The scaled reflection as a continuous linear equivalence. -/
def flatScaleEquiv {a : ℝ} (ha : a ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (flatScale ℓ v a) (flatScale ℓ v a⁻¹)
    (ContinuousLinearMap.ext (flatScale_flatScale_inv hv ha))
    (ContinuousLinearMap.ext (flatScale_inv_flatScale hv ha))

/-- If `a ≠ 0`, then the underlying function of `flatScaleEquiv hv ha` equals `flatScale ℓ v a`.
-/
@[simp]
theorem coe_flatScaleEquiv {a : ℝ} (ha : a ≠ 0) : ⇑(flatScaleEquiv hv ha) = flatScale ℓ v a :=
  rfl

/-- `det Rₐ = -a`: `Rₐ` is the transvection `x ↦ x + ℓ x • (-(1 + a) • v)`. -/
theorem det_flatScale [FiniteDimensional ℝ E] (a : ℝ) :
    LinearMap.det (flatScale ℓ v a : E →ₗ[ℝ] E) = -a := by
  have e : (flatScale ℓ v a : E →ₗ[ℝ] E) =
      LinearMap.transvection (ℓ : E →ₗ[ℝ] ℝ) (-(1 + a) • v) := by
    ext x
    rw [LinearMap.transvection.apply, ContinuousLinearMap.coe_coe, flatScale_apply]
    simp only [ContinuousLinearMap.coe_coe, smul_smul]
    module
  rw [e, LinearMap.transvection.det]
  simp [hv]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The hyperplane `ker ℓ` is a null set. -/
theorem addHaar_setOf_apply_eq_zero : μ {x | ℓ x = 0} = 0 := by
  simpa using addHaar_graph_eq_zero hv μ (g := 0) measurable_const

/-- **`Rₐ` scales Haar measure by `a⁻¹`**: `μ.map Rₐ = a⁻¹ • μ` for `a > 0`. -/
theorem map_flatScale {a : ℝ} (ha : 0 < a) :
    μ.map (flatScale ℓ v a) = ENNReal.ofReal a⁻¹ • μ := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ
    (f := (flatScale ℓ v a : E →ₗ[ℝ] E)) (by rw [det_flatScale hv]; linarith)
  rw [det_flatScale hv, inv_neg, abs_neg, abs_of_pos (inv_pos.2 ha)] at h
  exact h

/-- **Change of variables** `∫ g (Rₐ x) dx = a⁻¹ ∫ g` for `a > 0`. -/
theorem integral_comp_flatScale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ}
    (ha : 0 < a) (g : E → F) : ∫ x, g (flatScale ℓ v a x) ∂μ = a⁻¹ • ∫ y, g y ∂μ := by
  have h := (flatScaleEquiv hv ha.ne').toHomeomorph.measurableEmbedding.integral_map (μ := μ) g
  change ∫ y, g y ∂μ.map (flatScale ℓ v a) = ∫ x, g (flatScale ℓ v a x) ∂μ at h
  rw [← h, map_flatScale hv μ ha, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 ha.le)]

/-- Compositions with `Rₐ` preserve integrability. -/
theorem Integrable.comp_flatScale {F : Type*} [NormedAddCommGroup F] {a : ℝ} (ha : 0 < a)
    {g : E → F} (hg : Integrable g μ) : Integrable (fun x ↦ g (flatScale ℓ v a x)) μ := by
  have h := (flatScaleEquiv hv ha.ne').toHomeomorph.measurableEmbedding.integrable_map_iff
    (g := g) (μ := μ)
  refine h.1 ?_
  change Integrable g (μ.map (flatScale ℓ v a))
  rw [map_flatScale hv μ ha]
  exact hg.smul_measure ENNReal.ofReal_ne_top

/-- **Folding an integral onto a half-space with a scaled reflection**:
`∫ F = ∫_{ℓ > 0} (F + a⁻¹ F ∘ R_{a⁻¹})` for integrable `F` and `a > 0`. -/
theorem integral_eq_setIntegral_add_flatScale {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : ℝ} (ha : 0 < a) {f : E → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x in {x | 0 < ℓ x}, (f x + a⁻¹ • f (flatScale ℓ v a⁻¹ x)) ∂μ := by
  have hs : MeasurableSet {x : E | 0 < ℓ x} := measurableSet_lt measurable_const ℓ.measurable
  have hs' : MeasurableSet {x : E | 0 ≤ ℓ x} := measurableSet_le measurable_const ℓ.measurable
  have hf' : Integrable (fun x ↦ f (flatScale ℓ v a⁻¹ x)) μ :=
    Integrable.comp_flatScale hv μ (inv_pos.2 ha) hf
  have hcompl : ∫ x in {x | 0 < ℓ x}ᶜ, f x ∂μ =
      a⁻¹ • ∫ x in {x | 0 < ℓ x}, f (flatScale ℓ v a⁻¹ x) ∂μ := by
    have e : {x : E | 0 < ℓ x}ᶜ.indicator f = fun x ↦
        {x : E | 0 ≤ ℓ x}.indicator (fun y ↦ f (flatScale ℓ v a⁻¹ y)) (flatScale ℓ v a x) := by
      funext x
      by_cases hx : 0 < ℓ x
      · rw [indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x}ᶜ from fun h ↦ h hx),
          indicator_of_notMem]
        simp only [mem_ofPred_eq, apply_flatScale hv, not_le, neg_neg_iff_pos]
        exact mul_pos ha hx
      · rw [indicator_of_mem (show x ∈ {x : E | 0 < ℓ x}ᶜ from hx), indicator_of_mem,
          flatScale_inv_flatScale hv ha.ne']
        simp only [mem_ofPred_eq, apply_flatScale hv, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 hx)
    have hpre : {x : E | 0 ≤ ℓ x} =ᵐ[μ] {x : E | 0 < ℓ x} := by
      refine (ae_eq_set.2 ⟨?_, ?_⟩)
      · refine measure_mono_null (fun x hx ↦ ?_) (addHaar_setOf_apply_eq_zero hv μ)
        exact le_antisymm (not_lt.1 hx.2) hx.1
      · exact measure_mono_null (fun x hx ↦ (hx.2 (show 0 ≤ ℓ x from le_of_lt hx.1)).elim)
          measure_empty
    rw [← integral_indicator hs.compl, e, integral_comp_flatScale hv μ ha, integral_indicator hs',
      setIntegral_congr_set hpre]
  rw [← integral_add_compl hs hf, hcompl, ← integral_smul]
  exact (integral_add hf.integrableOn (hf'.smul a⁻¹).integrableOn).symm

end Scale

/-! ### The scaled extension -/

variable (ℓ v) in
/-- The **scaled extension** of `f` from `{ℓ > 0}`: `f` on `{ℓ > 0}` and `f ∘ Rₐ` elsewhere. -/
def scaledExtension {F : Type*} (a : ℝ) (f : E → F) : E → F :=
  fun x ↦ if 0 < ℓ x then f x else f (flatScale ℓ v a x)

variable (ℓ v) in
/-- The differential of the scaled extension: `Df` on `{ℓ > 0}`, `Df (Rₐ ·) ∘ Rₐ` elsewhere. -/
def scaledExtensionDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ)
    (Df : E → E →L[ℝ] F) : E → E →L[ℝ] F :=
  fun x ↦ if 0 < ℓ x then Df x else (Df (flatScale ℓ v a x)).comp (flatScale ℓ v a)

/-- The scaled extension agrees with `f` on the half-space `ℓ > 0`. -/
theorem scaledExtension_of_pos {F : Type*} (a : ℝ) (f : E → F) {x : E} (hx : 0 < ℓ x) :
    scaledExtension ℓ v a f x = f x := by
  rw [scaledExtension, ite_eq_left hx]

/-- Where `ℓ ≤ 0`, the scaled extension is `f` at the scaled reflected point. -/
theorem scaledExtension_of_nonpos {F : Type*} (a : ℝ) (f : E → F) {x : E} (hx : ℓ x ≤ 0) :
    scaledExtension ℓ v a f x = f (flatScale ℓ v a x) := by
  rw [scaledExtension, ite_eq_right (not_lt.2 hx)]

/-- The derivative of the scaled extension agrees with `Df` on the half-space `ℓ > 0`. -/
theorem scaledExtensionDeriv_of_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (Df : E → E →L[ℝ] F) {x : E} (hx : 0 < ℓ x) :
    scaledExtensionDeriv ℓ v a Df x = Df x := by
  rw [scaledExtensionDeriv, ite_eq_left hx]

/-- Where `ℓ ≤ 0`, the derivative of the scaled extension is given by the chain rule. -/
theorem scaledExtensionDeriv_of_nonpos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (Df : E → E →L[ℝ] F) {x : E} (hx : ℓ x ≤ 0) :
    scaledExtensionDeriv ℓ v a Df x = (Df (flatScale ℓ v a x)).comp (flatScale ℓ v a) := by
  rw [scaledExtensionDeriv, ite_eq_right (not_lt.2 hx)]

/-! ### The weak differential of the scaled extension -/

section WeakDeriv

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : Opens E} {f : E → F} {Df : E → E →L[ℝ] F} {a : ℝ}

omit [CompleteSpace F] in
/-- Passage to the limit in the integrals of `G k` (step in the proof of
`integral_indicator_eq_neg_scaled`). -/
private theorem integral_indicator_eq_neg_scaled_hGlim (E : Type u_1) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (v : E) [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (U : Opens E) (f : E → F) (a : ℝ) (ha : 0 < a) (φ : 𝓓(U, ℝ)) (w : E) :
    let S : E →L[ℝ] E := flatScale ℓ v a;
    let R' : E →L[ℝ] E := flatScale ℓ v a⁻¹;
    let H : Set E := {x | 0 < ℓ x};
    let ψ : E → ℝ := ⇑φ;
    let ψ' : E → ℝ := (fun _ : E ↦ a⁻¹) * (ψ ∘ R');
    ∀ hψ : ContDiff ℝ ∞ ψ, ∀ hψc : HasCompactSupport ψ, ∀ hψU : tsupport ψ ⊆ U,
    ∀ hψ' : ContDiff ℝ ∞ ψ', ∀ hψ'c : HasCompactSupport ψ', ∀ hψ'U : tsupport ψ' ⊆ U,
    let T : ℕ → 𝓓(U ⊓ openHalfSpace ℓ, ℝ) := fun k ↦ cutoffTestFunction (ℓ := ℓ) hψ hψc hψU k;
    let T' : ℕ → 𝓓(U ⊓ openHalfSpace ℓ, ℝ) := fun k ↦ cutoffTestFunction (ℓ := ℓ) hψ' hψ'c hψ'U k;
    (LocallyIntegrableOn f (↑(U ⊓ openHalfSpace ℓ) : Set E) μ) →
    let G : ℕ → E → F := fun k x ↦ fderiv ℝ (T k) x w • f x + fderiv ℝ (T' k) x (S w) • f x;
    let K : Set E := tsupport ψ ∪ tsupport ψ';
    (MeasurableSet (K ∩ H)) → (IntegrableOn f (K ∩ H) μ) → ∀ M₁ : ℝ,
    (∀ (x : E), ‖fderiv ℝ ψ x‖ ≤ M₁) → ∀ M₂ : ℝ, (∀ (x : E), ‖fderiv ℝ ψ' x‖ ≤ M₂) →
    ∀ L : ℝ≥0, (LipschitzWith L ψ) → ∀ Cη : ℝ,
    (∀ (t : ℝ), |deriv Real.smoothTransition t| ≤ Cη) →
    (∀ k x, G k x = (halfSpaceCutoff ℓ (k + 1) x * (fderiv ℝ ψ x w + fderiv ℝ ψ' x (S w)) +
    deriv Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) * ((k + 1 : ℕ) * ℓ w) * (ψ x - ψ (R' x))) •
    f x) →
    (∀ k x, ℓ x ≤ 0 → halfSpaceCutoff ℓ (k + 1) x = 0 ∧ deriv Real.smoothTransition ((k + 1
    : ℕ) * ℓ x - 1) = 0) →
    (∀ x, 0 < ℓ x → ∀ᶠ k : ℕ in atTop, halfSpaceCutoff ℓ (k + 1) x = 1 ∧ deriv
    Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) = 0) →
    (∀ x, x ∉ K → ψ x = 0 ∧ ψ' x = 0 ∧ fderiv ℝ ψ x = 0 ∧ fderiv ℝ ψ' x = 0) →
    (∀ x, x ∉ K → ψ (R' x) = 0) →
    let C : ℝ := M₁ * ‖w‖ + M₂ * ‖S w‖ + Cη * |ℓ w| * (2 * L * ((1 + a⁻¹) * ‖v‖));
    (0 ≤ Cη) → (0 ≤ C) → Tendsto (fun k ↦ ∫ x, G k x ∂μ) atTop (𝓝 (∫ x, H.indicator (fun
    x ↦ (fderiv ℝ ψ x w + fderiv ℝ ψ' x (S w)) • f x) x ∂μ)) := by
  intro S R' H ψ ψ' hψ hψc hψU hψ' hψ'c hψ'U T T' hfl G K hKH hfK M₁ hM₁ M₂ hM₂ L hL Cη hCη hG hzero
      hlarge hnotK hψR' C hCη0 hC0
  refine tendsto_integral_of_dominated_convergence ((K ∩ H).indicator fun x ↦ C * ‖f x‖)
    (fun k ↦ ((integrable_fderiv_testFunction_smul _ w hfl).add
      (integrable_fderiv_testFunction_smul _ (S w) hfl)).aestronglyMeasurable)
    (IntegrableOn.integrable_indicator (hfK.norm.const_mul C) hKH)
    (fun k ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ?_)
  · rw [hG]
    by_cases hxH : x ∈ H
    swap
    · rw [(hzero k x (not_lt.1 hxH)).1, (hzero k x (not_lt.1 hxH)).2]
      simp only [zero_mul, add_zero, zero_smul, norm_zero]
      exact indicator_nonneg (fun y _ ↦ mul_nonneg hC0 (norm_nonneg _)) x
    by_cases hxK : x ∈ K
    swap
    · obtain ⟨h₁, -, h₃, h₄⟩ := hnotK x hxK
      simp only [h₁, hψR' x hxK, h₃, h₄, zero_apply, add_zero, mul_zero, sub_self,
        zero_smul, norm_zero]
      exact indicator_nonneg (fun y _ ↦ mul_nonneg hC0 (norm_nonneg _)) x
    rw [indicator_of_mem (show x ∈ K ∩ H from ⟨hxK, hxH⟩), norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hxH' : 0 < ℓ x := hxH
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_halfSpaceCutoff_le_one _ _)).trans ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_) <;>
        gcongr
      · exact hM₁ x
      · exact hM₂ x
    · by_cases hd : deriv Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) = 0
      · rw [hd]
        simp only [zero_mul, norm_zero]
        positivity
      have hk2 : ((k + 1 : ℕ) : ℝ) * ℓ x ≤ 2 := by
        by_contra h
        exact hd (deriv_smoothTransition_eq_zero (Or.inr (by linarith)))
      have hlip : |ψ x - ψ (R' x)| ≤ L * (ℓ x * ((1 + a⁻¹) * ‖v‖)) := by
        rw [← Real.dist_eq]
        refine (hL.dist_le_mul x (R' x)).trans_eq ?_
        rw [dist_eq_norm, flatScale_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity :
        (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      calc |deriv Real.smoothTransition (((k + 1 : ℕ) : ℝ) * ℓ x - 1)| *
            (((k + 1 : ℕ) : ℝ) * |ℓ w|) * |ψ x - ψ (R' x)|
          ≤ Cη * (((k + 1 : ℕ) : ℝ) * |ℓ w|) * (L * (ℓ x * ((1 + a⁻¹) * ‖v‖))) := by
            gcongr
            · exact hCη _
        _ = Cη * |ℓ w| * (L * ((1 + a⁻¹) * ‖v‖)) * (((k + 1 : ℕ) : ℝ) * ℓ x) := by ring
        _ ≤ Cη * |ℓ w| * (L * ((1 + a⁻¹) * ‖v‖)) * 2 := by gcongr
        _ = Cη * |ℓ w| * (2 * L * ((1 + a⁻¹) * ‖v‖)) := by ring
  · by_cases hxH : x ∈ H
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlarge x hxH] with k hk
      show _ = G k x
      rw [hG, hk.1, hk.2, indicator_of_mem hxH]
      simp
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      change _ = G k x
      rw [hG, (hzero k x (not_lt.1 hxH)).1, (hzero k x (not_lt.1 hxH)).2,
        indicator_of_notMem hxH]
      simp

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The integration-by-parts identity of the scaled extension, folded onto `{ℓ > 0}`: for
`ψ ∈ C_c^∞(U)` and `ψ' = a⁻¹ ψ ∘ R_{a⁻¹}`,
`∫_{ℓ>0} (Dψ w + Dψ' (Rₐ w)) • f = -∫_{ℓ>0} (ψ • Df w + ψ' • Df (Rₐ w))`. -/
private theorem integral_indicator_eq_neg_scaled (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U) (hf : HasWeakFDeriv μ (U ⊓ openHalfSpace ℓ) f Df)
    (hfi : LocallyIntegrableOn (scaledExtension ℓ v a f) U μ)
    (hDfi : LocallyIntegrableOn (scaledExtensionDeriv ℓ v a Df) U μ) (φ : 𝓓(U, ℝ)) (w : E) :
    ∫ x, {x | 0 < ℓ x}.indicator (fun x ↦ (fderiv ℝ φ x w + fderiv ℝ
        ((fun _ : E ↦ a⁻¹) * ((φ : E → ℝ) ∘ flatScale ℓ v a⁻¹)) x (flatScale ℓ v a w)) • f x) x
        ∂μ =
      -∫ x, {x | 0 < ℓ x}.indicator (fun x ↦ φ x • Df x w +
        ((fun _ : E ↦ a⁻¹) * ((φ : E → ℝ) ∘ flatScale ℓ v a⁻¹)) x •
          Df x (flatScale ℓ v a w)) x ∂μ := by
  set S := flatScale ℓ v a
  set R' := flatScale ℓ v a⁻¹
  set H : Set E := {x | 0 < ℓ x}
  have hH : MeasurableSet H := measurableSet_lt measurable_const ℓ.measurable
  set ψ : E → ℝ := ⇑φ
  set ψ' : E → ℝ := (fun _ : E ↦ a⁻¹) * (ψ ∘ R')
  have hψ : ContDiff ℝ ∞ ψ := φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport
  have hψU : tsupport ψ ⊆ U := φ.tsupport_subset
  have hψ' : ContDiff ℝ ∞ ψ' := contDiff_const.mul (hψ.comp R'.contDiff)
  have hψ'c : HasCompactSupport ψ' :=
    (hψc.comp_homeomorph (flatScaleEquiv hv (inv_ne_zero ha.ne')).toHomeomorph).mul_left
  have hψ'U : tsupport ψ' ⊆ U := fun x hx ↦ by
    have h := hU (hψU (tsupport_comp_subset_preimage ψ R'.continuous
      (tsupport_mul_subset_right hx)))
    rwa [flatScale_flatScale_inv hv ha.ne'] at h
  -- the cut-off test functions on `U₊` and the identities they satisfy
  set T := fun k ↦ cutoffTestFunction (ℓ := ℓ) hψ hψc hψU k
  set T' := fun k ↦ cutoffTestFunction (ℓ := ℓ) hψ' hψ'c hψ'U k
  have hfl := hf.locallyIntegrableOn
  have hDw := (hf.hasWeakLineDeriv w).locallyIntegrableOn_deriv
  have hDRw := (hf.hasWeakLineDeriv (S w)).locallyIntegrableOn_deriv
  set G : ℕ → E → F := fun k x ↦ fderiv ℝ (T k) x w • f x + fderiv ℝ (T' k) x (S w) • f x
  set Hk : ℕ → E → F := fun k x ↦ T k x • Df x w + T' k x • Df x (S w)
  have hGH : ∀ k, ∫ x, G k x ∂μ = -∫ x, Hk k x ∂μ := fun k ↦ by
    rw [integral_add (integrable_fderiv_testFunction_smul _ w hfl)
      (integrable_fderiv_testFunction_smul _ (S w) hfl),
      integral_add (integrable_testFunction_smul _ hDw) (integrable_testFunction_smul _ hDRw),
      (hf.hasWeakLineDeriv w).integral_fderiv_smul_eq,
      (hf.hasWeakLineDeriv (S w)).integral_fderiv_smul_eq,
      neg_add]
  -- bounds
  set K : Set E := tsupport ψ ∪ tsupport ψ'
  have hK : IsCompact K := hψc.isCompact.union hψ'c.isCompact
  have hKU : K ⊆ U := union_subset hψU hψ'U
  have hKH : MeasurableSet (K ∩ H) := hK.measurableSet.inter hH
  have hfK : IntegrableOn f (K ∩ H) μ :=
    ((hfi.integrableOn_compact_subset hKU hK).mono_set inter_subset_left).congr_fun
      (fun x hx ↦ scaledExtension_of_pos a f hx.2) hKH
  have hDfK : IntegrableOn Df (K ∩ H) μ :=
    ((hDfi.integrableOn_compact_subset hKU hK).mono_set inter_subset_left).congr_fun
      (fun x hx ↦ scaledExtensionDeriv_of_pos a Df hx.2) hKH
  obtain ⟨M₁, hM₁⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, hM₂⟩ := (hψ'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψ'c.fderiv (𝕜 := ℝ))
  obtain ⟨B₁, hB₁⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨B₂, hB₂⟩ := hψ'.continuous.bounded_above_of_compact_support hψ'c
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (n := ∞) (by simp)
  obtain ⟨Cη, hCη⟩ := exists_abs_deriv_smoothTransition_le
  -- pointwise formulas
  have hSw : ℓ (S w) = -(a * ℓ w) := apply_flatScale hv a w
  have hG : ∀ k x, G k x = (halfSpaceCutoff ℓ (k + 1) x * (fderiv ℝ ψ x w + fderiv ℝ ψ' x (S w)) +
      deriv Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) * ((k + 1 : ℕ) * ℓ w) *
        (ψ x - ψ (R' x))) • f x := fun k x ↦ by
    simp only [G, T, T', fderiv_cutoffTestFunction_apply, hSw, ← add_smul]
    congr 1
    simp only [ψ', Pi.mul_apply, Function.comp_apply]
    field_simp
    ring
  have hHk : ∀ k x, Hk k x = halfSpaceCutoff ℓ (k + 1) x • (ψ x • Df x w + ψ' x • Df x (S w)) :=
    fun k x ↦ by
      simp only [Hk, T, T', cutoffTestFunction_apply, smul_add, mul_smul]
      rw [smul_comm (ψ x), smul_comm (ψ' x)]
  have hzero : ∀ k x, ℓ x ≤ 0 → halfSpaceCutoff ℓ (k + 1) x = 0 ∧
      deriv Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) = 0 := fun k x hx ↦ by
    have : ((k + 1 : ℕ) : ℝ) * ℓ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
    exact ⟨halfSpaceCutoff_eq_zero (by linarith),
      deriv_smoothTransition_eq_zero (Or.inl (by linarith))⟩
  have hlarge : ∀ x, 0 < ℓ x → ∀ᶠ k : ℕ in atTop, halfSpaceCutoff ℓ (k + 1) x = 1 ∧
      deriv Real.smoothTransition ((k + 1 : ℕ) * ℓ x - 1) = 0 := fun x hx ↦ by
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hx).eventually_gt_atTop 2]
      with k hk
    have : (2 : ℝ) < ((k + 1 : ℕ) : ℝ) * ℓ x := by push_cast; nlinarith
    exact ⟨halfSpaceCutoff_eq_one this.le, deriv_smoothTransition_eq_zero (Or.inr (by linarith))⟩
  have hnotK : ∀ x, x ∉ K → ψ x = 0 ∧ ψ' x = 0 ∧ fderiv ℝ ψ x = 0 ∧ fderiv ℝ ψ' x = 0 :=
    fun x hx ↦ ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (Or.inl h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (Or.inr h)⟩
  have hψR' : ∀ x, x ∉ K → ψ (R' x) = 0 := fun x hx ↦ by
    have h₂ := (hnotK x hx).2.1
    simp only [ψ', Pi.mul_apply, Function.comp_apply, mul_eq_zero, inv_eq_zero] at h₂
    exact h₂.resolve_left ha.ne'
  -- the left-hand side
  set C : ℝ := M₁ * ‖w‖ + M₂ * ‖S w‖ + Cη * |ℓ w| * (2 * L * ((1 + a⁻¹) * ‖v‖))
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hCη0 : 0 ≤ Cη := (abs_nonneg _).trans (hCη 0)
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  have hC0 : 0 ≤ C := by positivity
  have hGlim : Tendsto (fun k ↦ ∫ x, G k x ∂μ) atTop (𝓝 (∫ x, H.indicator (fun x ↦ (fderiv ℝ ψ x w +
      fderiv ℝ ψ' x (S w)) • f x) x ∂μ)) := integral_indicator_eq_neg_scaled_hGlim E ℓ v μ U f a ha
      φ w hψ hψc hψU hψ' hψ'c hψ'U hfl hKH hfK M₁ hM₁ M₂ hM₂ L hL Cη hCη hG hzero hlarge hnotK hψR'
      hCη0 hC0
  -- the right-hand side
  set C' : ℝ := B₁ * ‖w‖ + B₂ * ‖S w‖
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have hC'0 : 0 ≤ C' := by positivity
  have hHlim : Tendsto (fun k ↦ ∫ x, Hk k x ∂μ) atTop (𝓝 (∫ x, H.indicator
      (fun x ↦ ψ x • Df x w + ψ' x • Df x (S w)) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence ((K ∩ H).indicator fun x ↦ C' * ‖Df x‖)
      (fun k ↦ ((integrable_testFunction_smul _ hDw).add
        (integrable_testFunction_smul _ hDRw)).aestronglyMeasurable)
      (IntegrableOn.integrable_indicator (hDfK.norm.const_mul C') hKH)
      (fun k ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [hHk]
      by_cases hxH : x ∈ H
      swap
      · rw [(hzero k x (not_lt.1 hxH)).1, zero_smul, norm_zero]
        exact indicator_nonneg (fun y _ ↦ mul_nonneg hC'0 (norm_nonneg _)) x
      by_cases hxK : x ∈ K
      swap
      · obtain ⟨h₁, h₂, -, -⟩ := hnotK x hxK
        simp only [h₁, h₂, zero_smul, add_zero, smul_zero, norm_zero]
        exact indicator_nonneg (fun y _ ↦ mul_nonneg hC'0 (norm_nonneg _)) x
      rw [indicator_of_mem (show x ∈ K ∩ H from ⟨hxK, hxH⟩), norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_halfSpaceCutoff_le_one _ _)).trans ?_
      refine (norm_add_le _ _).trans ?_
      calc ‖ψ x • Df x w‖ + ‖ψ' x • Df x (S w)‖
          ≤ B₁ * (‖Df x‖ * ‖w‖) + B₂ * (‖Df x‖ * ‖S w‖) := by
            rw [norm_smul, norm_smul]
            exact add_le_add (mul_le_mul (hB₁ x) ((Df x).le_opNorm w) (norm_nonneg _) hB₁0)
              (mul_le_mul (hB₂ x) ((Df x).le_opNorm (S w)) (norm_nonneg _) hB₂0)
        _ = C' * ‖Df x‖ := by ring
    · by_cases hxH : x ∈ H
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge x hxH] with k hk
        show _ = Hk k x
        rw [hHk, hk.1, indicator_of_mem hxH, one_smul]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        change _ = Hk k x
        rw [hHk, (hzero k x (not_lt.1 hxH)).1, indicator_of_notMem hxH, zero_smul]
  exact tendsto_nhds_unique (hGlim.congr fun k ↦ hGH k) hHlim.neg

/-- **Weak differential of the scaled extension.** If `Df` is a weak differential of `f` on
`U₊ = U ∩ {ℓ > 0}`, `a > 0`, `Rₐ U ⊆ U`, and the scaled extensions of `f` and `Df` are locally
integrable on `U`, then `scaledExtensionDeriv ℓ v a Df` is a weak differential of
`scaledExtension ℓ v a f` on `U`. -/
theorem HasWeakFDeriv.scaledExtension (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U) (hf : HasWeakFDeriv μ (U ⊓ openHalfSpace ℓ) f Df)
    (hfi : LocallyIntegrableOn (scaledExtension ℓ v a f) U μ)
    (hDfi : LocallyIntegrableOn (scaledExtensionDeriv ℓ v a Df) U μ) :
    HasWeakFDeriv μ U (scaledExtension ℓ v a f) (scaledExtensionDeriv ℓ v a Df) := by
  have hDw : ∀ w : E, LocallyIntegrableOn (fun x ↦ scaledExtensionDeriv ℓ v a Df x w) U μ :=
    fun w ↦ (ContinuousLinearMap.apply ℝ F w).locallyIntegrableOn_comp hDfi
  refine ⟨hDfi, fun w ↦ ⟨hfi, hDw w, fun φ ↦ ?_⟩⟩
  set S := flatScale ℓ v a
  set R' := flatScale ℓ v a⁻¹
  set H : Set E := {x | 0 < ℓ x}
  have hH : MeasurableSet H := measurableSet_lt measurable_const ℓ.measurable
  have hR'S : ∀ y, R' (S y) = y := flatScale_inv_flatScale hv ha.ne'
  have hSR' : ∀ y, S (R' y) = y := flatScale_flatScale_inv hv ha.ne'
  have hR : ∀ x, fderiv ℝ ((fun _ : E ↦ a⁻¹) * ((φ : E → ℝ) ∘ R')) x (S w) =
      a⁻¹ * fderiv ℝ φ (R' x) w := fun x ↦ by
    have hd : DifferentiableAt ℝ ((φ : E → ℝ) ∘ R') x :=
      ((φ.contDiff.comp R'.contDiff).differentiable (by simp)) x
    rw [show ((fun _ : E ↦ a⁻¹) * ((φ : E → ℝ) ∘ R')) = fun y ↦ a⁻¹ * ((φ : E → ℝ) ∘ R') y
      from rfl, fderiv_const_mul hd,
      show ((φ : E → ℝ) ∘ R') = (φ : E → ℝ) ∘ (flatScaleEquiv hv (inv_ne_zero ha.ne'))
        from rfl, ContinuousLinearEquiv.comp_right_fderiv]
    simp [R', S, hR'S]
  have hlow : ∀ x, 0 < ℓ x → ℓ (R' x) ≤ 0 := fun x hx ↦ by
    rw [apply_flatScale hv]
    exact neg_nonpos.2 (mul_nonneg (inv_pos.2 ha).le hx.le)
  have e₁ : H.indicator (fun x ↦ fderiv ℝ φ x w • PDEResLib.scaledExtension ℓ v a f x +
      a⁻¹ • (fderiv ℝ φ (R' x) w • PDEResLib.scaledExtension ℓ v a f (R' x))) =
      H.indicator (fun x ↦ (fderiv ℝ φ x w +
        fderiv ℝ ((fun _ : E ↦ a⁻¹) * ((φ : E → ℝ) ∘ R')) x (S w)) • f x) :=
    indicator_congr fun x hx ↦ by
      rw [scaledExtension_of_pos a f hx, scaledExtension_of_nonpos a f (hlow x hx), hSR', hR,
        smul_smul, ← add_smul]
  have e₂ : H.indicator (fun x ↦ φ x • scaledExtensionDeriv ℓ v a Df x w +
      a⁻¹ • (φ (R' x) • scaledExtensionDeriv ℓ v a Df (R' x) w)) =
      H.indicator (fun x ↦ φ x • Df x w +
        ((fun _ : E ↦ a⁻¹) * ((φ : E → ℝ) ∘ R')) x • Df x (S w)) :=
    indicator_congr fun x hx ↦ by
      rw [scaledExtensionDeriv_of_pos a Df hx, scaledExtensionDeriv_of_nonpos a Df (hlow x hx),
        hSR', smul_smul]
      rfl
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral,
    integral_eq_setIntegral_add_flatScale hv μ ha
      (integrable_fderiv_testFunction_smul φ w hfi),
    integral_eq_setIntegral_add_flatScale hv μ ha (integrable_testFunction_smul φ (hDw w)),
    ← integral_indicator hH, ← integral_indicator hH, e₁, e₂]
  exact integral_indicator_eq_neg_scaled hv ha hU hf hfi hDfi φ w

end WeakDeriv

/-! ### `Lᵖ` bounds and `W^{1,p}` -/

section Lp

variable (ℓ v) in
/-- The **scaled fold**: the identity on `{ℓ > 0}` and `Rₐ` elsewhere. -/
def scaledFold (a : ℝ) (x : E) : E :=
  if 0 < ℓ x then x else flatScale ℓ v a x

/-- The scaled extension is composition with the scaled fold map. -/
theorem scaledExtension_eq_comp {F : Type*} (a : ℝ) (f : E → F) :
    scaledExtension ℓ v a f = f ∘ scaledFold ℓ v a := by
  funext x
  by_cases hx : 0 < ℓ x
  · simp [scaledExtension, scaledFold, hx]
  · simp [scaledExtension, scaledFold, hx]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : Opens E} {a : ℝ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The scaled fold map is measurable. -/
theorem measurable_scaledFold : Measurable (scaledFold ℓ v a) := by
  have : scaledFold ℓ v a = fun x ↦ if x ∈ {x : E | 0 < ℓ x} then x else flatScale ℓ v a x :=
    rfl
  rw [this]
  exact Measurable.ite (show MeasurableSet {x : E | x ∈ {x : E | 0 < ℓ x}} from
    measurableSet_lt (measurable_const (a := (0 : ℝ))) ℓ.measurable) measurable_id
    (flatScale ℓ v a).continuous.measurable

/-- **The scaled fold dominates `μ|U` by `(1 + a⁻¹) μ|U₊`** for `a > 0` and `Rₐ U ⊆ U`. -/
theorem map_scaledFold_le (hv : ℓ v = 1) (ha : 0 < a) (hU : MapsTo (flatScale ℓ v a) U U) :
    (μ.restrict U).map (scaledFold ℓ v a) ≤
      ENNReal.ofReal (1 + a⁻¹) • μ.restrict ((U ⊓ openHalfSpace ℓ : Opens E) : Set E) := by
  set Up : Set E := ((U ⊓ openHalfSpace ℓ : Opens E) : Set E)
  have hUp : MeasurableSet Up := (U ⊓ openHalfSpace ℓ).isOpen.measurableSet
  have hR := (flatScale ℓ v a).continuous.measurable
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [Measure.map_apply measurable_scaledFold hS,
    Measure.restrict_apply (measurable_scaledFold hS), smul_apply,
    Measure.restrict_apply hS, smul_eq_mul]
  have hpre : μ (flatScale ℓ v a ⁻¹' (S ∩ Up)) = ENNReal.ofReal a⁻¹ * μ (S ∩ Up) := by
    rw [← Measure.map_apply hR (hS.inter hUp), map_flatScale hv μ ha, smul_apply,
      smul_eq_mul]
  calc μ (scaledFold ℓ v a ⁻¹' S ∩ U)
      ≤ μ ((S ∩ Up) ∪ flatScale ℓ v a ⁻¹' (S ∩ Up) ∪ {x | ℓ x = 0}) := by
        refine measure_mono fun x ⟨hxS, hxU⟩ ↦ ?_
        by_cases hx : 0 < ℓ x
        · simp only [mem_preimage, scaledFold, ite_eq_left hx] at hxS
          exact Or.inl (Or.inl ⟨hxS, hxU, hx⟩)
        · rcases (not_lt.1 hx).lt_or_eq with hx' | hx'
          · simp only [mem_preimage, scaledFold, ite_eq_right hx] at hxS
            refine Or.inl (Or.inr ⟨hxS, hU hxU, ?_⟩)
            change 0 < ℓ (flatScale ℓ v a x)
            rw [apply_flatScale hv]
            nlinarith
          · exact Or.inr hx'
    _ ≤ μ (S ∩ Up) + μ (flatScale ℓ v a ⁻¹' (S ∩ Up)) + 0 := by
        rw [← addHaar_setOf_apply_eq_zero hv μ]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = ENNReal.ofReal (1 + a⁻¹) * μ (S ∩ Up) := by
        rw [hpre, add_zero, ENNReal.ofReal_add zero_le_one (inv_pos.2 ha).le, ENNReal.ofReal_one,
          add_mul, one_mul]

/-- **`Lᵖ` bound for the scaled extension**:
`‖scaledExtension ℓ v a g‖_{Lᵖ(U)} ≤ (1 + a⁻¹)^{1/p} ‖g‖_{Lᵖ(U₊)}`. -/
theorem eLpNorm_scaledExtension_le (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U) {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) (p : ℝ≥0∞) :
    eLpNorm (scaledExtension ℓ v a g) p (μ.restrict U) ≤
      ENNReal.ofReal (1 + a⁻¹) ^ (1 / p).toReal *
        eLpNorm g p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)) := by
  rw [scaledExtension_eq_comp]
  exact eLpNorm_comp_le_of_map_le hg measurable_scaledFold.aemeasurable
    (map_scaledFold_le hv ha hU) p

/-- Scaled extensions preserve `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.scaledExtension (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U)
    {G : Type*} [NormedAddCommGroup G] {g : E → G} {p : ℝ≥0∞}
    (hg : MemLp g p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    MemLp (PDEResLib.scaledExtension ℓ v a g) p (μ.restrict U) := by
  rw [scaledExtension_eq_comp]
  exact hg.comp_of_map_le measurable_scaledFold.aemeasurable (map_scaledFold_le hv ha hU)
    ENNReal.ofReal_ne_top

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The differential of a scaled extension as a sum of two truncated functions. -/
private theorem scaledExtensionDeriv_eq_indicator_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ℓ : E →L[ℝ] ℝ) (v : E) (a : ℝ) (Df : E → E →L[ℝ] F) :
    PDEResLib.scaledExtensionDeriv ℓ v a Df =
      {x | 0 < ℓ x}.indicator (PDEResLib.scaledExtension ℓ v a Df) +
        {x | 0 < ℓ x}ᶜ.indicator fun x ↦ (ContinuousLinearMap.compL ℝ E E F).flip
          (flatScale ℓ v a) (PDEResLib.scaledExtension ℓ v a Df x) := by
  funext x
  by_cases hx : 0 < ℓ x
  · rw [Pi.add_apply, indicator_of_mem (show x ∈ {x : E | 0 < ℓ x} from hx),
      indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x}ᶜ from fun h ↦ h hx), add_zero,
      scaledExtensionDeriv_of_pos a Df hx, scaledExtension_of_pos a Df hx]
  · rw [Pi.add_apply, indicator_of_notMem (show x ∉ {x : E | 0 < ℓ x} from hx),
      indicator_of_mem (show x ∈ {x : E | 0 < ℓ x}ᶜ from hx), zero_add,
      scaledExtensionDeriv_of_nonpos a Df (not_lt.1 hx),
      scaledExtension_of_nonpos a Df (not_lt.1 hx)]
    rfl

/-- The differential of a scaled extension is a.e. strongly measurable. -/
theorem aestronglyMeasurable_scaledExtensionDeriv (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Df : E → E →L[ℝ] F}
    (hDf : AEStronglyMeasurable Df (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    AEStronglyMeasurable (scaledExtensionDeriv ℓ v a Df) (μ.restrict U) := by
  have h₁ : AEStronglyMeasurable (scaledExtension ℓ v a Df) (μ.restrict U) := by
    rw [scaledExtension_eq_comp]
    exact hDf.comp_of_map_le measurable_scaledFold.aemeasurable (map_scaledFold_le hv ha hU)
  have hH : MeasurableSet {x : E | 0 < ℓ x} := measurableSet_lt measurable_const ℓ.measurable
  rw [scaledExtensionDeriv_eq_indicator_add]
  exact (h₁.indicator hH).add ((ContinuousLinearMap.continuous _).comp_aestronglyMeasurable
    h₁ |>.indicator hH.compl)

/-- **`Lᵖ` bound for the differential of the scaled extension**:
`‖scaledExtensionDeriv ℓ v a Df‖_{Lᵖ(U)} ≤ max 1 ‖Rₐ‖ (1 + a⁻¹)^{1/p} ‖Df‖_{Lᵖ(U₊)}`. -/
theorem eLpNorm_scaledExtensionDeriv_le (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Df : E → E →L[ℝ] F}
    (hDf : AEStronglyMeasurable Df (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) (p : ℝ≥0∞) :
    eLpNorm (scaledExtensionDeriv ℓ v a Df) p (μ.restrict U) ≤
      ENNReal.ofReal (max 1 ‖flatScale ℓ v a‖) * (ENNReal.ofReal (1 + a⁻¹) ^ (1 / p).toReal *
        eLpNorm Df p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (aestronglyMeasurable_scaledExtensionDeriv hv ha hU hDf) (g := scaledExtension ℓ v a Df)
    (ae_of_all _ fun x ↦ ?_) p).trans
    (by gcongr; exact eLpNorm_scaledExtension_le hv ha hU hDf p)
  by_cases hx : 0 < ℓ x
  · rw [scaledExtensionDeriv_of_pos a Df hx, scaledExtension_of_pos a Df hx]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  · rw [scaledExtensionDeriv_of_nonpos a Df (not_lt.1 hx),
      scaledExtension_of_nonpos a Df (not_lt.1 hx), mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

/-- The differential of a scaled extension of an `Lᵖ` differential is in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.scaledExtensionDeriv (hv : ℓ v = 1) (ha : 0 < a)
    (hU : MapsTo (flatScale ℓ v a) U U) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Df : E → E →L[ℝ] F} {p : ℝ≥0∞}
    (hDf : MemLp Df p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) :
    MemLp (PDEResLib.scaledExtensionDeriv ℓ v a Df) p (μ.restrict U) := by
  have h₁ := hDf.scaledExtension hv ha hU
  set P : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E E F).flip (flatScale ℓ v a)
  have h₂ : MemLp (fun x ↦ P (PDEResLib.scaledExtension ℓ v a Df x)) p (μ.restrict U) :=
    P.comp_memLp' h₁
  have hH : MeasurableSet {x : E | 0 < ℓ x} := measurableSet_lt measurable_const ℓ.measurable
  rw [scaledExtensionDeriv_eq_indicator_add]
  exact MemLp.add (ε := E →L[ℝ] F) (MemLp.indicator (ε := E →L[ℝ] F)
    hH.nullMeasurableSet h₁)
    (MemLp.indicator (ε := E →L[ℝ] F) hH.compl.nullMeasurableSet h₂)

/-- **Scaled extensions map `W^{1,p}(U₊)` to `W^{1,p}(U)`** (`1 ≤ p ≤ ∞`, `a > 0`,
`Rₐ U ⊆ U`). -/
theorem MemWkp.scaledExtension (hv : ℓ v = 1) (ha : 0 < a) (hU : MapsTo (flatScale ℓ v a) U U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemWkp μ (U ⊓ openHalfSpace ℓ) p 1 f) :
    MemWkp μ U p 1 (PDEResLib.scaledExtension ℓ v a f) := by
  obtain ⟨Df, hDf, hDfL⟩ : ∃ Df, HasWeakFDeriv μ (U ⊓ openHalfSpace ℓ) f Df ∧
      MemLp Df p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)) :=
    ⟨_, hf.hasWeakFDeriv, hf.memLp_weakFDeriv le_rfl⟩
  have hL := hf.memLp.scaledExtension hv ha hU
  have hDE := hDfL.scaledExtensionDeriv hv ha hU
  exact memWkp_one_iff.2 ⟨hL, _, hDf.scaledExtension hv ha hU
    (locallyIntegrableOn_of_memLp_restrict hL hp)
    (locallyIntegrableOn_of_memLp_restrict hDE hp), hDE⟩

end Lp

end PDEResLib
