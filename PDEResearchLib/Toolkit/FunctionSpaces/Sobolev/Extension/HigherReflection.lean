import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.GraphCoordinates
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lp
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
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds ht).mono fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [h.deriv_eq, deriv_const]
  · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds ht).mono fun s hs => Real.smoothTransition.one_of_one_le hs.le
    rw [h.deriv_eq, deriv_const]

/-- The derivative of the smooth transition is bounded. -/
theorem exists_abs_deriv_smoothTransition_le : ∃ C, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => deriv_smoothTransition_eq_zero (by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact ht)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun t => by simpa [Real.norm_eq_abs] using hC t⟩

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

/-- The topological support of `halfSpaceCutoff ℓ k` is contained in `{x | 1 ≤ k * ℓ x}`. -/
theorem tsupport_halfSpaceCutoff_subset (k : ℕ) :
    tsupport (halfSpaceCutoff ℓ k) ⊆ {x | 1 ≤ k * ℓ x} :=
  closure_minimal (fun _ hx => not_lt.1 fun h => hx (halfSpaceCutoff_eq_zero h.le))
    (isClosed_le continuous_const (continuous_const.mul ℓ.continuous))

/-- The product of a compactly supported smooth function on `U` with the cut-off `χ_{k+1}`, as a
test function on `U ∩ {ℓ > 0}`. -/
def cutoffTestFunction {U : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (k : ℕ) :
    𝓓(U ⊓ openHalfSpace ℓ, ℝ) :=
  ⟨fun x => ψ x * halfSpaceCutoff ℓ (k + 1) x, hψ.mul (contDiff_halfSpaceCutoff _),
    hψc.mul_right, fun x hx => by
      refine ⟨hψU (tsupport_mul_subset_left hx), ?_⟩
      have h := tsupport_halfSpaceCutoff_subset (ℓ := ℓ) (k + 1) (tsupport_mul_subset_right hx)
      change 0 < ℓ x
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      by_contra h'
      have : ((k + 1 : ℕ) : ℝ) * ℓ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.1 h')
      exact absurd (mem_setOf_eq ▸ h) (by linarith)⟩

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

/-- The scaled reflection as a continuous linear equivalence. -/
def flatScaleEquiv {a : ℝ} (ha : a ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (flatScale ℓ v a) (flatScale ℓ v a⁻¹)
    (flatScale_inv_flatScale hv ha) (flatScale_flatScale_inv hv ha)

/-- If `a ≠ 0`, then the underlying function of `flatScaleEquiv hv ha` equals `flatScale ℓ v a`.
-/
@[simp]
theorem coe_flatScaleEquiv {a : ℝ} (ha : a ≠ 0) : ⇑(flatScaleEquiv hv ha) = flatScale ℓ v a :=
  rfl

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

end Scale

/-! ### The scaled extension -/

/-! ### The weak differential of the scaled extension -/

section WeakDeriv

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : Opens E} {f : E → F} {Df : E → E →L[ℝ] F} {a : ℝ}

end WeakDeriv

/-! ### `Lᵖ` bounds and `W^{1,p}` -/

section Lp

variable (ℓ v) in
/-- The **scaled fold**: the identity on `{ℓ > 0}` and `Rₐ` elsewhere. -/
def scaledFold (a : ℝ) (x : E) : E :=
  if 0 < ℓ x then x else flatScale ℓ v a x

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : Opens E} {a : ℝ}

end Lp

end PDEResLib
