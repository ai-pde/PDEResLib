import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.HigherReflection
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.Flatten

/-!
# Even reflection of `W^{1,p}` functions across a hyperplane

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `ℓ : E →L[ℝ] ℝ`
a functional and `v` a vector with `ℓ v = 1`. The **flat reflection** `R x = x - (2 ℓ x) • v`
(`flatReflect`) exchanges the half-spaces `{ℓ > 0}` and `{ℓ < 0}` and fixes the hyperplane
`ker ℓ`; no inner product is needed (the reflection is oblique). For an open set `U` with
`R U ⊆ U`, the **even extension** of a function `f` on `U₊ = U ∩ {ℓ > 0}` is `f` on `{ℓ > 0}` and
`f ∘ R` on `{ℓ ≤ 0}` (`evenExtension`). It maps `W^{1,p}(U₊)` to `W^{1,p}(U)` (Evans §5.4, Thm 1,
step 1; Brezis, Lemma 9.2), for every `1 ≤ p ≤ ∞` and values in a Banach space.

This file is the case `a = 1` of the scaled reflections `Rₐ = flatScale ℓ v a` of
`Sobolev/Extension/HigherReflection.lean`: `R = R₁`, and the even extension, its
differential and the fold are the scaled ones of scale `1`. Every result here is a corollary of
the corresponding result for `Rₐ`. (The even extension is also the higher-order reflection of
order `1`, `babichExtension_one` in `Sobolev/Extension/C1Domain.lean`.)

## Main definitions

* `PDEResLib.flatReflect ℓ v = flatScale ℓ v 1`: the reflection `x ↦ x - (2 ℓ x) • v`, a
  continuous linear map.
* `PDEResLib.flatFold ℓ v`: the identity on `{ℓ > 0}` and the reflection elsewhere.
* `PDEResLib.evenExtension ℓ v f = f ∘ flatFold ℓ v` and
  `PDEResLib.evenExtensionDeriv ℓ v Df`: `Df` on `{ℓ > 0}` and `Df(R ·) ∘ R` elsewhere.

## Main results

* `PDEResLib.HasWeakFDeriv.evenExtension`: if `Df` is a weak differential of `f` on `U₊`, and the
  even extensions of `f` and `Df` are locally integrable on `U` (integrability up to the
  hyperplane), then `evenExtensionDeriv ℓ v Df` is a weak differential of `evenExtension ℓ v f`
  on `U`.
* `PDEResLib.MemWkp.evenExtension`: `f ∈ W^{1,p}(U₊)` implies `evenExtension ℓ v f ∈ W^{1,p}(U)`
  (`1 ≤ p`), with the bounds `PDEResLib.eLpNorm_evenExtension_le`
  (`‖evenExtension ℓ v f‖_{Lᵖ(U)} ≤ 2^{1/p} ‖f‖_{Lᵖ(U₊)}`) and
  `PDEResLib.eLpNorm_evenExtensionDeriv_le`.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-! ### The flat reflection -/

section Reflection

variable (ℓ v) in
/-- The **flat reflection** `x ↦ x - (2 ℓ x) • v` across the hyperplane `ker ℓ` along `v`: the
scaled reflection of scale `1`. -/
def flatReflect : E →L[ℝ] E :=
  flatScale ℓ v 1

/-- The scaled reflection of scale `1` is the flat reflection. -/
theorem flatScale_one : flatScale ℓ v 1 = flatReflect ℓ v :=
  rfl

/-- Formula for the reflection across the hyperplane `ℓ = 0` along `v`. -/
theorem flatReflect_apply (x : E) : flatReflect ℓ v x = x - (2 * ℓ x) • v := by
  rw [← flatScale_one, flatScale_apply]
  norm_num

variable (hv : ℓ v = 1)
include hv

/-- The flat reflection changes the sign of `ℓ`. -/
theorem apply_flatReflect (x : E) : ℓ (flatReflect ℓ v x) = -ℓ x := by
  rw [← flatScale_one, apply_flatScale hv, one_mul]

/-- The flat reflection is an involution. -/
theorem flatReflect_flatReflect (x : E) : flatReflect ℓ v (flatReflect ℓ v x) = x := by
  simpa [flatScale_one] using flatScale_inv_flatScale hv one_ne_zero x

/-- The flat reflection is the reflection `reflectAlong ℓ hv 0` across the graph of `0`. -/
theorem coe_flatReflect_eq_reflectAlong : ⇑(flatReflect ℓ v) = reflectAlong ℓ hv 0 := by
  funext x
  rw [flatReflect_apply, reflectAlong_apply, Pi.zero_apply]
  module

/-- The flat reflection as a continuous linear equivalence (it is its own inverse). -/
def flatReflectEquiv : E ≃L[ℝ] E :=
  flatScaleEquiv hv one_ne_zero

/-- The reflection equivalence has the reflection as its underlying map. -/
@[simp]
theorem coe_flatReflectEquiv : ⇑(flatReflectEquiv hv) = flatReflect ℓ v :=
  rfl

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The flat reflection preserves every additive Haar measure. -/
theorem measurePreserving_flatReflect : MeasurePreserving (flatReflect ℓ v) μ μ :=
  ⟨(flatReflect ℓ v).continuous.measurable, by
    rw [← flatScale_one, map_flatScale hv μ one_pos, inv_one, ENNReal.ofReal_one, one_smul]⟩

/-- **Folding an integral onto a half-space**: `∫ F = ∫_{ℓ > 0} (F + F ∘ R)` for integrable `F`. -/
theorem integral_eq_setIntegral_add_flatReflect {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x in {x | 0 < ℓ x}, (f x + f (flatReflect ℓ v x)) ∂μ := by
  simpa [flatScale_one] using integral_eq_setIntegral_add_flatScale hv μ one_pos hf

end Reflection

/-! ### The even extension -/

variable (ℓ v) in
/-- The **flat fold**: the identity on `{ℓ > 0}` and the flat reflection elsewhere. -/
def flatFold (x : E) : E :=
  scaledFold ℓ v 1 x

variable (ℓ v) in
/-- The **even extension** of `f` from `{ℓ > 0}` across the hyperplane `ker ℓ`: `f` on `{ℓ > 0}`
and `f ∘ R` elsewhere, `R = flatReflect ℓ v`. -/
def evenExtension {F : Type*} (f : E → F) : E → F :=
  scaledExtension ℓ v 1 f

variable (ℓ v) in
/-- The differential of the even extension: `Df` on `{ℓ > 0}` and `Df (R ·) ∘ R` elsewhere. -/
def evenExtensionDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Df : E → E →L[ℝ] F) : E → E →L[ℝ] F :=
  scaledExtensionDeriv ℓ v 1 Df

/-- The fold map is the identity on the half-space `ℓ > 0`. -/
theorem flatFold_of_pos {x : E} (hx : 0 < ℓ x) : flatFold ℓ v x = x :=
  ite_eq_left hx

/-- The fold map is the reflection where `ℓ ≤ 0`. -/
theorem flatFold_of_nonpos {x : E} (hx : ℓ x ≤ 0) : flatFold ℓ v x = flatReflect ℓ v x :=
  ite_eq_right (not_lt.2 hx)

/-- The even extension is composition with the fold map. -/
theorem evenExtension_eq_comp {F : Type*} (f : E → F) :
    evenExtension ℓ v f = f ∘ flatFold ℓ v :=
  scaledExtension_eq_comp 1 f

/-- The even extension agrees with `f` on the half-space `ℓ > 0`. -/
theorem evenExtension_of_pos {F : Type*} (f : E → F) {x : E} (hx : 0 < ℓ x) :
    evenExtension ℓ v f x = f x :=
  scaledExtension_of_pos 1 f hx

/-- Where `ℓ ≤ 0`, the even extension is `f` at the reflected point. -/
theorem evenExtension_of_nonpos {F : Type*} (f : E → F) {x : E} (hx : ℓ x ≤ 0) :
    evenExtension ℓ v f x = f (flatReflect ℓ v x) :=
  scaledExtension_of_nonpos 1 f hx

/-- The derivative of the even extension agrees with `Df` on the half-space `ℓ > 0`. -/
theorem evenExtensionDeriv_of_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Df : E → E →L[ℝ] F) {x : E} (hx : 0 < ℓ x) : evenExtensionDeriv ℓ v Df x = Df x :=
  scaledExtensionDeriv_of_pos 1 Df hx

/-- Where `ℓ ≤ 0`, the derivative of the even extension is `Df` at the reflected point composed with
the reflection. -/
theorem evenExtensionDeriv_of_nonpos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Df : E → E →L[ℝ] F) {x : E} (hx : ℓ x ≤ 0) :
    evenExtensionDeriv ℓ v Df x = (Df (flatReflect ℓ v x)).comp (flatReflect ℓ v) :=
  scaledExtensionDeriv_of_nonpos 1 Df hx

section Measure

variable (hv : ℓ v = 1)
include hv

/-- On the reflected side, the even extension takes the values of `f`: `f̃ (R x) = f x` for
`ℓ x > 0`. -/
theorem evenExtension_flatReflect {F : Type*} (f : E → F) {x : E} (hx : 0 < ℓ x) :
    evenExtension ℓ v f (flatReflect ℓ v x) = f x := by
  rw [evenExtension_of_nonpos f (by rw [apply_flatReflect hv]; linarith),
    flatReflect_flatReflect hv]

/-- At a reflected point, the derivative of the even extension is `Df x` composed with the
reflection. -/
theorem evenExtensionDeriv_flatReflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Df : E → E →L[ℝ] F) {x : E} (hx : 0 < ℓ x) :
    evenExtensionDeriv ℓ v Df (flatReflect ℓ v x) = (Df x).comp (flatReflect ℓ v) := by
  rw [evenExtensionDeriv_of_nonpos Df (by rw [apply_flatReflect hv]; linarith),
    flatReflect_flatReflect hv]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : Opens E}

omit hv [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The fold map is measurable. -/
theorem measurable_flatFold : Measurable (flatFold ℓ v) :=
  measurable_scaledFold

/-- **The fold is two-sheeted**: for `R U ⊆ U`, it pushes `μ|U` forward to at most
`2 μ|U₊`, `U₊ = U ∩ {ℓ > 0}`. -/
theorem map_flatFold_le (hU : MapsTo (flatReflect ℓ v) U U) :
    (μ.restrict U).map (flatFold ℓ v) ≤
      (2 : ℝ≥0∞) • μ.restrict ((U ⊓ openHalfSpace ℓ : Opens E) : Set E) := by
  have h := map_scaledFold_le (μ := μ) hv one_pos hU
  rwa [inv_one, one_add_one_eq_two, ENNReal.ofReal_ofNat] at h

end Measure

/-! ### The weak differential of the even extension -/

section WeakDeriv

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : Opens E} {f : E → F} {Df : E → E →L[ℝ] F}

/-- **Weak differential of the even extension.** If `Df` is a weak differential of `f` on
`U₊ = U ∩ {ℓ > 0}`, `R U ⊆ U`, and the even extensions of `f` and `Df` are locally integrable on
`U` (integrability up to the hyperplane), then `evenExtensionDeriv ℓ v Df` (`Df` on `{ℓ > 0}`,
`Df (R ·) ∘ R` elsewhere) is a weak differential of `evenExtension ℓ v f` on `U`. -/
theorem HasWeakFDeriv.evenExtension (hv : ℓ v = 1) (hU : MapsTo (flatReflect ℓ v) U U)
    (hf : HasWeakFDeriv μ (U ⊓ openHalfSpace ℓ) f Df)
    (hfi : LocallyIntegrableOn (evenExtension ℓ v f) U μ)
    (hDfi : LocallyIntegrableOn (evenExtensionDeriv ℓ v Df) U μ) :
    HasWeakFDeriv μ U (evenExtension ℓ v f) (evenExtensionDeriv ℓ v Df) :=
  hf.scaledExtension hv one_pos hU hfi hDfi

/-- **`Lᵖ` bound for the even extension**: `‖evenExtension ℓ v f‖_{Lᵖ(U)} ≤ 2^{1/p} ‖f‖_{Lᵖ(U₊)}`
for `R U ⊆ U`. -/
theorem eLpNorm_evenExtension_le (hv : ℓ v = 1) (hU : MapsTo (flatReflect ℓ v) U U)
    {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) (p : ℝ≥0∞) :
    eLpNorm (evenExtension ℓ v g) p (μ.restrict U) ≤
      2 ^ (1 / p).toReal * eLpNorm g p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E)) := by
  have h := eLpNorm_scaledExtension_le hv one_pos hU hg p
  rwa [inv_one, one_add_one_eq_two, ENNReal.ofReal_ofNat] at h

omit [CompleteSpace F] in
/-- **`Lᵖ` bound for the differential of the even extension**:
`‖evenExtensionDeriv ℓ v Df‖_{Lᵖ(U)} ≤ max 1 ‖R‖ 2^{1/p} ‖Df‖_{Lᵖ(U₊)}` for `R U ⊆ U`. -/
theorem eLpNorm_evenExtensionDeriv_le (hv : ℓ v = 1) (hU : MapsTo (flatReflect ℓ v) U U)
    (hDf : AEStronglyMeasurable Df (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) (p : ℝ≥0∞) :
    eLpNorm (evenExtensionDeriv ℓ v Df) p (μ.restrict U) ≤
      ENNReal.ofReal (max 1 ‖flatReflect ℓ v‖) * (2 ^ (1 / p).toReal *
        eLpNorm Df p (μ.restrict (U ⊓ openHalfSpace ℓ : Opens E))) := by
  have h := eLpNorm_scaledExtensionDeriv_le hv one_pos hU hDf p
  rwa [inv_one, one_add_one_eq_two, ENNReal.ofReal_ofNat] at h

/-- **The even extension maps `W^{1,p}(U₊)` to `W^{1,p}(U)`** (`1 ≤ p ≤ ∞`) for an open `U` with
`R U ⊆ U`, `U₊ = U ∩ {ℓ > 0}`, `R = flatReflect ℓ v`. -/
theorem MemWkp.evenExtension (hv : ℓ v = 1) (hU : MapsTo (flatReflect ℓ v) U U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : MemWkp μ (U ⊓ openHalfSpace ℓ) p 1 f) :
    MemWkp μ U p 1 (evenExtension ℓ v f) :=
  hf.scaledExtension hv one_pos hU hp

end WeakDeriv

end PDEResLib
