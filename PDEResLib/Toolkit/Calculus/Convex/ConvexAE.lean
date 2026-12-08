import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous

/-!
# Convex functions: almost-everywhere differentiability and subgradients

Two facts from convex analysis used in Brenier's theorem.

* `ae_differentiableAt_of_locallyLipschitzOn` — **Rademacher on open sets**: a function that is
  locally Lipschitz on an open set `U` of a finite-dimensional space is differentiable at
  almost every point of `U` (for any additive Haar measure). Mathlib states Rademacher for
  functions Lipschitz on a set; a countable subcover of `U` reduces to that case. In particular
  a convex function on an open convex set (locally Lipschitz by `ConvexOn.locallyLipschitzOn`)
  is differentiable almost everywhere there (`ConvexOn.ae_differentiableAt`).
* `gradient_eq_of_eventually_le` — at a point of differentiability, a local **subgradient** is
  the gradient: if `f x + ⟪y, w − x⟫ ≤ f w` for `w` near `x`, then `∇f(x) = y` (the function
  `w ↦ f w − ⟪y, w⟫` has a local minimum at `x`).

`measurable_gradient` records that `x ↦ ∇f(x)` is measurable for every `f`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace OptimalTransport

section Rademacher

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Rademacher's theorem on an open set**: a function locally Lipschitz on an open set `U` is
differentiable at almost every point of `U`. -/
theorem ae_differentiableAt_of_locallyLipschitzOn {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : LocallyLipschitzOn U f) : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x := by
  have key : ∀ x : U, ∃ t : Set E, IsOpen t ∧ (x : E) ∈ t ∧ ∃ K, LipschitzOnWith K f t := by
    rintro ⟨x, hx⟩
    obtain ⟨K, t, ht, hK⟩ := hf hx
    rw [hU.nhdsWithin_eq hx] at ht
    obtain ⟨t', ht't, ht'o, hxt'⟩ := mem_nhds_iff.mp ht
    exact ⟨t', ht'o, hxt', K, hK.mono ht't⟩
  choose t hto hxt K hK using key
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable t hto
  have hae : ∀ i ∈ S, ∀ᵐ x ∂μ, x ∈ t i → DifferentiableAt ℝ f x := fun i _ => by
    filter_upwards [(hK i).ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxt
    exact (hx hxt).differentiableAt ((hto i).mem_nhds hxt)
  filter_upwards [(ae_ball_iff hS).mpr hae] with x hx hxU
  have hmem : x ∈ ⋃ i, t i := mem_iUnion.mpr ⟨⟨x, hxU⟩, hxt _⟩
  rw [← hSU] at hmem
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hmem
  exact hx i hi hxi

/-- A convex function on an open convex set is differentiable almost everywhere there. -/
theorem ConvexOn.ae_differentiableAt {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ConvexOn ℝ U f) : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x :=
  ae_differentiableAt_of_locallyLipschitzOn hU (hf.locallyLipschitzOn hU)

end Rademacher

section Subgradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- At a point of differentiability a local subgradient is the gradient. -/
theorem gradient_eq_of_eventually_le {f : V → ℝ} {x y : V} (hd : DifferentiableAt ℝ f x)
    (hle : ∀ᶠ w in 𝓝 x, f x + ⟪y, w - x⟫ ≤ f w) : gradient f x = y := by
  set L : V →L[ℝ] ℝ := innerSL ℝ y with hL
  have hmin : IsLocalMin (fun w => f w - L w) x := by
    filter_upwards [hle] with w hw
    simp only [hL, innerSL_apply_apply]
    rw [inner_sub_right] at hw
    linarith
  have hderiv : HasFDerivAt (fun w => f w - L w) (fderiv ℝ f x - L) x :=
    hd.hasFDerivAt.sub L.hasFDerivAt
  have h0 := hmin.hasFDerivAt_eq_zero hderiv
  have hfd : fderiv ℝ f x = L := sub_eq_zero.mp h0
  have hdual : (InnerProductSpace.toDual ℝ V) y = fderiv ℝ f x := by
    rw [hfd]
    ext v
    simp [hL]
  have hg : HasGradientAt f y x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hd.hasFDerivAt
  exact hg.gradient

variable [MeasurableSpace V] [BorelSpace V]

/-- `x ↦ ∇f(x)` is measurable for every `f`. -/
theorem measurable_gradient (f : V → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

end Subgradient

end OptimalTransport
