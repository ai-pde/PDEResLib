import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Iterated derivatives of integrals with a parameter

Let `F : X → α → E` be smooth in the first variable. If all derivatives in `x` are dominated,
locally uniformly in `x`, by integrable functions, then `x ↦ ∫ F x a ∂μ` is smooth, and its
derivatives of all orders are the integrals of the derivatives.

## Main results

* `contDiff_integral_of_dominated`: smoothness of the integral.
* `iteratedFDeriv_integral_of_dominated`: `Dⁿ ∫ F(x, a) dμ(a) = ∫ Dⁿₓ F(x, a) dμ(a)`.
* `continuous_iteratedFDeriv_prodMk`: for a jointly smooth function, the partial derivatives are
  continuous in the other variable. This gives the measurability needed above.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

namespace PDEResLib

variable {X Y α E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivatives in the first variable of a jointly smooth function, as restrictions of
the derivatives of the function. -/
theorem iteratedFDeriv_prodMk_left {Φ : X × Y → E} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) (x : X) (y : Y) :
    iteratedFDeriv ℝ n (fun x ↦ Φ (x, y)) x =
      (iteratedFDeriv ℝ n Φ (x, y)).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inl ℝ X Y := by
  have h := (ContinuousLinearMap.inl ℝ X Y).iteratedFDeriv_comp_right
    (f := fun z ↦ Φ (z + (0, y))) (i := n) (n := ∞) (hΦ.comp (contDiff_id.add contDiff_const)) x
    (by exact_mod_cast le_top)
  have h' : (fun z ↦ Φ (z + (0, y))) ∘ ContinuousLinearMap.inl ℝ X Y = fun x ↦ Φ (x, y) := by
    ext x
    simp
  rw [← h', h, iteratedFDeriv_comp_add_right]
  simp

/-- The derivatives of `y ↦ Φ(x, y)` in terms of those of `Φ`. -/
theorem iteratedFDeriv_prodMk_right {Φ : X × Y → E} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) (x : X) (y : Y) :
    iteratedFDeriv ℝ n (fun y ↦ Φ (x, y)) y =
      (iteratedFDeriv ℝ n Φ (x, y)).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inr ℝ X Y := by
  have h := (ContinuousLinearMap.inr ℝ X Y).iteratedFDeriv_comp_right
    (f := fun z ↦ Φ (z + (x, 0))) (i := n) (n := ∞) (hΦ.comp (contDiff_id.add contDiff_const)) y
    (by exact_mod_cast le_top)
  have h' : (fun z ↦ Φ (z + (x, 0))) ∘ ContinuousLinearMap.inr ℝ X Y = fun y ↦ Φ (x, y) := by
    ext y
    simp
  rw [← h', h, iteratedFDeriv_comp_add_right]
  simp

/-- The partial derivatives in the first variable of a jointly smooth function are jointly
continuous. -/
theorem continuous_iteratedFDeriv_prodMk {Φ : X × Y → E} (hΦ : ContDiff ℝ ∞ Φ) (n : ℕ) :
    Continuous fun z : X × Y ↦ iteratedFDeriv ℝ n (fun x ↦ Φ (x, z.2)) z.1 := by
  simp only [iteratedFDeriv_prodMk_left hΦ]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := E)
    fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ X Y).continuous.comp
    (hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top))

variable [CompleteSpace E] [MeasurableSpace α] {μ : Measure α} {F : X → α → E}

/-- The integrals of the derivatives form a Taylor series of the integral. -/
private theorem hasFTaylorSeriesUpTo_integral (hF : ∀ a, ContDiff ℝ ∞ fun x ↦ F x a)
    (hmeas : ∀ (n : ℕ) (x : X),
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ n (fun x ↦ F x a) x) μ)
    (hbound : ∀ (n : ℕ) (x₀ : X), ∃ s ∈ 𝓝 x₀, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ a, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun x ↦ F x a) x‖ ≤ b a) :
    HasFTaylorSeriesUpTo ∞ (fun x ↦ ∫ a, F x a ∂μ)
      fun x n ↦ ∫ a, iteratedFDeriv ℝ n (fun x ↦ F x a) x ∂μ := by
  have hint (n : ℕ) (x : X) : Integrable (fun a ↦ iteratedFDeriv ℝ n (fun x ↦ F x a) x) μ := by
    obtain ⟨s, hs, b, hb, h⟩ := hbound n x
    exact hb.mono' (hmeas n x) (Eventually.of_forall fun a ↦ h a x (mem_of_mem_nhds hs))
  have hd (n : ℕ) (x₀ : X) : HasFDerivAt (fun x ↦ ∫ a, iteratedFDeriv ℝ n (fun x ↦ F x a) x ∂μ)
      (∫ a, iteratedFDeriv ℝ (n + 1) (fun x ↦ F x a) x₀ ∂μ).curryLeft x₀ := by
    obtain ⟨s, hs, b, hb, h⟩ := hbound (n + 1) x₀
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ X) E)
    have hL (a : α) (x : X) : fderiv ℝ (iteratedFDeriv ℝ n fun x ↦ F x a) x
        = L (iteratedFDeriv ℝ (n + 1) (fun x ↦ F x a) x) := by
      rw [fderiv_iteratedFDeriv]
      rfl
    have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ) (s := s)
      (F := fun x a ↦ iteratedFDeriv ℝ n (fun x ↦ F x a) x)
      (F' := fun x a ↦ fderiv ℝ (iteratedFDeriv ℝ n fun x ↦ F x a) x) (bound := b) hs
      (Eventually.of_forall fun x ↦ hmeas n x) (hint n x₀)
      (by
        simp only [hL]
        exact L.continuous.comp_aestronglyMeasurable (hmeas (n + 1) x₀))
      (Eventually.of_forall fun a x hx ↦ by
        rw [hL, L.norm_map]
        exact h a x hx) hb
      (Eventually.of_forall fun a x _ ↦
        ((hF a).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
          x).hasFDerivAt)
    simp only [hL] at h1
    have h2 := ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
      (E := X [×(n + 1)]→L[ℝ] E) (F := X →L[ℝ] X [×n]→L[ℝ] E) L.toContinuousLinearEquiv
      fun a ↦ iteratedFDeriv ℝ (n + 1) (fun x ↦ F x a) x₀
    exact h1.congr_fderiv h2
  refine ⟨fun x ↦ ?_, fun n _ x ↦ hd n x, fun n _ ↦ ?_⟩
  · have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ X) E 0).integral_comp_comm
      (hint 0 x)
    rw [ContinuousMultilinearMap.curry0]
    simpa using h.symm
  · exact continuous_iff_continuousAt.2 fun x ↦ (hd n x).continuousAt

/-- **Smoothness of integrals with a parameter.** If `F` is smooth in `x`, and every derivative in
`x` is bounded near every point by an integrable function, then `x ↦ ∫ F x a ∂μ` is smooth. -/
theorem contDiff_integral_of_dominated (hF : ∀ a, ContDiff ℝ ∞ fun x ↦ F x a)
    (hmeas : ∀ (n : ℕ) (x : X),
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ n (fun x ↦ F x a) x) μ)
    (hbound : ∀ (n : ℕ) (x₀ : X), ∃ s ∈ 𝓝 x₀, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ a, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun x ↦ F x a) x‖ ≤ b a) :
    ContDiff ℝ ∞ fun x ↦ ∫ a, F x a ∂μ :=
  (hasFTaylorSeriesUpTo_integral hF hmeas hbound).contDiff

/-- **Differentiation under the integral, all orders.** If `F` is smooth in `x`, and every
derivative in `x` is bounded near every point by an integrable function, then
`Dⁿ ∫ F(x, a) dμ(a) = ∫ Dⁿₓ F(x, a) dμ(a)`. -/
theorem iteratedFDeriv_integral_of_dominated (hF : ∀ a, ContDiff ℝ ∞ fun x ↦ F x a)
    (hmeas : ∀ (n : ℕ) (x : X),
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ n (fun x ↦ F x a) x) μ)
    (hbound : ∀ (n : ℕ) (x₀ : X), ∃ s ∈ 𝓝 x₀, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ a, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun x ↦ F x a) x‖ ≤ b a) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (fun x ↦ ∫ a, F x a ∂μ) x =
      ∫ a, iteratedFDeriv ℝ n (fun x ↦ F x a) x ∂μ :=
  ((hasFTaylorSeriesUpTo_integral hF hmeas hbound).eq_iteratedFDeriv (m := n)
    (by exact_mod_cast le_top) x).symm

end PDEResLib
