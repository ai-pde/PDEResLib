import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Sup-convolutions

The sup-convolution of a function `u` on a compact set `K` with the parameter `ε > 0` is
`uᵋ x = sup_{y ∈ K} (u y - ‖x - y‖² / (2ε))`. It is defined on the whole space, it is semiconvex, it
lies above `u` on `K`, and it converges to `u` as `ε → 0`.

## Main definitions

* `supConvolution K ε u`: the sup-convolution.

## Main results

* `exists_supConvolution_eq`: the supremum is attained.
* `convexOn_supConvolution_add`: the function `uᵋ + ‖·‖² / (2ε)` is convex.
* `norm_sub_sq_le_of_supConvolution_eq`: the supremum is attained near `x`.
* `exists_supConvolution_close`, `supConvolution_le_add`: closeness to `u` for small `ε`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 5.1.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] {K : Set E} {ε : ℝ} {u : E → ℝ} {x y : E}

/-- The **sup-convolution** `uᵋ x = sup_{y ∈ K} (u y - ‖x - y‖² / (2ε))`. -/
def supConvolution (K : Set E) (ε : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  sSup ((fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) '' K)

/-- The supremum in the sup-convolution is attained. -/
theorem exists_supConvolution_eq (hK : IsCompact K) (hne : K.Nonempty) (hu : ContinuousOn u K)
    (ε : ℝ) (x : E) : ∃ y ∈ K, supConvolution K ε u x = u y - ‖x - y‖ ^ 2 / (2 * ε) :=
  hK.exists_sSup_image_eq hne (by fun_prop)

/-- The values `u y - ‖x - y‖² / (2ε)` are at most the sup-convolution. -/
theorem le_supConvolution (hK : IsCompact K) (hu : ContinuousOn u K) (ε : ℝ) (x : E) (hy : y ∈ K) :
    u y - ‖x - y‖ ^ 2 / (2 * ε) ≤ supConvolution K ε u x :=
  le_csSup (hK.bddAbove_image (by fun_prop)) ⟨y, hy, rfl⟩

/-- The sup-convolution lies above the function. -/
theorem self_le_supConvolution (hK : IsCompact K) (hu : ContinuousOn u K) (ε : ℝ) (hx : x ∈ K) :
    u x ≤ supConvolution K ε u x := by
  simpa using le_supConvolution hK hu ε x hx

/-- The supremum in the sup-convolution at `x` is attained near `x`. -/
theorem norm_sub_sq_le_of_supConvolution_eq (hK : IsCompact K) (hu : ContinuousOn u K) (hε : 0 < ε)
    (hx : x ∈ K) (h : supConvolution K ε u x = u y - ‖x - y‖ ^ 2 / (2 * ε)) :
    ‖x - y‖ ^ 2 ≤ 2 * ε * (u y - u x) := by
  have h1 := self_le_supConvolution hK hu ε hx
  rw [h, le_sub_comm, div_le_iff₀ (by positivity)] at h1
  linarith

/-- The parameter of a sup-convolution can be chosen so that the suprema at the points of `K` are
attained within a given distance `σ`. -/
theorem exists_supConvolution_close (hK : IsCompact K) (hu : ContinuousOn u K) {v : E → ℝ}
    (hv : ContinuousOn v K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ y ∈ K,
      (supConvolution K ε u x = u y - ‖x - y‖ ^ 2 / (2 * ε) → ‖x - y‖ < σ) ∧
      (supConvolution K ε v x = v y - ‖x - y‖ ^ 2 / (2 * ε) → ‖x - y‖ < σ) := by
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hu
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hv
  set B := max (max B₁ B₂) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  set ε := σ ^ 2 / (4 * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεB : 2 * ε * (2 * B) < σ ^ 2 := by
    have h1 : 2 * ε * (2 * B) = σ ^ 2 * (B / (B + 1)) := by
      rw [hε]
      field_simp
      ring
    rw [h1]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  have key : ∀ w : E → ℝ, ContinuousOn w K → (∀ z ∈ K, ‖w z‖ ≤ B) → ∀ x ∈ K, ∀ y ∈ K,
      supConvolution K ε w x = w y - ‖x - y‖ ^ 2 / (2 * ε) → ‖x - y‖ < σ := by
    intro w hw hwB x hx y hy h
    have h1 := norm_sub_sq_le_of_supConvolution_eq hK hw hε0 hx h
    have h2 : w y - w x ≤ 2 * B := by
      linarith [(le_abs_self _).trans (hwB y hy), (neg_abs_le (w x)), hwB x hx,
        Real.norm_eq_abs (w x)]
    have h3 : ‖x - y‖ ^ 2 < σ ^ 2 := (h1.trans (by gcongr)).trans_lt hεB
    exact lt_of_pow_lt_pow_left₀ 2 hσ.le h3
  exact ⟨ε, hε0, fun x hx y hy ↦ ⟨key u hu (fun z hz ↦ (hB₁ z hz).trans
    ((le_max_left _ _).trans (le_max_left _ _))) x hx y hy, key v hv (fun z hz ↦ (hB₂ z hz).trans
    ((le_max_right _ _).trans (le_max_left _ _))) x hx y hy⟩⟩

/-- A sup-convolution exceeds the function by at most the oscillation of the function. -/
theorem supConvolution_le_add (hK : IsCompact K) (hu : ContinuousOn u K) {ε σ η : ℝ}
    (hε : 0 < ε) (hosc : ∀ a ∈ K, ∀ b ∈ K, dist a b < σ → dist (u a) (u b) < η) {x : E} (hx : x ∈ K)
    (hclose : ∀ y ∈ K, supConvolution K ε u x = u y - ‖x - y‖ ^ 2 / (2 * ε) → ‖x - y‖ < σ) :
    supConvolution K ε u x ≤ u x + η := by
  obtain ⟨y, hy, h⟩ := exists_supConvolution_eq hK ⟨x, hx⟩ hu ε x
  have h1 := hosc y hy x hx (by rw [dist_comm, dist_eq_norm]; exact hclose y hy h)
  rw [Real.dist_eq] at h1
  have h2 : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := by positivity
  linarith [le_abs_self (u y - u x)]

/-- **The sup-convolution is semiconvex**: `uᵋ + ‖·‖² / (2ε)` is convex. -/
theorem convexOn_supConvolution_add [InnerProductSpace ℝ E] (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (ε : ℝ) :
    ConvexOn ℝ univ fun x ↦ supConvolution K ε u x + ε⁻¹ / 2 * ‖x‖ ^ 2 := by
  have h1 : ∀ x y, u y - ‖x - y‖ ^ 2 / (2 * ε) + ε⁻¹ / 2 * ‖x‖ ^ 2 =
      u y - ε⁻¹ / 2 * ‖y‖ ^ 2 + ε⁻¹ * ⟪y, x⟫ := by
    intro x y
    rw [norm_sub_sq_real, real_inner_comm x y]
    ring
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y, hy, hmax⟩ := exists_supConvolution_eq hK hne hu ε (a • x + b • z)
  have hx := le_supConvolution hK hu ε x hy
  have hz := le_supConvolution hK hu ε z hy
  dsimp only
  rw [hmax, h1, inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hx (ε⁻¹ / 2 * ‖x‖ ^ 2)) ha
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left hz (ε⁻¹ / 2 * ‖z‖ ^ 2)) hb
  rw [h1] at h2 h3
  have h4 : u y - ε⁻¹ / 2 * ‖y‖ ^ 2 =
      a * (u y - ε⁻¹ / 2 * ‖y‖ ^ 2) + b * (u y - ε⁻¹ / 2 * ‖y‖ ^ 2) := by
    rw [← add_mul, hab, one_mul]
  linarith

end PDEResLib
