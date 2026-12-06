import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Examples of Lipschitz and smooth domains

## Main results

* Locality and gluing: `IsLocalSupergraph.of_inter_eq` (only `Ω` near the point matters) and
  `HasGraphBoundary.inter` (intersections of sets with disjoint frontiers). Corollaries:
  removing a ball, `HasLipschitzBoundary.diff_closedBall`, `HasCkBoundary.diff_closedBall` and
  the `diff_ball` versions.
* Half-spaces: `{c < ℓ x}`, `{c ≤ ℓ x}`, `{ℓ x < c}` and `{ℓ x ≤ c}` have `C^k` boundary for
  every `k` (the graph function is constant), e.g. `hasCkBoundary_setOf_lt_apply`, and hence
  Lipschitz boundary.
* Balls in a normed space: `hasLipschitzBoundary_ball`, `hasLipschitzBoundary_closedBall` and
  the exterior domains `hasLipschitzBoundary_compl_ball`, `hasLipschitzBoundary_compl_closedBall`.
* Euclidean balls (inner-product space): `hasCkBoundary_ball`, `hasCkBoundary_closedBall`,
  `hasCkBoundary_compl_ball`, `hasCkBoundary_compl_closedBall`, for every `k : ℕ∞`, in
  particular `HasCkBoundary ⊤` (`C^∞`). Near a sphere point the graph function is
  `y ↦ -√(r² - ‖y‖²)` over the tangent hyperplane, made global by a smooth modification of the
  square root away from the base point.
* Boxes in `ι → ℝ` (sup norm): `hasLipschitzBoundary_pi_Ioo`, `hasLipschitzBoundary_Icc`, and in
  coordinates given by a continuous linear map `e : E →L[ℝ] (ι → ℝ)`:
  `hasLipschitzBoundary_preimage_pi_Ioo`, `hasLipschitzBoundary_preimage_Icc`.

## Implementation notes

* `HasCkBoundary` takes `k : ℕ∞`, so `⊤` means `C^∞`. There is no analytic class: a graph
  function analytic on the whole hyperplane cannot describe the boundary of a ball.
-/

open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Locality and intersections -/

section Locality

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω Ω' W : Set E} {x₀ : E}

end Locality

/-! ### Half-spaces -/

section HalfSpace

end HalfSpace

/-! ### Balls in a normed space -/

section NormedBall

end NormedBall

/-! ### Boxes -/

section Box

variable {ι : Type*} [Fintype ι]

end Box

/-! ### Euclidean balls -/

section EuclideanBall

/-- A smooth function on `ℝ` equal to `√s` for `s ≥ a > 0`: the square root of
`s₀ + (s - s₀) τ((s - s₀) / s₀)`, `s₀ = a / 2`, where `τ` is a smooth transition. -/
private theorem exists_contDiff_eq_sqrt {a : ℝ} (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ s, a ≤ s → φ s = √s := by
  set s₀ := a / 2 with hs₀_def
  have hs₀ : 0 < s₀ := half_pos ha
  set h : ℝ → ℝ := fun s => s₀ + (s - s₀) * Real.smoothTransition ((s - s₀) / s₀)
  have hpos : ∀ s, 0 < h s := fun s => by
    rcases le_or_gt s s₀ with hs | hs
    · rw [show h s = s₀ by simp [h, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hs₀.le)]]
      exact hs₀
    · exact add_pos_of_pos_of_nonneg hs₀
        (mul_nonneg (sub_pos.2 hs).le (Real.smoothTransition.nonneg _))
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  refine ⟨fun s => √(h s), hh.sqrt fun s => (hpos s).ne', fun s hs => ?_⟩
  have h1 : 1 ≤ (s - s₀) / s₀ := by rw [le_div_iff₀ hs₀]; linarith
  simp only [h, Real.smoothTransition.one_of_one_le h1, mul_one, add_sub_cancel]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Balls centred at `0` have `C^∞` boundary. -/
private theorem hasCkBoundary_ball_zero (r : ℝ) : HasCkBoundary ⊤ (ball (0 : F) r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact hasGraphBoundary_empty
  obtain ⟨φ, hφ, hφeq⟩ := exists_contDiff_eq_sqrt (a := r ^ 2 / 2) (by positivity)
  intro z hz
  rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
  -- the inward unit normal `ν = -z / r`, with `ℓ = ⟪ν, ·⟫` and `v = ν`
  set ν : F := -(r⁻¹ • z) with hν_def
  have hνν : ⟪ν, ν⟫ = 1 := by
    rw [hν_def, inner_neg_neg, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hz]
    field_simp
  set ℓ : F →L[ℝ] ℝ := innerSL ℝ ν with hℓ_def
  have hℓ : ∀ x, ℓ x = ⟪ν, x⟫ := fun x => innerSL_apply_apply ℝ ν x
  have hv : ℓ ν = 1 := by rw [hℓ, hνν]
  set π := kerProjAlong ℓ hv with hπ_def
  -- Pythagoras: `‖x‖² = ‖π x‖² + (ℓ x)²`
  have hpyth : ∀ x, ‖x‖ ^ 2 = ‖π x‖ ^ 2 + ℓ x ^ 2 := fun x => by
    have hx := coe_kerProjAlong_add_smul ℓ hv x
    have h0 : ⟪(π x : F), ν⟫ = 0 := by
      rw [real_inner_comm, ← hℓ]
      exact apply_coe_kerProjAlong ℓ hv x
    have hn : ‖ℓ x • ν‖ ^ 2 = ℓ x ^ 2 := by
      rw [norm_smul, mul_pow, ← real_inner_self_eq_norm_sq ν, hνν, Real.norm_eq_abs, sq_abs,
        mul_one]
    conv_lhs => rw [← hx]
    rw [norm_add_sq_real, real_inner_smul_right, h0, mul_zero, mul_zero, add_zero, hn,
      Submodule.coe_norm]
  have hℓz : ℓ z = -r := by
    rw [hℓ, hν_def, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz]
    field_simp
  have hπz : π z = 0 := by
    ext1
    rw [hπ_def, coe_kerProjAlong, hℓz, hν_def, smul_neg, neg_smul, neg_neg, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul, sub_self, ZeroMemClass.coe_zero]
  -- the graph function `y ↦ -√(r² - ‖y‖²)` near `0`, made global
  refine ⟨ℓ, ν, hv, fun y => -φ (r ^ 2 - ‖y‖ ^ 2), {x | ℓ x < 0} ∩ π ⁻¹' ball 0 (r / 2),
    (hφ.continuous.comp (continuous_const.sub (continuous_norm.pow 2))).neg,
    (hφ.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).neg,
    (isOpen_lt ℓ.continuous continuous_const).inter (isOpen_ball.preimage π.continuous),
    ⟨by simp only [mem_setOf_eq, hℓz]; linarith, by
      rw [mem_preimage, hπz]; exact mem_ball_self (half_pos hr)⟩, ?_, ?_⟩
  all_goals
    have key : ∀ x ∈ {x | ℓ x < 0} ∩ π ⁻¹' ball 0 (r / 2),
        φ (r ^ 2 - ‖π x‖ ^ 2) = √(r ^ 2 - ‖π x‖ ^ 2) := fun x ⟨_, hxB⟩ => by
      refine hφeq _ ?_
      have h1 : ‖π x‖ < r / 2 := mem_ball_zero_iff.1 hxB
      nlinarith [norm_nonneg (π x)]
  · rintro x ⟨hxU, hx⟩
    change -φ (r ^ 2 - ‖π x‖ ^ 2) < ℓ x at hx
    rw [key x hxU] at hx
    have hlt : -ℓ x < √(r ^ 2 - ‖π x‖ ^ 2) := by linarith
    rw [Real.lt_sqrt (by linarith [hxU.1.out])] at hlt
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) hr.le, hpyth]
    nlinarith
  · rintro x ⟨hxΩ, hxU⟩
    change -φ (r ^ 2 - ‖π x‖ ^ 2) ≤ ℓ x
    rw [key x hxU]
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) hr.le, hpyth] at hxΩ
    have : -ℓ x < √(r ^ 2 - ‖π x‖ ^ 2) :=
      (Real.lt_sqrt (by linarith [hxU.1.out])).2 (by nlinarith)
    linarith

/-- **Euclidean balls have `C^∞` boundary**: `HasCkBoundary k (ball c r)` for every `k : ℕ∞`,
in every real inner-product space. -/
theorem hasCkBoundary_ball (c : F) (r : ℝ) (k : ℕ∞) : HasCkBoundary k (ball c r) := by
  have : ball c r = (· + c) '' ball (0 : F) r := by
    ext x
    simp [Set.image_add_right, mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [this]
  exact ((hasCkBoundary_ball_zero r).mono le_top).image_add_right c

end EuclideanBall

end PDEResLib
