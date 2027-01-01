import Mathlib.Analysis.InnerProductSpace.Convex
import PDEResLib.EllipticRegularity.Nonlocal.Boundary.GlobalHolder

/-!
# The distance to the boundary under interior and exterior ball conditions

If every boundary point of `Ω` is touched by balls of radius `r` from inside and from outside, then
near the boundary the distance to the complement differs from the distance to the tangent hyperplane
by at most `|y|²/r`, where `y` is the displacement. No regularity of the distance function is used:
the bounds follow from the comparison with the two balls.

## Main results

* `HasUniformInteriorBalls`: the interior ball condition with a fixed radius.
* `isHalfSpaceLike_infDist`: the approximation of the distance.
* `exists_le_infDist_smul`: points at distance `ρ` from a boundary point and from the complement.
-/

open Metric Set PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}

/-- **The interior ball condition with radius `r`**: every boundary point of `Ω` lies on the sphere
of a ball of radius `r` contained in `Ω`. -/
def HasUniformInteriorBalls (r : ℝ) (Ω : Set E) : Prop :=
  ∀ b ∈ frontier Ω, ∃ a : E, dist b a = r ∧ ball a r ⊆ Ω

/-- The ball with the distance to the complement as radius is contained in the set. -/
theorem ball_infDist_compl_subset (x : E) : ball x (infDist x Ωᶜ) ⊆ Ω :=
  disjoint_compl_right_iff_subset.1 disjoint_ball_infDist

/-- Vectors with maximal inner product are parallel. -/
theorem eq_smul_of_norm_add_eq {v w : E} {ρ r : ℝ} (hr : 0 < r) (hv : ‖v‖ = ρ) (hw : ‖w‖ = r)
    (h : ρ + r ≤ ‖v + w‖) : v = (ρ / r) • w := by
  have h1 : SameRay ℝ v w := sameRay_iff_norm_add.2 ((norm_add_le v w).antisymm (by rwa [hv, hw]))
  have h2 := h1.norm_smul_eq
  rw [hv, hw] at h2
  rw [div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ hr.ne']

/-- The upper bound of the distance by the distance to an exterior ball. -/
theorem infDist_compl_le (hr : 0 < r) {a : E} (h : Disjoint (ball a r) Ω) (hΩ : IsOpen Ω) (z : E) :
    infDist z Ωᶜ ≤ max (dist z a - r) 0 := by
  have hsub : closedBall a r ⊆ Ωᶜ := by
    rw [← closure_ball a hr.ne']
    exact (h.closure_left hΩ).subset_compl_right
  obtain ⟨y, hzy, hya⟩ := exists_dist_le_le (le_max_right (dist z a - r) 0) hr.le
    (by linarith [le_max_left (dist z a - r) 0] : dist z a ≤ r + max (dist z a - r) 0)
  exact (infDist_le_dist_of_mem (hsub (mem_closedBall.2 hya))).trans hzy

/-- The lower bound of the distance by the distance to the sphere of an interior ball. -/
theorem le_infDist_compl {a : E} (h : ball a r ⊆ Ω) (hne : (Ωᶜ : Set E).Nonempty) (z : E) :
    r - dist z a ≤ infDist z Ωᶜ := by
  refine (le_infDist hne).2 fun {p} hp ↦ ?_
  have h1 : r ≤ dist p a := not_lt.1 fun h' ↦ hp (h (mem_ball.2 h'))
  linarith [dist_triangle_left p a z]

/-- **The centres of the exterior and the interior ball** at the nearest boundary point `b` of `x`
lie on the line through `x` and `b`. -/
private theorem exists_centres_on_normal (hr : 0 < r) (hΩ : IsOpen Ω)
    (hint : HasUniformInteriorBalls r Ω) (hext : HasUniformExteriorBalls r Ω) {x : E} (hx : x ∈ Ω)
    (hρ : 0 < infDist x Ωᶜ) (hne : (Ωᶜ : Set E).Nonempty) :
    ∃ e a a' : E, ‖e‖ = 1 ∧ Disjoint (ball a r) Ω ∧ ball a' r ⊆ Ω ∧
      x - a = (infDist x Ωᶜ + r) • e ∧ x - a' = -((r - infDist x Ωᶜ) • e) := by
  set ρ := infDist x Ωᶜ
  obtain ⟨b, hb, hxb⟩ := exists_mem_frontier_infDist_compl_eq hΩ hx hne
  obtain ⟨a, hba, ha⟩ := hext b hb
  obtain ⟨a', hba', ha'⟩ := hint b hb
  have h1 : ρ + r ≤ dist x a := (disjoint_ball_ball_iff hρ hr).1
    (ha.symm.mono_left (ball_infDist_compl_subset x))
  have h2 : r + r ≤ dist a' a := (disjoint_ball_ball_iff hr hr).1 (ha.symm.mono_left ha')
  have hbn : ‖b - a‖ = r := by rw [← dist_eq_norm, hba]
  have e1 : x - b = (ρ / r) • (b - a) := eq_smul_of_norm_add_eq hr
    (by rw [← dist_eq_norm, ← hxb]) hbn (by rwa [sub_add_sub_cancel, ← dist_eq_norm])
  have e2 : a' - b = (r / r) • (b - a) := eq_smul_of_norm_add_eq hr
    (by rw [← dist_eq_norm, dist_comm, hba']) hbn (by rwa [sub_add_sub_cancel, ← dist_eq_norm])
  have hba2 : b - a = r • r⁻¹ • (b - a) := by rw [smul_inv_smul₀ hr.ne']
  refine ⟨r⁻¹ • (b - a), a, a', ?_, ha, ha', ?_, ?_⟩
  · rw [norm_smul, hbn, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  · rw [← sub_add_sub_cancel x b a, e1, add_smul, ← hba2, smul_smul, div_eq_mul_inv]
  · rw [← sub_sub_sub_cancel_right x a' b, e1, e2, div_self hr.ne', sub_smul, ← hba2, smul_smul,
      div_eq_mul_inv, one_smul, neg_sub]

/-- **The distance to the complement is close to the distance to a hyperplane** near the boundary,
if `Ω` has interior and exterior balls of radius `r`. -/
theorem isHalfSpaceLike_infDist (hr : 0 < r) (hΩ : IsOpen Ω) (hint : HasUniformInteriorBalls r Ω)
    (hext : HasUniformExteriorBalls r Ω) {x : E} (hρ : 0 < infDist x Ωᶜ)
    (hxr : infDist x Ωᶜ ≤ r / 2) :
    IsHalfSpaceLike (1 / r) (fun z ↦ infDist z Ωᶜ) x := by
  set ρ := infDist x Ωᶜ with hρdef
  have hne : (Ωᶜ : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hρ.ne' (by simp [hρdef, h])
  have hx : x ∈ Ω := not_notMem.1 fun h ↦ hρ.ne' (infDist_zero_of_mem h)
  obtain ⟨e, a, a', hen, ha, ha', hxa, hxa'⟩ := exists_centres_on_normal hr hΩ hint hext hx hρ hne
  rw [← hρdef] at hxa hxa'
  have hdx : dist x a = ρ + r := by
    rw [dist_eq_norm, hxa, norm_smul, hen, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨e, hen, fun y ↦ ?_⟩
  simp only
  rw [← hρdef]
  have hup := abs_max_dist_sub_sub_le hr a (by rw [hdx]; linarith : r < dist x a) y
  rw [hdx, hxa, inv_smul_smul₀ (by linarith), add_sub_cancel_right, max_eq_left hρ.le] at hup
  refine abs_le.2 ⟨?_, by linarith [(abs_le.1 hup).2, infDist_compl_le hr ha hΩ (x + y)]⟩
  -- the interior ball
  set D := dist (x + y) a' with hD
  have ht0 : 0 < 2 * (r - ρ) := by linarith
  have hD2 : D ^ 2 = (r - ρ) ^ 2 - 2 * ((r - ρ) * inner ℝ e y) + ‖y‖ ^ 2 := by
    rw [hD, dist_eq_norm, add_sub_right_comm, hxa', norm_add_sq_real, norm_neg, norm_smul, hen,
      inner_neg_left, real_inner_smul_left, mul_one, Real.norm_of_nonneg (by linarith)]
    ring
  have h5 : D - (r - ρ - inner ℝ e y) ≤ ‖y‖ ^ 2 / (2 * (r - ρ)) := by
    rw [le_div_iff₀ ht0]
    linarith [sq_nonneg (D - (r - ρ))]
  have h6 : ‖y‖ ^ 2 / (2 * (r - ρ)) ≤ 1 / r * ‖y‖ ^ 2 := by
    rw [one_div_mul_eq_div]
    gcongr
    linarith
  have h11 : max (ρ + inner ℝ e y) 0 ≤ infDist (x + y) Ωᶜ + 1 / r * ‖y‖ ^ 2 :=
    max_le (by linarith [le_infDist_compl ha' hne (x + y)]) (add_nonneg infDist_nonneg
      (by positivity))
  linarith

/-- **Points at a given distance from a boundary point**: for `ρ ≤ r` there is a unit vector `e`
with `dist(b + ρ e, Ωᶜ) ≥ ρ`. -/
theorem exists_le_infDist_smul (hr : 0 < r) (hint : HasUniformInteriorBalls r Ω) (hΩ : IsOpen Ω)
    {b : E} (hb : b ∈ frontier Ω) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r → ρ ≤ infDist (b + ρ • e) Ωᶜ := by
  obtain ⟨a, hba, ha⟩ := hint b hb
  have hn : ‖a - b‖ = r := by rw [← dist_eq_norm, dist_comm, hba]
  refine ⟨r⁻¹ • (a - b), by
    rw [norm_smul, hn, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne'],
    fun ρ hρ hρr ↦ le_trans (le_of_eq ?_) (le_infDist_compl ha ⟨b, (hΩ.frontier_eq ▸ hb).2⟩ _)⟩
  rw [dist_eq_norm, show b + ρ • r⁻¹ • (a - b) - a = (ρ * r⁻¹ - 1) • (a - b) by module, norm_smul,
    hn, Real.norm_of_nonpos (by
      rw [sub_nonpos, ← div_eq_mul_inv, div_le_one hr]
      exact hρr)]
  field_simp
  ring

end EllipticRegularity
