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
theorem ball_infDist_compl_subset (x : E) : ball x (infDist x Ωᶜ) ⊆ Ω := fun y hy ↦ by
  by_contra hy'
  have := infDist_le_dist_of_mem (x := x) (mem_compl hy')
  rw [dist_comm] at this
  exact absurd (mem_ball.1 hy) (not_lt.2 this)

/-- Vectors with maximal inner product are parallel. -/
theorem eq_smul_of_norm_add_eq {v w : E} {ρ r : ℝ} (hr : 0 < r) (hv : ‖v‖ = ρ) (hw : ‖w‖ = r)
    (h : ρ + r ≤ ‖v + w‖) : v = (ρ / r) • w := by
  have hρ : 0 ≤ ρ := hv ▸ norm_nonneg v
  have h1 : (ρ + r) ^ 2 ≤ ‖v + w‖ ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  rw [norm_add_sq_real, hv, hw] at h1
  have h2 : ‖r • v - ρ • w‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hv, hw, real_inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hρ]
    nlinarith [mul_nonneg hr.le hρ, mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.le hρ)]
  have h3 : r • v = ρ • w := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [div_eq_inv_mul, mul_smul, ← h3, inv_smul_smul₀ hr.ne']

/-- The upper bound of the distance by the distance to an exterior ball. -/
theorem infDist_compl_le (hr : 0 < r) {a : E} (h : Disjoint (ball a r) Ω) (hΩ : IsOpen Ω) (z : E) :
    infDist z Ωᶜ ≤ max (dist z a - r) 0 := by
  have hsub : closedBall a r ⊆ Ωᶜ := by
    rw [← closure_ball a hr.ne']
    exact (h.closure_left hΩ).subset_compl_right
  rcases le_or_gt (dist z a) r with hz | hz
  · rw [infDist_zero_of_mem (hsub (mem_closedBall.2 hz))]
    exact le_max_right _ _
  · have hd0 : 0 < dist z a := hr.trans hz
    set p := a + (r / dist z a) • (z - a) with hp
    have hpm : p ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm, hp, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd0.ne']
    refine (infDist_le_dist_of_mem (hsub hpm)).trans (le_trans (le_of_eq ?_) (le_max_left _ _))
    have e : z - p = (1 - r / dist z a) • (z - a) := by
      rw [hp]
      module
    rw [dist_eq_norm z p, e, norm_smul, ← dist_eq_norm z a, Real.norm_of_nonneg (by
      rw [sub_nonneg, div_le_one hd0]
      exact hz.le)]
    field_simp

/-- The lower bound of the distance by the distance to the sphere of an interior ball. -/
theorem le_infDist_compl {a : E} (h : ball a r ⊆ Ω) (hne : (Ωᶜ : Set E).Nonempty) (z : E) :
    r - dist z a ≤ infDist z Ωᶜ := by
  refine (le_infDist hne).2 fun {p} hp ↦ ?_
  have h1 : r ≤ dist p a := not_lt.1 fun h' ↦ hp (h (mem_ball.2 h'))
  linarith [dist_triangle_left p a z]

/-- **The distance to the complement is close to the distance to a hyperplane** near the boundary,
if `Ω` has interior and exterior balls of radius `r`. -/
theorem isHalfSpaceLike_infDist (hr : 0 < r) (hΩ : IsOpen Ω) (hint : HasUniformInteriorBalls r Ω)
    (hext : HasUniformExteriorBalls r Ω) {x : E} (hρ : 0 < infDist x Ωᶜ)
    (hxr : infDist x Ωᶜ ≤ r / 2) :
    IsHalfSpaceLike (1 / r) (fun z ↦ infDist z Ωᶜ) x := by
  set ρ := infDist x Ωᶜ with hρdef
  have hne : (Ωᶜ : Set E).Nonempty := by
    by_contra h
    rw [hρdef, not_nonempty_iff_eq_empty.1 h, infDist_empty] at hρ
    exact lt_irrefl _ hρ
  have hx : x ∈ Ω := by
    by_contra h
    rw [hρdef, infDist_zero_of_mem (mem_compl h)] at hρ
    exact lt_irrefl _ hρ
  obtain ⟨b, hb, hxb⟩ := exists_mem_frontier_infDist_compl_eq hΩ hx hne
  obtain ⟨a, hba, ha⟩ := hext b hb
  obtain ⟨a', hba', ha'⟩ := hint b hb
  have hballx : ball x ρ ⊆ Ω := ball_infDist_compl_subset x
  -- the centres lie on one line
  have h1 : ρ + r ≤ dist x a :=
    (disjoint_ball_ball_iff hρ hr).1 (ha.symm.mono_left hballx)
  have h2 : r + r ≤ dist a' a := (disjoint_ball_ball_iff hr hr).1 (ha.symm.mono_left ha')
  have hbn : ‖b - a‖ = r := by rw [← dist_eq_norm, hba]
  have e1 : x - b = (ρ / r) • (b - a) := eq_smul_of_norm_add_eq hr
    (by rw [← dist_eq_norm, ← hxb]) hbn (by rwa [sub_add_sub_cancel, ← dist_eq_norm])
  have e2 : a' - b = (r / r) • (b - a) := eq_smul_of_norm_add_eq hr
    (by rw [← dist_eq_norm, dist_comm, hba']) hbn (by rwa [sub_add_sub_cancel, ← dist_eq_norm])
  rw [div_self hr.ne', one_smul] at e2
  set e : E := r⁻¹ • (b - a) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, hbn, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have hba2 : b - a = r • e := by rw [he, smul_inv_smul₀ hr.ne']
  have hxa : x - a = (ρ + r) • e := by
    rw [← sub_add_sub_cancel x b a, e1, hba2, smul_smul, div_mul_cancel₀ _ hr.ne', add_smul]
  have hxa' : x - a' = -((r - ρ) • e) := by
    rw [← sub_sub_sub_cancel_right x a' b, e1, e2, hba2, smul_smul, div_mul_cancel₀ _ hr.ne',
      sub_smul, neg_sub]
  have hdx : dist x a = ρ + r := by
    rw [dist_eq_norm, hxa, norm_smul, hen, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨e, hen, fun y ↦ ?_⟩
  simp only
  rw [← hρdef]
  have hup := abs_max_dist_sub_sub_le hr a (by rw [hdx]; linarith : r < dist x a) y
  rw [hdx, hxa, inv_smul_smul₀ (by linarith), add_sub_cancel_right, max_eq_left hρ.le] at hup
  rw [abs_le]
  constructor
  · -- the interior ball
    have h3 := le_infDist_compl ha' hne (x + y)
    set D := dist (x + y) a' with hD
    set t := r - ρ with ht
    have ht0 : r / 2 ≤ t := by linarith
    have hD2 : D ^ 2 = t ^ 2 - 2 * (t * inner ℝ e y) + ‖y‖ ^ 2 := by
      rw [hD, dist_eq_norm, add_sub_right_comm, hxa', norm_add_sq_real, norm_neg, norm_smul, hen,
        inner_neg_left, real_inner_smul_left, mul_one, Real.norm_of_nonneg (by linarith)]
      ring
    have h4 : D ≤ t - inner ℝ e y + 1 / r * ‖y‖ ^ 2 := by
      have h5 : 2 * t * D ≤ 2 * t * (t - inner ℝ e y) + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (D - t)]
      have h6 : ‖y‖ ^ 2 ≤ 2 * t * (1 / r * ‖y‖ ^ 2) := by
        have h7 : 1 ≤ 2 * t * (1 / r) := by
          rw [mul_one_div, one_le_div hr]
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖y‖)]
      have h8 : 2 * t * D ≤ 2 * t * (t - inner ℝ e y + 1 / r * ‖y‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_left h8 (by linarith)
    have h9 : 0 ≤ 1 / r * ‖y‖ ^ 2 := by positivity
    have h10 : 0 ≤ infDist (x + y) Ωᶜ := infDist_nonneg
    have h11 : max (ρ + inner ℝ e y) 0 ≤ infDist (x + y) Ωᶜ + 1 / r * ‖y‖ ^ 2 :=
      max_le (by linarith) (by linarith)
    linarith
  · -- the exterior ball
    have h3 := infDist_compl_le hr ha hΩ (x + y)
    linarith [(abs_le.1 hup).2]

/-- **Points at a given distance from a boundary point**: for `ρ ≤ r` there is a unit vector `e`
with `dist(b + ρ e, Ωᶜ) ≥ ρ`. -/
theorem exists_le_infDist_smul (hr : 0 < r) (hint : HasUniformInteriorBalls r Ω) (hΩ : IsOpen Ω)
    {b : E} (hb : b ∈ frontier Ω) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r → ρ ≤ infDist (b + ρ • e) Ωᶜ := by
  obtain ⟨a, hba, ha⟩ := hint b hb
  have hbΩ : b ∈ Ωᶜ := by
    rw [hΩ.frontier_eq] at hb
    exact hb.2
  have hn : ‖a - b‖ = r := by rw [← dist_eq_norm, dist_comm, hba]
  refine ⟨r⁻¹ • (a - b), by
    rw [norm_smul, hn, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne'],
    fun ρ hρ hρr ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (le_infDist_compl ha ⟨b, hbΩ⟩ _)
  have e1 : b + ρ • r⁻¹ • (a - b) - a = (ρ / r - 1) • (a - b) := by
    rw [div_eq_mul_inv]
    module
  rw [dist_eq_norm, e1, norm_smul, hn, Real.norm_of_nonpos (by
    rw [sub_nonpos, div_le_one hr]
    exact hρr)]
  field_simp
  ring

end EllipticRegularity
