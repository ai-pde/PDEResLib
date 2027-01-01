import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Holder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SpaceTime
import PDEResLib.Toolkit.Calculus.Differentiation.DerivativeInterpolation

/-!
# The variation of functions of class `C^{2,1}`

Bounds of `Du` and `∂ₜu` control the variation of `u`. Bounds of `D²u` and `∂ₜu` control the
variation of `Du`, also in time, although the mixed derivative of `u` need not exist: `Du` is
Lipschitz continuous for the parabolic distance, so Hölder continuous in time with the exponent
`1/2`.

## Main definitions

* `closedCylinder z r`: the closed backward cylinder `[t₀ − r², t₀] × B̄_r(x₀)`.

## Main results

* `IsC21On.norm_sub_le`: the variation of `u`.
* `IsC21On.norm_spaceFDeriv_sub_le_of_closedBall`: the variation of `Du` on a convex product set
  that contains a ball.
* `IsC21On.norm_spaceFDeriv_sub_le`: the variation of `Du`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-! ### Closed cylinders -/

section Cylinder

variable {E : Type*} [NormedAddCommGroup E]

/-- The closed backward cylinder `[t₀ − r², t₀] × B̄_r(x₀)`, `z = (t₀, x₀)`. -/
def closedCylinder (z : ℝ × E) (r : ℝ) : Set (ℝ × E) := Icc (z.1 - r ^ 2) z.1 ×ˢ closedBall z.2 r

/-- The center belongs to the closed cylinder. -/
theorem mem_closedCylinder_self (z : ℝ × E) {r : ℝ} (hr : 0 ≤ r) : z ∈ closedCylinder z r :=
  ⟨⟨by linarith [sq_nonneg r], le_rfl⟩, mem_closedBall_self hr⟩

/-- The half-open cylinder is contained in the closed one. -/
theorem cylinder_subset_closedCylinder (z : ℝ × E) (r : ℝ) : cylinder z r ⊆ closedCylinder z r :=
  prod_mono Ioc_subset_Icc_self ball_subset_closedBall

/-- A closed cylinder is contained in the half-open cylinders with a larger radius. -/
theorem closedCylinder_subset_cylinder (z : ℝ × E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    closedCylinder z r ⊆ cylinder z R := by
  have h1 : r ^ 2 < R ^ 2 := by gcongr
  exact prod_mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) (closedBall_subset_ball hrR)

/-- Concentric closed cylinders are nested. -/
theorem closedCylinder_subset_closedCylinder (z : ℝ × E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    closedCylinder z r ⊆ closedCylinder z R :=
  prod_mono (Icc_subset_Icc_left (by gcongr)) (closedBall_subset_closedBall hrR)

/-- The points of a closed cylinder have at most the distance `r` from the center. -/
theorem parabolicDist_le_of_mem_closedCylinder {z y : ℝ × E} {r : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ closedCylinder z r) : parabolicDist y z ≤ r := by
  refine max_le ?_ (mem_closedBall.1 hy.2)
  rw [Real.sqrt_le_left hr, abs_le]
  exact ⟨by linarith [hy.1.1], by linarith [hy.1.2, sq_nonneg r]⟩

/-- The points in the past at the distance at most `r` belong to the closed cylinder. -/
theorem mem_closedCylinder_of_parabolicDist_le {z y : ℝ × E} {r : ℝ} (ht : y.1 ≤ z.1)
    (hy : parabolicDist y z ≤ r) : y ∈ closedCylinder z r := by
  have h1 := (abs_sub_le_sq_parabolicDist y z).trans
    (pow_le_pow_left₀ (parabolicDist_nonneg y z) hy 2)
  exact ⟨⟨by linarith [(abs_le.1 h1).1], ht⟩, mem_closedBall.2 ((le_max_right _ _).trans hy)⟩

/-- A Hölder bound for the parabolic distance gives continuity. -/
theorem continuousOn_of_le_parabolicDist {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] {g : ℝ × E → G} {S : Set (ℝ × E)} {K α : ℝ} (hα : 0 < α)
    (h : ∀ z ∈ S, ∀ w ∈ S, ‖g z - g w‖ ≤ K * parabolicDist z w ^ α) : ContinuousOn g S :=
  fun z hz ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ h w hw z hz) ?_)
    have h1 : Continuous fun w : ℝ × E ↦ K * parabolicDist w z ^ α := by
      refine continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ .inr hα.le)
      unfold parabolicDist
      fun_prop
    simpa [hα.ne', parabolicDist_self] using
      (h1.tendsto z).mono_left (nhdsWithin_le_nhds (s := S))

/-- Closed cylinders of finite-dimensional spaces are compact. -/
theorem isCompact_closedCylinder [ProperSpace E] (z : ℝ × E) (r : ℝ) :
    IsCompact (closedCylinder z r) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

end Cylinder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : ℝ × E → F} {U : Set (ℝ × E)}

/-- **The variation in time** of a function of class `C^{2,1}` with `|∂ₜu| ≤ M`. -/
theorem IsC21On.norm_sub_le_of_timeDeriv (hu : IsC21On u U) {I : Set ℝ} (hI : Convex ℝ I) {x : E}
    {M : ℝ} (hsub : ∀ s ∈ I, (s, x) ∈ U) (h3 : ∀ s ∈ I, ‖timeDeriv u (s, x)‖ ≤ M) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : ‖u (s, x) - u (t, x)‖ ≤ M * |s - t| :=
  hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ u (s, x))
    (fun s hs ↦ (hu.differentiableAt_time (s, x) (hsub s hs)).hasDerivAt.hasDerivWithinAt) h3 ht hs

/-- **The variation of a function of class `C^{2,1}`** between two points of a convex product set,
first in time and then in space. -/
theorem IsC21On.norm_sub_le (hu : IsC21On u U) {I : Set ℝ} {B : Set E} (hI : Convex ℝ I)
    (hB : Convex ℝ B) (hsub : I ×ˢ B ⊆ U) {M₁ M₃ : ℝ}
    (h1 : ∀ w ∈ I ×ˢ B, ‖spaceFDeriv u w‖ ≤ M₁) (h3 : ∀ w ∈ I ×ˢ B, ‖timeDeriv u w‖ ≤ M₃)
    {y z : ℝ × E} (hy : y ∈ I ×ˢ B) (hz : z ∈ I ×ˢ B) :
    ‖u y - u z‖ ≤ M₃ * |y.1 - z.1| + M₁ * dist y.2 z.2 := by
  have e1 := hu.norm_sub_le_of_timeDeriv hI (fun s hs ↦ hsub ⟨hs, hy.2⟩)
    (fun s hs ↦ h3 (s, y.2) ⟨hs, hy.2⟩) hy.1 hz.1
  have e2 : ‖u (z.1, y.2) - u z‖ ≤ M₁ * dist y.2 z.2 := by
    rw [dist_eq_norm]
    exact hB.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x ↦ u (z.1, x))
      (fun x hx ↦ hu.differentiableAt_space (z.1, x) (hsub ⟨hz.1, hx⟩))
      (fun x hx ↦ h1 (z.1, x) ⟨hz.1, hx⟩) hz.2 hy.2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e1 e2)

/-- **The variation of `Du`** between two points of a convex product set `I × B`, if `|D²u| ≤ M₂`
and `|∂ₜu| ≤ M₃` there and `B` contains the ball `B̄_ρ(m)`. The variation in time is estimated at
the center `m`, by the interpolation between `u(s, ·) − u(t, ·)` and its second differential. -/
theorem IsC21On.norm_spaceFDeriv_sub_le_of_closedBall (hu : IsC21On u U) {I : Set ℝ} {B : Set E}
    (hI : Convex ℝ I) (hB : Convex ℝ B) (hsub : I ×ˢ B ⊆ U) {M₂ M₃ : ℝ}
    (h2 : ∀ w ∈ I ×ˢ B, ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ M₂)
    (h3 : ∀ w ∈ I ×ˢ B, ‖timeDeriv u w‖ ≤ M₃) {y z : ℝ × E} (hy : y ∈ I ×ˢ B) (hz : z ∈ I ×ˢ B)
    {m : E} {ρ : ℝ} (hρ : 0 < ρ) (hm : closedBall m ρ ⊆ B) :
    ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤
      M₂ * (‖y.2 - m‖ + ‖z.2 - m‖) + (2 * (M₃ * |y.1 - z.1|) / ρ + 2 * M₂ * ρ) := by
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (h2 z hz)
  have hmB : m ∈ B := hm (mem_closedBall_self hρ.le)
  have hsp : ∀ t ∈ I, ∀ x ∈ B, ‖spaceFDeriv u (t, x) - spaceFDeriv u (t, m)‖ ≤ M₂ * ‖x - m‖ :=
    fun t ht x hx ↦ hB.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x ↦ spaceFDeriv u (t, x))
      (fun x hx ↦ hu.differentiableAt_spaceFDeriv (t, x) (hsub ⟨ht, hx⟩))
      (fun x hx ↦ h2 (t, x) ⟨ht, hx⟩) hmB hx
  have d1 : ∀ t ∈ I, ∀ x ∈ closedBall m ρ, DifferentiableAt ℝ (fun x ↦ u (t, x)) x :=
    fun t ht x hx ↦ hu.differentiableAt_space (t, x) (hsub ⟨ht, hm hx⟩)
  have hd : ∀ x ∈ closedBall m ρ, fderiv ℝ (fun x ↦ u (y.1, x) - u (z.1, x)) x =
      spaceFDeriv u (y.1, x) - spaceFDeriv u (z.1, x) := fun x hx ↦
    fderiv_fun_sub (d1 _ hy.1 x hx) (d1 _ hz.1 x hx)
  have htime := norm_fderiv_le_of_norm_fderiv_sub_le (ω := 2 * M₂ * ρ) hρ
    (fun x hx ↦ (d1 _ hy.1 x hx).fun_sub (d1 _ hz.1 x hx))
    (fun x hx ↦ hu.norm_sub_le_of_timeDeriv hI (fun s hs ↦ hsub ⟨hs, hm hx⟩)
      (fun s hs ↦ h3 (s, x) ⟨hs, hm hx⟩) hy.1 hz.1) fun x hx ↦ by
        rw [hd x hx, hd m (mem_closedBall_self hρ.le), sub_sub_sub_comm]
        have h4 : M₂ * ‖x - m‖ ≤ M₂ * ρ := by
          gcongr
          exact mem_closedBall_iff_norm.1 hx
        linarith [_root_.norm_sub_le (spaceFDeriv u (y.1, x) - spaceFDeriv u (y.1, m))
          (spaceFDeriv u (z.1, x) - spaceFDeriv u (z.1, m)), hsp _ hy.1 x (hm hx),
          hsp _ hz.1 x (hm hx)]
  rw [hd m (mem_closedBall_self hρ.le)] at htime
  have h5 := hsp _ hz.1 _ hz.2
  rw [norm_sub_rev] at h5
  linarith [norm_sub_le_norm_sub_add_norm_sub (spaceFDeriv u y) (spaceFDeriv u (y.1, m))
    (spaceFDeriv u z), norm_sub_le_norm_sub_add_norm_sub (spaceFDeriv u (y.1, m))
    (spaceFDeriv u (z.1, m)) (spaceFDeriv u z), hsp _ hy.1 _ hy.2]

/-- **The variation of `Du`**: if `|D²u| ≤ M₂` and `|∂ₜu| ≤ M₃` on a closed cylinder with the center
`z`, then `|Du(y) − Du(z)| ≤ (3 M₂ + 2 M₃) d(y, z)` with the parabolic distance `d`. -/
theorem IsC21On.norm_spaceFDeriv_sub_le (hu : IsC21On u U) {z y : ℝ × E} {r M₂ M₃ : ℝ} (hr : 0 ≤ r)
    (hsub : closedCylinder z r ⊆ U)
    (h2 : ∀ w ∈ closedCylinder z r, ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ M₂)
    (h3 : ∀ w ∈ closedCylinder z r, ‖timeDeriv u w‖ ≤ M₃) (hy : y ∈ closedCylinder z r) :
    ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (3 * M₂ + 2 * M₃) * parabolicDist y z := by
  have hz := mem_closedCylinder_self z hr
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (h2 z hz)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (h3 z hz)
  set d := parabolicDist y z with hd
  have hdr : d ≤ r := parabolicDist_le_of_mem_closedCylinder hr hy
  rcases (parabolicDist_nonneg y z).eq_or_lt with h0 | h0
  · have h4 := mem_closedCylinder_of_parabolicDist_le hy.1.2 h0.symm.le
    have h5 : y = z := Prod.ext (by nlinarith [h4.1.1, h4.1.2]) (by simpa using h4.2)
    rw [h5, sub_self, norm_zero]
    positivity
  refine (hu.norm_spaceFDeriv_sub_le_of_closedBall (convex_Icc _ _) (convex_closedBall _ _) hsub h2
    h3 hy hz h0 (closedBall_subset_closedBall hdr)).trans ?_
  have h4 : 2 * (M₃ * |y.1 - z.1|) / d ≤ 2 * (M₃ * d ^ 2) / d := by
    gcongr
    exact abs_sub_le_sq_parabolicDist y z
  have h5 : 2 * (M₃ * d ^ 2) / d = 2 * M₃ * d := by field_simp
  have h6 : M₂ * ‖y.2 - z.2‖ ≤ M₂ * d := by
    gcongr
    exact (dist_eq_norm y.2 z.2).symm.trans_le (le_max_right _ _)
  rw [sub_self, norm_zero, add_zero]
  linarith

end EllipticRegularity.Parabolic
