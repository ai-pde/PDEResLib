import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Holder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SpaceTime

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
* `IsC21On.norm_spaceFDeriv_sub_le`: the variation of `Du`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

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

/-- **The variation of a function of class `C^{2,1}`** between two points of a convex product set,
first in time and then in space. -/
theorem IsC21On.norm_sub_le (hu : IsC21On u U) {I : Set ℝ} {B : Set E} (hI : Convex ℝ I)
    (hB : Convex ℝ B) (hsub : I ×ˢ B ⊆ U) {M₁ M₃ : ℝ}
    (h1 : ∀ w ∈ I ×ˢ B, ‖spaceFDeriv u w‖ ≤ M₁) (h3 : ∀ w ∈ I ×ˢ B, ‖timeDeriv u w‖ ≤ M₃)
    {y z : ℝ × E} (hy : y ∈ I ×ˢ B) (hz : z ∈ I ×ˢ B) :
    ‖u y - u z‖ ≤ M₃ * |y.1 - z.1| + M₁ * dist y.2 z.2 := by
  have e1 : ‖u y - u (z.1, y.2)‖ ≤ M₃ * |y.1 - z.1| :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ u (s, y.2))
      (f' := fun s ↦ timeDeriv u (s, y.2))
      (fun s hs ↦ (hu.differentiableAt_time (s, y.2)
        (hsub ⟨hs, hy.2⟩)).hasDerivAt.hasDerivWithinAt)
      (fun s hs ↦ h3 (s, y.2) ⟨hs, hy.2⟩) hz.1 hy.1
  have e2 : ‖u (z.1, y.2) - u z‖ ≤ M₁ * dist y.2 z.2 := by
    rw [dist_eq_norm]
    exact hB.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x ↦ u (z.1, x))
      (fun x hx ↦ hu.differentiableAt_space (z.1, x) (hsub ⟨hz.1, hx⟩))
      (fun x hx ↦ h1 (z.1, x) ⟨hz.1, hx⟩) hz.2 hy.2
  calc ‖u y - u z‖ = ‖(u y - u (z.1, y.2)) + (u (z.1, y.2) - u z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2)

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
  -- the variation in space
  have hsp : ∀ t ∈ Icc (z.1 - r ^ 2) z.1, ∀ x ∈ closedBall z.2 r,
      ‖spaceFDeriv u (t, x) - spaceFDeriv u (t, z.2)‖ ≤ M₂ * ‖x - z.2‖ := fun t ht x hx ↦
    (convex_closedBall z.2 r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x ↦ spaceFDeriv u (t, x))
      (fun x hx ↦ hu.differentiableAt_spaceFDeriv (t, x) (hsub ⟨ht, hx⟩))
      (fun x hx ↦ h2 (t, x) ⟨ht, hx⟩) hz.2 hx
  -- the variation in time
  set h := √|y.1 - z.1| with hh
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : |y.1 - z.1| = h ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
  have hhr : h ≤ r := (le_max_left _ _).trans (parabolicDist_le_of_mem_closedCylinder hr hy)
  have htime : ‖spaceFDeriv u (y.1, z.2) - spaceFDeriv u z‖ ≤ 2 * (M₂ + M₃) * h := by
    rcases hh0.eq_or_lt with h0 | h0
    · have h4 : y.1 = z.1 := by
        rw [← h0, zero_pow two_ne_zero, abs_nonpos_iff.symm.trans (by rw [abs_abs])] at hh2
        exact sub_eq_zero.1 (abs_nonpos_iff.1 hh2)
      rw [h4, ← h0, mul_zero]
      simp
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
    set x' := z.2 + h • v with hx'
    have hx'z : ‖x' - z.2‖ = h := by
      rw [hx', add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hh0]
    have hx'm : x' ∈ closedBall z.2 h := mem_closedBall_iff_norm.2 hx'z.le
    have hbr : closedBall z.2 h ⊆ closedBall z.2 r := closedBall_subset_closedBall hhr
    have htay : ∀ t ∈ Icc (z.1 - r ^ 2) z.1,
        ‖u (t, x') - u (t, z.2) - h • spaceFDeriv u (t, z.2) v‖ ≤ M₂ * h ^ 2 := fun t ht ↦ by
      have h4 := (convex_closedBall z.2 h).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
        (f := fun x ↦ u (t, x)) (φ := spaceFDeriv u (t, z.2)) (C := M₂ * h)
        (fun x hx ↦ hu.differentiableAt_space (t, x) (hsub ⟨ht, hbr hx⟩))
        (fun x hx ↦ (hsp t ht x (hbr hx)).trans (by
          gcongr
          exact mem_closedBall_iff_norm.1 hx)) (mem_closedBall_self hh0) hx'm
      rw [hx'z, hx', add_sub_cancel_left, map_smul] at h4
      exact h4.trans_eq (by ring)
    have htt : ∀ x ∈ closedBall z.2 r, ‖u (y.1, x) - u (z.1, x)‖ ≤ M₃ * h ^ 2 := fun x hx ↦ by
      rw [← hh2]
      exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ u (s, x))
        (f' := fun s ↦ timeDeriv u (s, x))
        (fun s hs ↦ (hu.differentiableAt_time (s, x) (hsub ⟨hs, hx⟩)).hasDerivAt.hasDerivWithinAt)
        (fun s hs ↦ h3 (s, x) ⟨hs, hx⟩) hz.1 hy.1
    have h5 : h • (spaceFDeriv u (y.1, z.2) - spaceFDeriv u z) v =
        (u (z.1, x') - u (z.1, z.2) - h • spaceFDeriv u (z.1, z.2) v) -
          (u (y.1, x') - u (y.1, z.2) - h • spaceFDeriv u (y.1, z.2) v) +
            ((u (y.1, x') - u (z.1, x')) - (u (y.1, z.2) - u (z.1, z.2))) := by
      rw [sub_apply, smul_sub]
      abel
    have h6 : h * ‖(spaceFDeriv u (y.1, z.2) - spaceFDeriv u z) v‖ ≤
        h * (2 * (M₂ + M₃) * h) := by
      rw [← Real.norm_of_nonneg hh0, ← norm_smul, Real.norm_of_nonneg hh0, h5]
      refine (norm_add_le _ _).trans ((add_le_add (_root_.norm_sub_le _ _)
        (_root_.norm_sub_le _ _)).trans ?_)
      linarith [htay z.1 hz.1, htay y.1 hy.1, htt x' (hbr hx'm), htt z.2 hz.2]
    exact le_of_mul_le_mul_left h6 h0
  have hd1 : ‖y.2 - z.2‖ ≤ parabolicDist y z :=
    (dist_eq_norm y.2 z.2).symm.trans_le (le_max_right _ _)
  have hd2 : h ≤ parabolicDist y z := le_max_left _ _
  calc ‖spaceFDeriv u y - spaceFDeriv u z‖ = ‖(spaceFDeriv u y - spaceFDeriv u (y.1, z.2)) +
        (spaceFDeriv u (y.1, z.2) - spaceFDeriv u z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ M₂ * ‖y.2 - z.2‖ + 2 * (M₂ + M₃) * h :=
        (norm_add_le _ _).trans (add_le_add (hsp y.1 hy.1 y.2 hy.2) htime)
    _ ≤ M₂ * parabolicDist y z + 2 * (M₂ + M₃) * parabolicDist y z := by gcongr
    _ = _ := by ring

end EllipticRegularity.Parabolic
