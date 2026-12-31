import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatHessianEstimate
import PDEResLib.EllipticRegularity.Parabolic.Boundary.Reflection
import PDEResLib.EllipticRegularity.Parabolic.Schauder.FrozenCoefficients

/-!
# Interpolation and comparison on cylinders at a flat lateral boundary

Let `H = {c < ℓ(x)}` be a half-space, as a set in the space-time. On the sets `Q_r(z) ∩ H` with
`z ∈ H` the gradient of a function of class `C^{2,1}` is bounded by the function and its derivatives
`D²u` and `∂ₜu`, uniformly up to the hyperplane, and the quadratic parts of polynomials are bounded
by the polynomials.

## Main results

* `IsC21On.norm_spaceFDeriv_le_halfSpace`: the interpolation of `Du`.
* `IsC21On.norm_spaceFDeriv_sub_le_halfSpace`: the variation of `Du` for the parabolic distance.
* `exists_quadratic_part_le_halfSpace`: the bound of the quadratic part of a polynomial.
* `exists_quadratic_part_sub_le_of_approx_halfSpace`: comparison of the quadratic parts of
  approximating polynomials at two points.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- The part of a backward cylinder in a half-space is a product. -/
theorem cylinder_inter_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ℝ × E) (r : ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    cylinder z r ∩ halfSpace (spaceForm ℓ) c =
      Ioc (z.1 - r ^ 2) z.1 ×ˢ (ball z.2 r ∩ halfSpace ℓ c) := by
  ext y
  exact and_assoc

/-- The part of a closed backward cylinder in a half-space is a product. -/
theorem closedCylinder_inter_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ℝ × E) (r : ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    closedCylinder z r ∩ halfSpace (spaceForm ℓ) c =
      Icc (z.1 - r ^ 2) z.1 ×ˢ (closedBall z.2 r ∩ halfSpace ℓ c) := by
  ext y
  exact and_assoc

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {c : ℝ} {u : ℝ × E → ℝ} {U : Set (ℝ × E)}

/-- **Interpolation of the gradient up to a flat boundary.** -/
theorem IsC21On.norm_spaceFDeriv_le_halfSpace (hu : IsC21On u U) (hℓ : ℓ ≠ 0) {y : ℝ × E}
    {t S K : ℝ} (ht : 0 < t) (hy : c < ℓ y.2)
    (hsub : ∀ x ∈ closedBall y.2 t ∩ halfSpace ℓ c, (y.1, x) ∈ U)
    (h0 : ∀ x ∈ closedBall y.2 t ∩ halfSpace ℓ c, |u (y.1, x)| ≤ S)
    (h2 : ∀ x ∈ closedBall y.2 t ∩ halfSpace ℓ c, ‖spaceFDeriv (spaceFDeriv u) (y.1, x)‖ ≤ K) :
    ‖spaceFDeriv u y‖ ≤ 8 * S / t + 2 * K * t :=
  norm_fderiv_le_halfSpace (u := fun x ↦ u (y.1, x)) hℓ ht hy
    (fun x hx ↦ hu.differentiableAt_space (y.1, x) (hsub x hx))
    (fun x hx ↦ hu.differentiableAt_spaceFDeriv (y.1, x) (hsub x hx)) h0 h2

/-- **The variation of `Du` up to a flat boundary**: if `|D²u| ≤ M₂` and `|∂ₜu| ≤ M₃` on
`Q̄_r(z) ∩ H`, then `|Du(y) − Du(z)| ≤ (5 M₂ + 8 M₃) d(y, z)` with the parabolic distance `d`. -/
theorem IsC21On.norm_spaceFDeriv_sub_le_halfSpace (hu : IsC21On u U) (hU : IsOpen U) (hℓ : ℓ ≠ 0)
    {z y : ℝ × E} {r M₂ M₃ : ℝ} (hr : 0 ≤ r) (hzH : c < ℓ z.2)
    (hsub : closedCylinder z r ∩ halfSpace (spaceForm ℓ) c ⊆ U)
    (h2 : ∀ w ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c,
      ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ M₂)
    (h3 : ∀ w ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c, |timeDeriv u w| ≤ M₃)
    (hy : y ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c) :
    ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (5 * M₂ + 8 * M₃) * parabolicDist y z := by
  have hz : z ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c :=
    ⟨mem_closedCylinder_self z hr, hzH⟩
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (h2 z hz)
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (h3 z hz)
  have hmem : ∀ t ∈ Icc (z.1 - r ^ 2) z.1, ∀ x ∈ closedBall z.2 r ∩ halfSpace ℓ c,
      (t, x) ∈ closedCylinder z r ∩ halfSpace (spaceForm ℓ) c := fun t ht x hx ↦
    ⟨⟨ht, hx.1⟩, hx.2⟩
  -- the variation in space
  have hsp : ‖spaceFDeriv u y - spaceFDeriv u (y.1, z.2)‖ ≤ M₂ * ‖y.2 - z.2‖ :=
    (convex_closedBall_inter_halfSpace z.2 r ℓ c).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x ↦ spaceFDeriv u (y.1, x))
      (fun x hx ↦ hu.differentiableAt_spaceFDeriv (y.1, x) (hsub (hmem _ hy.1.1 x hx)))
      (fun x hx ↦ h2 (y.1, x) (hmem _ hy.1.1 x hx)) ⟨hz.1.2, hzH⟩ ⟨hy.1.2, hy.2⟩
  -- the variation in time
  set h := √|y.1 - z.1| with hh
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : |y.1 - z.1| = h ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
  have hhr : h ≤ r := (le_max_left _ _).trans (parabolicDist_le_of_mem_closedCylinder hr hy.1)
  have htime : ‖spaceFDeriv u (y.1, z.2) - spaceFDeriv u z‖ ≤ (4 * M₂ + 8 * M₃) * h := by
    rcases hh0.eq_or_lt with h0 | h0
    · have h4 : y.1 = z.1 := by
        rw [← h0, zero_pow two_ne_zero, abs_nonpos_iff.symm.trans (by rw [abs_abs])] at hh2
        exact sub_eq_zero.1 (abs_nonpos_iff.1 hh2)
      rw [h4, ← h0, mul_zero]
      simp
    have hbr : closedBall z.2 h ∩ halfSpace ℓ c ⊆ closedBall z.2 r ∩ (halfSpace ℓ c : Set E) :=
      inter_subset_inter_left _ (closedBall_subset_closedBall hhr)
    set f₁ : E → ℝ := fun x ↦ u (y.1, x) with hf₁
    set f₂ : E → ℝ := fun x ↦ u (z.1, x) with hf₂
    have hnear : ∀ t ∈ Icc (z.1 - r ^ 2) z.1, ∀ x ∈ closedBall z.2 h ∩ halfSpace ℓ c,
        ∀ᶠ x' in 𝓝 x, (t, x') ∈ U := fun t ht x hx ↦
      (hU.preimage (by fun_prop : Continuous fun x' : E ↦ (t, x'))).mem_nhds
        (hsub (hmem t ht x (hbr hx)))
    have hfd : ∀ x ∈ closedBall z.2 h ∩ halfSpace ℓ c,
        fderiv ℝ (fun x ↦ f₁ x - f₂ x) =ᶠ[𝓝 x] fun x ↦ fderiv ℝ f₁ x - fderiv ℝ f₂ x :=
      fun x hx ↦ by
        filter_upwards [hnear y.1 hy.1.1 x hx, hnear z.1 hz.1.1 x hx] with x' h1 h2
        exact fderiv_fun_sub (hu.differentiableAt_space (y.1, x') h1)
          (hu.differentiableAt_space (z.1, x') h2)
    have hzb : z.2 ∈ closedBall z.2 h ∩ (halfSpace ℓ c : Set E) :=
      ⟨mem_closedBall_self hh0, hzH⟩
    have d2 : ∀ x ∈ closedBall z.2 h ∩ halfSpace ℓ c,
        DifferentiableAt ℝ (fderiv ℝ f₁) x ∧ DifferentiableAt ℝ (fderiv ℝ f₂) x := fun x hx ↦
      ⟨hu.differentiableAt_spaceFDeriv (y.1, x) (hsub (hmem _ hy.1.1 x (hbr hx))),
        hu.differentiableAt_spaceFDeriv (z.1, x) (hsub (hmem _ hz.1.1 x (hbr hx)))⟩
    have h4 := norm_fderiv_le_halfSpace (u := fun x ↦ f₁ x - f₂ x) (S := M₃ * h ^ 2)
      (K := 2 * M₂) hℓ h0 hzH
      (fun x hx ↦ (hu.differentiableAt_space (y.1, x) (hsub (hmem _ hy.1.1 x (hbr hx)))).sub
        (hu.differentiableAt_space (z.1, x) (hsub (hmem _ hz.1.1 x (hbr hx)))))
      (fun x hx ↦ ((d2 x hx).1.sub (d2 x hx).2).congr_of_eventuallyEq (hfd x hx))
      (fun x hx ↦ by
        rw [← hh2]
        exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ u (s, x))
          (f' := fun s ↦ timeDeriv u (s, x)) (fun s hs ↦ (hu.differentiableAt_time (s, x)
            (hsub (hmem s hs x (hbr hx)))).hasDerivAt.hasDerivWithinAt)
          (fun s hs ↦ h3 (s, x) (hmem s hs x (hbr hx))) hz.1.1 hy.1.1) fun x hx ↦ by
        rw [(hfd x hx).fderiv_eq, fderiv_fun_sub (d2 x hx).1 (d2 x hx).2, two_mul]
        exact (_root_.norm_sub_le _ _).trans (add_le_add (h2 (y.1, x) (hmem _ hy.1.1 x (hbr hx)))
          (h2 (z.1, x) (hmem _ hz.1.1 x (hbr hx))))
    rw [(hfd z.2 hzb).eq_of_nhds] at h4
    refine h4.trans_eq ?_
    field_simp
    ring
  have hd1 : ‖y.2 - z.2‖ ≤ parabolicDist y z :=
    (dist_eq_norm y.2 z.2).symm.trans_le (le_max_right _ _)
  have hd2 : h ≤ parabolicDist y z := le_max_left _ _
  calc ‖spaceFDeriv u y - spaceFDeriv u z‖ = ‖(spaceFDeriv u y - spaceFDeriv u (y.1, z.2)) +
        (spaceFDeriv u (y.1, z.2) - spaceFDeriv u z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ M₂ * ‖y.2 - z.2‖ + (4 * M₂ + 8 * M₃) * h :=
        (norm_add_le _ _).trans (add_le_add hsp htime)
    _ ≤ M₂ * parabolicDist y z + (4 * M₂ + 8 * M₃) * parabolicDist y z := by gcongr
    _ = _ := by ring

end Interpolation

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The quadratic part of a polynomial** of parabolic degree two is bounded by the size of the
polynomial on `Q_r(w) ∩ H`, for points `w` of the half-space. -/
theorem exists_quadratic_part_le_halfSpace (d : ℕ+) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z w : ℝ × 𝔼 d) (r X e a c : ℝ) (l ℓ : (𝔼 d) →L[ℝ] ℝ)
      (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < r → ℓ ≠ 0 → c < ℓ w.2 → (∀ v v', B v v' = B v' v) →
      (∀ y ∈ cylinder w r ∩ halfSpace (spaceForm ℓ) c, |parabPoly z e l B a y| ≤ X) →
      r ^ 2 * ‖B‖ ≤ K * X := by
  obtain ⟨K, hK, hcoeff⟩ := exists_parabolic_coeff_le (d : ℕ) (le_top : 1 ≤ (⊤ : ℝ≥0∞))
  refine ⟨4 * K, by positivity, fun z w r X e a c l ℓ B hr hℓ hw hB hp ↦ ?_⟩
  have hX : 0 ≤ X := (abs_nonneg _).trans (hp w ⟨mem_cylinder_self w hr, hw⟩)
  obtain ⟨m, hm⟩ := hasInteriorBalls_halfSpace hℓ c r (S := halfSpace ℓ c) Subset.rfl w.2 hw r hr
    le_rfl
  have hsub : cylinder (w.1, m) (1 / 2 * r) ⊆ cylinder w r ∩ halfSpace (spaceForm ℓ) c :=
    fun y hy ↦ ⟨⟨⟨by nlinarith [hy.1.1, sq_nonneg r], hy.1.2⟩, (hm hy.2).1⟩, (hm hy.2).2⟩
  have h1 := hcoeff (w.1, m) (1 / 2 * r) (parabPoly z e l B a (w.1, m)) a (l + B (m - z.2)) B
    (by positivity) hB
  rw [← parabPoly_eq_parabPoly hB (w.1, m)] at h1
  have h2 := h1.trans (mul_le_mul_right ((eLpNorm_top_avgMeasure_le_iff (by positivity) hX
    continuous_parabPoly.aestronglyMeasurable).2 ((ae_restrict_iff' (measurableSet_cylinder _ _)).2
      (ae_of_all _ fun y hy ↦ hp y (hsub hy)))) _)
  rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : (1 / 2 * r) ^ 2 * ‖B‖ ≤ K * X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h2
  linarith

/-- **Comparison of the quadratic parts up to a flat boundary.** If polynomials of parabolic degree
two approximate `u` on `Q_r(z) ∩ H` and `Q_r(w) ∩ H` with the error `M (r/ρ)^{2+α}`, then their
quadratic parts differ by at most `C M ρ^{-2} (d(w, z)/ρ)^α`. -/
theorem exists_quadratic_part_sub_le_of_approx_halfSpace (d : ℕ+) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z w : ℝ × 𝔼 d) (ρ M e e' a a' c : ℝ) (l l' ℓ : (𝔼 d) →L[ℝ] ℝ)
      (B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : ℝ × (𝔼 d) → ℝ), 0 < ρ → 0 ≤ M → ℓ ≠ 0 →
      c < ℓ w.2 → (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylinder z r ∩ halfSpace (spaceForm ℓ) c,
        |u y - parabPoly z e l B a y| ≤ M * (r / ρ) ^ (2 + α)) →
      (∀ r, 0 < r → r ≤ ρ → ∀ y ∈ cylinder w r ∩ halfSpace (spaceForm ℓ) c,
        |u y - parabPoly w e' l' B' a' y| ≤ M * (r / ρ) ^ (2 + α)) →
      w.1 ≤ z.1 → 0 < parabolicDist w z → parabolicDist w z ≤ ρ / 2 →
      ρ ^ 2 * ‖B - B'‖ ≤ C * M * (parabolicDist w z / ρ) ^ α := by
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_part_le_halfSpace d
  refine ⟨K * (2 ^ (2 + α) + 1), by positivity,
    fun z w ρ M e e' a a' c l l' ℓ B B' u hρ hM hℓ hwH hB hB' hz hw hwz hr hrρ ↦ ?_⟩
  set r := parabolicDist w z with hrd
  have hsub : cylinder w r ⊆ cylinder z (2 * r) := by
    have h1 := mem_closedCylinder_of_parabolicDist_le hwz hrd.symm.le
    refine prod_mono (fun t ht ↦ ⟨?_, ht.2.trans hwz⟩) (ball_subset_ball' ?_)
    · linarith [h1.1.1, ht.1, sq_nonneg r]
    · linarith [mem_closedBall.1 h1.2]
  have h5 := hcoeff w w r (M * (r / ρ) ^ (2 + α) + M * (2 * r / ρ) ^ (2 + α))
    (parabPoly z e l B a w - e') (a - a') c (l + B (w.2 - z.2) - l') ℓ (B - B') hr hℓ hwH
    (fun v v' ↦ by simp only [sub_apply, hB v v', hB' v v']) fun y hy ↦ by
      rw [← parabPoly_sub, ← parabPoly_eq_parabPoly hB w, Pi.sub_apply,
        ← sub_sub_sub_cancel_left _ _ (u y)]
      exact (abs_sub _ _).trans (add_le_add (hw r hr (by linarith) y hy)
        (hz (2 * r) (by positivity) (by linarith) y ⟨hsub hy.1, hy.2⟩))
  have h6 : (2 * r / ρ) ^ (2 + α) = 2 ^ (2 + α) * (r / ρ) ^ (2 + α) := by
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
  have h7 : (r / ρ) ^ (2 + α) = r ^ 2 / ρ ^ 2 * (r / ρ) ^ α := by
    rw [Real.rpow_add (by positivity), Real.rpow_two, div_pow]
  rw [h6, h7] at h5
  refine le_of_mul_le_mul_left (a := r ^ 2 / ρ ^ 2) ?_ (by positivity)
  calc r ^ 2 / ρ ^ 2 * (ρ ^ 2 * ‖B - B'‖) = r ^ 2 * ‖B - B'‖ := by field_simp
    _ ≤ _ := h5
    _ = _ := by ring

end EllipticRegularity.Parabolic
