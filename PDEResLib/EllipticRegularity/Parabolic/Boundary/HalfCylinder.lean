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

/-- The interpolation of the gradient up to a flat boundary, normalized at the scale `δ`. -/
theorem IsC21On.mul_norm_spaceFDeriv_le_halfSpace (hu : IsC21On u U) (hℓ : ℓ ≠ 0) {y : ℝ × E}
    {τ δ S P : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hy : c < ℓ y.2)
    (hsub : ∀ x ∈ closedBall y.2 (τ * δ) ∩ halfSpace ℓ c, (y.1, x) ∈ U)
    (h0 : ∀ x ∈ closedBall y.2 (τ * δ) ∩ halfSpace ℓ c, |u (y.1, x)| ≤ S)
    (h2 : ∀ x ∈ closedBall y.2 (τ * δ) ∩ halfSpace ℓ c,
      δ ^ 2 * ‖spaceFDeriv (spaceFDeriv u) (y.1, x)‖ ≤ P) :
    δ * ‖spaceFDeriv u y‖ ≤ 8 * S / τ + 2 * τ * P :=
  mul_norm_fderiv_le_halfSpace (u := fun x ↦ u (y.1, x)) hℓ hτ hδ hy
    (fun x hx ↦ hu.differentiableAt_space (y.1, x) (hsub x hx))
    (fun x hx ↦ hu.differentiableAt_spaceFDeriv (y.1, x) (hsub x hx)) h0 h2

/-- **The variation of `Du` up to a flat boundary**: if `|D²u| ≤ M₂` and `|∂ₜu| ≤ M₃` on
`Q̄_r(z) ∩ H`, then `|Du(y) − Du(z)| ≤ (5 M₂ + 8 M₃) d(y, z)` with the parabolic distance `d`. -/
theorem IsC21On.norm_spaceFDeriv_sub_le_halfSpace (hu : IsC21On u U) (_hU : IsOpen U) (hℓ : ℓ ≠ 0)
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
  set d := parabolicDist y z
  have hdr : d ≤ r := parabolicDist_le_of_mem_closedCylinder hr hy.1
  rcases (parabolicDist_nonneg y z).eq_or_lt with h0 | h0
  · rw [eq_of_parabolicDist_eq_zero h0.symm, sub_self, norm_zero]
    positivity
  obtain ⟨m, hm⟩ := hasInteriorBalls_halfSpace hℓ c d (S := halfSpace ℓ c) Subset.rfl z.2 hzH d h0
    le_rfl
  rw [closedCylinder_inter_halfSpace] at hsub h2 h3 hy hz
  refine (hu.norm_spaceFDeriv_sub_le_of_closedBall (convex_Icc _ _)
    (convex_closedBall_inter_halfSpace z.2 r ℓ c) hsub h2 h3 hy hz (ρ := d / 4) (by positivity)
    ((closedBall_subset_ball (by linarith)).trans (hm.trans (inter_subset_inter_left _
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hdr)))))).trans ?_
  have h4 : 2 * (M₃ * |y.1 - z.1|) / (d / 4) ≤ 2 * (M₃ * d ^ 2) / (d / 4) := by
    gcongr
    exact abs_sub_le_sq_parabolicDist y z
  have h5 : 2 * (M₃ * d ^ 2) / (d / 4) = 8 * M₃ * d := by field_simp; ring
  have h6 : dist z.2 m ≤ d := (mem_ball'.1 (hm (mem_ball_self (by positivity))).1).le
  have h7 : ‖y.2 - m‖ + ‖z.2 - m‖ ≤ 3 * d := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [dist_triangle y.2 z.2 m, show dist y.2 z.2 ≤ d from le_max_right _ _]
  linarith [mul_le_mul_of_nonneg_left h7 hM₂, mul_nonneg hM₂ h0.le]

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
  set r := parabolicDist w z
  have hsub : cylinder w r ⊆ cylinder z (2 * r) := cylinder_subset_cylinder_two_mul hwz
  have h5 := hcoeff w w r (M * (r / ρ) ^ (2 + α) + M * (2 * r / ρ) ^ (2 + α))
    (parabPoly z e l B a w - e') (a - a') c (l + B (w.2 - z.2) - l') ℓ (B - B') hr hℓ hwH
    (fun v v' ↦ by simp only [sub_apply, hB v v', hB' v v']) fun y hy ↦ by
      rw [← parabPoly_sub, ← parabPoly_eq_parabPoly hB w, Pi.sub_apply,
        ← sub_sub_sub_cancel_left _ _ (u y)]
      exact (abs_sub _ _).trans (add_le_add (hw r hr (by linarith) y hy)
        (hz (2 * r) (by positivity) (by linarith) y ⟨hsub hy.1, hy.2⟩))
  rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)] at h5
  exact sq_mul_le_rpow_of_sq_mul_le_rpow hr hρ (h5.trans_eq (by ring))

end EllipticRegularity.Parabolic
