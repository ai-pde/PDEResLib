import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Operators
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.MeasureEstimate
import PDEResLib.EllipticRegularity.Foundations.Covering.Euclidean
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Harnack

/-!
# Points touched from below by paraboloids
 For a function `u` on `Ω`, let `paraboloidContact Ω u t` be the set of points at which the graph of
`u` is touched from below, over the whole of `Ω`, by a paraboloid `−t|x|²/2 + affine`. For a
supersolution in the Pucci class the measure of the complement of this set decays like a power of
the opening `t`. Second differences of `u` are at least `−t|h|²` at a point of the set, so this is
an `L^ε` bound for second differences, with a small exponent `ε > 0`.

## Main results

* `exists_measure_paraboloidContact_ge`: if the contact set for the opening `t` meets a ball, the
  contact set for the opening `N t` fills a fixed fraction of a smaller ball.
* `exists_measure_sdiff_paraboloidContact_le`: the power decay in the opening.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 7.1.
-/

open MeasureTheory Metric Filter Topology PDEResLib Set Geometry
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The points of `Ω` at which `u` is touched from below, over `Ω`, by a paraboloid of opening `t`.
-/
def paraboloidContact (Ω : Set E) (u : E → ℝ) (t : ℝ) : Set E :=
  {y | y ∈ Ω ∧ ∃ p : E, ∀ y' ∈ Ω, u y + ⟪p, y' - y⟫ - t / 2 * ‖y' - y‖ ^ 2 ≤ u y'}

/-- The contact set grows with the opening. -/
theorem monotone_paraboloidContact (Ω : Set E) (u : E → ℝ) : Monotone (paraboloidContact Ω u) := by
  rintro s t hst y ⟨hy, p, hp⟩
  refine ⟨hy, p, fun y' hy' ↦ le_trans ?_ (hp y' hy')⟩
  have : s / 2 * ‖y' - y‖ ^ 2 ≤ t / 2 * ‖y' - y‖ ^ 2 := by gcongr
  linarith

/-- At a contact point for the opening `t`, second differences are at least `−t|h|²`. -/
theorem neg_mul_sq_le_of_mem_paraboloidContact {y h : E} (hy : y ∈ paraboloidContact Ω u t)
    (h1 : y + h ∈ Ω) (h2 : y - h ∈ Ω) : -(t * ‖h‖ ^ 2) ≤ u (y + h) + u (y - h) - 2 * u y := by
  obtain ⟨-, p, hp⟩ := hy
  have h3 := hp _ h1
  have h4 := hp _ h2
  rw [add_sub_cancel_left] at h3
  rw [sub_sub_cancel_left, inner_neg_right, norm_neg] at h4
  linarith

/-- The contact set of a continuous function which is bounded below on a convex open set is
measurable. -/
theorem measurableSet_paraboloidContact (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hu : ContinuousOn u Ω) (hb : BddBelow (u '' Ω)) (ht : 0 ≤ t) :
    MeasurableSet (paraboloidContact Ω u t) := by
  set w : E → ℝ := fun x ↦ u x + t / 2 * ‖x‖ ^ 2 with hw
  have hwb : BddBelow (w '' Ω) := by
    obtain ⟨b, hb⟩ := hb
    refine ⟨b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hb ⟨x, hx, rfl⟩
    have h2 : 0 ≤ t / 2 * ‖x‖ ^ 2 := by positivity
    simp only [hw]
    linarith
  have hΓ := convexOn_convexEnvelope hconv hwb
  have hnorm (y y' : E) : ‖y'‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, y' - y⟫ + ‖y' - y‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have heq : paraboloidContact Ω u t = Ω ∩ {y | w y - convexEnvelope Ω w y ≤ 0} := by
    ext y
    constructor
    · rintro ⟨hy, p, hp⟩
      refine ⟨hy, ?_⟩
      have h1 := affine_le_convexEnvelope (g := w) (innerSL ℝ (p + t • y)) (w y - ⟪p + t • y, y⟫)
        (fun y' hy' ↦ ?_) hy
      · simp only [innerSL_apply_apply] at h1
        simp only [mem_ofPred_eq]
        linarith
      · have h2 := hp y' hy'
        have h3 := hnorm y y'
        have h4 : ⟪p + t • y, y'⟫ - ⟪p + t • y, y⟫ = ⟪p, y' - y⟫ + t * ⟪y, y' - y⟫ := by
          rw [← inner_sub_right, inner_add_left, real_inner_smul_left]
        simp only [innerSL_apply_apply, hw]
        rw [h3]
        linarith
    · rintro ⟨hy, hyΓ⟩
      obtain ⟨s, hs⟩ := hΓ.exists_forall_add_inner_le hΩ hy
      refine ⟨hy, s - t • y, fun y' hy' ↦ ?_⟩
      have h1 := (hs y' hy').trans (convexEnvelope_le hwb hy')
      simp only [mem_ofPred_eq] at hyΓ
      have h3 := hnorm y y'
      simp only [hw] at h1 hyΓ
      rw [h3] at h1
      rw [inner_sub_left, real_inner_smul_left]
      linarith
  have hc : ContinuousOn (fun y ↦ w y - convexEnvelope Ω w y) Ω :=
    (hu.add (by fun_prop)).sub (hΓ.continuousOn hΩ)
  have h1 := hc.isOpen_inter_preimage hΩ (isOpen_Ioi (a := (0 : ℝ)))
  have h2 : paraboloidContact Ω u t =
      Ω \ (Ω ∩ (fun y ↦ w y - convexEnvelope Ω w y) ⁻¹' Ioi 0) := by
    rw [heq]
    ext y
    refine ⟨fun h ↦ ⟨h.1, fun h' ↦ absurd (mem_ofPred_eq ▸ h.2) (not_le.2 h'.2)⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    exact not_lt.1 fun h' : 0 < w y - convexEnvelope Ω w y ↦ h.2 ⟨h.1, h'⟩
  rw [h2]
  exact hΩ.measurableSet.diff h1.measurableSet

/-- Adding a paraboloid of opening `−1` minus an affine function keeps the Pucci class. -/
theorem IsPucciSuper.sub_paraboloid (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hu : IsPucciSuper lam Lam (fun _ ↦ 1) Ω u) (x₁ p : E) :
    IsPucciSuper lam Lam (fun _ ↦ 1 + Lam * d) Ω
      fun y ↦ u y - (u x₁ + ⟪p, y - x₁⟫ - 1 / 2 * ‖y - x₁‖ ^ 2) := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hφ : ContDiff ℝ 2 fun z ↦ -u x₁ + J (-p) (z - x₁) + 1 / 2 * J (z - x₁) (z - x₁) := by
    fun_prop
  have h1 := (hu.add_contDiff hl hlL fun x _ ↦ hφ.contDiffAt).mono_rhs (g := fun _ ↦ 1 + Lam * d)
    fun x _ ↦ by
      rw [hessian_quadratic_half, symmMatrix_innerSL hJ]
      have h2 := pucciPlus_le_of_posSemidef hlL (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
      rw [Matrix.trace_one, Fintype.card_fin] at h2
      linarith
  convert h1 using 2 with y
  rw [hJ, hJ, inner_neg_left, real_inner_self_eq_norm_sq]
  ring

/-- If a supersolution on `Ω ⊇ B̄_1` is touched from below over `Ω` by a paraboloid of opening `1`
at a point of `B_θ`, then it is touched by paraboloids of opening `N` on a fixed part of `B_r`. -/
theorem exists_measure_paraboloidContact_unit (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (hr : 0 < r) (hr1 : r < 1) :
    ∃ N c : ℝ, 1 < N ∧ 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ),
      IsPucciSuper lam Lam (fun _ ↦ 1) Ω u → closedBall (0 : E) 1 ⊆ Ω →
      (ball (0 : E) θ ∩ paraboloidContact Ω u 1).Nonempty →
      ENNReal.ofReal c ≤ volume (ball (0 : E) r ∩ paraboloidContact Ω u N) := by
  obtain ⟨M, ε₀, c, hM, hε₀, hc, hest⟩ := measure_contact_isPucciSuper_unit hd hl hlL hθ0 hθ hr
  have hL : 0 < Lam := hl.trans_le hlL
  -- the volume factor in the norm of a constant
  set V : ℝ := (volume (closedBall (0 : E) 1) ^ (1 / (d : ℝ))).toReal with hV
  have hVtop : volume (closedBall (0 : E) 1) ^ (1 / (d : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  set A : ℝ := (1 + Lam * d) * (V + 1) / ε₀ + 1 with hA
  have hA0 : 0 < A := by positivity
  set δ := 1 - r with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  refine ⟨1 + 2 * (A * M) * (1 / δ ^ 2 + 1 / δ), c, by
    have : 0 < 2 * (A * M) * (1 / δ ^ 2 + 1 / δ) := by positivity
    linarith, hc, fun Ω u hu hΩ ⟨x₁, hx₁, hx₁Ω, p, hp⟩ ↦ ?_⟩
  set ℓ : E → ℝ := fun y ↦ u x₁ + ⟪p, y - x₁⟫ - 1 / 2 * ‖y - x₁‖ ^ 2 with hℓ
  have hℓu : ∀ y ∈ Ω, ℓ y ≤ u y := fun y hy ↦ by simpa only [hℓ] using hp y hy
  have hv := ((hu.mono hΩ).sub_paraboloid hl hlL x₁ p).affine hl hlL (inv_nonneg.2 hA0.le) 0
  have hnorm : eLpNorm (fun _ : E ↦ A⁻¹ * (1 + Lam * d)) d
      (volume.restrict (closedBall (0 : E) 1)) ≤ ENNReal.ofReal ε₀ := by
    rw [eLpNorm_const _ (by simpa using hd.ne') (by
      rw [Ne, Measure.restrict_eq_zero]
      exact (measure_closedBall_pos volume _ one_pos).ne'), Measure.restrict_apply_univ,
      ENNReal.toReal_natCast, Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_toReal hVtop,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hV, mul_assoc, inv_mul_le_iff₀ hA0, hA]
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have : ((1 + Lam * d) * (V + 1) / ε₀ + 1) * ε₀ = (1 + Lam * d) * (V + 1) + ε₀ := by
      field_simp
    rw [this]
    nlinarith [mul_nonneg hL.le (Nat.cast_nonneg (α := ℝ) d)]
  refine (hest _ _ _ hv continuousOn_const (fun x hx ↦ ?_) subset_rfl ⟨x₁, hx₁, ?_⟩ hnorm).trans
    (measure_mono ?_)
  · have := hℓu x (hΩ hx)
    simp only [hℓ] at this
    have h2 : 0 ≤ u x - (u x₁ + ⟪p, x - x₁⟫ - 1 / 2 * ‖x - x₁‖ ^ 2) := by linarith
    positivity
  · simp
  rintro y ⟨hyr, hyM, q, hq, hy⟩
  have hy1 : y ∈ closedBall (0 : E) 1 := closedBall_subset_closedBall hr1.le
    (ball_subset_closedBall hyr)
  refine ⟨hyr, hΩ hy1, A • q + p - (y - x₁), fun y' hy' ↦ ?_⟩
  -- the paraboloid through `y`, in terms of `ℓ` and of the paraboloid for the rescaled function
  have hsq : ‖y' - x₁‖ ^ 2 = ‖y - x₁‖ ^ 2 + 2 * ⟪y - x₁, y' - y⟫ + ‖y' - y‖ ^ 2 := by
    rw [← norm_add_sq_real]
    congr 2
    abel
  have hpy : ⟪p, y' - x₁⟫ = ⟪p, y - x₁⟫ + ⟪p, y' - y⟫ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hin : ⟪A • q + p - (y - x₁), y' - y⟫ = A * ⟪q, y' - y⟫ + ⟪p, y' - y⟫ -
      ⟪y - x₁, y' - y⟫ := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left]
  set s := ‖y' - y‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hK : A * M * (s ^ 2 / δ ^ 2 + s ^ 2 / δ) =
      (1 + 2 * (A * M) * (1 / δ ^ 2 + 1 / δ)) / 2 * s ^ 2 - 1 / 2 * s ^ 2 := by
    ring
  have hAM : 0 < A * M := by positivity
  rcases lt_or_ge ‖y'‖ 1 with hy'1 | hy'1
  · have h1 := mul_le_mul_of_nonneg_left (hy y' (mem_ball_zero_iff.2 hy'1)) hA0.le
    simp only [add_zero] at h1
    rw [mul_sub, mul_add, mul_inv_cancel_left₀ hA0.ne', mul_inv_cancel_left₀ hA0.ne'] at h1
    have h2 : s ^ 2 ≤ s ^ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ0.le hδ1)
    have h3 : A * M * (s ^ 2 / 2) ≤ A * M * (s ^ 2 / δ ^ 2 + s ^ 2 / δ) := by
      gcongr
      have : 0 ≤ s ^ 2 / δ := by positivity
      nlinarith
    rw [hin]
    rw [hsq, hpy] at h1
    linarith
  · have hsδ : δ ≤ s := by
      have h1 := norm_sub_norm_le y' y
      rw [mem_ball_zero_iff] at hyr
      rw [hs, hδ]
      linarith
    have h1 := hℓu y' hy'
    simp only [hℓ] at h1
    rw [hsq, hpy] at h1
    have h2 : A * (A⁻¹ * (u y - (u x₁ + ⟪p, y - x₁⟫ - 1 / 2 * ‖y - x₁‖ ^ 2)) + 0) ≤ A * M := by
      gcongr
    rw [add_zero, mul_inv_cancel_left₀ hA0.ne'] at h2
    have h3 : A * ⟪q, y' - y⟫ ≤ A * (M * s) := by
      gcongr
      exact (real_inner_le_norm _ _).trans (by gcongr)
    have h4 : A * M * (1 + s) ≤ A * M * (s ^ 2 / δ ^ 2 + s ^ 2 / δ) := by
      gcongr
      · rw [one_le_div₀ (by positivity)]
        gcongr
      · rw [le_div_iff₀ hδ0, sq]
        gcongr
    rw [hin]
    linarith

/-- Contact sets under a change of variables `x ↦ z + ρ x` and a multiplication by `(t ρ²)⁻¹`. -/
theorem mem_paraboloidContact_comp_affine (z : E) {ρ s : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (x : E) :
    x ∈ paraboloidContact ((fun x ↦ z + ρ • x) ⁻¹' Ω)
      (fun x ↦ (t * ρ ^ 2)⁻¹ * u (z + ρ • x) + 0) s ↔
      z + ρ • x ∈ paraboloidContact Ω u (s * t) := by
  have hsub (x' : E) : z + ρ • x' - (z + ρ • x) = ρ • (x' - x) := by
    rw [add_sub_add_left_eq_sub, smul_sub]
  have hc : 0 < t * ρ ^ 2 := by positivity
  constructor
  · rintro ⟨hx, p, hp⟩
    refine ⟨hx, (t * ρ) • p, fun y' hy' ↦ ?_⟩
    obtain ⟨x', rfl⟩ : ∃ x', z + ρ • x' = y' :=
      ⟨ρ⁻¹ • (y' - z), by rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]⟩
    have h1 := mul_le_mul_of_nonneg_left (hp x' hy') hc.le
    beta_reduce at h1
    rw [add_zero, add_zero, mul_sub, mul_add, mul_inv_cancel_left₀ hc.ne',
      mul_inv_cancel_left₀ hc.ne'] at h1
    rw [hsub, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le]
    linarith
  · rintro ⟨hx, p, hp⟩
    refine ⟨hx, (t * ρ)⁻¹ • p, fun x' hx' ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hp _ hx') (inv_nonneg.2 hc.le)
    rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le] at h1
    beta_reduce
    rw [add_zero, add_zero, real_inner_smul_left]
    refine le_trans (le_of_eq ?_) h1
    field_simp

/-- **The point estimate for contact sets.** If a supersolution on `Ω ⊇ B̄_ρ(z)` is touched from
below over `Ω` by a paraboloid of opening `t` at a point of `B_{θρ}(z)`, then it is touched by
paraboloids of opening `N t` on a fixed fraction of `B_{rρ}(z)`. -/
theorem exists_measure_paraboloidContact_ge (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (hr : 0 < r) (hr1 : r < 1) :
    ∃ N c : ℝ, 1 < N ∧ 0 < c ∧ ∀ (Ω : Set E) (u : E → ℝ) (z : E) (ρ t : ℝ), 0 < ρ → ρ ≤ 1 → 1 ≤ t →
      IsPucciSuper lam Lam (fun _ ↦ 1) Ω u → closedBall z ρ ⊆ Ω →
      (ball z (θ * ρ) ∩ paraboloidContact Ω u t).Nonempty →
      ENNReal.ofReal (c * ρ ^ d) ≤ volume (ball z (r * ρ) ∩ paraboloidContact Ω u (N * t)) := by
  obtain ⟨N, c, hN, hc, h⟩ := exists_measure_paraboloidContact_unit hd hl hlL hθ0 hθ hr hr1
  refine ⟨N, c, hN, hc, fun Ω u z ρ t hρ hρ1 ht hu hΩ ⟨x, hx, hxt⟩ ↦ ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hball (a : ℝ) : (fun y ↦ z + ρ • y) ⁻¹' ball z (a * ρ) = ball (0 : E) a := by
    simpa [mul_comm] using preimage_affine_ball z 0 hρ a
  have hv := ((hu.comp_affine z hρ).affine hl hlL (a := (t * ρ ^ 2)⁻¹) (by positivity) 0).mono_rhs
    (g := fun _ ↦ 1) fun y _ ↦ by
      rw [mul_one, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      exact inv_le_one_of_one_le₀ ht
  obtain ⟨x', rfl⟩ : ∃ x', z + ρ • x' = x :=
    ⟨ρ⁻¹ • (x - z), by rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]⟩
  have h1 := h _ _ hv (fun y hy ↦ hΩ ?_) ⟨x', ?_, ?_⟩
  · have hset : ball (0 : E) r ∩ paraboloidContact ((fun x ↦ z + ρ • x) ⁻¹' Ω)
        (fun x ↦ (t * ρ ^ 2)⁻¹ * u (z + ρ • x) + 0) N =
        (fun y ↦ z + ρ • y) ⁻¹' (ball z (r * ρ) ∩ paraboloidContact Ω u (N * t)) := by
      ext y
      rw [mem_inter_iff, mem_paraboloidContact_comp_affine z hρ ht0, preimage_inter, hball]
      rfl
    rw [hset, volume_preimage_affine z hρ] at h1
    calc ENNReal.ofReal (c * ρ ^ d) = ENNReal.ofReal (ρ ^ d) * ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
      _ ≤ _ := mul_le_mul_right h1 _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hρ.le,
            Real.rpow_natCast, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  · rw [mem_closedBall_zero_iff] at hy
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hy
  · rw [← hball]
    exact hx
  · rw [mem_paraboloidContact_comp_affine z hρ ht0, one_mul]
    exact hxt

/-- A function with `|u| ≤ 1` on the unit ball is touched from below by a paraboloid of opening
`100` at a point of `B_{1/4}`. -/
theorem exists_mem_paraboloidContact (hu : ContinuousOn u (ball 0 1))
    (hu1 : ∀ x ∈ ball (0 : E) 1, |u x| ≤ 1) :
    (ball (0 : E) (1 / 4) ∩ paraboloidContact (ball 0 1) u 100).Nonempty := by
  have hsub : closedBall (0 : E) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn
    (nonempty_closedBall.2 (by norm_num)) ((hu.mono hsub).add
      (g := fun x ↦ 50 * ‖x‖ ^ 2) (by fun_prop))
  have h0 : u x₀ + 50 * ‖x₀‖ ^ 2 ≤ 1 := by
    have h1 := hmin (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have h2 := abs_le.1 (hu1 0 (mem_ball_self one_pos))
    have h3 : u x₀ + 50 * ‖x₀‖ ^ 2 ≤ u 0 + 50 * ‖(0 : E)‖ ^ 2 := h1
    rw [norm_zero] at h3
    linarith
  have h1 := abs_le.1 (hu1 x₀ (hsub hx₀))
  refine ⟨x₀, ?_, hsub hx₀, -(100 : ℝ) • x₀, fun y' hy' ↦ ?_⟩
  · rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg x₀]
  have h2 : ‖y'‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, y' - x₀⟫ + ‖y' - x₀‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have h3 : u x₀ + 50 * ‖x₀‖ ^ 2 ≤ u y' + 50 * ‖y'‖ ^ 2 := by
    rcases le_or_gt ‖y'‖ (1 / 2) with h | h
    · exact hmin (mem_closedBall_zero_iff.2 h)
    · have := abs_le.1 (hu1 y' hy')
      nlinarith
  rw [real_inner_smul_left]
  linarith

/-- **Power decay of the contact sets.** For a supersolution with `|u| ≤ 1` in the unit ball, the
part of a small ball where `u` is not touched from below by a paraboloid of opening `t` has measure
at most `C t^{−ε}`. -/
theorem exists_measure_sdiff_paraboloidContact_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ δ ε C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < C ∧ ∀ u : E → ℝ,
      IsPucciSuper lam Lam (fun _ ↦ 1) (ball 0 1) u → (∀ x ∈ ball (0 : E) 1, |u x| ≤ 1) →
      ∀ t : ℝ, 0 < t → volume (ball (0 : E) δ \ paraboloidContact (ball 0 1) u t) ≤
        ENNReal.ofReal (C * t ^ (-ε)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set r : ℝ := 1 / (16 * d) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 16 := by
    rw [hr]
    gcongr
    linarith
  have hrd : r * d = 1 / 16 := by rw [hr]; field_simp
  obtain ⟨N, c, hN, hc, hge⟩ := exists_measure_paraboloidContact_ge hd hl hlL (θ := 1 / 2)
    (by norm_num) (by norm_num) hr0 (by linarith)
  set μ₀ := min c (1 / 2) with hμ₀
  have hμ₀0 : 0 < μ₀ := lt_min hc (by norm_num)
  obtain ⟨ε, C, hε, hC, hdecay⟩ := measure_sdiff_le_rpow (X := E) (μ := volume) hN hμ₀0
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨r / 2, ε, C * 100 ^ ε, by positivity, by linarith, hε, by positivity,
    fun u hu hu1 t ht ↦ ?_⟩
  -- the change of variables carrying the center of the unit cube to `0`
  set T : E → E := fun y ↦ -(r • unitCenter d) + r • y with hT
  have hTn (y y' : E) : ‖T y' - T y‖ = r * ‖y' - y‖ := by
    rw [hT, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le]
  have hT0 : T (unitCenter d) = 0 := by simp [hT]
  set G : ℝ → Set E := fun s ↦ T ⁻¹' paraboloidContact (ball 0 1) u (100 * s) with hG
  have hGm : ∀ s, 1 ≤ s → MeasurableSet (G s) := fun s hs ↦
    (measurableSet_paraboloidContact isOpen_ball (convex_ball _ _) hu.1
      ⟨-1, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (hu1 x hx)).1⟩ (by positivity)).preimage
      (by fun_prop)
  have hGmono : Monotone G := fun a b hab ↦
    preimage_mono (monotone_paraboloidContact _ _ (by linarith))
  -- the point estimate on a dyadic cube
  have hcube : ∀ k (m : Fin d → ℤ), dyadicCube k m ⊆ (euclideanUnitCube d).top → ∀ s, 1 ≤ s →
      (∃ x, ‖x - dyadicCenter k m‖ < 4 * d * ((2 : ℝ) ^ k)⁻¹ ∧ x ∈ G s) →
      ENNReal.ofReal μ₀ * volume (dyadicCube k m) ≤ volume (dyadicCube k m ∩ G (N * s)) := by
    rintro k m hQ s hs ⟨x, hx, hxs⟩
    set a : ℝ := ((2 : ℝ) ^ k)⁻¹ with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    set z := T (dyadicCenter k m) with hz
    have hzn : ‖z‖ ≤ 1 / 16 := by
      rw [← sub_zero z, ← hT0, hTn, ← hrd]
      gcongr
      simpa using norm_sub_le_of_mem_dyadicCube (hQ (dyadicCenter_mem k m))
        (dyadicCenter_mem (d := d) 0 0)
    have h1 := hge (ball 0 1) u z (a / 2) (100 * s) (by positivity) (by linarith) (by linarith) hu
      (fun y hy ↦ ?_) ⟨T x, ?_, hxs⟩
    · have hpre : T ⁻¹' (ball z (r * (a / 2)) ∩ paraboloidContact (ball 0 1) u (N * (100 * s))) ⊆
          dyadicCube k m ∩ G (N * s) := by
        rintro y ⟨hy, hy'⟩
        refine ⟨ball_dyadicCenter_subset k m ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, hz, hTn] at hy
          rw [mem_ball, dist_eq_norm]
          exact lt_of_mul_lt_mul_left hy hr0.le
        · rw [hG, mem_preimage, show 100 * (N * s) = N * (100 * s) by ring]
          exact hy'
      refine le_trans ?_ (measure_mono hpre)
      rw [volume_preimage_affine _ hr0, volume_dyadicCube]
      calc ENNReal.ofReal μ₀ * ENNReal.ofReal (a ^ d)
          ≤ ENNReal.ofReal (r ^ (-(d : ℝ))) * ENNReal.ofReal (c * (a / 2) ^ d) := by
            rw [← ENNReal.ofReal_mul hμ₀0.le, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
            calc μ₀ * a ^ d ≤ c * (r⁻¹ * (a / 2)) ^ d := by
                  gcongr
                  · exact min_le_left _ _
                  · have : 2 ≤ r⁻¹ := by
                      rw [le_inv_comm₀ two_pos hr0]
                      linarith
                    nlinarith
              _ = _ := by rw [mul_pow, inv_pow]; ring
        _ ≤ _ := by gcongr
    · rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add y z]
    · rw [mem_ball, dist_eq_norm, hz, hTn]
      calc r * ‖x - dyadicCenter k m‖ < r * (4 * d * a) := by gcongr
        _ = 1 / 2 * (a / 2) := by linear_combination 4 * a * hrd
  have htop : ENNReal.ofReal μ₀ * volume (euclideanUnitCube d).top ≤
      volume ((euclideanUnitCube d).top ∩ G N) := by
    obtain ⟨x₀, hx₀, hc₀⟩ := exists_mem_paraboloidContact hu.1 hu1
    have h1 := hcube 0 0 subset_rfl 1 le_rfl ⟨unitCenter d + r⁻¹ • x₀, ?_, ?_⟩
    · rwa [mul_one] at h1
    · rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_lt_iff₀ hr0]
      rw [mem_ball_zero_iff] at hx₀
      refine hx₀.trans_eq ?_
      simp only [pow_zero, inv_one, mul_one]
      linear_combination -4 * hrd
    · rw [hG, mem_preimage, mul_one]
      convert hc₀ using 1
      simp [hT, smul_add, smul_smul, hr0.ne']
  have hmain := hdecay (euclideanUnitCube d) G hGm hGmono (fun k Q hQ s hs ⟨x, hxP, hxs⟩ ↦ ?_) htop
    (t / 100) (by positivity)
  · have hsub : T ⁻¹' (ball 0 (r / 2) \ paraboloidContact (ball 0 1) u t) ⊆
        (euclideanUnitCube d).top \ G (t / 100) := by
      rintro y ⟨hy, hy'⟩
      refine ⟨ball_dyadicCenter_subset 0 0 ?_, fun hyG ↦ hy' ?_⟩
      · rw [mem_ball_zero_iff, ← sub_zero (T y), ← hT0, hTn] at hy
        rw [mem_ball, dist_eq_norm, pow_zero, inv_one]
        refine lt_of_mul_lt_mul_left (hy.trans_eq ?_) hr0.le
        ring
      · rw [hG, mem_preimage, mul_div_cancel₀ t (by norm_num : (100 : ℝ) ≠ 0)] at hyG
        exact hyG
    have h1 := (measure_mono hsub).trans hmain
    rw [volume_preimage_affine _ hr0, show (euclideanUnitCube d).top = dyadicCube 0 0 from rfl,
      volume_dyadicCube, pow_zero, inv_one, one_pow, ENNReal.ofReal_one, mul_one] at h1
    have h2 : 1 ≤ r ^ (-(d : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (by linarith) (by linarith)
    refine (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 h2)).trans (h1.trans_eq ?_)
    rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100)]
    congr 1
    rw [div_inv_eq_mul]
    ring
  · have hQP := (euclideanUnitCube d).subset_parent k Q hQ
    have hQtop := (euclideanUnitCube d).subset_top hQ
    have hP := (euclideanUnitCube d).parent_mem k Q hQ
    obtain ⟨m, -, rfl⟩ := hQ
    obtain ⟨m', -, hP'⟩ := hP
    refine hcube _ _ hQtop s hs ⟨x, ?_, hxs⟩
    rw [hP'] at hxP hQP
    refine (norm_sub_le_of_mem_dyadicCube hxP (hQP (dyadicCenter_mem _ _))).trans_lt ?_
    rw [pow_succ, mul_inv]
    have : (0 : ℝ) < d * ((2 : ℝ) ^ k)⁻¹ := by positivity
    linarith

end EllipticRegularity
