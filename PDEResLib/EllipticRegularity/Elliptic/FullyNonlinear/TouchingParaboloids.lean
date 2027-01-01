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

* `mem_paraboloidContact_of_ball`: from a contact in the unit ball to a contact over `Ω`.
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
    refine ⟨b, forall_mem_image.2 fun x hx ↦ (hb ⟨x, hx, rfl⟩).trans ?_⟩
    exact le_add_of_nonneg_right (by positivity)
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
  obtain ⟨T, hT, h1⟩ := continuousOn_iff_isClosed.1 hc (Iic 0) isClosed_Iic
  rw [heq, inter_comm]
  exact h1 ▸ hT.measurableSet.inter hΩ.measurableSet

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

/-- From a contact in the unit ball to a contact over `Ω`: if `v ≥ 0` in `Ω` is touched from below
in `B_1` at a point `y` with `‖y‖ ≤ 1 − δ`, and the value, the slope and the opening are at most
`K`, then it is touched there over `Ω` by a paraboloid whose opening is a multiple of `K`. -/
theorem mem_paraboloidContact_of_ball {v : E → ℝ} {δ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hv : ∀ y ∈ Ω, 0 ≤ v y) {y q : E} (hyΩ : y ∈ Ω) (hyδ : ‖y‖ ≤ 1 - δ) (hyK : v y ≤ K)
    (hq : ‖q‖ ≤ K)
    (hy : ∀ y' ∈ ball (0 : E) 1, v y + ⟪q, y' - y⟫ - K / 2 * ‖y' - y‖ ^ 2 ≤ v y') :
    y ∈ paraboloidContact Ω v (2 * K * (1 / δ ^ 2 + 1 / δ)) := by
  have hK : 0 ≤ K := (norm_nonneg q).trans hq
  refine ⟨hyΩ, q, fun y' hy' ↦ ?_⟩
  set s := ‖y' - y‖ with hs
  rcases lt_or_ge ‖y'‖ 1 with h1 | h1
  · refine le_trans ?_ (hy y' (mem_ball_zero_iff.2 h1))
    have h2 : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
    have h3 : 0 < 1 / δ ^ 2 := by positivity
    gcongr
    linarith [mul_le_mul_of_nonneg_left h2 hK, mul_nonneg hK h3.le]
  · have h2 : 1 ≤ s / δ := (one_le_div hδ).2 (by linarith [norm_sub_norm_le y' y])
    have h3 : ⟪q, y' - y⟫ ≤ K * s := (real_inner_le_norm _ _).trans (by gcongr)
    have h4 : K * 1 ≤ K * (s / δ) ^ 2 := by
      gcongr
      exact one_le_pow₀ h2
    have h5 : K * s * 1 ≤ K * s * (s / δ) := by gcongr
    have h6 : 2 * K * (1 / δ ^ 2 + 1 / δ) / 2 * s ^ 2 = K * (s / δ) ^ 2 + K * s * (s / δ) := by
      ring
    linarith [hv y' hy']

/-- Multiplication by `a > 0` and addition of a paraboloid of opening `1` change the opening `t`
into `1 + a t`. -/
theorem mem_paraboloidContact_of_sub_paraboloid {a b c : ℝ} (ha : 0 < a) {x₁ p y : E}
    (hy : y ∈ paraboloidContact Ω
      (fun y ↦ a⁻¹ * (u y - (c + ⟪p, y - x₁⟫ - 1 / 2 * ‖y - x₁‖ ^ 2)) + b) t) :
    y ∈ paraboloidContact Ω u (1 + a * t) := by
  obtain ⟨hyΩ, q, hq⟩ := hy
  refine ⟨hyΩ, a • q + p - (y - x₁), fun y' hy' ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hq y' hy') ha.le
  have h2 : ‖y' - x₁‖ ^ 2 = ‖y - x₁‖ ^ 2 + 2 * ⟪y - x₁, y' - y⟫ + ‖y' - y‖ ^ 2 := by
    rw [← norm_add_sq_real, add_comm, sub_add_sub_cancel]
  have h3 : ⟪p, y' - x₁⟫ = ⟪p, y' - y⟫ + ⟪p, y - x₁⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [mul_sub, mul_add, mul_add, mul_add, mul_inv_cancel_left₀ ha.ne',
    mul_inv_cancel_left₀ ha.ne', h2, h3] at h1
  rw [inner_sub_left, inner_add_left, real_inner_smul_left]
  linarith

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
  set μ : Measure E := volume.restrict (closedBall (0 : E) 1) with hμ
  -- the solution is divided by `A`, so that the right-hand side becomes small
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using measure_closedBall_lt_top⟩
  have hfin : eLpNorm (fun _ : E ↦ 1 + Lam * d) d μ ≠ ⊤ := (memLp_const _).eLpNorm_ne_top
  set A : ℝ := (eLpNorm (fun _ : E ↦ 1 + Lam * d) d μ).toReal / ε₀ + 1 with hA
  have hA0 : 0 < A := by positivity
  have hnorm : eLpNorm (fun _ : E ↦ A⁻¹ * (1 + Lam * d)) d μ ≤ ENNReal.ofReal ε₀ := by
    change eLpNorm (A⁻¹ • fun _ : E ↦ 1 + Lam * d) d μ ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hA0, hA, add_mul, div_mul_cancel₀ _ hε₀.ne']
    linarith
  have hδ0 : 0 < 1 - r := by linarith
  refine ⟨1 + A * (2 * M * (1 / (1 - r) ^ 2 + 1 / (1 - r))), c,
    lt_add_of_pos_right _ (by positivity), hc, fun Ω u hu hΩ ⟨x₁, hx₁, hx₁Ω, p, hp⟩ ↦ ?_⟩
  have hv := (hu.sub_paraboloid hl hlL x₁ p).affine hl hlL (inv_nonneg.2 hA0.le) 0
  have hv0 (x : E) (hx : x ∈ Ω) :
      0 ≤ A⁻¹ * (u x - (u x₁ + ⟪p, x - x₁⟫ - 1 / 2 * ‖x - x₁‖ ^ 2)) + 0 := by
    have := sub_nonneg.2 (hp x hx)
    positivity
  refine (hest _ _ _ (hv.mono hΩ) continuousOn_const (fun x hx ↦ hv0 x (hΩ hx)) subset_rfl
    ⟨x₁, hx₁, by simp⟩ hnorm).trans (measure_mono ?_)
  rintro y ⟨hyr, hyM, q, hq, hy⟩
  have hyr' := mem_ball_zero_iff.1 hyr
  exact ⟨hyr, mem_paraboloidContact_of_sub_paraboloid hA0 (mem_paraboloidContact_of_ball hδ0
    (by linarith) hv0 (hΩ (mem_closedBall_zero_iff.2 (by linarith))) (by linarith) hyM hq hy)⟩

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

/-- **The point estimate on a dyadic cube.** The unit cube is moved into a small ball by
`T y = r (y − e)`, where `e` is its center and `r d = 1/16`. If a contact set for the opening `t`
contains `T x` with `x` close to a dyadic cube, the contact set for the opening `N t` fills a fixed
part of the image of the cube. -/
private theorem ofReal_mul_volume_dyadicCube_le {N c r μ₀ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (hrd : r * d = 1 / 16) (hμ₀ : 0 < μ₀) (hμ₀c : μ₀ ≤ c)
    (hge : ∀ (z : E) (ρ t : ℝ), 0 < ρ → ρ ≤ 1 → 1 ≤ t → closedBall z ρ ⊆ ball 0 1 →
      (ball z (1 / 2 * ρ) ∩ paraboloidContact (ball 0 1) u t).Nonempty →
      ENNReal.ofReal (c * ρ ^ d) ≤
        volume (ball z (r * ρ) ∩ paraboloidContact (ball 0 1) u (N * t)))
    {k : ℕ} {m : Fin d → ℤ} (hQ : dyadicCube k m ⊆ (euclideanUnitCube d).top) (ht : 1 ≤ t) {x : E}
    (hx : ‖x - dyadicCenter k m‖ < 4 * d * ((2 : ℝ) ^ k)⁻¹)
    (hxt : -(r • unitCenter d) + r • x ∈ paraboloidContact (ball 0 1) u t) :
    ENNReal.ofReal μ₀ * volume (dyadicCube k m) ≤ volume (dyadicCube k m ∩
      (fun y ↦ -(r • unitCenter d) + r • y) ⁻¹' paraboloidContact (ball 0 1) u (N * t)) := by
  set T : E → E := fun y ↦ -(r • unitCenter d) + r • y with hT
  have hTn (y y' : E) : ‖T y' - T y‖ = r * ‖y' - y‖ := norm_add_smul_sub_add_smul _ hr0.le y' y
  set a : ℝ := ((2 : ℝ) ^ k)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  set z := T (dyadicCenter k m) with hz
  have hzn : ‖z‖ ≤ 1 / 16 := by
    rw [← sub_zero z, show (0 : E) = T (unitCenter d) by simp [hT], hTn, ← hrd]
    gcongr
    simpa using norm_sub_le_of_mem_dyadicCube (hQ (dyadicCenter_mem k m))
      (dyadicCenter_mem (d := d) 0 0)
  have h1 := hge z (a / 2) t (by positivity) (by linarith) ht
    (closedBall_subset_ball' (by rw [dist_zero_right]; linarith)) ⟨T x, ?_, hxt⟩
  · have hpre : T ⁻¹' ball z (r * (a / 2)) ⊆ dyadicCube k m := fun y hy ↦ by
      rw [mem_preimage, mem_ball_iff_norm, hz, hTn] at hy
      exact ball_dyadicCenter_subset k m
        (mem_ball_iff_norm.2 (lt_of_mul_lt_mul_left hy hr0.le))
    refine le_trans ?_ (measure_mono (inter_subset_inter_left _ hpre))
    rw [← preimage_inter, volume_preimage_affine _ hr0, volume_dyadicCube]
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul hμ₀.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr2 : 2 ≤ r⁻¹ := by rwa [le_inv_comm₀ two_pos hr0, ← one_div]
    calc μ₀ * a ^ d ≤ c * (r⁻¹ * (a / 2)) ^ d := by
          gcongr
          · exact hμ₀.le.trans hμ₀c
          · linarith [mul_le_mul_of_nonneg_right hr2 (half_pos ha0).le]
      _ = _ := by
          rw [Real.rpow_neg hr0.le, Real.rpow_natCast, mul_pow, inv_pow]
          ring
  · rw [mem_ball_iff_norm, hz, hTn]
    calc r * ‖x - dyadicCenter k m‖ < r * (4 * d * a) := by gcongr
      _ = 1 / 2 * (a / 2) := by linear_combination 4 * a * hrd

/-- The same change of variables `T y = r (y − e)` with `r ≤ 1` does not decrease the measure, and
`T⁻¹ B_{r/2}` lies in the unit cube. -/
private theorem volume_ball_sdiff_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (S : Set E) :
    volume (ball (0 : E) (r / 2) \ S) ≤
      volume ((euclideanUnitCube d).top \ (fun y ↦ -(r • unitCenter d) + r • y) ⁻¹' S) := by
  set T : E → E := fun y ↦ -(r • unitCenter d) + r • y with hT
  have hsub : T ⁻¹' (ball 0 (r / 2) \ S) ⊆ (euclideanUnitCube d).top \ T ⁻¹' S := by
    rintro y ⟨hy, hy'⟩
    refine ⟨ball_dyadicCenter_subset 0 0 (mem_ball_iff_norm.2 ?_), hy'⟩
    rw [mem_ball_zero_iff, ← sub_zero (T y), show (0 : E) = T (unitCenter d) by simp [hT],
      norm_add_smul_sub_add_smul _ hr0.le] at hy
    refine lt_of_mul_lt_mul_left (hy.trans_eq ?_) hr0.le
    ring
  have h1 := measure_mono (μ := volume) hsub
  rw [volume_preimage_affine _ hr0] at h1
  refine le_trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)) h1
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by simp)

/-- **Power decay of the contact sets.** For a supersolution with `|u| ≤ 1` in the unit ball, the
part of a small ball where `u` is not touched from below by a paraboloid of opening `t` has measure
at most `C t^{−ε}`. -/
theorem exists_measure_sdiff_paraboloidContact_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ δ ε C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < C ∧ ∀ u : E → ℝ,
      IsPucciSuper lam Lam (fun _ ↦ 1) (ball 0 1) u → (∀ x ∈ ball (0 : E) 1, |u x| ≤ 1) →
      ∀ t : ℝ, 0 < t → volume (ball (0 : E) δ \ paraboloidContact (ball 0 1) u t) ≤
        ENNReal.ofReal (C * t ^ (-ε)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨r, hr0, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r * d = 1 / 16 :=
    ⟨1 / (16 * d), by positivity, by field_simp⟩
  have hr1 : r ≤ 1 / 16 := hrd ▸ le_mul_of_one_le_right hr0.le hd1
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
  set G : ℝ → Set E := fun s ↦ T ⁻¹' paraboloidContact (ball 0 1) u (100 * s) with hG
  have hGm : ∀ s, 1 ≤ s → MeasurableSet (G s) := fun s hs ↦
    (measurableSet_paraboloidContact isOpen_ball (convex_ball _ _) hu.1
      ⟨-1, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (hu1 x hx)).1⟩ (by positivity)).preimage
      (by fun_prop)
  have hGmono : Monotone G := fun a b hab ↦
    preimage_mono (monotone_paraboloidContact _ _ (by linarith))
  have hcube (k : ℕ) (m : Fin d → ℤ) (hQ : dyadicCube k m ⊆ (euclideanUnitCube d).top) (s : ℝ)
      (hs : 1 ≤ s) (x : E) (hx : ‖x - dyadicCenter k m‖ < 4 * d * ((2 : ℝ) ^ k)⁻¹)
      (hxs : x ∈ G s) :
      ENNReal.ofReal μ₀ * volume (dyadicCube k m) ≤ volume (dyadicCube k m ∩ G (N * s)) := by
    simp only [hG, mul_left_comm _ N]
    exact ofReal_mul_volume_dyadicCube_le hr0 (by linarith) hrd hμ₀0 (min_le_left _ _)
      (fun z ρ t hρ hρ1 ht hz ↦ hge _ u z ρ t hρ hρ1 ht hu hz) hQ (by linarith) hx hxs
  have htop : ENNReal.ofReal μ₀ * volume (euclideanUnitCube d).top ≤
      volume ((euclideanUnitCube d).top ∩ G N) := by
    obtain ⟨x₀, hx₀, hc₀⟩ := exists_mem_paraboloidContact hu.1 hu1
    rw [← mul_one N]
    refine hcube 0 0 subset_rfl 1 le_rfl (unitCenter d + r⁻¹ • x₀) ?_ ?_
    · rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_lt_iff₀ hr0, pow_zero, inv_one]
      linarith [mem_ball_zero_iff.1 hx₀]
    · simpa [hG, hT, smul_smul, hr0.ne'] using hc₀
  have hmain := hdecay (euclideanUnitCube d) G hGm hGmono (fun k Q hQ s hs ⟨x, hxP, hxs⟩ ↦ ?_) htop
    (t / 100) (by positivity)
  · have h1 := (volume_ball_sdiff_le hr0 (by linarith) _).trans hmain
    rw [mul_div_cancel₀ t (by norm_num : (100 : ℝ) ≠ 0),
      show (euclideanUnitCube d).top = dyadicCube 0 0 from rfl, volume_dyadicCube, pow_zero,
      inv_one, one_pow, ENNReal.ofReal_one, mul_one, Real.div_rpow ht.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100), div_inv_eq_mul, mul_comm (t ^ _),
      ← mul_assoc] at h1
    exact h1
  · obtain ⟨m, rfl, hm⟩ := exists_eq_dyadicCube_of_mem_parent hQ hxP
    refine hcube _ _ ((euclideanUnitCube d).subset_top hQ) s hs x (hm.trans_lt ?_) hxs
    have : (0 : ℝ) < d * ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    linarith

end EllipticRegularity
