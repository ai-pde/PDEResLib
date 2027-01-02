import PDEResLib.EllipticRegularity.Kinetic.Schauder.ClassicalFunctions
import PDEResLib.EllipticRegularity.Kinetic.Schauder.Polynomials
import PDEResLib.EllipticRegularity.Kinetic.Schauder.SolutionOperator

/-!
# Comparison with solutions of the Kolmogorov equation

A function `w` with `|L w| ≤ ε` differs from a solution `h` of `L h = 0` by at most `C ε`: subtract
the solution operator applied to `L w` times a cutoff. The polynomial which approximates `h` then
approximates `w`.

## Main results

* `exists_parabPoly_approx_of_contDiff`: approximation of smooth functions.
* `exists_parabPoly_approx_of_isKineticC2On`: approximation of functions of the kinetic class.
-/

open Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {w : Phase d → ℝ}

/-- The operator applied to a smooth function is smooth. -/
theorem contDiff_kolmogorovOp (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (kolmogorovOp A w) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ w)) := h1.fderiv_right (by simp)
  have h : kolmogorovOp A w = _ :=
    funext fun z ↦ kolmogorovOp_eq_fderiv (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  rw [h]
  exact (h1.clm_apply (by fun_prop)).sub (ContDiff.sum fun i _ ↦
    (h2.clm_apply contDiff_const).clm_apply contDiff_const)

/-- The balls of the product norm are boxes. -/
private theorem norm_phase_lt_iff {q : Phase d} {c : ℝ} :
    ‖q‖ < c ↔ |q.1| < c ∧ ‖q.2.1‖ < c ∧ ‖q.2.2‖ < c := by
  rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff, Real.norm_eq_abs]

/-- The unit cylinder lies in the unit ball of the product norm. -/
theorem cyl_zero_one_subset_ball : cyl (0 : Phase d) 1 ⊆ ball 0 1 := fun z hz ↦ by
  have h1 := mem_cyl.1 hz
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero, one_pow] at h1
  exact mem_ball_zero_iff.2 (norm_phase_lt_iff.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h1.2.2⟩)

/-- The points of the ball of radius two with nonpositive times lie in `Q_2(0)`. -/
theorem mem_cyl_zero_two {z : Phase d} (hz : z ∈ ball 0 2) (h0 : z.1 ≤ 0) : z ∈ cyl 0 2 := by
  obtain ⟨h1, h2, h3⟩ := norm_phase_lt_iff.1 (mem_ball_zero_iff.1 hz)
  refine mem_cyl.2 ?_
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero]
  exact ⟨by linarith [(abs_lt.1 h1).1], h0, by linarith, h3⟩

/-- **Approximation by polynomials for a bounded right side.** If a smooth function satisfies
`|w| ≤ Y` on `Q_1(0)` and `|L w| ≤ ε` on `Q_2(0)`, then it differs on `Q_θ(0)` from a polynomial `p`
of kinetic degree two with `L p = 0` by at most `C (θ³ Y + ε)`. -/
theorem exists_parabPoly_approx_of_contDiff (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam → ∀ (w : Phase d → ℝ) (Y ε : ℝ),
      ContDiff ℝ ∞ w → (∀ y ∈ cyl 0 1, |w y| ≤ Y) → (∀ y ∈ cyl 0 2, |kolmogorovOp A w y| ≤ ε) →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        (∀ a b, B a b = B b a) ∧ ∀ θ, 0 < θ → θ ≤ 1 / 64 → ∀ y ∈ cyl 0 θ,
        |w y - parabPoly 0 c l B (hessianTrace A B) (y.1, y.2.2)| ≤ C * (θ ^ 3 * Y + ε) := by
  obtain ⟨C, hC, happ⟩ := exists_parabPoly_approx_of_isKolmogorov d hlam Lam
  let χ : ContDiffBump (0 : Phase d) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨4 * C + 4, by positivity, fun A hlow hup w Y ε hw hY hε ↦ ?_⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (self_mem_cyl _ two_pos))
  have hχ0 : ∀ z, χ z ≠ 0 → z ∈ ball 0 2 := fun z hz ↦ χ.support_eq ▸ hz
  obtain ⟨u, hu, hLu, hub⟩ := exists_kolmogorovOp_eq (g := fun z ↦ χ z * kolmogorovOp A w z)
    hlam.le hlow hup (χ.contDiff.mul (contDiff_kolmogorovOp hw)) χ.hasCompactSupport.mul_right
    zero_le_two (t₀ := -2)
    fun z hz ↦ by
      refine mul_eq_zero_of_left (by_contra fun h ↦ ?_) _
      linarith [(abs_lt.1 (norm_phase_lt_iff.1 (mem_ball_zero_iff.1 (hχ0 z h))).1).1]
  have hu4 : ∀ z : Phase d, z.1 ≤ 0 → |u z| ≤ 4 * ε := fun z hz ↦ by
    refine (hub z ε fun y hy ↦ ?_).trans_eq (by norm_num)
    rcases eq_or_ne (χ y) 0 with h | h
    · simpa [h] using hε0
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans
      (hε y (mem_cyl_zero_two (hχ0 y h) (hy.trans hz)))
  have hh : IsKolmogorov A (fun z ↦ w z + -1 * u z) (ball 0 1) :=
    ⟨(hw.add (contDiff_const.mul hu)).contDiffOn, fun z hz ↦ by
      rw [kolmogorovOp_add_const_mul _ (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        (hu.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
        hLu z (by linarith [(abs_lt.1 (norm_phase_lt_iff.1 (mem_ball_zero_iff.1 hz)).1).2]),
        χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
      ring⟩
  obtain ⟨c, l, B, hB, hp⟩ := happ A hlow hup _ _ (Y + 4 * ε) isOpen_ball hh
    cyl_zero_one_subset_ball fun y hy ↦ by
    have h1 := hY y hy
    have h2 := hu4 y (mem_cyl.1 hy).2.1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  refine ⟨c, l, B, hB, fun θ hθ hθ1 y hy ↦ ?_⟩
  have h1 := hp θ hθ (by linarith) y hy
  have h2 := hu4 y (mem_cyl.1 hy).2.1
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY 0 (self_mem_cyl _ one_pos))
  have hθ3 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  have h3 : C * (Y + 4 * ε) * θ ^ 3 + 4 * ε ≤ (4 * C + 4) * (θ ^ 3 * Y + ε) := by
    have h4 : 0 ≤ C * (θ ^ 3 * Y) := by positivity
    have h5 : 0 ≤ θ ^ 3 * Y := by positivity
    have h6 : C * ε * θ ^ 3 ≤ C * ε := mul_le_of_le_one_right (by positivity) hθ3
    linarith
  refine le_trans ?_ h3
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **Approximation by polynomials for a bounded right side**, for functions of the kinetic class:
if `|w| ≤ Y` and `|L w| ≤ ε` on `Q_4(0)`, then `w` differs on `Q_θ(0)` from a polynomial `p` of
kinetic degree two with `L p = 0` by at most `C (θ³ Y + ε)`, up to an arbitrarily small error. -/
theorem exists_parabPoly_approx_of_isKineticC2On (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (w : Phase d → ℝ) (Y ε η : ℝ), IsOpen U → IsKineticC2On w U →
      cyl 0 4 ⊆ U → (∀ y ∈ cyl 0 4, |w y| ≤ Y) → (∀ y ∈ cyl 0 4, |kolmogorovOp A w y| ≤ ε) →
      0 < η →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        (∀ a b, B a b = B b a) ∧ ∀ θ, 0 < θ → θ ≤ 1 / 64 → ∀ y ∈ cyl 0 θ,
        |w y - parabPoly 0 c l B (hessianTrace A B) (y.1, y.2.2)| ≤ C * (θ ^ 3 * Y + ε) + η := by
  obtain ⟨C, hC, happ⟩ := exists_parabPoly_approx_of_contDiff d hlam Lam
  refine ⟨C, hC, fun A hlow hup U w Y ε η hU hw hsub hY hε hη ↦ ?_⟩
  -- a compact set between the cylinders
  set K : Set (Phase d) := Icc (-4) 0 ×ˢ closedBall 0 8 ×ˢ closedBall 0 2 with hKdef
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set O : Set (Phase d) := Ioi (-16) ×ˢ ball 0 64 ×ˢ ball 0 4 with hOdef
  have hO : IsOpen O := isOpen_Ioi.prod (isOpen_ball.prod isOpen_ball)
  have hO4 : ∀ y ∈ O, y.1 ≤ 0 → y ∈ cyl 0 4 := fun y ⟨h1, h2, h3⟩ h0 ↦ mem_cyl.2 (by
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero]
    exact ⟨by linarith [mem_Ioi.1 h1], h0, by linarith [mem_ball_zero_iff.1 h2],
      mem_ball_zero_iff.1 h3⟩)
  have hKO : K ⊆ O := fun y ⟨h1, h2, h3⟩ ↦ ⟨mem_Ioi.2 (by linarith [h1.1]),
    closedBall_subset_ball (by norm_num) h2, closedBall_subset_ball (by norm_num) h3⟩
  have hK2 : cyl 0 2 ⊆ K := fun y hy ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hy
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at h1 h2 h3 h4
    exact ⟨⟨by linarith, h2⟩, mem_closedBall_zero_iff.2 (by linarith),
      mem_closedBall_zero_iff.2 h4.le⟩
  have hδ : 0 < η / (C + 1) := by positivity
  obtain ⟨v, hv, hvw⟩ := hw.exists_contDiff_approx (A := A) hU hK hO
    (fun y hy ↦ hsub (hO4 y (hKO hy) hy.1.2)) hKO hδ (T := 0) (fun y hy ↦ hy.1.2)
    fun y _ hy h0 ↦ hε y (hO4 y hy h0)
  have h2 := (kinetic d).cyl_mono (0 : Phase d) (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨c, l, B, hB, hp⟩ := happ A hlow hup v (Y + η / (C + 1)) ε hv (fun y hy ↦ by
    have h3 := hY y (hO4 y (hKO (hK2 (h2 hy))) (mem_cyl.1 hy).2.1)
    have h4 := (hvw y (hK2 (h2 hy))).1
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith) fun y hy ↦ (hvw y (hK2 hy)).2
  refine ⟨c, l, B, hB, fun θ hθ hθ1 y hy ↦ ?_⟩
  have h3 := hp θ hθ hθ1 y hy
  have h4 := (hvw y (hK2 ((kinetic d).cyl_mono _ (by linarith) hy))).1
  have h5 : C * (θ ^ 3 * (η / (C + 1))) + η / (C + 1) ≤ η := by
    calc C * (θ ^ 3 * (η / (C + 1))) + η / (C + 1) ≤ C * (1 * (η / (C + 1))) + η / (C + 1) := by
          gcongr
          exact pow_le_one₀ hθ.le (by linarith)
      _ = η := by field_simp
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

end EllipticRegularity.Kinetic
