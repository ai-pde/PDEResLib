import PDEResLib.EllipticRegularity.Kinetic.Schauder.ClassicalFunctions
import PDEResLib.EllipticRegularity.Kinetic.Schauder.Polynomials
import PDEResLib.EllipticRegularity.Kinetic.Schauder.SolutionOperator

/-!
# Comparison with solutions of the Kolmogorov equation

A function `w` with `|L w| ≤ ε` differs from a solution `h` of `L h = 0` by at most `C ε`: subtract
the solution operator applied to `L w` times a cutoff. The polynomial which approximates `h` then
approximates `w`.

## Main results

* `exists_isKolmogorov_abs_sub_le`: comparison of a smooth function with a solution.
* `exists_parabPoly_approx_of_contDiff`: approximation of smooth functions.
* `exists_parabPoly_approx_of_isKineticC2On`: approximation of functions of the kinetic class.
-/

open Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {w : Phase d → ℝ}

/-- The composition of two Galilean scalings. -/
private theorem kinetic_map_map (z y w : Phase d) (R r : ℝ) :
    (kinetic d).map z R ((kinetic d).map y r w) =
      (kinetic d).map ((kinetic d).map z R y) (R * r) w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [kinetic]
  exacts [by ring, by module, by module]

/-- The Galilean scaling maps the cylinder `Q_r(y)` onto `Q_{Rr}(T_{z,R} y)`. -/
theorem kinetic_map_mem_cyl_iff (z y w : Phase d) {R r : ℝ} (hR : 0 < R) :
    (kinetic d).map z R w ∈ cyl ((kinetic d).map z R y) (R * r) ↔ w ∈ cyl y r := by
  rcases le_or_gt r 0 with hr | hr
  · have h : ∀ (q q' : Phase d) {ρ : ℝ}, ρ ≤ 0 → q ∉ cyl q' ρ := fun q q' ρ hρ h ↦
      ((norm_nonneg _).trans_lt (mem_cyl.1 h).2.2.2).not_ge hρ
    exact iff_of_false (h _ _ (mul_nonpos_of_nonneg_of_nonpos hR.le hr)) (h _ _ hr)
  have h1 := (kinetic d).map_cyl y r 1 hr one_pos
  have h2 := (kinetic d).map_cyl ((kinetic d).map z R y) (R * r) 1 (by positivity) one_pos
  rw [mul_one] at h1 h2
  simp only [← h1, ← h2, ← kinetic_map_map]
  rw [← image_image, ((kinetic d).measurableEmbedding_map z R hR).injective.mem_set_image]

/-- The Galilean scaling maps the cylinder `Q_r(0)` onto `Q_{Rr}(z)`. -/
theorem kinetic_map_mem_cyl_zero_iff (z w : Phase d) {R r : ℝ} (hR : 0 < R) :
    (kinetic d).map z R w ∈ cyl z (R * r) ↔ w ∈ cyl 0 r := by
  simpa [kinetic] using kinetic_map_mem_cyl_iff z 0 w hR (r := r)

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

/-- **Comparison with a solution.** A smooth function with `|L w| ≤ ε` on `Q_2(0)` differs from a
solution of `L h = 0` in the unit ball by at most `4 ε`, at the points with nonpositive times. -/
theorem exists_isKolmogorov_abs_sub_le {lam Lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) (hup : ‖A‖ ≤ Lam) (hw : ContDiff ℝ ∞ w) {ε : ℝ}
    (hε : ∀ y ∈ cyl 0 2, |kolmogorovOp A w y| ≤ ε) :
    ∃ h, IsKolmogorov A h (ball 0 1) ∧ ∀ z : Phase d, z.1 ≤ 0 → |h z - w z| ≤ 4 * ε := by
  let χ : ContDiffBump (0 : Phase d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (self_mem_cyl _ two_pos))
  have hχ0 : ∀ z, χ z ≠ 0 → z ∈ ball 0 2 := fun z hz ↦ χ.support_eq ▸ hz
  have ht : ∀ {z : Phase d} {c : ℝ}, z ∈ ball 0 c → |z.1| < c := fun hz ↦
    (norm_phase_lt_iff.1 (mem_ball_zero_iff.1 hz)).1
  obtain ⟨u, hu, hLu, hub⟩ := exists_kolmogorovOp_eq (g := fun z ↦ χ z * kolmogorovOp A w z)
    hlam.le hlow hup (χ.contDiff.mul (contDiff_kolmogorovOp hw)) χ.hasCompactSupport.mul_right
    zero_le_two (t₀ := -2) fun z hz ↦ mul_eq_zero_of_left (by_contra fun h ↦ by
      linarith [(abs_lt.1 (ht (hχ0 z h))).1]) _
  refine ⟨fun z ↦ w z + -1 * u z, ⟨(hw.add (contDiff_const.mul hu)).contDiffOn, fun z hz ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · rw [kolmogorovOp_add_const_mul _ (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hu.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
      hLu z (by linarith [(abs_lt.1 (ht hz)).2]),
      χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
    ring
  · rw [add_sub_cancel_left, neg_one_mul, abs_neg]
    refine (hub z ε fun y hy ↦ ?_).trans_eq (by norm_num)
    rcases eq_or_ne (χ y) 0 with h | h
    · simpa [h] using hε0
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans
      (hε y (mem_cyl_zero_two (hχ0 y h) (hy.trans hz)))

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
  refine ⟨4 * C + 4, by positivity, fun A hlow hup w Y ε hw hY hε ↦ ?_⟩
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY 0 (self_mem_cyl _ one_pos))
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (self_mem_cyl _ two_pos))
  obtain ⟨h, hh, hhw⟩ := exists_isKolmogorov_abs_sub_le hlam hlow hup hw hε
  obtain ⟨c, l, B, hB, hp⟩ := happ A hlow hup _ h (Y + 4 * ε) isOpen_ball hh
    cyl_zero_one_subset_ball fun y hy ↦ by
      linarith [hY y hy, hhw y (mem_cyl.1 hy).2.1, abs_sub_abs_le_abs_sub (h y) (w y)]
  refine ⟨c, l, B, hB, fun θ hθ hθ1 y hy ↦ ?_⟩
  have h1 := hhw y (mem_cyl.1 hy).2.1
  rw [abs_sub_comm] at h1
  have h2 : C * ε * θ ^ 3 ≤ C * ε :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hθ.le (by linarith))
  refine (abs_sub_le _ (h y) _).trans ((add_le_add h1 (hp θ hθ (by linarith) y hy)).trans ?_)
  linarith [(by positivity : 0 ≤ 3 * (C * (θ ^ 3 * Y)) + 4 * (θ ^ 3 * Y))]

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
  let K : Set (Phase d) := Icc (-2 ^ 2) 0 ×ˢ closedBall 0 (2 ^ 3) ×ˢ closedBall 0 2
  let O : Set (Phase d) := Ioi (-4 ^ 2) ×ˢ ball 0 (4 ^ 3) ×ˢ ball 0 4
  have hO4 : ∀ y ∈ O, y.1 ≤ 0 → y ∈ cyl 0 4 := fun y hy h0 ↦
    cyl_zero_eq d 4 ▸ ⟨⟨hy.1, h0⟩, hy.2⟩
  have hKO : K ⊆ O := prod_mono (fun t ht ↦ mem_Ioi.2 (by linarith [ht.1]))
    (prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by norm_num)))
  have hK2 : cyl 0 2 ⊆ K := cyl_zero_eq d 2 ▸ prod_mono Ioc_subset_Icc_self
    (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hK4 : ∀ y ∈ K, y ∈ cyl 0 4 := fun y hy ↦ hO4 y (hKO hy) hy.1.2
  have hδ : 0 < η / (C + 1) := by positivity
  obtain ⟨v, hv, hvw⟩ := hw.exists_contDiff_approx (A := A) hU
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    (isOpen_Ioi.prod (isOpen_ball.prod isOpen_ball)) (fun y hy ↦ hsub (hK4 y hy)) hKO hδ (T := 0)
    (fun y hy ↦ hy.1.2) fun y _ hy h0 ↦ hε y (hO4 y hy h0)
  have h12 : cyl (0 : Phase d) 1 ⊆ K := ((kinetic d).cyl_mono 0 one_le_two).trans hK2
  obtain ⟨c, l, B, hB, hp⟩ := happ A hlow hup v (Y + η / (C + 1)) ε hv (fun y hy ↦ by
    linarith [hY y (hK4 y (h12 hy)), (hvw y (h12 hy)).1, abs_sub_abs_le_abs_sub (v y) (w y)])
      fun y hy ↦ (hvw y (hK2 hy)).2
  refine ⟨c, l, B, hB, fun θ hθ hθ1 y hy ↦ ?_⟩
  have h4 := (hvw y (h12 ((kinetic d).cyl_mono _ (by linarith) hy))).1
  rw [abs_sub_comm] at h4
  refine (abs_sub_le _ (v y) _).trans ((add_le_add h4 (hp θ hθ hθ1 y hy)).trans ?_)
  have h5 : θ ^ 3 * (η / (C + 1)) ≤ η / (C + 1) :=
    mul_le_of_le_one_left hδ.le (pow_le_one₀ hθ.le (by linarith))
  have h6 : (C + 1) * (η / (C + 1)) = η := by field_simp
  linarith [mul_le_mul_of_nonneg_left h5 hC.le]

end EllipticRegularity.Kinetic
