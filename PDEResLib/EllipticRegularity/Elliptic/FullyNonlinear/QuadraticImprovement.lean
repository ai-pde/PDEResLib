import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.EvansKrylov
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.Toolkit.Calculus.Differentiation.DerivativeInterpolation

/-!
# Approximation of solutions by quadratic polynomials at one scale

Let `G(·, x)` be uniformly elliptic and concave with `G(0, 0) = 0`, and let `u` be a viscosity
solution of `G(D²u, x) = 0` in the unit ball with `|u| ≤ 1`. If the oscillation of `G` in `x` is
small, then there is a quadratic polynomial `P` with `G(D²P, 0) = 0` and `|u − P| ≤ θ^{2+α}` in a
ball of a fixed radius `θ`. The proof is by compactness: limits of solutions satisfy an equation
`F(D²u) = 0`, for which the interior `C^{2,α}` estimate holds.

## Main results

* `IsUniformlyElliptic.exists_add_smul_one_eq`: the operator takes every value along the multiples
  of the identity.
* `IsViscositySolution.sub_quadPoly`: subtraction of a quadratic polynomial from a solution.
* `exists_quadratic_improvement`: the approximation at one scale.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 8.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Adding a multiple `t ≥ 0` of the identity increases `F` by at least `λ t`. -/
theorem IsUniformlyElliptic.le_add_smul_one (hF : IsUniformlyElliptic lam Lam F) (hd : 0 < d)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) {t : ℝ}
    (ht : 0 ≤ t) : F M + lam * t ≤ F (M + t • 1) := by
  have h1 : (t • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := Matrix.isSymm_one.smul t
  have h2 := hF.pucciMinus_le_sub (hM.add h1) hM
  rw [add_sub_cancel_left] at h2
  have h3 := (pucciPlus_le_of_posSemidef (M := t • (1 : Matrix (Fin d) (Fin d) ℝ)) (lam := lam) hlL
    (Matrix.PosSemidef.one.smul ht)).2
  have h4 : (t • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = t * d := by simp
  rw [h4] at h3
  have h5 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h6 : lam * t ≤ lam * (t * d) := by
    gcongr
    exact le_mul_of_one_le_right ht h5
  linarith

/-- Lines in a normed space are continuous. In the space of bilinear forms the continuity is not
found directly by instance search. -/
private theorem continuous_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v w : V) :
    Continuous fun t : ℝ ↦ v + t • w := by
  fun_prop

/-- **A uniformly elliptic operator takes every value along the multiples of the identity.** The
multiple is at most the difference of the values, divided by `λ`. -/
theorem IsUniformlyElliptic.exists_add_smul_one_eq (hF : IsUniformlyElliptic lam Lam F)
    (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (a : ℝ) : ∃ t : ℝ, F (M + t • 1) = a ∧ |t| ≤ |a - F M| / lam := by
  have hsymm : ∀ t : ℝ, (M + t • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := fun t ↦
    hM.add (Matrix.isSymm_one.smul t)
  have hcont : Continuous fun t : ℝ ↦ F (M + t • 1) := by
    obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    simp only [← symmMatrix_add_smul hJ]
    exact (hF.continuous_comp_symmMatrix hl.le hlL).comp
      (continuous_add_smul Q J)
  set T := |a - F M| / lam with hT
  have hT0 : 0 ≤ T := by positivity
  have hlT : lam * T = |a - F M| := by rw [hT]; field_simp
  have h1 := hF.le_add_smul_one hd hl.le hlL (hsymm (-T)) hT0
  have h2 := hF.le_add_smul_one hd hl.le hlL hM hT0
  rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at h1
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc (by linarith : -T ≤ T) hcont.continuousOn
    (show a ∈ _ from ⟨by linarith [neg_abs_le (a - F M)], by linarith [le_abs_self (a - F M)]⟩)
  exact ⟨t, hta, abs_le.2 ht⟩

/-! ### Subtraction of a quadratic polynomial -/

/-- **Subtraction of a quadratic polynomial** from a viscosity solution of `F(D²u) = f` gives a
solution for the shifted operator. -/
theorem IsViscositySolution.sub_quadPoly (hu : IsViscositySolution F f Ω u) (z : E) (c : ℝ)
    (l : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    IsViscositySolution (fun M ↦ F (M + symmMatrix B)) f Ω fun x ↦ u x - quadPoly z c l B x :=
  isViscositySolution_iff_isOperatorSolution.2
    ((isViscositySolution_iff_isOperatorSolution.1 hu).sub_quadPoly z c l B)

/-! ### The approximation at one scale -/

/-- **The Taylor polynomial of degree two of a function with Hölder continuous second derivatives**
has an error of the order `2 + α`. -/
theorem abs_sub_taylor_two_le_of_holderBound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X → ℝ} {x z : X} {α K R : ℝ} (hα : 0 ≤ α) (hv : ContDiffOn ℝ 2 v (ball z R))
    (hH : HolderBound α K (fderiv ℝ (fderiv ℝ v)) (ball z R)) (hx : x ∈ ball z R) :
    |v x - quadPoly z (v z) (fderiv ℝ v z) (fderiv ℝ (fderiv ℝ v) z) x| ≤
      K * ‖x - z‖ ^ (2 + α) := by
  have hK := hH.nonneg
  have h1 := norm_sub_taylor_two_le (r := ‖x - z‖) (ω := K * ‖x - z‖ ^ α) isOpen_ball hv
    (closedBall_subset_ball (mem_ball_iff_norm.1 hx)) (fun y hy ↦ by
      refine (hH.norm_sub_le y ((mem_closedBall.1 hy).trans_lt (mem_ball_iff_norm.1 hx)) z
        (mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hx)))).trans ?_
      gcongr
      exact mem_closedBall.1 hy) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [add_comm 2 α, Real.rpow_add_of_nonneg (norm_nonneg _) hα zero_le_two, Real.rpow_two,
    ← mul_assoc]

/-- The Taylor polynomial at the origin of a solution of an equation with the right-hand side zero
approximates the solution with the order `2 + α`, and its coefficients are bounded. -/
theorem exists_taylor_of_isViscositySolution (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ 0 < K ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → F 0 = 0 →
      IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) →
      ∃ l B, (∀ v w, B v w = B w v) ∧ F (symmMatrix B) = 0 ∧ ‖l‖ ≤ K ∧ ‖B‖ ≤ K ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < 1 / 2 →
          |u x - quadPoly 0 (u 0) l B x| ≤ K * ‖x‖ ^ (2 + α) := by
  obtain ⟨α, C, hα, hα1, hC, hEK⟩ :=
    exists_holderBound_fderiv_fderiv_of_isViscositySolution d hd hl hlL
  obtain ⟨β, C', hβ, hβ1, hC', hfirst⟩ :=
    exists_holderBound_fderiv_of_isViscositySolution d hd hl hlL
  refine ⟨α, C + C', hα, hα1, by positivity, fun F u hF hconc hF0 hu hu1 ↦ ?_⟩
  obtain ⟨hC2, hb⟩ := hEK F u 1 hF hconc one_pos (by simp [hF0]) hu hu1
  have hfb := (hfirst F (fun _ ↦ 0) u 1 0 ⟨hF, hu, hu1, le_rfl, fun x _ y _ ↦ by simp⟩).2
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    mem_ball_self (by norm_num)
  have hat : ContDiffAt ℝ 2 u 0 := hC2.contDiffAt (isOpen_ball.mem_nhds h0)
  refine ⟨fderiv ℝ u 0, fderiv ℝ (fderiv ℝ u) 0, hat.isSymmSndFDerivAt (by simp), ?_,
    by linarith [hfb.norm_le 0 h0], by linarith [hb.norm_le 0 h0], fun x hx ↦ ?_⟩
  · rw [← hessian_eq_symmMatrix hat]
    exact sub_eq_zero.1 ((isViscositySolution_iff_isOperatorSolution.1 hu).eq_zero_of_contDiffAt
      (mem_ball_self one_pos) hat)
  · refine (abs_sub_taylor_two_le_of_holderBound hα.le hC2 hb (mem_ball_zero_iff.2 hx)).trans ?_
    rw [sub_zero]
    gcongr
    linarith

/-- **Approximation by a quadratic polynomial at one scale.** For every exponent `α` below the one
of the equations `F(D²u) = 0`, there are `θ` and `δ` such that solutions of `G(D²u, x) = 0` with
`|u| ≤ 1` are at the distance `θ^{2+α}` in `B_θ` from a quadratic polynomial `P` with
`G(D²P, 0) = 0`, if `G(M, x)` and `G(M, 0)` differ by at most `δ (1 + ‖M‖)`. -/
theorem exists_quadratic_improvement (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ α₀ K : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ 0 < K ∧ ∀ α, 0 < α → α < α₀ →
      ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < δ ∧
        ∀ (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ), IsConcaveOperator lam Lam G (ball 0 1) → G 0 0 = 0 →
        IsOperatorSolution G (ball 0 1) u →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ Q,
          |G (symmMatrix Q) x - G (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖)) →
        ∃ c l B, (∀ v w, B v w = B w v) ∧ G (symmMatrix B) 0 = 0 ∧ |c| ≤ K ∧ ‖l‖ ≤ K ∧ ‖B‖ ≤ K ∧
          ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ θ →
            |u x - quadPoly 0 c l B x| ≤ θ ^ (2 + α) := by
  obtain ⟨α₀, K, hα₀, hα₀1, hK, hT⟩ := exists_taylor_of_isViscositySolution d hd hl hlL
  refine ⟨α₀, K + 1, hα₀, hα₀1, by positivity, fun α hα hαα ↦ ?_⟩
  obtain ⟨J, hJ, hJ1⟩ : ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    (∀ a b, J a b = ⟪a, b⟫) ∧ ‖J‖ ≤ 1 := ⟨innerSL ℝ, fun _ _ ↦ rfl, norm_innerSL_le ℝ⟩
  -- the radius
  obtain ⟨θ, hθ, hθ2, hθK⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧
      K * θ ^ (2 + α₀) ≤ 1 / 3 * θ ^ (2 + α) :=
    exists_mul_rpow_le_mul_rpow (by linarith) K (by norm_num) (by norm_num)
  by_contra! hcon
  choose Gs us hGs hG0 hus hu1 hosc hno using fun k : ℕ ↦
    hcon θ (1 / ((k : ℝ) + 1)) hθ hθ2 (by positivity)
  obtain ⟨n, F, u, hF, hF0, hFc, hu, hub, hFlim, hulim⟩ :=
    exists_limit_isOperatorSolution hd hl hlL hGs hG0 hus hu1 hosc
  obtain ⟨l, B, hB, hFB, hl1, hB1, hrem⟩ := hT F u hF hFc hF0
    (isViscositySolution_iff_isOperatorSolution.2 (by simpa only [sub_zero] using hu)) hub
  -- the comparison with the limit
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_ball_self one_pos
  set η := 1 / 3 * θ ^ (2 + α) with hη
  have hη0 : 0 < η := by positivity
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hulim _
      (closedBall_subset_ball (by linarith)) (isCompact_closedBall 0 θ)) η hη0
  have hsmall := (hFB ▸ hFlim _ (isSymm_symmMatrix B)).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < lam * min 1 η))
  obtain ⟨k, hk1, hk2⟩ := (hunif.and hsmall).exists
  obtain ⟨t, ht, htb⟩ := ((hGs (n k)).elliptic 0 h0).exists_add_smul_one_eq hd hl hlL
    (isSymm_symmMatrix B) 0
  have ht1 : |t| ≤ min 1 η := by
    refine htb.trans ?_
    rw [div_le_iff₀' hl, abs_sub_comm]
    exact (Real.dist_eq _ _ ▸ hk2).le
  have hJt : ‖t • J‖ ≤ |t| := (J.opNorm_smul_le t).trans (mul_le_of_le_one_right (abs_nonneg t) hJ1)
  obtain ⟨x, hx, hxu⟩ := hno (n k) (u 0) l (B + t • J)
    (fun v w ↦ by simp only [_root_.add_apply, _root_.smul_apply, hJ, hB v w, real_inner_comm v w])
    (by rw [symmMatrix_add_smul hJ, ht]) (by linarith [hub 0 h0]) (by linarith)
    ((B.opNorm_add_le (t • J)).trans (add_le_add hB1 (hJt.trans (ht1.trans (min_le_left _ _)))))
  refine hxu.not_ge ?_
  have h1 := hk1 x (by simpa using hx)
  have h2 := hrem x (by linarith)
  have h3 : K * ‖x‖ ^ (2 + α₀) ≤ K * θ ^ (2 + α₀) := by gcongr
  have h4 : quadPoly 0 (u 0) l (B + t • J) x = quadPoly 0 (u 0) l B x + t * ‖x‖ ^ 2 / 2 := by
    simp only [quadPoly, sub_zero, _root_.add_apply, _root_.smul_apply, hJ, smul_eq_mul,
      real_inner_self_eq_norm_sq]
    ring
  have h5 : |t * ‖x‖ ^ 2 / 2| ≤ η := by
    have h6 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖x‖)]
    linarith [ht1.trans (min_le_right _ _), mul_le_of_le_one_right (abs_nonneg t) h6, abs_nonneg t]
  rw [Real.dist_eq, abs_lt] at h1
  rw [h4]
  rw [abs_le] at h2 h5 ⊢
  constructor <;> linarith

end EllipticRegularity
