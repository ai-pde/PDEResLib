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

/-- **A uniformly elliptic operator takes every value along the multiples of the identity.** The
multiple is at most the difference of the values, divided by `λ`. -/
theorem IsUniformlyElliptic.exists_add_smul_one_eq (hF : IsUniformlyElliptic lam Lam F)
    (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (a : ℝ) : ∃ t : ℝ, F (M + t • 1) = a ∧ |t| ≤ |a - F M| / lam := by
  have hsymm : ∀ t : ℝ, (M + t • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := fun t ↦
    hM.add (Matrix.isSymm_one.smul t)
  have hadd : ∀ s t : ℝ, M + t • (1 : Matrix (Fin d) (Fin d) ℝ) = M + s • 1 + (t - s) • 1 :=
    fun s t ↦ by rw [add_assoc, ← add_smul, add_sub_cancel]
  have hup : ∀ s t, s ≤ t → F (M + t • 1) ≤ F (M + s • 1) + Lam * d * (t - s) := fun s t h ↦ by
    rw [hadd s t]
    exact hF.add_smul_one_le hlL (hsymm s) (sub_nonneg.2 h)
  have hlow : ∀ s t, s ≤ t → F (M + s • 1) + lam * (t - s) ≤ F (M + t • 1) := fun s t h ↦ by
    rw [hadd s t]
    exact hF.le_add_smul_one hd hl.le hlL (hsymm s) (sub_nonneg.2 h)
  have hLd : 0 ≤ Lam * d := mul_nonneg (hl.le.trans hlL) (Nat.cast_nonneg d)
  have hcont : Continuous fun t : ℝ ↦ F (M + t • 1) := by
    refine (LipschitzWith.of_dist_le_mul (K := (Lam * d).toNNReal) fun s t ↦ ?_).continuous
    rw [Real.coe_toNNReal _ hLd, Real.dist_eq, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h), abs_le]
      have h1 := hlow s t h
      have h2 := mul_nonneg hl.le (sub_nonneg.2 h)
      have h3 := mul_nonneg hLd (sub_nonneg.2 h)
      constructor <;> linarith [hup s t h]
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
      have h1 := hlow t s h
      have h2 := mul_nonneg hl.le (sub_nonneg.2 h)
      have h3 := mul_nonneg hLd (sub_nonneg.2 h)
      constructor <;> linarith [hup t s h]
  set T := |a - F M| / lam with hT
  have hT0 : 0 ≤ T := by positivity
  have hlT : lam * T = |a - F M| := by rw [hT]; field_simp
  have h0 : F (M + (0 : ℝ) • 1) = F M := by rw [zero_smul, add_zero]
  have h1 := hlow (-T) 0 (by linarith)
  have h2 := hlow 0 T hT0
  rw [h0] at h1 h2
  rw [zero_sub, neg_neg] at h1
  rw [sub_zero] at h2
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
  refine ⟨fderiv ℝ u 0, fderiv ℝ (fderiv ℝ u) 0, hat.isSymmSndFDerivAt (by simp), ?_, ?_, ?_,
    fun x hx ↦ ?_⟩
  · have h01 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_ball_self one_pos
    have h1 := hu.sub.2 0 h01 u hat rfl (Eventually.of_forall fun _ ↦ le_rfl)
    have h2 := hu.super.2 0 h01 u hat rfl (Eventually.of_forall fun _ ↦ le_rfl)
    rw [hessian_eq_symmMatrix hat] at h1 h2
    dsimp only at h1 h2
    linarith
  · linarith [hfb.norm_le 0 h0]
  · linarith [hb.norm_le 0 h0]
  · have h1 := norm_sub_taylor_two_le (z := 0) (r := ‖x‖) (ω := C * ‖x‖ ^ α) isOpen_ball hC2
      (closedBall_subset_ball hx) (fun y hy ↦ by
        rw [mem_closedBall] at hy
        refine (hb.norm_sub_le y (mem_ball.2 (hy.trans_lt hx)) 0 h0).trans ?_
        rw [mul_one]
        gcongr) (y := x) (by simp)
    rw [Real.norm_eq_abs] at h1
    simp only [quadPoly]
    rw [sub_zero] at h1 ⊢
    have h3 : ‖x‖ ^ (2 + α) = ‖x‖ ^ α * ‖x‖ ^ 2 := by
      rw [add_comm, Real.rpow_add_of_nonneg (norm_nonneg _) hα.le zero_le_two, Real.rpow_two]
    rw [smul_eq_mul] at h1
    rw [h3]
    have h4 : 0 ≤ C' * (‖x‖ ^ α * ‖x‖ ^ 2) := by positivity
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
  obtain ⟨J, hJ⟩ : ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hJ1 : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
    rw [hJ, one_mul]
    exact norm_inner_le_norm a b
  -- the radius
  obtain ⟨θ, hθ, hθ2, hθK⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ K * θ ^ (2 + α₀) ≤ θ ^ (2 + α) / 3 := by
    have h1 : Tendsto (fun θ : ℝ ↦ K * θ ^ (α₀ - α)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun θ : ℝ ↦ K * θ ^ (α₀ - α) :=
        continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.2 hαα.le))
      exact tendsto_nhdsWithin_of_tendsto_nhds
        (h2.tendsto' _ _ (by simp [Real.zero_rpow (sub_pos.2 hαα).ne']))
    obtain ⟨θ, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
      ((Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    refine ⟨θ, h3, h4, ?_⟩
    have h5 : θ ^ (2 + α₀) = θ ^ (α₀ - α) * θ ^ (2 + α) := by
      rw [← Real.rpow_add h3]
      ring_nf
    have h6 : 0 < θ ^ (2 + α) := Real.rpow_pos_of_pos h3 _
    rw [h5, ← mul_assoc]
    nlinarith
  by_contra hcon
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    mem_ball_self one_pos
  have hbad : ∀ k : ℕ, ∃ (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsConcaveOperator lam Lam G (ball 0 1) ∧ G 0 0 = 0 ∧
      IsOperatorSolution G (ball 0 1) u ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ Q,
        |G (symmMatrix Q) x - G (symmMatrix Q) 0| ≤ 1 / ((k : ℝ) + 1) * (1 + ‖Q‖)) ∧
      ¬∃ c l B, (∀ v w, B v w = B w v) ∧ G (symmMatrix B) 0 = 0 ∧ |c| ≤ K + 1 ∧ ‖l‖ ≤ K + 1 ∧
        ‖B‖ ≤ K + 1 ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ θ →
          |u x - quadPoly 0 c l B x| ≤ θ ^ (2 + α) := fun k ↦ by
    by_contra h
    push Not at h
    exact hcon ⟨θ, 1 / ((k : ℝ) + 1), hθ, hθ2, by positivity,
      fun G u h1 h2 h3 h4 h5 ↦ h G u h1 h2 h3 h4 h5⟩
  choose Gs us hGs hG0 hus hu1 hosc hno using hbad
  -- the limits
  obtain ⟨n, hn, F, hF, hF00, hFc, hFlim⟩ := exists_subseq_tendsto_operator hl.le hlL
    (fun k ↦ (hGs k).elliptic 0 h0) hG0 (fun k ↦ (hGs k).concave 0 h0)
  obtain ⟨m, hm, u, hulim⟩ := exists_subseq_tendsto_solution hd hl hlL
    (fun k ↦ (hGs (n k)).elliptic) (fun k ↦ hus (n k))
    (fun k ↦ (hGs (n k)).continuousOn 0 Matrix.isSymm_zero) (fun k x hx ↦ by
      have h1 := hosc (n k) x hx 0
      rw [symmMatrix_zero, hG0, sub_zero, ContinuousLinearMap.opNorm_zero, add_zero, mul_one] at h1
      refine h1.trans ?_
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg (n k) : (0 : ℝ) ≤ n k)]) (fun k ↦ hu1 (n k))
  have hnm : StrictMono (n ∘ m) := hn.comp hm
  have hFlim' : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      Tendsto (fun k ↦ Gs (n (m k)) M 0) atTop (𝓝 (F M)) := fun M hM ↦
    (hFlim M hM).comp hm.tendsto_atTop
  have hGlim : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → TendstoLocallyUniformlyOn
      (fun k ↦ Gs (n (m k)) M) (fun _ ↦ F M) atTop (ball 0 1) := fun M hM ↦ by
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun k ↦ 1 / (((n ∘ m) k : ℕ) + 1 : ℝ) * (1 + ‖Q‖)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hnm.tendsto_atTop).mul_const
        (1 + ‖Q‖)
    filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε)),
      (hFlim' _ hM).eventually (ball_mem_nhds _ (half_pos hε))] with k hk1 hk2 x hx
    rw [Real.dist_eq] at hk2
    rw [dist_comm, Real.dist_eq]
    refine (abs_sub_le _ (Gs (n (m k)) (symmMatrix Q) 0) _).trans_lt ?_
    linarith [(hosc (n (m k)) x hx Q).trans_lt hk1]
  have hu : IsViscositySolution F (fun _ ↦ 0) (ball 0 1) u := by
    refine isViscositySolution_iff_isOperatorSolution.2 ?_
    simp only [sub_zero]
    exact IsOperatorSolution.of_tendsto hlL isOpen_ball (fun k ↦ (hGs (n (m k))).elliptic) hGlim
      (fun _ _ ↦ continuousOn_const) (fun k ↦ hus (n (m k))) hulim
  have hub : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ 1 := fun x hx ↦
    le_of_tendsto' (hulim.tendsto_at hx).abs fun k ↦ hu1 (n (m k)) x hx
  obtain ⟨l, B, hB, hFB, hl1, hB1, hrem⟩ := hT F u hF hFc hF00 hu hub
  -- the comparison with the limit
  set η := θ ^ (2 + α) / 3 with hη
  have hη0 : 0 < η := by positivity
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin d)) θ ⊆ ball 0 1 :=
    closedBall_subset_ball (by linarith)
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hulim _ hsub
      (isCompact_closedBall 0 θ)) η hη0
  have hsmall := (hFB ▸ hFlim' _ (isSymm_symmMatrix B)).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < lam * min 1 η))
  obtain ⟨k, hk1, hk2⟩ := (hunif.and hsmall).exists
  set k' := n (m k)
  obtain ⟨t, ht, htb⟩ := ((hGs k').elliptic 0 h0).exists_add_smul_one_eq hd hl hlL
    (isSymm_symmMatrix B) 0
  have ht1 : |t| ≤ min 1 η := by
    refine htb.trans ?_
    rw [div_le_iff₀' hl, abs_sub_comm]
    rw [Real.dist_eq] at hk2
    exact hk2.le
  refine hno k' ⟨u 0, l, B + t • J, fun v w ↦ ?_, ?_, ?_, by linarith, ?_, fun x hx ↦ ?_⟩
  · simp only [_root_.add_apply, _root_.smul_apply, hJ, hB v w, real_inner_comm v w]
  · rw [symmMatrix_add_smul hJ, ht]
  · linarith [hub 0 (mem_ball_self one_pos)]
  · have h1 : ‖t • J‖ ≤ 1 := by
      refine (J.opNorm_smul_le t).trans ?_
      rw [Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg t) hJ1).trans (ht1.trans (min_le_left _ _))
    exact (B.opNorm_add_le (t • J)).trans (add_le_add hB1 h1)
  · have h1 := hk1 x (by simpa using hx)
    have h2 := hrem x (by linarith)
    have h3 : K * ‖x‖ ^ (2 + α₀) ≤ K * θ ^ (2 + α₀) := by gcongr
    have h4 : quadPoly 0 (u 0) l (B + t • J) x =
        quadPoly 0 (u 0) l B x + t * ‖x‖ ^ 2 / 2 := by
      simp only [quadPoly, sub_zero, _root_.add_apply, _root_.smul_apply, hJ, smul_eq_mul,
        real_inner_self_eq_norm_sq]
      ring
    have h5 : |t * ‖x‖ ^ 2 / 2| ≤ η := by
      have h6 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖x‖)]
      have h7 := ht1.trans (min_le_right _ _)
      have h8 : |t| * ‖x‖ ^ 2 ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) h6
      linarith
    rw [Real.dist_eq] at h1
    rw [h4]
    rw [abs_le] at h2 h5 ⊢
    rw [abs_lt] at h1
    constructor <;> linarith

end EllipticRegularity
