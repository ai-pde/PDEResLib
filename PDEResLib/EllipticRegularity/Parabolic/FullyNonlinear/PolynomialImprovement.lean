import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.QuadraticImprovement
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.EvansKrylov
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.PointwiseApproximation
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.Stability

/-!
# Approximation of solutions of parabolic equations by polynomials at one scale

Let `G(·, z)` be uniformly elliptic and concave with `G(0, 0) = 0`, and let `u` be a viscosity
solution of `G(D²u, z) − ∂ₜu = 0` in the unit cylinder with `|u| ≤ 1`. If the oscillation of `G` in
`z` is small, then there is a polynomial `P` of parabolic degree two with `G(D²P, 0) = ∂ₜP` and
`|u − P| ≤ θ^{2+α}` in a cylinder of a fixed radius `θ` with the same top center. The proof is by
compactness: limits of solutions satisfy an equation `F(D²u) − ∂ₜu = 0`, for which the interior
estimates of the second derivatives hold.

## Main results

* `abs_sub_parabPoly_le_of_holder`: the expansion of a function with Hölder continuous derivatives.
* `exists_parabPoly_limit`: limits of the expansions at the final time.
* `exists_parabPoly_at_final_time`: the expansion of the solutions of `F(D²u) − ∂ₜu = 0` at the
  final time.
* `exists_parabolic_improvement`: the approximation at one scale.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: II*, Comm. Pure Appl.
  Math. 45 (1992), 141–178.
-/

open Matrix Metric Filter Topology PDEResLib Set

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The space `ℝᵈ`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {lam Lam : ℝ} {u : ℝ × (𝔼 d) → ℝ}

/-- **The expansion of parabolic degree two** at a point `(t, 0)` for the earlier times, if the
derivatives `D²u` and `∂ₜu` are Hölder continuous for the parabolic distance. -/
theorem abs_sub_parabPoly_le_of_holder {α K T R : ℝ} (hα : 0 < α)
    (hs : ∀ z ∈ Ioo T 0 ×ˢ ball (0 : 𝔼 d) R, ContDiffAt ℝ 2 (fun x ↦ u (z.1, x)) z.2)
    (ht : ∀ z ∈ Ioo T 0 ×ˢ ball (0 : 𝔼 d) R, DifferentiableAt ℝ (fun s ↦ u (s, z.2)) z.1)
    (hH : ParabolicHolderBound α K (spaceFDeriv (spaceFDeriv u)) (Ioo T 0 ×ˢ ball (0 : 𝔼 d) R))
    (hτ : ParabolicHolderBound α K (timeDeriv u) (Ioo T 0 ×ˢ ball (0 : 𝔼 d) R)) {t : ℝ}
    (ht0 : t < 0) {y : ℝ × 𝔼 d} (hy : y ∈ Ioo T 0 ×ˢ ball (0 : 𝔼 d) R) (hyt : y.1 ≤ t) :
    |u y - parabPoly (t, 0) (u (t, 0)) (spaceFDeriv u (t, 0))
      (spaceFDeriv (spaceFDeriv u) (t, 0)) (timeDeriv u (t, 0)) y| ≤
        2 * K * parabolicDist y (t, 0) ^ (2 + α) := by
  have hK := hH.nonneg
  set δ := parabolicDist y (t, 0) with hδ
  have hδ0 : 0 ≤ δ := parabolicDist_nonneg _ _
  have hxδ : ‖y.2‖ ≤ δ := by
    rw [← dist_zero_right]
    exact le_max_right _ _
  have htδ : |y.1 - t| ≤ δ ^ 2 := abs_sub_le_sq_parabolicDist y (t, 0)
  have hxR : ‖y.2‖ < R := mem_ball_zero_iff.1 hy.2
  have h0R : (0 : 𝔼 d) ∈ ball (0 : 𝔼 d) R := mem_ball_self ((norm_nonneg _).trans_lt hxR)
  have hpow : δ ^ (2 + α) = δ ^ α * δ ^ 2 := by
    rw [add_comm, Real.rpow_add_of_nonneg hδ0 hα.le zero_le_two, Real.rpow_two]
  have htT : t ∈ Ioo T 0 := ⟨hy.1.1.trans_le hyt, ht0⟩
  -- the expansion in space at the time `t`
  have h1 : |u (t, y.2) - quadPoly 0 (u (t, 0)) (spaceFDeriv u (t, 0))
      (spaceFDeriv (spaceFDeriv u) (t, 0)) y.2| ≤ K * δ ^ (2 + α) := by
    have hC : ContDiffOn ℝ 2 (fun x ↦ u (t, x)) (ball 0 R) := fun x hx ↦
      (hs (t, x) ⟨htT, hx⟩).contDiffWithinAt
    have h2 := norm_sub_taylor_two_le (z := 0) (r := ‖y.2‖) (ω := K * δ ^ α) isOpen_ball hC
      (closedBall_subset_ball hxR) (fun x hx ↦ by
        have h3 := hH.norm_sub_le (t, x) ⟨htT, closedBall_subset_ball hxR hx⟩ (t, 0) ⟨htT, h0R⟩
        refine h3.trans ?_
        change K * parabolicDist (t, x) (t, 0) ^ α ≤ _
        have h4 : parabolicDist (t, x) (t, (0 : 𝔼 d)) = ‖x‖ := by simp [parabolicDist]
        rw [h4]
        rw [mem_closedBall_zero_iff] at hx
        gcongr
        exact hx.trans hxδ) (y := y.2) (by simp)
    rw [Real.norm_eq_abs, smul_eq_mul] at h2
    refine h2.trans ?_
    rw [hpow, mul_assoc]
    gcongr
  -- the expansion in time
  have h2 : |u y - u (t, y.2) - timeDeriv u (t, 0) * (y.1 - t)| ≤ K * δ ^ (2 + α) := by
    have h3 : ∀ s ∈ Icc y.1 t, HasDerivWithinAt (fun s ↦ u (s, y.2) - timeDeriv u (t, 0) * s)
        (timeDeriv u (s, y.2) - timeDeriv u (t, 0)) (Icc y.1 t) s := fun s hs' ↦ by
      have h4 := (ht (s, y.2) ⟨⟨hy.1.1.trans_le hs'.1, hs'.2.trans_lt ht0⟩, hy.2⟩).hasDerivAt
      have h5 := h4.sub ((hasDerivAt_id s).const_mul (timeDeriv u (t, 0)))
      rw [mul_one] at h5
      exact h5.hasDerivWithinAt
    have h4 := (convex_Icc y.1 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K * δ ^ α) h3
      (fun s hs' ↦ by
        have h5 := hτ.norm_sub_le (s, y.2) ⟨⟨hy.1.1.trans_le hs'.1, hs'.2.trans_lt ht0⟩, hy.2⟩
          (t, 0) ⟨htT, h0R⟩
        refine h5.trans ?_
        change K * parabolicDist (s, y.2) (t, 0) ^ α ≤ _
        have h6 : parabolicDist (s, y.2) (t, 0) ≤ δ := by
          refine max_le_max (Real.sqrt_le_sqrt ?_) le_rfl
          rw [abs_of_nonpos (by linarith [hs'.2]), abs_of_nonpos (by linarith)]
          linarith [hs'.1]
        have h7 := parabolicDist_nonneg (s, y.2) (t, 0)
        gcongr) (right_mem_Icc.2 hyt) (left_mem_Icc.2 hyt)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h4
    have h5 : u y - u (t, y.2) - timeDeriv u (t, 0) * (y.1 - t) =
        u (y.1, y.2) - timeDeriv u (t, 0) * y.1 - (u (t, y.2) - timeDeriv u (t, 0) * t) := by ring
    rw [h5]
    refine h4.trans ?_
    rw [hpow, ← mul_assoc]
    gcongr
  have h3 : u y - parabPoly (t, 0) (u (t, 0)) (spaceFDeriv u (t, 0))
      (spaceFDeriv (spaceFDeriv u) (t, 0)) (timeDeriv u (t, 0)) y =
      (u y - u (t, y.2) - timeDeriv u (t, 0) * (y.1 - t)) +
        (u (t, y.2) - quadPoly 0 (u (t, 0)) (spaceFDeriv u (t, 0))
          (spaceFDeriv (spaceFDeriv u) (t, 0)) y.2) := by
    simp only [parabPoly]
    ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The parabolic distances of convergent sequences converge. -/
theorem tendsto_parabolicDist {f g : ℕ → ℝ × 𝔼 d} {y z : ℝ × 𝔼 d} (hf : Tendsto f atTop (𝓝 y))
    (hg : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun k ↦ parabolicDist (f k) (g k)) atTop (𝓝 (parabolicDist y z)) :=
  ((hf.fst_nhds.sub hg.fst_nhds).abs.sqrt).max (hf.snd_nhds.dist hg.snd_nhds)

/-- **Limits of expansions**: the errors of the expansions at the points `(t_k, 0)`, `t_k → 0`, for
the earlier times are preserved in the limit. -/
theorem abs_sub_parabPoly_le_of_tendsto {α K' : ℝ} (hα : 0 < α) (hu : ContinuousOn u (cylinder 0 1))
    {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Ioo (-(1 / 2) : ℝ) 0) (htn : Tendsto t atTop (𝓝 0))
    {l : ℕ → (𝔼 d) →L[ℝ] ℝ} {l₀ : (𝔼 d) →L[ℝ] ℝ} (hl : Tendsto l atTop (𝓝 l₀))
    {B : ℕ → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {B₀ : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    (hB : ∀ v w, Tendsto (fun k ↦ B k v w) atTop (𝓝 (B₀ v w))) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀))
    (hexp : ∀ k, ∀ y ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4), y.1 ≤ t k →
      |u y - parabPoly (t k, 0) (u (t k, 0)) (l k) (B k) (a k) y| ≤
        K' * parabolicDist y (t k, 0) ^ (2 + α))
    {y : ℝ × 𝔼 d} (hy : y ∈ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4)) :
    |u y - parabPoly 0 (u 0) l₀ B₀ a₀ y| ≤ K' * parabolicDist y 0 ^ (2 + α) := by
  have hcyl : ∀ y : ℝ × 𝔼 d, y ∈ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4) →
      y ∈ cylinder (0 : ℝ × 𝔼 d) 1 := fun y hy ↦ by
    refine ⟨⟨?_, hy.1.2⟩, ball_subset_ball (by norm_num) hy.2⟩
    have := hy.1.1
    simp only [Prod.fst_zero, one_pow]
    linarith
  let q : ℕ → ℝ × 𝔼 d := fun k ↦ (min y.1 (t k), y.2)
  have hqlim : Tendsto q atTop (𝓝 y) := by
    have h1 : Tendsto (fun k ↦ min y.1 (t k)) atTop (𝓝 (min y.1 0)) :=
      tendsto_const_nhds.min htn
    rw [min_eq_left hy.1.2] at h1
    exact h1.prodMk_nhds tendsto_const_nhds
  have hqD : ∀ k, q k ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4) := fun k ↦
    ⟨⟨lt_min hy.1.1 (ht k).1, (min_le_right _ _).trans_lt (ht k).2⟩, hy.2⟩
  have hzlim : Tendsto (fun k ↦ (t k, (0 : 𝔼 d))) atTop (𝓝 0) :=
    htn.prodMk_nhds tendsto_const_nhds
  have hin : ∀ z ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4),
      z ∈ cylinder (0 : ℝ × 𝔼 d) 1 := fun z hz ↦ hcyl z ⟨Ioo_subset_Ioc_self hz.1, hz.2⟩
  have h1 : Tendsto (fun k ↦ u (q k)) atTop (𝓝 (u y)) :=
    (hu y (hcyl y hy)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hqlim, Eventually.of_forall fun k ↦ hin _ (hqD k)⟩)
  have h2 : Tendsto (fun k ↦ u (t k, 0)) atTop (𝓝 (u 0)) :=
    (hu 0 (hcyl 0 ⟨⟨by norm_num, le_rfl⟩, mem_ball_self (by norm_num)⟩)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hzlim, Eventually.of_forall fun k ↦
        hin _ ⟨ht k, mem_ball_self (by norm_num)⟩⟩)
  have hly : Tendsto (fun k ↦ l k y.2) atTop (𝓝 (l₀ y.2)) :=
    ((ContinuousLinearMap.apply ℝ ℝ y.2).continuous.tendsto _).comp hl
  have h3 : Tendsto (fun k ↦ parabPoly (t k, 0) (u (t k, 0)) (l k) (B k)
      (a k) (q k)) atTop (𝓝 (parabPoly 0 (u 0) l₀ B₀ a₀ y)) := by
    have h4 := (((h2.add hly).add ((hB y.2 y.2).const_mul (1 / 2))).add
      (ha.mul (((continuous_fst.tendsto _).comp hqlim).sub htn)))
    refine (h4.congr fun k ↦ ?_).trans_eq ?_
    · simp only [parabPoly, quadPoly, sub_zero, q, Function.comp_apply]
    · simp only [parabPoly, quadPoly, sub_zero, Prod.fst_zero, Prod.snd_zero]
  have h4 : Tendsto (fun k ↦ K' * parabolicDist (q k) (t k, 0) ^ (2 + α)) atTop
      (𝓝 (K' * parabolicDist y 0 ^ (2 + α))) := by
    exact ((tendsto_parabolicDist hqlim hzlim).rpow_const (Or.inr (by linarith))).const_mul K'
  exact le_of_tendsto_of_tendsto' (h1.sub h3).abs h4 fun k ↦
    hexp k (q k) (hqD k) (min_le_right _ _)

/-- **Limits of expansions at the final time.** If `u` has expansions of parabolic degree two at the
points `(t, 0)`, `t < 0`, with bounded coefficients and uniform errors, then it has an expansion at
the origin, and relations between the coefficients of the second order are preserved. -/
theorem exists_parabPoly_limit {α K K' : ℝ} (hα : 0 < α) {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hF : Continuous fun Q : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ ↦ F (symmMatrix Q))
    (hu : ContinuousOn u (cylinder 0 1)) {l : ℝ → (𝔼 d) →L[ℝ] ℝ}
    {B : ℝ → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {a : ℝ → ℝ}
    (hbd : ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0, ‖l t‖ ≤ K ∧ ‖B t‖ ≤ K ∧ |a t| ≤ K)
    (hB : ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0, ∀ v w, B t v w = B t w v)
    (hFB : ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0, F (symmMatrix (B t)) = a t)
    (hexp : ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0, ∀ y ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4),
      y.1 ≤ t → |u y - parabPoly (t, 0) (u (t, 0)) (l t) (B t) (a t) y| ≤
        K' * parabolicDist y (t, 0) ^ (2 + α)) :
    ∃ l' B' a', (∀ v w, B' v w = B' w v) ∧ F (symmMatrix B') = a' ∧ ‖l'‖ ≤ K ∧ ‖B'‖ ≤ K ∧
      |a'| ≤ K ∧ ∀ y ∈ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4),
        |u y - parabPoly 0 (u 0) l' B' a' y| ≤ K' * parabolicDist y 0 ^ (2 + α) := by
  -- the polynomials at the points `(tₙ, 0)`
  let t : ℕ → ℝ := fun n ↦ -(1 / 4 * (1 / ((n : ℝ) + 1)))
  have ht0 : ∀ n, t n < 0 := fun n ↦ neg_neg_iff_pos.2 (by positivity)
  have ht1 : ∀ n, -(1 / 2) < t n := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [t]
    linarith
  have htlim : Tendsto t atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)).neg
    rwa [mul_zero, neg_zero] at h1
  have htI : ∀ n, t n ∈ Ioo (-(1 / 2) : ℝ) 0 := fun n ↦ ⟨ht1 n, ht0 n⟩
  let X := ((𝔼 d) →L[ℝ] ℝ) × ((𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) × ℝ
  let p : ℕ → X := fun n ↦ (l (t n), B (t n), a (t n))
  have : ProperSpace ((𝔼 d) →L[ℝ] ℝ) := FiniteDimensional.proper_real ((𝔼 d) →L[ℝ] ℝ)
  have : ProperSpace ((𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) :=
    FiniteDimensional.proper_real ((𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ)
  have hpb : ∀ n, p n ∈ closedBall (0 : X) K := fun n ↦ by
    obtain ⟨h1, h2, h3⟩ := hbd (t n) (htI n)
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · exact (dist_zero_right _).trans_le h1
    · exact (dist_zero_right (B (t n))).trans_le h2
    · exact (dist_zero_right _).trans_le h3
  obtain ⟨⟨l', B', a'⟩, hpK, n, hn, hlim⟩ := (isCompact_closedBall (0 : X) K).tendsto_subseq hpb
  have hl' : Tendsto (fun k ↦ l (t (n k))) atTop (𝓝 l') :=
    (continuous_fst.tendsto _).comp hlim
  have hB' : Tendsto (fun k ↦ B (t (n k))) atTop (𝓝 B') :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have ha' : Tendsto (fun k ↦ a (t (n k))) atTop (𝓝 a') :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have htn : Tendsto (fun k ↦ t (n k)) atTop (𝓝 0) := htlim.comp hn.tendsto_atTop
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hpK
  have hBapp : ∀ v w, Tendsto (fun k ↦ B (t (n k)) v w) atTop (𝓝 (B' v w)) := fun v w ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ ((𝔼 d) →L[ℝ] ℝ) v).continuous.tendsto _).comp hB')
  refine ⟨l', B', a', fun v w ↦ ?_, ?_, ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · exact tendsto_nhds_unique (hBapp v w) ((hBapp w v).congr fun k ↦ hB _ (htI (n k)) w v)
  · exact tendsto_nhds_unique ((hF.tendsto _).comp hB')
      (ha'.congr fun k ↦ (hFB _ (htI (n k))).symm)
  · exact (dist_zero_right l').symm.trans_le ((le_max_left _ _).trans hpK)
  · exact (dist_zero_right B').symm.trans_le
      (((le_max_left _ _).trans (le_max_right _ _)).trans hpK)
  · exact (dist_zero_right a').symm.trans_le
      (((le_max_right _ _).trans (le_max_right _ _)).trans hpK)
  · exact abs_sub_parabPoly_le_of_tendsto hα hu (fun k ↦ htI (n k)) htn hl' hBapp ha'
      (fun k ↦ hexp _ (htI (n k))) hy

/-- **The expansion at the final time.** The solutions of `F(D²u) − ∂ₜu = 0` in the unit cylinder
are approximated at the origin, which is a point at the final time, by a polynomial of parabolic
degree two with an error of the order `2 + α`. -/
theorem exists_parabPoly_at_final_time (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ 0 < K ∧ ∀ (F : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (u : ℝ × (𝔼 d) → ℝ), IsUniformlyElliptic lam Lam F →
      ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F → F 0 = 0 →
      IsParabolicOperatorSolution (fun M _ ↦ F M) (cylinder 0 1) u →
      (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ 1) →
      ∃ l B a, (∀ v w, B v w = B w v) ∧ F (symmMatrix B) = a ∧ ‖l‖ ≤ K ∧ ‖B‖ ≤ K ∧ |a| ≤ K ∧
        ∀ y ∈ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4),
          |u y - parabPoly 0 (u 0) l B a y| ≤ K * parabolicDist y 0 ^ (2 + α) := by
  obtain ⟨α₁, C₁, hα₁, hα₁1, hC₁, hsecond⟩ := exists_holderBound_spaceHessian (d := d) hd hl hlL
  obtain ⟨α₂, C₂, hα₂, hC₂, htime⟩ := exists_holderBound_timeDeriv (d := d) hd hl hlL
  obtain ⟨α₃, C₃, hα₃, hC₃, hfirst⟩ := exists_holderBound_spaceFDeriv (d := d) hd hl hlL
  have hα : 0 < min α₁ α₂ := lt_min hα₁ hα₂
  refine ⟨min α₁ α₂, 2 * (C₁ + C₂ + C₃), hα, (min_le_left _ _).trans_lt hα₁1, by positivity,
    fun F u hF hconc hF0 hu hu1 ↦ ?_⟩
  set α := min α₁ α₂
  have hdata : IsParabolicLipschitzData lam Lam F (fun _ ↦ 0) u 1 0 := by
    refine ⟨hF, isParabolicViscositySolution_iff_isParabolicOperatorSolution.2 ?_, hu1, le_rfl,
      fun z _ w _ ↦ by simp⟩
    simpa only [sub_zero] using hu
  obtain ⟨hreg, hH⟩ := hsecond F _ u 1 0 hdata hconc one_pos (by simp [hF0]) (by simp)
  obtain ⟨-, hτ⟩ := htime α hα (min_le_right _ _) F _ u 1 0 hdata
  obtain ⟨-, hD⟩ := hfirst α₃ hα₃ le_rfl F _ u 1 0 hdata
  rw [add_zero, mul_one] at hH hτ hD
  set D : Set (ℝ × 𝔼 d) := Ioo (-(1 / 2)) 0 ×ˢ ball 0 (1 / 4) with hDdef
  have hDsub : D ⊆ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 2) :=
    prod_mono subset_rfl (ball_subset_ball (by norm_num))
  have hdiam : ∀ x ∈ D, ∀ y ∈ D, parabolicDist x y ≤ 1 := fun x hx y hy ↦ by
    refine max_le ?_ ?_
    · rw [Real.sqrt_le_left zero_le_one, one_pow, abs_le]
      constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
    · have h1 := mem_ball.1 hx.2
      have h2 := mem_ball.1 hy.2
      linarith [dist_triangle_right x.2 y.2 0]
  have hH' : ParabolicHolderBound α (C₁ + C₂ + C₃) (spaceFDeriv (spaceFDeriv u)) D :=
    (HolderBound.of_exponent_le hH hα.le (min_le_left _ _) hdiam).mono subset_rfl (by linarith)
  have hτ' : ParabolicHolderBound α (C₁ + C₂ + C₃) (timeDeriv u) D :=
    hτ.mono hDsub (by linarith)
  have hexp := fun t (ht : t < 0) y hy hyt ↦ abs_sub_parabPoly_le_of_holder (y := y) hα
    (fun z hz ↦ (hreg z hz).1) (fun z hz ↦ (hreg z hz).2.1) hH' hτ' ht hy hyt
  set K := C₁ + C₂ + C₃ with hK
  have hle : K ≤ 2 * K := by linarith [hH'.nonneg]
  have hzD : ∀ t ∈ Ioo (-(1 / 2) : ℝ) 0, (t, (0 : 𝔼 d)) ∈ D := fun t ht ↦
    ⟨ht, mem_ball_self (by norm_num)⟩
  have hFc : Continuous fun Q : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ ↦ F (symmMatrix Q) :=
    continuous_iff_continuousAt.2 fun Q ↦ by
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      have h1 : Continuous fun Q' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ ↦ Lam * d * dist Q' Q := by fun_prop
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun Q' ↦ ?_) (h1.tendsto' Q 0 (by simp))
      exact (hF.abs_sub_le hl.le hlL Q' Q).trans_eq
        (congrArg (Lam * d * ·) (dist_eq_norm Q' Q).symm)
  exact exists_parabPoly_limit (l := fun t ↦ spaceFDeriv u (t, 0))
    (B := fun t ↦ spaceFDeriv (spaceFDeriv u) (t, 0)) (a := fun t ↦ timeDeriv u (t, 0)) hα hFc
    hu.sub.1 (fun t ht ↦ ⟨(hD.norm_le _ (hDsub (hzD t ht))).trans (by linarith),
      (hH'.norm_le _ (hzD t ht)).trans hle, (hτ'.norm_le _ (hzD t ht)).trans hle⟩)
    (fun t ht v w ↦ ((hreg _ (hzD t ht)).1.isSymmSndFDerivAt (by simp)) v w)
    (fun t ht ↦ by
      obtain ⟨h2, -, h3⟩ := hreg _ (hzD t ht)
      rw [spaceHessian, hessian_eq_symmMatrix h2] at h3
      exact sub_eq_zero.1 h3) fun t ht y hy hyt ↦ hexp t ht.2 y hy hyt

/-- **Approximation by a polynomial of parabolic degree two at one scale.** For every exponent `α`
below the one of the equations `F(D²u) − ∂ₜu = 0`, there are `θ` and `δ` such that solutions of
`G(D²u, z) − ∂ₜu = 0` with `|u| ≤ 1` are at the distance `θ^{2+α}`, in the cylinder with the radius
`θ`, from a polynomial `P` with `G(D²P, 0) = ∂ₜP`, if `G(M, z)` and `G(M, 0)` differ by at most
`δ (1 + ‖M‖)`. -/
theorem exists_parabolic_improvement (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α₀ K : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ 0 < K ∧ ∀ α, 0 < α → α < α₀ →
      ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ 0 < δ ∧
        ∀ (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (u : ℝ × (𝔼 d) → ℝ),
        IsConcaveOperator lam Lam G (cylinder 0 1) → G 0 0 = 0 →
        IsParabolicOperatorSolution G (cylinder 0 1) u →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ 1) →
        (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ Q,
          |G (symmMatrix Q) z - G (symmMatrix Q) 0| ≤ δ * (1 + ‖Q‖)) →
        ∃ c l B a, (∀ v w, B v w = B w v) ∧ G (symmMatrix B) 0 = a ∧ |c| ≤ K ∧ ‖l‖ ≤ K ∧
          ‖B‖ ≤ K ∧ |a| ≤ K ∧ ∀ y ∈ closedCylinder (0 : ℝ × 𝔼 d) θ,
            |u y - parabPoly 0 c l B a y| ≤ θ ^ (2 + α) := by
  obtain ⟨α₀, K, hα₀, hα₀1, hK, hT⟩ := exists_parabPoly_at_final_time (d := d) hd hl hlL
  refine ⟨α₀, K + 1, hα₀, hα₀1, by positivity, fun α hα hαα ↦ ?_⟩
  -- the radius
  obtain ⟨θ, hθ, hθ2, hθK⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ K * θ ^ (2 + α₀) ≤ θ ^ (2 + α) / 3 := by
    have h1 : Tendsto (fun θ : ℝ ↦ K * θ ^ (α₀ - α)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun θ : ℝ ↦ K * θ ^ (α₀ - α) :=
        continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.2 hαα.le))
      exact tendsto_nhdsWithin_of_tendsto_nhds
        (h2.tendsto' _ _ (by simp [Real.zero_rpow (sub_pos.2 hαα).ne']))
    obtain ⟨θ, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
      ((Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    refine ⟨θ, h3, h4, ?_⟩
    have h5 : θ ^ (2 + α₀) = θ ^ (α₀ - α) * θ ^ (2 + α) := by
      rw [← Real.rpow_add h3]
      ring_nf
    have h6 : 0 < θ ^ (2 + α) := Real.rpow_pos_of_pos h3 _
    rw [h5, ← mul_assoc]
    nlinarith
  by_contra hcon
  have h0 : (0 : ℝ × 𝔼 d) ∈ cylinder (0 : ℝ × 𝔼 d) 1 := mem_cylinder_self 0 one_pos
  have hbad : ∀ k : ℕ, ∃ (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (u : ℝ × (𝔼 d) → ℝ),
      IsConcaveOperator lam Lam G (cylinder 0 1) ∧ G 0 0 = 0 ∧
      IsParabolicOperatorSolution G (cylinder 0 1) u ∧
      (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ 1) ∧
      (∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, ∀ Q,
        |G (symmMatrix Q) z - G (symmMatrix Q) 0| ≤ 1 / ((k : ℝ) + 1) * (1 + ‖Q‖)) ∧
      ¬∃ c l B a, (∀ v w, B v w = B w v) ∧ G (symmMatrix B) 0 = a ∧ |c| ≤ K + 1 ∧ ‖l‖ ≤ K + 1 ∧
        ‖B‖ ≤ K + 1 ∧ |a| ≤ K + 1 ∧ ∀ y ∈ closedCylinder (0 : ℝ × 𝔼 d) θ,
          |u y - parabPoly 0 c l B a y| ≤ θ ^ (2 + α) := fun k ↦ by
    by_contra h
    push Not at h
    exact hcon ⟨θ, 1 / ((k : ℝ) + 1), hθ, hθ2, by positivity,
      fun G u h1 h2 h3 h4 h5 ↦ h G u h1 h2 h3 h4 h5⟩
  choose Gs us hGs hG0 hus hu1 hosc hno using hbad
  -- the limits
  obtain ⟨n, hn, F, hF, hF00, hFc, hFlim⟩ := exists_subseq_tendsto_operator hl.le hlL
    (fun k ↦ (hGs k).elliptic 0 h0) hG0 (fun k ↦ (hGs k).concave 0 h0)
  obtain ⟨m, hm, u, hulim⟩ := exists_subseq_tendsto_parabolicSolution hd hl hlL
    (fun k ↦ (hGs (n k)).elliptic) (fun k ↦ hus (n k))
    (fun k ↦ (hGs (n k)).continuousOn 0 Matrix.isSymm_zero) (fun k z hz ↦ by
      have h1 := hosc (n k) z hz 0
      rw [symmMatrix_zero, hG0, sub_zero, ContinuousLinearMap.opNorm_zero, add_zero, mul_one] at h1
      refine h1.trans ?_
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg (n k) : (0 : ℝ) ≤ n k)]) (fun k ↦ hu1 (n k))
  have hnm : StrictMono (n ∘ m) := hn.comp hm
  have hFlim' : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      Tendsto (fun k ↦ Gs (n (m k)) M 0) atTop (𝓝 (F M)) := fun M hM ↦
    (hFlim M hM).comp hm.tendsto_atTop
  have hGlim : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → TendstoLocallyUniformlyOn
      (fun k ↦ Gs (n (m k)) M) (fun _ ↦ F M) atTop (cylinder 0 1) := fun M hM ↦ by
    obtain ⟨Q, rfl⟩ := exists_symmMatrix_eq hM
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun k ↦ 1 / (((n ∘ m) k : ℕ) + 1 : ℝ) * (1 + ‖Q‖)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hnm.tendsto_atTop).mul_const
        (1 + ‖Q‖)
    filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε)),
      (hFlim' _ hM).eventually (ball_mem_nhds _ (half_pos hε))] with k hk1 hk2 z hz
    rw [Real.dist_eq] at hk2
    rw [dist_comm, Real.dist_eq]
    refine (abs_sub_le _ (Gs (n (m k)) (symmMatrix Q) 0) _).trans_lt ?_
    linarith [(hosc (n (m k)) z hz Q).trans_lt hk1]
  have hu : IsParabolicOperatorSolution (fun M _ ↦ F M) (cylinder 0 1) u :=
    IsParabolicOperatorSolution.of_tendsto hlL (isPastOpen_cylinder 0 1)
      (fun k ↦ (hGs (n (m k))).elliptic) hGlim (fun _ _ ↦ continuousOn_const)
      (fun k ↦ hus (n (m k))) hulim
  have hub : ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |u z| ≤ 1 := fun z hz ↦
    le_of_tendsto' (hulim.tendsto_at hz).abs fun k ↦ hu1 (n (m k)) z hz
  obtain ⟨l, B, a, hB, hFB, hl1, hB1, ha1, hrem⟩ := hT F u hF hFc hF00 hu hub
  -- the comparison with the limit
  set η := θ ^ (2 + α) / 3 with hη
  have hη0 : 0 < η := by positivity
  have hsub : closedCylinder (0 : ℝ × 𝔼 d) θ ⊆ cylinder 0 1 :=
    closedCylinder_subset_cylinder 0 hθ.le (by linarith)
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedCylinder 0 θ)).1 (hulim.mono hsub)) η hη0
  have hsmall := (hFB ▸ hFlim' _ (isSymm_symmMatrix B)).eventually
    (Metric.ball_mem_nhds a (by positivity : 0 < min 1 η))
  obtain ⟨k, hk1, hk2⟩ := (hunif.and hsmall).exists
  set k' := n (m k)
  rw [Real.dist_eq, lt_min_iff] at hk2
  refine hno k' ⟨u 0, l, B, _, hB, rfl, by linarith [hub 0 h0], by linarith, by linarith, ?_,
    fun y hy ↦ ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (Gs k' (symmMatrix B) 0) a
    linarith [hk2.1]
  · have hθsq : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
    have hθ4 : θ ^ 2 < 1 / 2 := by nlinarith
    have hy1 := hy.1.1
    have hy2 := hy.1.2
    simp only [Prod.fst_zero] at hy1 hy2
    have h1 := hk1 y hy
    have h2 := hrem y ⟨⟨by linarith, hy2⟩, closedBall_subset_ball hθ2 hy.2⟩
    have h3 : K * parabolicDist y 0 ^ (2 + α₀) ≤ K * θ ^ (2 + α₀) := by
      have h4 := parabolicDist_le_of_mem_closedCylinder hθ.le hy
      have h5 := parabolicDist_nonneg y 0
      gcongr
    have h4 : parabPoly 0 (u 0) l B (Gs k' (symmMatrix B) 0) y =
        parabPoly 0 (u 0) l B a y + (Gs k' (symmMatrix B) 0 - a) * y.1 := by
      simp only [parabPoly, Prod.fst_zero, sub_zero]
      ring
    have h5 : |(Gs k' (symmMatrix B) 0 - a) * y.1| ≤ η := by
      have h6 : |y.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h6).trans hk2.2.le
    rw [Real.dist_eq] at h1
    rw [h4]
    rw [abs_le] at h2 h5 ⊢
    rw [abs_lt] at h1
    constructor <;> linarith

end EllipticRegularity.Parabolic
