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
  have h0R : (0 : 𝔼 d) ∈ ball (0 : 𝔼 d) R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hy.2))
  have hI : Icc y.1 t ⊆ Ioo T 0 := Icc_subset_Ioo hy.1.1 ht0
  have htT : t ∈ Ioo T 0 := hI (right_mem_Icc.2 hyt)
  -- the expansion in space at the time `t`
  have h1 : |u (t, y.2) - quadPoly 0 (u (t, 0)) (spaceFDeriv u (t, 0))
      (spaceFDeriv (spaceFDeriv u) (t, 0)) y.2| ≤ K * δ ^ (2 + α) := by
    refine (abs_sub_taylor_two_le_of_holderBound (v := fun x ↦ u (t, x)) hα.le
      (fun x hx ↦ (hs (t, x) ⟨htT, hx⟩).contDiffWithinAt)
      ((hH.slice t).mono (fun x hx ↦ ⟨htT, hx⟩) le_rfl) hy.2).trans ?_
    gcongr
    exact (dist_eq_norm y.2 0).symm.trans_le (le_max_right _ _)
  -- the expansion in time
  have h2 : |u y - u (t, y.2) - timeDeriv u (t, 0) * (y.1 - t)| ≤ K * δ ^ (2 + α) := by
    have h4 := (convex_Icc y.1 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K * δ ^ α)
      (f := fun s ↦ u (s, y.2) - s * timeDeriv u (t, 0))
      (fun s hs' ↦ ((ht (s, y.2) ⟨hI hs', hy.2⟩).hasDerivAt.sub
        ((hasDerivAt_id s).mul_const (timeDeriv u (t, 0)))).hasDerivWithinAt) (fun s hs' ↦ by
        rw [one_mul]
        refine (hτ.norm_sub_le (s, y.2) ⟨hI hs', hy.2⟩ (t, 0) ⟨htT, h0R⟩).trans ?_
        change K * parabolicDist (s, y.2) (t, 0) ^ α ≤ _
        have h6 : parabolicDist (s, y.2) (t, 0) ≤ δ :=
          max_le_max (Real.sqrt_le_sqrt (Real.dist_right_le_of_mem_uIcc (Icc_subset_uIcc hs')))
            le_rfl
        have h7 := parabolicDist_nonneg (s, y.2) (t, 0)
        gcongr) (right_mem_Icc.2 hyt) (left_mem_Icc.2 hyt)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h4
    rw [show u y - u (t, y.2) - timeDeriv u (t, 0) * (y.1 - t) =
      u (y.1, y.2) - y.1 * timeDeriv u (t, 0) - (u (t, y.2) - t * timeDeriv u (t, 0)) by ring]
    refine h4.trans ?_
    rw [add_comm 2 α, Real.rpow_add_of_nonneg hδ0 hα.le zero_le_two, Real.rpow_two, ← mul_assoc]
    gcongr
    exact abs_sub_le_sq_parabolicDist y (t, 0)
  rw [parabPoly]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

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
  have hcyl : Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4) ⊆ cylinder (0 : ℝ × 𝔼 d) 1 :=
    prod_mono (Ioc_subset_Ioc_left (by norm_num)) (ball_subset_ball (by norm_num))
  let q : ℕ → ℝ × 𝔼 d := fun k ↦ (min y.1 (t k), y.2)
  have hqlim : Tendsto q atTop (𝓝 y) := by
    have h1 := (tendsto_const_nhds (x := y.1)).min htn
    rw [min_eq_left hy.1.2] at h1
    exact h1.prodMk_nhds tendsto_const_nhds
  have hqD : ∀ k, q k ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4) := fun k ↦
    ⟨⟨lt_min hy.1.1 (ht k).1, (min_le_right _ _).trans_lt (ht k).2⟩, hy.2⟩
  have hzlim : Tendsto (fun k ↦ (t k, (0 : 𝔼 d))) atTop (𝓝 0) :=
    htn.prodMk_nhds tendsto_const_nhds
  have hulim : ∀ {p : ℕ → ℝ × 𝔼 d} {z}, z ∈ Ioc (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4) →
      (∀ k, p k ∈ Ioo (-(1 / 2)) 0 ×ˢ ball (0 : 𝔼 d) (1 / 4)) → Tendsto p atTop (𝓝 z) →
      Tendsto (fun k ↦ u (p k)) atTop (𝓝 (u z)) := fun hz hp h ↦
    (hu _ (hcyl hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h, Eventually.of_forall fun k ↦ hcyl (prod_mono_left Ioo_subset_Ioc_self (hp k))⟩)
  have h0 : (0 : 𝔼 d) ∈ ball (0 : 𝔼 d) (1 / 4) := mem_ball_self (by norm_num)
  have h2 : Tendsto (fun k ↦ u (t k, 0)) atTop (𝓝 (u 0)) :=
    hulim ⟨⟨by norm_num, le_rfl⟩, h0⟩ (fun k ↦ ⟨ht k, h0⟩) hzlim
  have hly : Tendsto (fun k ↦ l k y.2) atTop (𝓝 (l₀ y.2)) :=
    ((ContinuousLinearMap.apply ℝ ℝ y.2).continuous.tendsto _).comp hl
  have h3 : Tendsto (fun k ↦ parabPoly (t k, 0) (u (t k, 0)) (l k) (B k)
      (a k) (q k)) atTop (𝓝 (parabPoly 0 (u 0) l₀ B₀ a₀ y)) := by
    simp only [parabPoly, quadPoly, sub_zero, q, Prod.fst_zero, Prod.snd_zero]
    have h4 := ha.mul (hqlim.fst_nhds.sub htn)
    rw [sub_zero] at h4
    exact ((h2.add hly).add ((hB y.2 y.2).const_mul (1 / 2))).add h4
  exact le_of_tendsto_of_tendsto' ((hulim hy hqD hqlim).sub h3).abs
    (((tendsto_parabolicDist hqlim hzlim).rpow_const (Or.inr (by linarith))).const_mul K')
    fun k ↦ hexp k (q k) (hqD k) (min_le_right _ _)

/-- Three bounded sequences in proper spaces have a common convergent subsequence. -/
private theorem exists_subseq_tendsto_of_norm_le {V W Z : Type*} [NormedAddCommGroup V]
    [ProperSpace V] [NormedAddCommGroup W] [ProperSpace W] [NormedAddCommGroup Z] [ProperSpace Z]
    {x : ℕ → V} {y : ℕ → W} {z : ℕ → Z} {K : ℝ} (h : ∀ n, ‖x n‖ ≤ K ∧ ‖y n‖ ≤ K ∧ ‖z n‖ ≤ K) :
    ∃ x' y' z', ∃ n : ℕ → ℕ, StrictMono n ∧ ‖x'‖ ≤ K ∧ ‖y'‖ ≤ K ∧ ‖z'‖ ≤ K ∧
      Tendsto (fun k ↦ x (n k)) atTop (𝓝 x') ∧ Tendsto (fun k ↦ y (n k)) atTop (𝓝 y') ∧
      Tendsto (fun k ↦ z (n k)) atTop (𝓝 z') := by
  have hmem : ∀ p : V × W × Z, p ∈ closedBall 0 K ↔ ‖p.1‖ ≤ K ∧ ‖p.2.1‖ ≤ K ∧ ‖p.2.2‖ ≤ K := by
    simp [Prod.norm_def]
  obtain ⟨⟨x', y', z'⟩, hp, n, hn, hlim⟩ := (isCompact_closedBall (0 : V × W × Z) K).tendsto_subseq
    (x := fun n ↦ (x n, y n, z n)) fun n ↦ (hmem _).2 (h n)
  obtain ⟨h1, h2, h3⟩ := (hmem _).1 hp
  exact ⟨x', y', z', n, hn, h1, h2, h3, hlim.fst_nhds, hlim.snd_nhds.fst_nhds,
    hlim.snd_nhds.snd_nhds⟩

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
  obtain ⟨t, -, htI, htlim⟩ := exists_seq_strictMono_tendsto' (by norm_num : -(1 / 2) < (0 : ℝ))
  have : ProperSpace ((𝔼 d) →L[ℝ] ℝ) := FiniteDimensional.proper_real ((𝔼 d) →L[ℝ] ℝ)
  have : ProperSpace ((𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) :=
    FiniteDimensional.proper_real ((𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ)
  obtain ⟨l', B', a', n, hn, hl1, hB1, ha1, hl', hB', ha'⟩ := exists_subseq_tendsto_of_norm_le
    (x := fun n ↦ l (t n)) (y := fun n ↦ B (t n)) (z := fun n ↦ a (t n)) fun n ↦ hbd (t n) (htI n)
  have hBapp : ∀ v w, Tendsto (fun k ↦ B (t (n k)) v w) atTop (𝓝 (B' v w)) := fun v w ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ ((𝔼 d) →L[ℝ] ℝ) v).continuous.tendsto _).comp hB')
  exact ⟨l', B', a', apply_comm_of_tendsto (fun k ↦ hB _ (htI (n k))) hB',
    tendsto_nhds_unique ((hF.tendsto _).comp hB') (ha'.congr fun k ↦ (hFB _ (htI (n k))).symm),
    hl1, hB1, ha1, fun y hy ↦ abs_sub_parabPoly_le_of_tendsto hα hu (fun k ↦ htI (n k))
      (htlim.comp hn.tendsto_atTop) hl' hBapp ha' (fun k ↦ hexp _ (htI (n k))) hy⟩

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
  exact exists_parabPoly_limit (l := fun t ↦ spaceFDeriv u (t, 0))
    (B := fun t ↦ spaceFDeriv (spaceFDeriv u) (t, 0)) (a := fun t ↦ timeDeriv u (t, 0)) hα
    (hF.continuous_comp_symmMatrix hl.le hlL) hu.sub.1
    (fun t ht ↦ ⟨(hD.norm_le _ (hDsub (hzD t ht))).trans (by linarith),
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
  obtain ⟨θ, hθ, hθ2, hθK⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧
      K * θ ^ (2 + α₀) ≤ 1 / 3 * θ ^ (2 + α) :=
    exists_mul_rpow_le_mul_rpow (by linarith) K (by norm_num) (by norm_num)
  by_contra! hcon
  choose Gs us hGs hG0 hus hu1 hosc hno using fun k : ℕ ↦
    hcon θ (1 / ((k : ℝ) + 1)) hθ hθ2 (by positivity)
  obtain ⟨n, F, u, hF, hF0, hFc, hu, hub, hFlim, hulim⟩ :=
    exists_limit_isParabolicOperatorSolution hd hl hlL hGs hG0 hus hu1 hosc
  obtain ⟨l, B, a, hB, hFB, hl1, hB1, ha1, hrem⟩ := hT F u hF hFc hF0 hu hub
  -- the comparison with the limit
  set η := 1 / 3 * θ ^ (2 + α) with hη
  have hη0 : 0 < η := by positivity
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedCylinder 0 θ)).1
        (hulim.mono (closedCylinder_subset_cylinder 0 hθ.le (by linarith)))) η hη0
  have hsmall := (hFB ▸ hFlim _ (isSymm_symmMatrix B)).eventually
    (Metric.ball_mem_nhds a (by positivity : 0 < min 1 η))
  obtain ⟨k, hk1, hk2⟩ := (hunif.and hsmall).exists
  rw [Real.dist_eq, lt_min_iff] at hk2
  obtain ⟨y, hy, hyu⟩ := hno (n k) (u 0) l B _ hB rfl
    (by linarith [hub 0 (mem_cylinder_self 0 one_pos)]) (by linarith) (by linarith)
    (by linarith [hk2.1, abs_sub_abs_le_abs_sub (Gs (n k) (symmMatrix B) 0) a])
  refine hyu.not_ge ?_
  have hθsq : θ ^ 2 < 1 / 2 := by nlinarith
  have hy1 : 0 - θ ^ 2 ≤ y.1 := hy.1.1
  have hy2 : y.1 ≤ 0 := hy.1.2
  have h1 := hk1 y hy
  have h2 := hrem y ⟨⟨by linarith, hy2⟩, closedBall_subset_ball hθ2 hy.2⟩
  have h3 : K * parabolicDist y 0 ^ (2 + α₀) ≤ K * θ ^ (2 + α₀) := by
    have h5 := parabolicDist_nonneg y 0
    gcongr
    exact parabolicDist_le_of_mem_closedCylinder hθ.le hy
  have h4 : parabPoly 0 (u 0) l B (Gs (n k) (symmMatrix B) 0) y =
      parabPoly 0 (u 0) l B a y + (Gs (n k) (symmMatrix B) 0 - a) * y.1 := by
    simp only [parabPoly, Prod.fst_zero, sub_zero]
    ring
  have h5 : |(Gs (n k) (symmMatrix B) 0 - a) * y.1| ≤ η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
      hk2.2.le
  rw [Real.dist_eq, abs_lt] at h1
  rw [h4]
  rw [abs_le] at h2 h5 ⊢
  constructor <;> linarith

end EllipticRegularity.Parabolic
