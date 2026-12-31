import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Stability
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.Increments
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.VariableOperators

/-!
# Stability and compactness of viscosity solutions of parabolic equations

Viscosity solutions of `G_k(D²u_k, z) − ∂ₜu_k = 0`, where the operators are uniformly elliptic with
the same constants, are stable under locally uniform convergence of `u_k` and of `G_k(M, ·)` for
every symmetric matrix `M`. The sets are only assumed to contain a backward cylinder with every
point, so that the results hold up to the final time.

## Main results

* `IsParabolicViscositySub.of_tendsto`, `IsParabolicOperatorSolution.of_tendsto`: stability.
* `exists_subseq_tendsto_parabolicSolution`: compactness of solutions in the unit cylinder, up to
  the final time.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: II*, Comm. Pure Appl.
  Math. 45 (1992), 141–178.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The space `ℝᵈ`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {lam Lam : ℝ} {G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ}
  {Gs : ℕ → Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ} {u : ℝ × (𝔼 d) → ℝ}
  {us : ℕ → ℝ × (𝔼 d) → ℝ} {U : Set (ℝ × 𝔼 d)}

/-- Small closed cylinders with the top center `z` lie in a given neighborhood of `z`. -/
theorem exists_closedCylinder_subset (z : ℝ × 𝔼 d) {W : Set (ℝ × 𝔼 d)} (hW : W ∈ 𝓝 z) :
    ∃ R₀ > 0, ∀ R, 0 ≤ R → R ≤ R₀ → closedCylinder z R ⊆ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨min 1 (δ / 2), by positivity, fun R hR hR1 y hy ↦ hball ?_⟩
  have h1 : R ≤ 1 := hR1.trans (min_le_left _ _)
  have h2 : R ≤ δ / 2 := hR1.trans (min_le_right _ _)
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hy.1.1, hy.1.2]
  · exact lt_of_le_of_lt (mem_closedBall.1 hy.2) (by linarith)

/-- **Stability of viscosity subsolutions** under locally uniform convergence. -/
theorem IsParabolicViscositySub.of_tendsto (hlL : lam ≤ Lam) (hU : IsPastOpen U)
    (hGs : ∀ k, ∀ z ∈ U, IsUniformlyElliptic lam Lam fun M ↦ Gs k M z)
    (hG : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      TendstoLocallyUniformlyOn (fun k ↦ Gs k M) (G M) atTop U)
    (hGc : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → ContinuousOn (G M) U)
    (hus : ∀ k, IsParabolicViscositySub (Gs k) U (us k))
    (hu : TendstoLocallyUniformlyOn us u atTop U) : IsParabolicViscositySub G U u := by
  obtain ⟨J, hJ⟩ : ∃ J : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ :=
    ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  refine ⟨hu.continuousOn (Frequently.of_forall fun k ↦ (hus k).1), fun z₀ hz₀ φ hφ he hle ↦ ?_⟩
  have hjet := isPastJet_of_contDiffAt hφ he hle
  rw [spaceHessian_eq_symmMatrix hφ]
  set Q := spaceFDeriv (spaceFDeriv φ) z₀
  set a := timeDeriv φ z₀
  set p := spaceFDeriv φ z₀
  have hQs := isSymm_symmMatrix Q
  have key : ∀ ε : ℝ, 0 < ε → a ≤ G (symmMatrix Q) z₀ + 4 * ε + Lam * d * (4 * ε) := by
    intro ε hε
    have hGe : ∀ᶠ y in 𝓝 z₀, y ∈ U → dist (G (symmMatrix Q) y) (G (symmMatrix Q) z₀) < ε :=
      eventually_nhdsWithin_iff.1 ((hGc _ hQs z₀ hz₀).eventually (ball_mem_nhds _ hε))
    obtain ⟨R₀, hR₀, hin⟩ := exists_closedCylinder_subset z₀ ((hjet ε hε).and hGe)
    obtain ⟨r, hr, hrU⟩ := hU z₀ hz₀
    obtain ⟨R, hR, hRR, hRr⟩ : ∃ R > 0, R ≤ R₀ ∧ R < r :=
      ⟨min R₀ (r / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
    set K := closedCylinder z₀ R with hK
    have hKU : K ⊆ U := (closedCylinder_subset_cylinder z₀ hR.le hRr).trans hrU
    have hKc : IsCompact K := isCompact_closedCylinder z₀ R
    have hzK : z₀ ∈ K := mem_closedCylinder_self z₀ hR.le
    -- the polynomial above `u`
    set P : ℝ × (𝔼 d) → ℝ := parabPoly z₀ (u z₀) p (Q + (4 * ε) • J) (a - 2 * ε) with hP
    have hPc : ContDiff ℝ 2 P := contDiff_parabPoly
    have huP : ∀ y ∈ K, u y ≤ P y - ε * ((z₀.1 - y.1) + ‖y.2 - z₀.2‖ ^ 2) := fun y hy ↦ by
      have h1 := (hin R hR.le hRR hy).1 hy.1.2
      simp only [hP, parabPoly, quadPoly, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hJ, real_inner_self_eq_norm_sq]
      linarith
    have hη : 0 < ε * R ^ 2 / 2 := by positivity
    have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1 (hu.mono hKU)
    have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1
      ((hG _ hQs).mono hKU)
    obtain ⟨k, hk1, hk2⟩ := ((Metric.tendstoUniformlyOn_iff.1 h1 _ hη).and
      (Metric.tendstoUniformlyOn_iff.1 h2 _ hε)).exists
    obtain ⟨y, hyK, hmax⟩ := hKc.exists_isMaxOn ⟨z₀, hzK⟩
      (((hus k).1.mono hKU).sub hPc.continuous.continuousOn)
    have h4 : us k z₀ - P z₀ ≤ us k y - P y := hmax hzK
    have h5 : P z₀ = u z₀ := by simp [hP, parabPoly, quadPoly]
    have h6 := hk1 z₀ hzK
    have h7 := hk1 y hyK
    rw [Real.dist_eq] at h6 h7
    have h8 := huP y hyK
    have hsmall : (z₀.1 - y.1) + ‖y.2 - z₀.2‖ ^ 2 < R ^ 2 := by
      have h9 : ε * ((z₀.1 - y.1) + ‖y.2 - z₀.2‖ ^ 2) < ε * R ^ 2 := by
        linarith [(abs_lt.1 h6).2, (abs_lt.1 h7).1]
      exact lt_of_mul_lt_mul_left h9 hε.le
    have hy1 : z₀.1 - R ^ 2 < y.1 := by linarith [sq_nonneg ‖y.2 - z₀.2‖]
    have hy2 : y.2 ∈ ball z₀.2 R := by
      rw [mem_ball, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hR.le (by linarith [hyK.1.2])
    have h9 := (hus k).2 y (hKU hyK) (fun w ↦ P w + (us k y - P y))
      (hPc.contDiffAt.add contDiffAt_const) (by ring) (by
        filter_upwards [(continuous_fst.tendsto y).eventually (lt_mem_nhds hy1),
          (continuous_snd.tendsto y).eventually (isOpen_ball.mem_nhds hy2)] with w hw1 hw2 hwy
        have h10 : us k w - P w ≤ us k y - P y :=
          hmax ⟨⟨hw1.le, hwy.trans hyK.1.2⟩, ball_subset_closedBall hw2⟩
        linarith)
    have h10 : (fun w ↦ P w + (us k y - P y)) =
        parabPoly z₀ (u z₀ + (us k y - P y)) p (Q + (4 * ε) • J) (a - 2 * ε) := by
      ext w
      simp only [hP, parabPoly, quadPoly]
      ring
    rw [h10, timeDeriv_parabPoly, spaceHessian_parabPoly, symmMatrix_add_smul hJ] at h9
    have h11 := (hGs k y (hKU hyK)).add_smul_one_le hlL hQs (by positivity : 0 ≤ 4 * ε)
    have h12 := hk2 y hyK
    have h13 := (hin R hR.le hRR hyK).2 (hKU hyK)
    rw [Real.dist_eq] at h12 h13
    linarith [(abs_lt.1 h12).1, (abs_lt.1 h13).2]
  have h1 : Tendsto (fun ε : ℝ ↦ G (symmMatrix Q) z₀ + 4 * ε + Lam * d * (4 * ε)) (𝓝[>] 0)
      (𝓝 (G (symmMatrix Q) z₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- **Stability of viscosity solutions** under locally uniform convergence. -/
theorem IsParabolicOperatorSolution.of_tendsto (hlL : lam ≤ Lam) (hU : IsPastOpen U)
    (hGs : ∀ k, ∀ z ∈ U, IsUniformlyElliptic lam Lam fun M ↦ Gs k M z)
    (hG : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
      TendstoLocallyUniformlyOn (fun k ↦ Gs k M) (G M) atTop U)
    (hGc : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → ContinuousOn (G M) U)
    (hus : ∀ k, IsParabolicOperatorSolution (Gs k) U (us k))
    (hu : TendstoLocallyUniformlyOn us u atTop U) : IsParabolicOperatorSolution G U u := by
  refine ⟨IsParabolicViscositySub.of_tendsto hlL hU hGs hG hGc (fun k ↦ (hus k).sub) hu,
    isParabolicViscositySuper_iff_neg.2 ?_⟩
  exact IsParabolicViscositySub.of_tendsto (Gs := fun k M z ↦ -Gs k (-M) z)
    (us := fun k z ↦ -us k z) hlL hU (fun k z hz ↦ (hGs k z hz).neg_comp_neg)
    (fun M hM ↦ uniformContinuous_neg.comp_tendstoLocallyUniformlyOn (hG (-M) hM.neg))
    (fun M hM ↦ (hGc (-M) hM.neg).neg)
    (fun k ↦ isParabolicViscositySuper_iff_neg.1 (hus k).super)
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hu)

/-- **Compactness of solutions.** Solutions in the unit cylinder of parabolic equations with
uniformly elliptic operators with `|u_k| ≤ 1` and `|G_k(0, z)| ≤ 1` have a subsequence which
converges locally uniformly, up to the final time. -/
theorem exists_subseq_tendsto_parabolicSolution (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hGs : ∀ k, ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, IsUniformlyElliptic lam Lam fun M ↦ Gs k M z)
    (hus : ∀ k, IsParabolicOperatorSolution (Gs k) (cylinder 0 1) (us k))
    (hGc : ∀ k, ContinuousOn (Gs k 0) (cylinder 0 1))
    (hG1 : ∀ k, ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |Gs k 0 z| ≤ 1)
    (hu1 : ∀ k, ∀ z ∈ cylinder (0 : ℝ × 𝔼 d) 1, |us k z| ≤ 1) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ u : ℝ × (𝔼 d) → ℝ,
      TendstoLocallyUniformlyOn (fun k ↦ us (n k)) u atTop (cylinder 0 1) := by
  obtain ⟨α, C, hα, hC, hhol⟩ := exists_holder_of_isParabolicPucci_bounded hd hl hlL
  have hsub := fun k ↦ (hus k).isParabolicPucciSub (hGs k)
  have hsup := fun k ↦ (hus k).isParabolicPucciSuper (hGs k)
  -- the extension to positive times by the values at the final time
  let g : ℝ × (𝔼 d) → ℝ × 𝔼 d := fun y ↦ (min y.1 0, y.2)
  have hg : Continuous g := by fun_prop
  set W : Set (ℝ × 𝔼 d) := Ioo (-1) 1 ×ˢ ball 0 1 with hW
  have hWo : IsOpen W := isOpen_Ioo.prod isOpen_ball
  have hmem : ∀ y : ℝ × 𝔼 d, y ∈ cylinder (0 : ℝ × 𝔼 d) 1 ↔ (-1 < y.1 ∧ y.1 ≤ 0) ∧ ‖y.2‖ < 1 :=
    fun y ↦ by simp [cylinder]
  have hgW : MapsTo g W (cylinder 0 1) := fun y hy ↦
    (hmem _).2 ⟨⟨lt_min hy.1.1 (by norm_num), min_le_right _ _⟩, mem_ball_zero_iff.1 hy.2⟩
  obtain ⟨n, hn, u, hu, -⟩ := ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn hWo
    (u := fun k y ↦ us k (g y)) (fun k ↦ (hus k).sub.1.comp hg.continuousOn hgW)
    (fun y hy ↦ ⟨1, fun k ↦ hu1 k _ (hgW hy)⟩) (fun y hy ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem _).1 (hgW hy)
      obtain ⟨R, hR, hR1, hR2⟩ : ∃ R > 0, R ≤ 1 - ‖y.2‖ ∧ R ^ 2 ≤ 1 + (g y).1 := by
        have h4 : 0 < 1 - ‖y.2‖ := sub_pos.2 h3
        have h5 : 0 < 1 + (g y).1 := by linarith
        refine ⟨min (1 - ‖y.2‖) √(1 + (g y).1), lt_min h4 (Real.sqrt_pos.2 h5), min_le_left _ _, ?_⟩
        calc min (1 - ‖y.2‖) √(1 + (g y).1) ^ 2 ≤ √(1 + (g y).1) ^ 2 :=
              pow_le_pow_left₀ (le_min h4.le (Real.sqrt_nonneg _)) (min_le_right _ _) 2
          _ = _ := Real.sq_sqrt h5.le
      have hR0 : 0 < R ^ 2 := by positivity
      -- the center of the cylinder is slightly later
      set z₀ : ℝ × 𝔼 d := (min (y.1 + R ^ 2 / 8) 0, y.2) with hz₀
      have h6 : (g y).1 ≤ z₀.1 := min_le_min_right _ (by linarith)
      have h7 : z₀.1 ≤ (g y).1 + R ^ 2 / 8 := by
        simp only [hz₀, g]
        rcases le_total y.1 0 with h | h
        · rw [min_eq_left h]
          exact min_le_left _ _
        · rw [min_eq_right h]
          exact (min_le_right _ _).trans (by linarith)
      have hRB : cylinder z₀ R ⊆ cylinder 0 1 := fun w hw ↦ by
        refine (hmem w).2 ⟨⟨by linarith [hw.1.1], hw.1.2.trans (min_le_right _ _)⟩, ?_⟩
        have h8 : ‖w.2 - y.2‖ < R := mem_ball_iff_norm.1 hw.2
        linarith [norm_le_norm_sub_add w.2 y.2]
      have h8 : Tendsto (fun w ↦ C * (parabolicDist (g y) (g w) / R) ^ α * (1 + R ^ 2 * 1)) (𝓝 y)
          (𝓝 0) := by
        have h9 : Continuous fun w ↦ parabolicDist (g y) (g w) / R := by
          unfold parabolicDist
          fun_prop
        have h10 : Continuous fun w ↦ C * (parabolicDist (g y) (g w) / R) ^ α * (1 + R ^ 2 * 1) :=
          (continuous_const.mul (h9.rpow_const fun _ ↦ Or.inr hα.le)).mul continuous_const
        exact h10.tendsto' _ _ (by simp [parabolicDist_self, Real.zero_rpow hα.ne'])
      refine Metric.equicontinuousAt_of_continuity_modulus _ h8 _ ?_
      have h9 : ∀ᶠ w : ℝ × 𝔼 d in 𝓝 y, dist w y < min (R ^ 2 / 8) (R / 2) :=
        ball_mem_nhds y (by positivity)
      have h10 : ∀ w : ℝ × 𝔼 d, dist w y < min (R ^ 2 / 8) (R / 2) →
          g w ∈ cylinder z₀ (R / 2) := fun w hw ↦ by
        rw [lt_min_iff, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, abs_lt] at hw
        refine ⟨⟨?_, min_le_min_right _ (by linarith [hw.1.1.2])⟩, hw.2.2⟩
        have h11 : (g y).1 - R ^ 2 / 8 < (g w).1 := by
          simp only [g]
          refine lt_min ?_ ?_
          · linarith [hw.1.1.1, min_le_left y.1 0]
          · linarith [min_le_right y.1 0]
        change z₀.1 - (R / 2) ^ 2 < (g w).1
        linarith
      filter_upwards [h9] with w hw k
      rw [Real.dist_eq]
      exact hhol (us k) (fun y ↦ -Gs k 0 y) 1 1 z₀ R hR zero_le_one ((hsub k).mono hRB)
        ((hsup k).mono hRB) ((hGc k).neg.mono hRB)
        (fun z hz ↦ (abs_neg _).trans_le (hG1 k z (hRB hz))) (fun z hz ↦ hu1 k z (hRB hz))
        (g y) (h10 y (by rw [dist_self]; positivity)) (g w) (h10 w hw))
  have hsubW : cylinder (0 : ℝ × 𝔼 d) 1 ⊆ W := fun y hy ↦ by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem y).1 hy
    exact ⟨⟨h1, by linarith⟩, mem_ball_zero_iff.2 h3⟩
  refine ⟨n, hn, u, (hu.mono hsubW).congr fun k y hy ↦ ?_⟩
  have h1 : g y = y := Prod.ext (min_eq_left ((hmem y).1 hy).1.2) rfl
  exact congrArg (us (n k)) h1

end EllipticRegularity.Parabolic
