import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Difference
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Envelope

/-!
# Perron's method for nonlocal equations

The two steps of Perron's method for an elliptic nonlocal operator which preserves continuity. The
limit of subsolutions from below, in particular the upper envelope of their supremum, is a
subsolution. If the lower envelope `V` of a subsolution `U` is not a supersolution, then `U` can be
increased near a point to a larger subsolution.

## Main results

* `isNonlocalUpperSub_of_forall_exists`: stability of subsolutions under suprema and limits.
* `exists_isNonlocalUpperSub_bump`: the bump construction.
* `exists_isNonlocalViscSol_of_barriers`: existence from comparison and barriers.

## References

* M. G. Crandall, H. Ishii, P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), Section 4.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ}

open Classical in
/-- **Adding a constant to the test function.** On `B_{R/2}(x₀)` the operator changes by at most a
multiple of `|c|` if `c` is added inside `B_R(x₀)` only. -/
theorem IsNonlocalElliptic.piecewise_add_const_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x₀ x : E} {R : ℝ}
    (hx : x ∈ Ω) (hxR : x ∈ ball x₀ (R / 2)) {φ : E → ℝ} (hu : IntegrableWeighted σ u)
    (hφ : ContDiffOn ℝ 2 φ (ball x₀ R)) (hM : ∃ M, ∀ y ∈ ball x₀ R, |φ y| ≤ M) (c : ℝ) :
    I ((ball x₀ R).piecewise (fun y ↦ φ y + c) u) x ≤ I ((ball x₀ R).piecewise φ u) x +
      (2 - σ) * Lam * (2 * |c| * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) := by
  have hR : 0 < R / 2 := pos_of_mem_ball hxR
  have hxR' : x ∈ ball x₀ R := ball_subset_ball (by linarith) hxR
  obtain ⟨M, hM⟩ := hM
  have a1 := isNonlocalAdmissible_piecewise hσ0 hu isOpen_ball hxR' hφ ⟨M, hM⟩
  have a2 : IsNonlocalAdmissible σ ((ball x₀ R).piecewise (fun y ↦ φ y + c) u) x :=
    isNonlocalAdmissible_piecewise hσ0 hu isOpen_ball hxR' (hφ.add contDiffOn_const)
      ⟨M + |c|, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hM y hy) le_rfl)⟩
  have hg : (fun y ↦ (ball (0 : E) (R / 2))ᶜ.indicator (fun _ ↦ 2 * |c|) y * nlKernel d σ y) =
      (ball (0 : E) (R / 2))ᶜ.indicator fun y ↦ 2 * |c| * nlKernel d σ y := by
    funext y
    by_cases hy : y ∈ (ball (0 : E) (R / 2))ᶜ
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, zero_mul]
  have hdiff : ∀ y, (ball x₀ R).piecewise (fun y ↦ φ y + c) u y - (ball x₀ R).piecewise φ u y =
      (ball x₀ R).indicator (fun _ ↦ c) y := fun y ↦ by
    by_cases hy : y ∈ ball x₀ R
    · rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ hy, indicator_of_mem hy]
      ring
    · rw [piecewise_eq_of_notMem _ _ _ hy, piecewise_eq_of_notMem _ _ _ hy,
        indicator_of_notMem hy, sub_self]
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx a2 a1
    (g := (ball (0 : E) (R / 2))ᶜ.indicator fun _ ↦ 2 * |c|) (by
      rw [hg]
      exact (integrable_indicator_iff measurableSet_ball.compl).2
        ((integrableOn_compl_ball_kernel hd hσ0 hR).const_mul _))
    (fun y ↦ indicator_nonneg (fun _ _ ↦ by positivity) y) fun y ↦ by
      have e : secondDiff ((ball x₀ R).piecewise (fun y ↦ φ y + c) u) x y -
          secondDiff ((ball x₀ R).piecewise φ u) x y =
            (ball x₀ R).indicator (fun _ ↦ c) (x + y) + (ball x₀ R).indicator (fun _ ↦ c) (x - y) -
              2 * c := by
        have := hdiff x
        rw [indicator_of_mem hxR'] at this
        rw [← hdiff, ← hdiff, secondDiff, secondDiff]
        linarith
      rw [e]
      by_cases hy : y ∈ (ball (0 : E) (R / 2))ᶜ
      · rw [indicator_of_mem hy]
        have hi : ∀ z, (ball x₀ R).indicator (fun _ ↦ c) z ≤ c + |c| := fun z ↦ by
          by_cases hz : z ∈ ball x₀ R
          · rw [indicator_of_mem hz]
            linarith [abs_nonneg c]
          · rw [indicator_of_notMem hz]
            linarith [neg_abs_le c]
        linarith [hi (x + y), hi (x - y)]
      · have hy' : ‖y‖ < R / 2 := by simpa using hy
        rw [mem_ball] at hxR
        have b1 : x + y ∈ ball x₀ R := by
          have := dist_triangle (x + y) x x₀
          rw [dist_eq_norm (x + y) x, add_sub_cancel_left] at this
          rw [mem_ball]
          linarith
        have b2 : x - y ∈ ball x₀ R := by
          have := dist_triangle (x - y) x x₀
          rw [dist_eq_norm (x - y) x, sub_sub_cancel_left, norm_neg] at this
          rw [mem_ball]
          linarith
        rw [indicator_of_notMem hy, indicator_of_mem b1, indicator_of_mem b2]
        linarith
  rw [hg, integral_indicator measurableSet_ball.compl, integral_const_mul] at h1
  linarith

/-- **Stability of subsolutions from below.** Let `U` be above all the functions of a family of
subsolutions of `I w ≥ f`, and suppose that near every point of `Ω` the family takes values
arbitrarily close to `U` from below. Then `U` is a subsolution. This applies to the upper
semicontinuous envelope of a supremum, to maxima and to increasing limits. -/
theorem isNonlocalUpperSub_of_forall_exists (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hc : PreservesContinuity σ I Ω)
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) {F : Set (E → ℝ)} {U : E → ℝ}
    (hF : ∀ w ∈ F, IsNonlocalUpperSub σ I f Ω w) (hU : IntegrableWeighted σ U)
    (hUc : UpperSemicontinuousOn U Ω) (hle : ∀ w ∈ F, ∀ x, w x ≤ U x)
    (happ : ∀ x ∈ Ω, ∀ ε > 0, ∃ᶠ y in 𝓝 x, ∃ w ∈ F, U x - ε < w y) :
    IsNonlocalUpperSub σ I f Ω U := by
  classical
  refine ⟨hU, hUc, fun x₀ hx₀ N hN hxN hNΩ φ₀ hφ₀ hM₀ hφx hle₀ ↦ ?_⟩
  refine hI.le_of_forall_strict hd hσ0 hσ hl hlL hx₀ hU hN hxN hφ₀ hM₀ hle₀ ?_
  obtain ⟨R₀, hR₀, hRN⟩ := Metric.isOpen_iff.1 hN x₀ hxN
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  have hcl : closedBall x₀ R ⊆ N := (closedBall_subset_ball hR.2).trans hRN
  have hbN : ball x₀ R ⊆ N := ball_subset_closedBall.trans hcl
  have hR2 : 0 < R / 2 := half_pos hR.1
  obtain ⟨M, hM⟩ := hM₀
  set φ : E → ℝ := fun y ↦ φ₀ y + ‖y - x₀‖ ^ 2 with hφdef
  have hφN : ContDiffOn ℝ 2 φ N := hφ₀.add (contDiff_norm_sub_sq x₀).contDiffOn
  have hφM : ∃ M, ∀ y ∈ ball x₀ R, |φ y| ≤ M := by
    obtain ⟨B, hB⟩ := (contDiff_norm_sub_sq x₀).continuous.exists_abs_le_ball x₀ R
    exact ⟨M + B, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hM y (hbN hy)) (hB y hy))⟩
  have hφx₀ : φ x₀ = U x₀ := by simp [hφdef, hφx]
  have hφc : ContinuousAt φ x₀ := hφN.continuousOn.continuousAt (hN.mem_nhds hxN)
  -- points of the family close to the value of `U`
  have hseq : ∀ n : ℕ, ∃ y ∈ ball x₀ R, |φ y - φ x₀| < 1 / ((n : ℝ) + 1) ∧
      ∃ w ∈ F, U x₀ - 1 / ((n : ℝ) + 1) < w y := fun n ↦ by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h1 : ∀ᶠ y in 𝓝 x₀, |φ y - φ x₀| < 1 / ((n : ℝ) + 1) :=
      Metric.tendsto_nhds.1 hφc _ hn
    obtain ⟨y, ⟨w, hw⟩, hy⟩ :=
      ((happ x₀ hx₀ _ hn).and_eventually (h1.and (ball_mem_nhds x₀ hR.1))).exists
    exact ⟨y, hy.2, hy.1, w, hw⟩
  choose y hyR hyφ w hwF hwy using hseq
  have hmax : ∀ n, ∃ z ∈ closedBall x₀ R, IsMaxOn (fun t ↦ w n t + -φ t) (closedBall x₀ R) z :=
    fun n ↦ (((hF _ (hwF n)).2.1.mono (hcl.trans hNΩ)).add
      (hφN.continuousOn.mono hcl).neg.upperSemicontinuousOn).exists_isMaxOn
        ⟨x₀, mem_closedBall_self hR.1.le⟩ (isCompact_closedBall x₀ R)
  choose z hzR hz using hmax
  set c : ℕ → ℝ := fun n ↦ w n (z n) - φ (z n) with hcdef
  have hc1 : ∀ n : ℕ, -(2 * (1 / ((n : ℝ) + 1))) ≤ c n := fun n ↦ by
    have h1 := isMaxOn_iff.1 (hz n) (y n) (ball_subset_closedBall (hyR n))
    have h2 := (abs_lt.1 (hyφ n)).2
    simp only [hcdef]
    linarith [hwy n]
  have hc2 : ∀ n, c n ≤ -‖z n - x₀‖ ^ 2 := fun n ↦ by
    have h1 := hle _ (hwF n) (z n)
    have h2 := hle₀ _ (hcl (hzR n))
    simp only [hcdef, hφdef]
    linarith
  have hlim0 : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hzl : Tendsto z atTop (𝓝 x₀) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 : Tendsto (fun n ↦ ‖z n - x₀‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by positivity) (fun n ↦ by linarith [hc1 n, hc2 n]) hlim0
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2
  have hcl0 : Tendsto (fun n ↦ |c n|) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ abs_le.2 ⟨hc1 n, by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith [hc2 n, sq_nonneg ‖z n - x₀‖]⟩) hlim0
  -- the inequality along the sequence
  have hineq : ∀ᶠ n in atTop, f (z n) ≤ I ((ball x₀ R).piecewise φ U) (z n) +
      (2 - σ) * Lam * (2 * |c n| * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) := by
    filter_upwards [hzl.eventually (ball_mem_nhds x₀ hR2)] with n hn
    have hn' : z n ∈ ball x₀ R := ball_subset_ball (half_le_self hR.1.le) hn
    have hzΩ : z n ∈ Ω := hNΩ (hbN hn')
    have hφc2 : ContDiffOn ℝ 2 (fun t ↦ φ t + c n) (ball x₀ R) :=
      (hφN.mono hbN).add contDiffOn_const
    have hφcM : ∃ M, ∀ y ∈ ball x₀ R, |φ y + c n| ≤ M := by
      obtain ⟨M, hM⟩ := hφM
      exact ⟨M + |c n|, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hM y hy) le_rfl)⟩
    have h1 := (hF _ (hwF n)).2.2 (z n) hzΩ _ isOpen_ball hn' (hbN.trans hNΩ) (fun t ↦ φ t + c n)
      hφc2 hφcM (by simp [hcdef]) fun t ht ↦ by
        have := isMaxOn_iff.1 (hz n) t (ball_subset_closedBall ht)
        simp only [hcdef]
        linarith
    have h2 := hI.le_of_touch hσ.le hl hzΩ
      (isNonlocalAdmissible_piecewise hσ0 (hF _ (hwF n)).1 isOpen_ball hn' hφc2 hφcM)
      (isNonlocalAdmissible_piecewise hσ0 hU isOpen_ball hn' hφc2 hφcM) (fun t ↦ by
        by_cases ht : t ∈ ball x₀ R
        · rw [piecewise_eq_of_mem _ _ _ ht, piecewise_eq_of_mem _ _ _ ht]
        · rw [piecewise_eq_of_notMem _ _ _ ht, piecewise_eq_of_notMem _ _ _ ht]
          exact hle _ (hwF n) t)
      (by rw [piecewise_eq_of_mem _ _ _ hn', piecewise_eq_of_mem _ _ _ hn'])
    exact h1.trans (h2.trans (hI.piecewise_add_const_le hd hσ0 hσ hl hlL hzΩ hn hU
      (hφN.mono hbN) hφM (c n)))
  have hadm : IsNonlocalAdmissible σ ((ball x₀ R).piecewise φ U) x₀ :=
    isNonlocalAdmissible_piecewise hσ0 hU isOpen_ball (mem_ball_self hR.1) (hφN.mono hbN) hφM
  have hr := ((hc x₀ hx₀ _ hadm).tendsto.comp hzl).add (((hcl0.const_mul 2).mul_const
    (∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y)).const_mul ((2 - σ) * Lam))
  simp only [mul_zero, zero_mul, add_zero] at hr
  exact le_of_tendsto_of_tendsto ((hf.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hzl) hr hineq

open Classical in
/-- **Strict minima on small balls suffice**: the version of
`IsNonlocalElliptic.le_of_forall_strict` for functions touching from below. -/
theorem IsNonlocalElliptic.ge_of_forall_strict (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) {x : E} (hx : x ∈ Ω)
    {w φ : E → ℝ} (hw : IntegrableWeighted σ w) {N : Set E} (hN : IsOpen N) (hxN : x ∈ N)
    (hφ : ContDiffOn ℝ 2 φ N) (hM : ∃ M, ∀ y ∈ N, |φ y| ≤ M) (hwφ : ∀ y ∈ N, φ y ≤ w y) {a : ℝ}
    (ha : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      I ((ball x ρ).piecewise (fun y ↦ φ y - ‖y - x‖ ^ 2) w) x ≤ a) :
    I (N.piecewise φ w) x ≤ a := by
  have e : ∀ (S : Set E) (ψ : E → ℝ), (fun y ↦ -S.piecewise (fun y ↦ -ψ y) (fun y ↦ -w y) y) =
      S.piecewise ψ w := fun S ψ ↦ by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  have h1 := h.neg.le_of_forall_strict hd hσ0 hσ hl hlL hx hw.neg hN hxN hφ.neg
    (by simpa only [abs_neg] using hM) (fun y hy ↦ neg_le_neg (hwφ y hy)) (a := -a)
    (ha.mono fun ρ hρ ↦ by
      have e2 := e (ball x ρ) fun y ↦ φ y - ‖y - x‖ ^ 2
      have e3 : (fun y ↦ -(φ y - ‖y - x‖ ^ 2)) = fun y ↦ -φ y + ‖y - x‖ ^ 2 := by
        funext y
        ring
      rw [e3] at e2
      rw [e2]
      exact neg_le_neg hρ)
  rw [e] at h1
  exact neg_le_neg_iff.1 h1

/-- The maximum of two functions integrable against the weight. -/
theorem IntegrableWeighted.max {u v : E → ℝ} (hu : IntegrableWeighted σ u)
    (hv : IntegrableWeighted σ v) : IntegrableWeighted σ fun y ↦ max (u y) (v y) := by
  refine (hu.integrable.sup hv.integrable).congr (.of_forall fun y ↦ ?_)
  simp only [Pi.sup_apply]
  exact (max_mul_of_nonneg _ _ (weight_pos σ y).le).symm

/-- **The bump construction.** Let `U` be a subsolution of `I U ≥ f` and let `V ≤ U` be lower
semicontinuous, with values approached by those of `U`. If `V` is not a supersolution, then there is
a subsolution `w ≥ U`, `w ≠ U`, which agrees with `U` outside a compact subset of `Ω`. -/
theorem exists_isNonlocalUpperSub_bump (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hc : PreservesContinuity σ I Ω)
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) {U V : E → ℝ} (hU : IsNonlocalUpperSub σ I f Ω U)
    (hV : IntegrableWeighted σ V) (hVc : LowerSemicontinuousOn V Ω) (hVU : ∀ x, V x ≤ U x)
    (happ : ∀ x ∈ Ω, ∀ ε > 0, ∃ᶠ y in 𝓝 x, U y < V x + ε)
    (hnot : ¬ IsNonlocalLowerSuper σ I f Ω V) :
    ∃ w : E → ℝ, IsNonlocalUpperSub σ I f Ω w ∧ (∀ x, U x ≤ w x) ∧ (∃ x, U x < w x) ∧
      ∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∉ K, w x = U x := by
  classical
  have h1 : ∃ x₀ ∈ Ω, ∃ N : Set E, IsOpen N ∧ x₀ ∈ N ∧ N ⊆ Ω ∧ ∃ φ : E → ℝ, ContDiffOn ℝ 2 φ N ∧
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) ∧ φ x₀ = V x₀ ∧ (∀ y ∈ N, φ y ≤ V y) ∧
        f x₀ < I (N.piecewise φ V) x₀ := by
    by_contra! hcon
    exact hnot ⟨hV, hVc, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦
      hcon x hx N hN hxN hNΩ φ hφ hM hφx hle⟩
  obtain ⟨x₀, hx₀, N, hN, hxN, hNΩ, φ, hφ, hM, hφx, hle, hlt⟩ := h1
  obtain ⟨R₀, hR₀, hRN⟩ := Metric.isOpen_iff.1 hN x₀ hxN
  have h2 : ∃ᶠ ρ in 𝓝[>] (0 : ℝ),
      f x₀ < I ((ball x₀ ρ).piecewise (fun y ↦ φ y - ‖y - x₀‖ ^ 2) V) x₀ := fun hcon ↦
    absurd (hI.ge_of_forall_strict hd hσ0 hσ hl hlL hx₀ hV hN hxN hφ hM hle
      (hcon.mono fun ρ hρ ↦ not_lt.1 hρ)) (not_le.2 hlt)
  obtain ⟨R, hRlt, hR⟩ := (h2.and_eventually (Ioo_mem_nhdsGT hR₀)).exists
  have hbN : ball x₀ R ⊆ N := (ball_subset_ball hR.2.le).trans hRN
  have hR2 : 0 < R / 2 := half_pos hR.1
  obtain ⟨M, hM⟩ := hM
  set ψ : E → ℝ := fun y ↦ φ y - ‖y - x₀‖ ^ 2 with hψdef
  have hψN : ContDiffOn ℝ 2 ψ (ball x₀ R) :=
    (hφ.mono hbN).sub (contDiff_norm_sub_sq x₀).contDiffOn
  have hψM : ∃ M, ∀ y ∈ ball x₀ R, |ψ y| ≤ M := by
    obtain ⟨B, hB⟩ := (contDiff_norm_sub_sq x₀).continuous.exists_abs_le_ball x₀ R
    exact ⟨M + B, fun y hy ↦ (abs_sub _ _).trans (add_le_add (hM y (hbN hy)) (hB y hy))⟩
  have hx₀R : x₀ ∈ ball x₀ R := mem_ball_self hR.1
  have hψx₀ : ψ x₀ = V x₀ := by simp [hψdef, hφx]
  have hψV : ∀ y ∈ ball x₀ R, ψ y + ‖y - x₀‖ ^ 2 ≤ V y := fun y hy ↦ by
    simp only [hψdef]
    linarith [hle y (hbN hy)]
  -- the strict inequality persists near `x₀`
  set W := (ball x₀ R).piecewise ψ V with hW
  have hWadm : IsNonlocalAdmissible σ W x₀ :=
    isNonlocalAdmissible_piecewise hσ0 hV isOpen_ball hx₀R hψN hψM
  set κ : ℝ := (I W x₀ - f x₀) / 2 with hκ
  have hκ0 : 0 < κ := half_pos (sub_pos.2 hRlt)
  have hgc : ContinuousAt (fun x ↦ I W x - f x) x₀ :=
    (hc x₀ hx₀ W hWadm).sub (hf.continuousAt (hΩ.mem_nhds hx₀))
  obtain ⟨r₁, hr₁, hr₁κ⟩ := Metric.mem_nhds_iff.1
    (hgc.eventually (lt_mem_nhds (by linarith : κ < I W x₀ - f x₀)))
  set C₁ : ℝ := (2 - σ) * Lam * (2 * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by linarith) (hl.trans hlL))
    (mul_nonneg zero_le_two (integral_nonneg fun y ↦ nlKernel_nonneg σ y))
  set r : ℝ := min r₁ (R / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ hR2
  set δ : ℝ := min (r ^ 2 / 2) (κ / (C₁ + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ < r ^ 2 := (min_le_left _ _).trans_lt (half_lt_self (by positivity))
  have hδκ : C₁ * δ ≤ κ := by
    have h3 : δ * (C₁ + 1) ≤ κ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  have hrR : closedBall x₀ r ⊆ ball x₀ R :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR.1))
  -- the bump
  set P := (ball x₀ R).piecewise (fun y ↦ ψ y + δ) U with hP
  have hψδ : ContDiffOn ℝ 2 (fun y ↦ ψ y + δ) (ball x₀ R) := hψN.add contDiffOn_const
  have hψδM : ∃ M, ∀ y ∈ ball x₀ R, |ψ y + δ| ≤ M := by
    obtain ⟨B, hB⟩ := hψM
    exact ⟨B + |δ|, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hB y hy) le_rfl)⟩
  have hPin : ∀ y ∈ ball x₀ R, P y = ψ y + δ := fun y hy ↦ piecewise_eq_of_mem _ _ _ hy
  have hPout : ∀ y ∉ ball x₀ R, P y = U y := fun y hy ↦ piecewise_eq_of_notMem _ _ _ hy
  set w : E → ℝ := fun y ↦ max (U y) (P y) with hw
  have hUw : ∀ x, U x ≤ w x := fun x ↦ le_max_left _ _
  -- where the bump is active
  have hact : ∀ x, U x < P x → x ∈ ball x₀ r := fun x hx ↦ by
    have hxR : x ∈ ball x₀ R := by
      by_contra h
      exact absurd hx (by rw [hPout x h]; exact lt_irrefl _)
    rw [hPin x hxR] at hx
    have h3 := hψV x hxR
    rw [mem_ball, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le (by linarith [hVU x])
  have hwout : ∀ x ∉ closedBall x₀ r, w x = U x := fun x hx ↦
    max_eq_left (not_lt.1 fun h ↦ hx (ball_subset_closedBall (hact x h)))
  have hww : IntegrableWeighted σ w := hU.1.max
    (isNonlocalAdmissible_piecewise hσ0 hU.1 isOpen_ball hx₀R hψδ hψδM).weighted
  refine ⟨w, ⟨hww, fun x hx c hxc ↦ ?_, fun x hx N₁ hN₁ hxN₁ hN₁Ω φ₁ hφ₁ hM₁ hφ₁x hle₁ ↦ ?_⟩, hUw,
    ?_, closedBall x₀ r, hrR.trans (hbN.trans hNΩ), isCompact_closedBall x₀ r, hwout⟩
  · -- upper semicontinuity
    have h3 := hU.2.1 x hx c ((hUw x).trans_lt hxc)
    by_cases hxR : x ∈ ball x₀ R
    · have h4 : ContinuousAt (fun y ↦ ψ y + δ) x :=
        hψδ.continuousOn.continuousAt (isOpen_ball.mem_nhds hxR)
      have h5 : ψ x + δ < c := by
        rw [← hPin x hxR]
        exact (le_max_right _ _).trans_lt hxc
      have h6 := (h4.eventually (gt_mem_nhds h5)).and (isOpen_ball.mem_nhds hxR)
      filter_upwards [h3, mem_nhdsWithin_of_mem_nhds h6] with y hy1 hy2
      exact max_lt hy1 (by rw [hPin y hy2.2]; exact hy2.1)
    · have h4 : (closedBall x₀ r)ᶜ ∈ 𝓝 x :=
        isClosed_closedBall.isOpen_compl.mem_nhds fun h ↦ hxR (hrR h)
      filter_upwards [h3, mem_nhdsWithin_of_mem_nhds h4] with y hy1 hy2
      rwa [hwout y hy2]
  · -- the viscosity inequality
    have hT := isNonlocalAdmissible_piecewise hσ0 hww hN₁ hxN₁ hφ₁ hM₁
    rcases (hUw x).eq_or_lt with hxU | hxU
    · have h3 := hU.2.2 x hx N₁ hN₁ hxN₁ hN₁Ω φ₁ hφ₁ hM₁ (hφ₁x.trans hxU.symm)
        fun y hy ↦ (hUw y).trans (hle₁ y hy)
      refine h3.trans (hI.le_of_touch hσ.le hl hx
        (isNonlocalAdmissible_piecewise hσ0 hU.1 hN₁ hxN₁ hφ₁ hM₁) hT (fun y ↦ ?_) ?_)
      · by_cases hy : y ∈ N₁
        · rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ hy]
        · rw [piecewise_eq_of_notMem _ _ _ hy, piecewise_eq_of_notMem _ _ _ hy]
          exact hUw y
      · rw [piecewise_eq_of_mem _ _ _ hxN₁, piecewise_eq_of_mem _ _ _ hxN₁]
    · have hxP : U x < P x := by
        by_contra h
        exact absurd (max_eq_left (not_lt.1 h)) hxU.ne'
      have hxr := hact x hxP
      have hxR : x ∈ ball x₀ R := hrR (ball_subset_closedBall hxr)
      have hxR2 : x ∈ ball x₀ (R / 2) := ball_subset_ball (min_le_right _ _) hxr
      have h3 : κ < I W x - f x := hr₁κ (ball_subset_ball (min_le_left _ _) hxr)
      have h4 := hI.piecewise_add_const_le hd hσ0 hσ hl hlL hx hxR2 hV hψδ hψδM (-δ)
      simp only [add_neg_cancel_right, abs_neg, abs_of_pos hδ0] at h4
      have h5 := hI.le_of_touch hσ.le hl hx
        (isNonlocalAdmissible_piecewise hσ0 hV isOpen_ball hxR hψδ hψδM) hT (fun y ↦ ?_) ?_
      · have h6 : (2 - σ) * Lam * (2 * δ * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) =
            C₁ * δ := by
          rw [hC₁]
          ring
        rw [h6] at h4
        linarith
      · have h6 : (ball x₀ R).piecewise (fun y ↦ ψ y + δ) V y ≤ w y := by
          by_cases hy : y ∈ ball x₀ R
          · rw [piecewise_eq_of_mem _ _ _ hy, ← hPin y hy]
            exact le_max_right _ _
          · rw [piecewise_eq_of_notMem _ _ _ hy]
            exact (hVU y).trans (hUw y)
        by_cases hy : y ∈ N₁
        · rw [piecewise_eq_of_mem N₁ _ _ hy]
          exact h6.trans (hle₁ y hy)
        · rwa [piecewise_eq_of_notMem N₁ _ _ hy]
      · rw [piecewise_eq_of_mem _ _ _ hxR, piecewise_eq_of_mem _ _ _ hxN₁, hφ₁x, ← hPin x hxR]
        exact (max_eq_right hxP.le).symm
  · -- the bump is not trivial
    have h3 : ContinuousAt ψ x₀ := hψN.continuousOn.continuousAt (isOpen_ball.mem_nhds hx₀R)
    have h4 := (h3.eventually (lt_mem_nhds (by linarith : ψ x₀ - δ / 2 < ψ x₀))).and
      (isOpen_ball.mem_nhds hx₀R)
    obtain ⟨y, hy1, hy2, hyR⟩ := ((happ x₀ hx₀ (δ / 2) (by positivity)).and_eventually h4).exists
    refine ⟨y, lt_max_of_lt_right ?_⟩
    rw [hPin y hyR]
    linarith

/-! ### Existence -/

/-- Raising a subsolution outside `Ω` keeps the subsolution property. -/
theorem IsNonlocalUpperSub.of_le_of_eqOn (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) {w w' : E → ℝ} (h : IsNonlocalUpperSub σ I f Ω w)
    (hw' : IntegrableWeighted σ w') (hle : ∀ x, w x ≤ w' x) (heq : EqOn w w' Ω) :
    IsNonlocalUpperSub σ I f Ω w' := by
  classical
  refine ⟨hw', fun x hx c hc ↦ ?_, fun x hx N hN hxN hNΩ φ hφ hM hφx hφw ↦ ?_⟩
  · filter_upwards [h.2.1 x hx c ((hle x).trans_lt hc), self_mem_nhdsWithin] with y hy hyΩ
    rwa [← heq hyΩ]
  · refine (h.2.2 x hx N hN hxN hNΩ φ hφ hM (hφx.trans (heq hx).symm)
      fun y hy ↦ (hle y).trans (hφw y hy)).trans (hI.le_of_touch hσ hl hx
        (isNonlocalAdmissible_piecewise hσ0 h.1 hN hxN hφ hM)
        (isNonlocalAdmissible_piecewise hσ0 hw' hN hxN hφ hM) (fun y ↦ ?_) ?_)
    · by_cases hy : y ∈ N
      · rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ hy]
      · rw [piecewise_eq_of_notMem _ _ _ hy, piecewise_eq_of_notMem _ _ _ hy]
        exact hle y
    · rw [piecewise_eq_of_mem _ _ _ hxN, piecewise_eq_of_mem _ _ _ hxN]

/-- Bounded measurable functions are integrable against the weight. -/
theorem integrableWeighted_of_abs_le (hσ : 0 < σ) {w : E → ℝ} (hw : AEStronglyMeasurable w volume)
    {B : ℝ} (hB : ∀ x, |w x| ≤ B) : IntegrableWeighted σ w :=
  (integrableWeighted_const hσ B).mono hw fun y ↦ (hB y).trans (le_abs_self B)

/-- **Perron's method.** Let `I` be elliptic and preserve continuity, let `f` be continuous in the
open set `Ω` and `g` continuous and bounded. Suppose that the comparison principle holds, and that
at each point outside `Ω` there are bounded continuous sub- and supersolutions below and above `g`
outside `Ω`, with values close to `g` at the point. Then `I u = f` in `Ω`, `u = g` outside `Ω`, has
a bounded continuous viscosity solution. -/
theorem exists_isNonlocalViscSol_of_barriers (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hc : PreservesContinuity σ I Ω)
    (hΩ : IsOpen Ω) (hne : ∃ b, b ∉ Ω) (hf : ContinuousOn f Ω) {g : E → ℝ} (hg : Continuous g)
    {B : ℝ} (hgB : ∀ x, |g x| ≤ B)
    (hcomp : ∀ u v : E → ℝ, IsNonlocalUpperSub σ I f Ω u → IsNonlocalLowerSuper σ I f Ω v →
      UpperSemicontinuous u → LowerSemicontinuous v → (∀ x ∉ Ω, u x ≤ v x) → ∀ x, u x ≤ v x)
    (hlow : ∀ b ∉ Ω, ∀ ε > 0, ∃ w : E → ℝ, IsNonlocalUpperSub σ I f Ω w ∧ Continuous w ∧
      (∃ M, ∀ x, |w x| ≤ M) ∧ (∀ x ∉ Ω, w x ≤ g x) ∧ g b - ε ≤ w b)
    (hup : ∀ b ∉ Ω, ∀ ε > 0, ∃ w : E → ℝ, IsNonlocalLowerSuper σ I f Ω w ∧ Continuous w ∧
      (∃ M, ∀ x, |w x| ≤ M) ∧ (∀ x ∉ Ω, g x ≤ w x) ∧ w b ≤ g b + ε) :
    ∃ u : E → ℝ, Continuous u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ IsNonlocalViscSol σ I f Ω u ∧
      ∀ x ∉ Ω, u x = g x := by
  classical
  set S : Set (E → ℝ) :=
    {w | IsNonlocalUpperSub σ I f Ω w ∧ UpperSemicontinuous w ∧ ∀ x ∉ Ω, w x = g x} with hS
  -- subsolutions below `g` outside `Ω` give elements of the class
  have hglue : ∀ w : E → ℝ, IsNonlocalUpperSub σ I f Ω w → Continuous w → (∃ M, ∀ x, |w x| ≤ M) →
      (∀ x ∉ Ω, w x ≤ g x) → Ω.piecewise w g ∈ S := fun w hw hwc ⟨M, hM⟩ hwg ↦ by
    have hle : ∀ x, w x ≤ Ω.piecewise w g x := fun x ↦ by
      by_cases hx : x ∈ Ω
      · rw [piecewise_eq_of_mem _ _ _ hx]
      · rw [piecewise_eq_of_notMem _ _ _ hx]
        exact hwg x hx
    have hbd : ∀ x, |Ω.piecewise w g x| ≤ max M B := fun x ↦ by
      by_cases hx : x ∈ Ω
      · rw [piecewise_eq_of_mem _ _ _ hx]
        exact (hM x).trans (le_max_left _ _)
      · rw [piecewise_eq_of_notMem _ _ _ hx]
        exact (hgB x).trans (le_max_right _ _)
    have hint : IntegrableWeighted σ (Ω.piecewise w g) := integrableWeighted_of_abs_le hσ0
      (aestronglyMeasurable_piecewise hΩ.measurableSet hwc.continuousOn
        hg.aestronglyMeasurable) hbd
    refine ⟨hw.of_le_of_eqOn hσ0 hσ.le hl hI hint hle fun x hx ↦
      (piecewise_eq_of_mem _ _ _ hx).symm, fun x c hxc ↦ ?_,
        fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx⟩
    have h1 : ∀ᶠ y in 𝓝 x, w y < c :=
      hwc.continuousAt.eventually (gt_mem_nhds ((hle x).trans_lt hxc))
    by_cases hx : x ∈ Ω
    · filter_upwards [h1, hΩ.mem_nhds hx] with y hy hyΩ
      rwa [piecewise_eq_of_mem _ _ _ hyΩ]
    · have hxc : Ω.piecewise w g x < c := hxc
      rw [piecewise_eq_of_notMem _ _ _ hx] at hxc
      filter_upwards [h1, hg.continuousAt.eventually (gt_mem_nhds hxc)] with y hy1 hy2
      by_cases hy : y ∈ Ω
      · rwa [piecewise_eq_of_mem _ _ _ hy]
      · rwa [piecewise_eq_of_notMem _ _ _ hy]
  have hSup : ∀ v : E → ℝ, IsNonlocalLowerSuper σ I f Ω v → Continuous v → (∀ x ∉ Ω, g x ≤ v x) →
      ∀ w ∈ S, ∀ x, w x ≤ v x := fun v hv hvc hgv w hw ↦
    hcomp w v hw.1 hv hw.2.1 hvc.lowerSemicontinuous fun x hx ↦ (hw.2.2 x hx).trans_le (hgv x hx)
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨w₀, hw₀, hw₀c, ⟨M₀, hM₀⟩, hw₀g, -⟩ := hlow b₀ hb₀ 1 one_pos
  obtain ⟨v₀, hv₀, hv₀c, ⟨M₁, hM₁⟩, hv₀g, -⟩ := hup b₀ hb₀ 1 one_pos
  have hw₀S := hglue w₀ hw₀ hw₀c ⟨M₀, hM₀⟩ hw₀g
  have : Nonempty S := ⟨⟨_, hw₀S⟩⟩
  -- the supremum of the class
  set F : E → ℝ := fun x ↦ ⨆ w : S, w.1 x with hF
  have hbdd : ∀ x, BddAbove (range fun w : S ↦ w.1 x) := fun x ↦
    ⟨M₁, by rintro _ ⟨w, rfl⟩; exact (hSup v₀ hv₀ hv₀c hv₀g w.1 w.2 x).trans (abs_le.1 (hM₁ x)).2⟩
  have hleF : ∀ w ∈ S, ∀ x, w x ≤ F x := fun w hw x ↦ le_ciSup (hbdd x) ⟨w, hw⟩
  have hFle : ∀ v : E → ℝ, IsNonlocalLowerSuper σ I f Ω v → Continuous v → (∀ x ∉ Ω, g x ≤ v x) →
      ∀ x, F x ≤ v x := fun v hv hvc hgv x ↦ ciSup_le fun w ↦ hSup v hv hvc hgv w.1 w.2 x
  have hFM : ∀ x, F x ≤ M₁ := fun x ↦ (hFle v₀ hv₀ hv₀c hv₀g x).trans (abs_le.1 (hM₁ x)).2
  have hFm : ∀ x, -max M₀ B ≤ F x := fun x ↦ by
    refine le_trans ?_ (hleF _ hw₀S x)
    by_cases hx : x ∈ Ω
    · rw [piecewise_eq_of_mem _ _ _ hx]
      linarith [(abs_le.1 (hM₀ x)).1, le_max_left M₀ B]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      linarith [(abs_le.1 (hgB x)).1, le_max_right M₀ B]
  have hFg : ∀ x ∉ Ω, F x = g x := fun x hx ↦ by
    simp only [hF]
    rw [iSup_congr fun w : S ↦ w.2.2.2 x hx, ciSup_const]
  -- its envelopes
  set U : E → ℝ := fun x ↦ limsup F (𝓝 x) with hU
  set V : E → ℝ := fun x ↦ liminf F (𝓝 x) with hV
  have hUc : UpperSemicontinuous U := upperSemicontinuous_limsup_nhds hFm hFM
  have hVc : LowerSemicontinuous V := lowerSemicontinuous_liminf_nhds hFm hFM
  have hFU : ∀ x, F x ≤ U x := le_limsup_nhds hFM
  have hVF : ∀ x, V x ≤ F x := liminf_nhds_le hFm
  have hUM : ∀ x, U x ≤ M₁ := fun x ↦ limsup_nhds_le hFm (.of_forall hFM)
  have hVm : ∀ x, -max M₀ B ≤ V x := fun x ↦ le_liminf_nhds hFM (.of_forall hFm)
  have hUb : ∀ x, |U x| ≤ max (max M₀ B) M₁ := fun x ↦ abs_le.2
    ⟨by linarith [hFm x, hFU x, le_max_left (max M₀ B) M₁], (hUM x).trans (le_max_right _ _)⟩
  have hVb : ∀ x, |V x| ≤ max (max M₀ B) M₁ := fun x ↦ abs_le.2
    ⟨by linarith [hVm x, le_max_left (max M₀ B) M₁],
      ((hVF x).trans (hFM x)).trans (le_max_right _ _)⟩
  have hUg : ∀ x ∉ Ω, U x = g x := fun x hx ↦ by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ((hFg x hx).symm.trans_le (hFU x))
    obtain ⟨v, hv, hvc, -, hvg, hvx⟩ := hup x hx (ε / 2) (by positivity)
    refine limsup_nhds_le hFm ?_
    filter_upwards [hvc.continuousAt.eventually (gt_mem_nhds (by linarith : v x < g x + ε))]
      with y hy
    exact (hFle v hv hvc hvg y).trans hy.le
  have hVg : ∀ x ∉ Ω, V x = g x := fun x hx ↦ by
    refine le_antisymm ((hVF x).trans_eq (hFg x hx)) (le_of_forall_pos_sub_le fun ε hε ↦ ?_)
    obtain ⟨w, hw, hwc, hwM, hwg, hwx⟩ := hlow x hx (ε / 2) (by positivity)
    refine le_liminf_nhds hFM ?_
    filter_upwards [hwc.continuousAt.eventually (lt_mem_nhds (by linarith : g x - ε < w x)),
      hg.continuousAt.eventually (lt_mem_nhds (by linarith : g x - ε < g x))] with y hy1 hy2
    refine le_trans ?_ (hleF _ (hglue w hw hwc hwM hwg) y)
    by_cases hy : y ∈ Ω
    · rw [piecewise_eq_of_mem _ _ _ hy]
      exact hy1.le
    · rw [piecewise_eq_of_notMem _ _ _ hy]
      exact hy2.le
  have hUw : IntegrableWeighted σ U :=
    integrableWeighted_of_abs_le hσ0 hUc.measurable.aestronglyMeasurable hUb
  have hVw : IntegrableWeighted σ V :=
    integrableWeighted_of_abs_le hσ0 hVc.measurable.aestronglyMeasurable hVb
  -- the upper envelope is a subsolution, so it belongs to the class
  have hUsub : IsNonlocalUpperSub σ I f Ω U := by
    refine isNonlocalUpperSub_of_forall_exists hd hσ0 hσ hl hlL hI hc hΩ hf (F := S)
      (fun w hw ↦ hw.1) hUw (hUc.upperSemicontinuousOn Ω)
      (fun w hw x ↦ (hleF w hw x).trans (hFU x)) fun x _ ε hε ↦ ?_
    refine (frequently_lt_of_lt_limsup_nhds hFm (sub_lt_self (U x) hε)).mono fun y hy ↦ ?_
    obtain ⟨w, hw⟩ := exists_lt_of_lt_ciSup hy
    exact ⟨w.1, w.2, hw⟩
  have hUS : U ∈ S := ⟨hUsub, hUc, hUg⟩
  have hUF : ∀ x, U x ≤ F x := hleF U hUS
  -- the lower envelope is a supersolution
  have hVsup : IsNonlocalLowerSuper σ I f Ω V := by
    by_contra hnot
    obtain ⟨w, hw, hwU, ⟨x, hx⟩, K, hKΩ, hK, hwK⟩ := exists_isNonlocalUpperSub_bump hd hσ0 hσ hl hlL
      hI hc hΩ hf hUsub hVw (hVc.lowerSemicontinuousOn Ω) (fun x ↦ (hVF x).trans (hFU x))
      (fun x _ ε hε ↦ (frequently_lt_of_liminf_nhds_lt hFM (lt_add_of_pos_right (V x) hε)).mono
        fun y hy ↦ (hUF y).trans_lt hy) hnot
    have hwS : w ∈ S := by
      refine ⟨hw, fun y c hyc ↦ ?_, fun y hy ↦ (hwK y fun h ↦ hy (hKΩ h)).trans (hUg y hy)⟩
      by_cases hy : y ∈ Ω
      · have := hw.2.1 y hy c hyc
        rwa [hΩ.nhdsWithin_eq hy] at this
      · have h1 : Kᶜ ∈ 𝓝 y := hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (hKΩ h)
        filter_upwards [hUc y c ((hwU y).trans_lt hyc), h1] with z hz1 hz2
        rwa [hwK z hz2]
    exact absurd ((hleF w hwS x).trans (hFU x)) (not_le.2 hx)
  -- the envelopes agree
  have hUV : U = V := funext fun x ↦ le_antisymm
    (hcomp U V hUsub hVsup hUc hVc (fun y hy ↦ ((hUg y hy).trans (hVg y hy).symm).le) x)
    ((hVF x).trans (hFU x))
  refine ⟨U, continuous_iff_lower_upperSemicontinuous.2 ⟨hUV ▸ hVc, hUc⟩, ⟨_, hUb⟩,
    isNonlocalViscSol_iff.2 ⟨hUsub, hUV ▸ hVsup⟩, hUg⟩

end EllipticRegularity
