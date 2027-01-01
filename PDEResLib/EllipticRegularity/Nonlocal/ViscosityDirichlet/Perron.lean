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
  have hsub : ball x (R / 2) ⊆ ball x₀ R := ball_subset_ball' (by linarith [mem_ball.1 hxR])
  have hxR' : x ∈ ball x₀ R := hsub (mem_ball_self hR)
  have hdiff (y : E) (hy : y ∈ ball x₀ R) : (ball x₀ R).piecewise (fun y ↦ φ y + c) u y -
      (ball x₀ R).piecewise φ u y = c := by
    rw [piecewise_eq_of_mem _ _ _ hy, piecewise_eq_of_mem _ _ _ hy, add_sub_cancel_left]
  refine h.le_add_integral_compl_ball hd hσ0 hσ hl hlL hx
    (isNonlocalAdmissible_piecewise hσ0 hu isOpen_ball hxR' (hφ.add contDiffOn_const)
      (exists_abs_add_le hM ⟨|c|, fun _ _ ↦ le_rfl⟩))
    (isNonlocalAdmissible_piecewise hσ0 hu isOpen_ball hxR' hφ hM) hR (abs_nonneg c)
    (fun y hy ↦ by rw [hdiff y (hsub hy), hdiff x hxR']) fun y ↦ ?_
  rw [hdiff x hxR']
  by_cases hy : y ∈ ball x₀ R
  · linarith [hdiff y hy, abs_nonneg c]
  · rw [piecewise_eq_of_notMem _ _ _ hy, piecewise_eq_of_notMem _ _ _ hy]
    linarith [neg_abs_le c]

open Classical in
/-- **Monotonicity in the values outside the region of the test function.** -/
theorem IsNonlocalElliptic.piecewise_le_piecewise (h : IsNonlocalElliptic σ lam Lam Ω I)
    (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam) {x : E} (hx : x ∈ Ω) {w w' φ : E → ℝ}
    (hw : IntegrableWeighted σ w) (hw' : IntegrableWeighted σ w') {N : Set E} (hN : IsOpen N)
    (hxN : x ∈ N) (hφ : ContDiffOn ℝ 2 φ N) (hM : ∃ M, ∀ y ∈ N, |φ y| ≤ M)
    (hle : ∀ y, w y ≤ w' y) : I (N.piecewise φ w) x ≤ I (N.piecewise φ w') x :=
  h.le_of_touch hσ hl hx (isNonlocalAdmissible_piecewise hσ0 hw hN hxN hφ hM)
    (isNonlocalAdmissible_piecewise hσ0 hw' hN hxN hφ hM)
    (piecewise_mono (fun _ _ ↦ le_rfl) fun y _ ↦ hle y) (by simp [hxN])

/-- **Touching points along a family.** Let `φ` touch `U` from above at `x₀` with a quadratic gap,
and let the functions of the family `F` be below `U`, with values approaching `U(x₀)` near `x₀`.
Then there are `wₙ ∈ F`, points `zₙ → x₀` and constants `cₙ → 0` such that `φ + cₙ` touches `wₙ`
from above at `zₙ`. -/
theorem exists_tendsto_touch_of_frequently {F : Set (E → ℝ)} {U φ : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hF : ∀ w ∈ F, UpperSemicontinuousOn w (closedBall x₀ R))
    (hle : ∀ w ∈ F, ∀ x, w x ≤ U x) (happ : ∀ ε > 0, ∃ᶠ y in 𝓝 x₀, ∃ w ∈ F, U x₀ - ε < w y)
    (hφ : ContinuousOn φ (closedBall x₀ R)) (hφx : φ x₀ = U x₀)
    (hφU : ∀ y ∈ closedBall x₀ R, U y + ‖y - x₀‖ ^ 2 ≤ φ y) :
    ∃ (w : ℕ → E → ℝ) (z : ℕ → E) (c : ℕ → ℝ), (∀ n, w n ∈ F) ∧ Tendsto z atTop (𝓝 x₀) ∧
      Tendsto c atTop (𝓝 0) ∧ (∀ n, φ (z n) + c n = w n (z n)) ∧
        ∀ n, ∀ y ∈ closedBall x₀ R, w n y ≤ φ y + c n := by
  have hφc : ContinuousAt φ x₀ := hφ.continuousAt (closedBall_mem_nhds x₀ hR)
  -- points of the family close to the value of `U`
  have hseq (n : ℕ) : ∃ y ∈ closedBall x₀ R, |φ y - φ x₀| < 1 / ((n : ℝ) + 1) ∧
      ∃ w ∈ F, U x₀ - 1 / ((n : ℝ) + 1) < w y := by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨y, ⟨w, hw⟩, hy⟩ := ((happ _ hn).and_eventually
      ((Metric.tendsto_nhds.1 hφc _ hn).and (closedBall_mem_nhds x₀ hR))).exists
    exact ⟨y, hy.2, hy.1, w, hw⟩
  choose y hyR hyφ w hwF hwy using hseq
  have hmax (n : ℕ) : ∃ z ∈ closedBall x₀ R,
      IsMaxOn (fun t ↦ w n t + -φ t) (closedBall x₀ R) z :=
    ((hF _ (hwF n)).add hφ.neg.upperSemicontinuousOn).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hR.le⟩ (isCompact_closedBall x₀ R)
  choose z hzR hz using hmax
  have hc1 (n : ℕ) : -(2 * (1 / ((n : ℝ) + 1))) ≤ w n (z n) - φ (z n) := by
    linarith [isMaxOn_iff.1 (hz n) (y n) (hyR n), (abs_lt.1 (hyφ n)).2, hwy n]
  have hc2 (n : ℕ) : w n (z n) - φ (z n) ≤ -‖z n - x₀‖ ^ 2 := by
    linarith [hle _ (hwF n) (z n), hφU _ (hzR n)]
  have hlim0 : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨w, z, fun n ↦ w n (z n) - φ (z n), hwF, tendsto_iff_norm_sub_tendsto_zero.2 ?_, ?_,
    fun n ↦ add_sub_cancel _ _, fun n t ht ↦ by linarith [isMaxOn_iff.1 (hz n) t ht]⟩
  · have h1 : Tendsto (fun n ↦ ‖z n - x₀‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by positivity) (fun n ↦ by linarith [hc1 n, hc2 n]) hlim0
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim0.neg) tendsto_const_nhds
      hc1 fun n ↦ (hc2 n).trans (neg_nonpos.2 (by positivity))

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
  refine hI.isNonlocalUpperSub_of_forall_strict hd hσ0 hσ hl hlL hU hUc
    fun x₀ hx₀ R hR hcl φ hφ hφc hφM hφx hleφ ↦ ?_
  obtain ⟨w, z, c, hwF, hzl, hc0, hwz, hwφ⟩ := exists_tendsto_touch_of_frequently hR
    (fun w hw ↦ (hF w hw).2.1.mono hcl) hle (happ x₀ hx₀) hφc hφx hleφ
  -- the inequality along the sequence
  have hineq : ∀ᶠ n in atTop, f (z n) ≤ I ((ball x₀ R).piecewise φ U) (z n) +
      (2 - σ) * Lam * (2 * |c n| * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) := by
    filter_upwards [hzl.eventually (ball_mem_nhds x₀ (half_pos hR))] with n hn
    have hn' : z n ∈ ball x₀ R := ball_subset_ball (half_le_self hR.le) hn
    have hbΩ : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hcl
    have hφc : ContDiffOn ℝ 2 (fun t ↦ φ t + c n) (ball x₀ R) := hφ.add contDiffOn_const
    have hφcM : ∃ M, ∀ y ∈ ball x₀ R, |φ y + c n| ≤ M :=
      exists_abs_add_le hφM ⟨|c n|, fun _ _ ↦ le_rfl⟩
    exact ((hF _ (hwF n)).2.2 (z n) (hbΩ hn') _ isOpen_ball hn' hbΩ (fun t ↦ φ t + c n) hφc hφcM
      (hwz n) fun t ht ↦ hwφ n t (ball_subset_closedBall ht)).trans
        ((hI.piecewise_le_piecewise hσ0 hσ.le hl (hbΩ hn') (hF _ (hwF n)).1 hU isOpen_ball hn' hφc
          hφcM (hle _ (hwF n))).trans
            (hI.piecewise_add_const_le hd hσ0 hσ hl hlL (hbΩ hn') hn hU hφ hφM (c n)))
  have hr := ((hc x₀ hx₀ _ (isNonlocalAdmissible_piecewise hσ0 hU isOpen_ball (mem_ball_self hR)
    hφ hφM)).tendsto.comp hzl).add (((hc0.abs.const_mul 2).mul_const
      (∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y)).const_mul ((2 - σ) * Lam))
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hr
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
  have h1 := h.neg.le_of_forall_strict hd hσ0 hσ hl hlL hx hw.neg hN hxN hφ.neg
    (by simpa only [abs_neg] using hM) (fun y hy ↦ neg_le_neg (hwφ y hy)) (a := -a)
    (ha.mono fun ρ hρ ↦ by
      rw [neg_piecewise_neg]
      simpa only [neg_add, neg_neg, ← sub_eq_add_neg] using neg_le_neg hρ)
  rw [neg_piecewise_neg] at h1
  simpa only [neg_neg, neg_le_neg_iff] using h1

/-- The maximum of two functions integrable against the weight. -/
theorem IntegrableWeighted.max {u v : E → ℝ} (hu : IntegrableWeighted σ u)
    (hv : IntegrableWeighted σ v) : IntegrableWeighted σ fun y ↦ max (u y) (v y) := by
  refine (hu.integrable.sup hv.integrable).congr (.of_forall fun y ↦ ?_)
  simp only [Pi.sup_apply]
  exact (max_mul_of_nonneg _ _ (weight_pos σ y).le).symm

open Classical in
/-- **A strict test function where a function is not a supersolution**: on some ball `B_R(x₀) ⊆ Ω`
there is a test function below `V`, with a quadratic gap and equality at `x₀`, for which the
supersolution inequality fails at `x₀`. -/
theorem exists_strict_test_of_not_isNonlocalLowerSuper (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) {V : E → ℝ}
    (hV : IntegrableWeighted σ V) (hVc : LowerSemicontinuousOn V Ω)
    (hnot : ¬ IsNonlocalLowerSuper σ I f Ω V) :
    ∃ (x₀ : E) (R : ℝ) (ψ : E → ℝ), 0 < R ∧ ball x₀ R ⊆ Ω ∧ ContDiffOn ℝ 2 ψ (ball x₀ R) ∧
      (∃ M, ∀ y ∈ ball x₀ R, |ψ y| ≤ M) ∧ ψ x₀ = V x₀ ∧
      (∀ y ∈ ball x₀ R, ψ y + ‖y - x₀‖ ^ 2 ≤ V y) ∧ f x₀ < I ((ball x₀ R).piecewise ψ V) x₀ := by
  simp only [IsNonlocalLowerSuper, hV, hVc, true_and] at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, N, hN, hxN, hNΩ, φ, hφ, ⟨M, hM⟩, hφx, hle, hlt⟩ := hnot
  obtain ⟨R₀, hR₀, hRN⟩ := Metric.isOpen_iff.1 hN x₀ hxN
  have h2 : ∃ᶠ ρ in 𝓝[>] (0 : ℝ),
      f x₀ < I ((ball x₀ ρ).piecewise (fun y ↦ φ y - ‖y - x₀‖ ^ 2) V) x₀ := fun hcon ↦
    absurd (hI.ge_of_forall_strict hd hσ0 hσ hl hlL hx₀ hV hN hxN hφ ⟨M, hM⟩ hle
      (hcon.mono fun ρ hρ ↦ not_lt.1 hρ)) (not_le.2 hlt)
  obtain ⟨R, hRlt, hR⟩ := (h2.and_eventually (Ioo_mem_nhdsGT hR₀)).exists
  have hbN : ball x₀ R ⊆ N := (ball_subset_ball hR.2.le).trans hRN
  refine ⟨x₀, R, fun y ↦ φ y - ‖y - x₀‖ ^ 2, hR.1, hbN.trans hNΩ,
    (hφ.mono hbN).sub (contDiff_norm_sub_sq x₀).contDiffOn, ?_, by simp [hφx],
    fun y hy ↦ (sub_add_cancel _ _).trans_le (hle y (hbN hy)), hRlt⟩
  simpa only [← sub_eq_add_neg] using exists_abs_add_le ⟨M, fun y hy ↦ hM y (hbN hy)⟩
    (Continuous.exists_abs_le_ball (φ := fun y ↦ -‖y - x₀‖ ^ 2) (by fun_prop) x₀ R)

open Classical in
/-- **The strict inequality for a raised test function**: if `I W > f` at `x₀` for the test
configuration `W` of `ψ` on `B_R(x₀)`, then `f ≤ I(·)` near `x₀` for the test function `ψ + δ` with
small `δ`. -/
theorem IsNonlocalElliptic.exists_le_piecewise_add_const (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hc : PreservesContinuity σ I Ω) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) {V ψ : E → ℝ} {x₀ : E}
    {R : ℝ} (hR : 0 < R) (hRΩ : ball x₀ R ⊆ Ω) (hV : IntegrableWeighted σ V)
    (hψ : ContDiffOn ℝ 2 ψ (ball x₀ R)) (hM : ∃ M, ∀ y ∈ ball x₀ R, |ψ y| ≤ M)
    (hlt : f x₀ < I ((ball x₀ R).piecewise ψ V) x₀) :
    ∃ r δ : ℝ, 0 < r ∧ r < R ∧ 0 < δ ∧ δ < r ^ 2 ∧ ∀ x ∈ ball x₀ r,
      f x ≤ I ((ball x₀ R).piecewise (fun y ↦ ψ y + δ) V) x := by
  have hx₀ := hRΩ (mem_ball_self hR)
  set W := (ball x₀ R).piecewise ψ V
  obtain ⟨κ, hκ0, hκ⟩ := exists_between (sub_pos.2 hlt)
  have hgc : ContinuousAt (fun x ↦ I W x - f x) x₀ :=
    (hc x₀ hx₀ W (isNonlocalAdmissible_piecewise hσ0 hV isOpen_ball (mem_ball_self hR) hψ hM)).sub
      (hf.continuousAt (hΩ.mem_nhds hx₀))
  obtain ⟨r₁, hr₁, hr₁κ⟩ := Metric.mem_nhds_iff.1 (hgc.eventually (lt_mem_nhds hκ))
  set C₁ : ℝ := (2 - σ) * Lam * (2 * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by linarith) (hl.trans hlL))
    (mul_nonneg zero_le_two (integral_nonneg fun y ↦ nlKernel_nonneg σ y))
  have hr0 : 0 < min r₁ (R / 2) := lt_min hr₁ (half_pos hR)
  obtain ⟨δ, hδ0, hδ⟩ := exists_between
    (show 0 < min (min r₁ (R / 2) ^ 2) (κ / (C₁ + 1)) by positivity)
  obtain ⟨hδr, hδκ⟩ := lt_min_iff.1 hδ
  rw [lt_div_iff₀ (by positivity)] at hδκ
  refine ⟨_, δ, hr0, (min_le_right _ _).trans_lt (half_lt_self hR), hδ0, hδr, fun x hx ↦ ?_⟩
  have hxR2 : x ∈ ball x₀ (R / 2) := ball_subset_ball (min_le_right _ _) hx
  have h3 : κ < I W x - f x := hr₁κ (ball_subset_ball (min_le_left _ _) hx)
  have h4 := hI.piecewise_add_const_le hd hσ0 hσ hl hlL
    (hRΩ (ball_subset_ball (half_le_self hR.le) hxR2)) hxR2 hV (hψ.add contDiffOn_const)
      (exists_abs_add_le hM ⟨|δ|, fun _ _ ↦ le_rfl⟩) (-δ)
  simp only [add_neg_cancel_right, abs_neg, abs_of_pos hδ0] at h4
  have h5 : (2 - σ) * Lam * (2 * δ * ∫ y in (ball (0 : E) (R / 2))ᶜ, nlKernel d σ y) = C₁ * δ := by
    rw [hC₁]; ring
  linarith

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
  obtain ⟨x₀, R, ψ, hR, hRΩ, hψ, hψM, hψx₀, hψV, hlt⟩ :=
    exists_strict_test_of_not_isNonlocalLowerSuper hd hσ0 hσ hl hlL hI hV hVc hnot
  obtain ⟨r, δ, hr0, hrR', hδ0, hδr, hIδ⟩ :=
    hI.exists_le_piecewise_add_const hd hσ0 hσ hl hlL hc hΩ hf hR hRΩ hV hψ hψM hlt
  have hx₀R : x₀ ∈ ball x₀ R := mem_ball_self hR
  have hrR : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball hrR'
  -- the bump
  set P := (ball x₀ R).piecewise (fun y ↦ ψ y + δ) U with hP
  have hψδ : ContDiffOn ℝ 2 (fun y ↦ ψ y + δ) (ball x₀ R) := hψ.add contDiffOn_const
  have hψδM : ∃ M, ∀ y ∈ ball x₀ R, |ψ y + δ| ≤ M :=
    exists_abs_add_le hψM ⟨|δ|, fun _ _ ↦ le_rfl⟩
  have hPin (y : E) (hy : y ∈ ball x₀ R) : P y = ψ y + δ := piecewise_eq_of_mem _ _ _ hy
  set w : E → ℝ := fun y ↦ max (U y) (P y) with hw
  have hUw (x : E) : U x ≤ w x := le_max_left _ _
  -- where the bump is active
  have hact (x : E) (hx : U x < P x) : x ∈ ball x₀ r := by
    have hxR : x ∈ ball x₀ R := by
      by_contra h
      exact hx.ne (piecewise_eq_of_notMem _ _ _ h).symm
    rw [hPin x hxR] at hx
    rw [mem_ball_iff_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le (by linarith [hVU x, hψV x hxR])
  have hwout (x : E) (hx : x ∉ closedBall x₀ r) : w x = U x :=
    max_eq_left (not_lt.1 fun h ↦ hx (ball_subset_closedBall (hact x h)))
  have hww : IntegrableWeighted σ w := hU.1.max
    (isNonlocalAdmissible_piecewise hσ0 hU.1 isOpen_ball hx₀R hψδ hψδM).weighted
  refine ⟨w, ⟨hww, fun x hx c hxc ↦ ?_, fun x hx N₁ hN₁ hxN₁ hN₁Ω φ₁ hφ₁ hM₁ hφ₁x hle₁ ↦ ?_⟩, hUw,
    ?_, closedBall x₀ r, hrR.trans hRΩ, isCompact_closedBall x₀ r, hwout⟩
  · -- upper semicontinuity
    have h3 := hU.2.1 x hx c ((hUw x).trans_lt hxc)
    by_cases hxR : x ∈ ball x₀ R
    · have hxR' := isOpen_ball.mem_nhds hxR
      have h5 : ψ x + δ < c := (hPin x hxR).symm.trans_lt ((le_max_right _ _).trans_lt hxc)
      filter_upwards [h3, mem_nhdsWithin_of_mem_nhds
        ((hψδ.continuousOn.continuousAt hxR').eventually (gt_mem_nhds h5)),
        mem_nhdsWithin_of_mem_nhds hxR'] with y hy1 hy2 hy3
      exact max_lt hy1 ((hPin y hy3).trans_lt hy2)
    · filter_upwards [h3, mem_nhdsWithin_of_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds fun h ↦ hxR (hrR h))] with y hy1 hy2
      rwa [hwout y hy2]
  · -- the viscosity inequality
    rcases (hUw x).eq_or_lt with hxU | hxU
    · exact (hU.2.2 x hx N₁ hN₁ hxN₁ hN₁Ω φ₁ hφ₁ hM₁ (hφ₁x.trans hxU.symm)
        fun y hy ↦ (hUw y).trans (hle₁ y hy)).trans
          (hI.piecewise_le_piecewise hσ0 hσ.le hl hx hU.1 hww hN₁ hxN₁ hφ₁ hM₁ hUw)
    · have hxP : U x < P x := (lt_max_iff.1 hxU).resolve_left (lt_irrefl _)
      have hxR : x ∈ ball x₀ R := hrR (ball_subset_closedBall (hact x hxP))
      have h6 : (ball x₀ R).piecewise (fun y ↦ ψ y + δ) V ≤ w :=
        (piecewise_mono (fun _ _ ↦ le_rfl) fun y _ ↦ hVU y).trans fun y ↦ le_max_right _ _
      refine (hIδ x (hact x hxP)).trans (hI.le_of_touch hσ.le hl hx
        (isNonlocalAdmissible_piecewise hσ0 hV isOpen_ball hxR hψδ hψδM)
        (isNonlocalAdmissible_piecewise hσ0 hww hN₁ hxN₁ hφ₁ hM₁)
        (le_piecewise (fun y hy ↦ (h6 y).trans (hle₁ y hy)) fun y _ ↦ h6 y) ?_)
      rw [piecewise_eq_of_mem _ _ _ hxR, piecewise_eq_of_mem _ _ _ hxN₁, hφ₁x, ← hPin x hxR]
      exact (max_eq_right hxP.le).symm
  · -- the bump is not trivial
    have h3 := hψ.continuousOn.continuousAt (isOpen_ball.mem_nhds hx₀R)
    obtain ⟨y, hy1, hy2, hyR⟩ := ((happ x₀ (hRΩ hx₀R) (δ / 2) (by positivity)).and_eventually
      ((h3.eventually (lt_mem_nhds (by linarith : ψ x₀ - δ / 2 < ψ x₀))).and
        (isOpen_ball.mem_nhds hx₀R))).exists
    exact ⟨y, lt_max_of_lt_right (by rw [hPin y hyR]; linarith)⟩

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
  · exact (h.2.2 x hx N hN hxN hNΩ φ hφ hM (hφx.trans (heq hx).symm)
      fun y hy ↦ (hle y).trans (hφw y hy)).trans
        (hI.piecewise_le_piecewise hσ0 hσ hl hx h.1 hw' hN hxN hφ hM hle)

/-- Bounded measurable functions are integrable against the weight. -/
theorem integrableWeighted_of_abs_le (hσ : 0 < σ) {w : E → ℝ} (hw : AEStronglyMeasurable w volume)
    {B : ℝ} (hB : ∀ x, |w x| ≤ B) : IntegrableWeighted σ w :=
  integrableWeighted_of_bounded hσ hw hB

open Classical in
/-- **Subsolutions with prescribed values outside `Ω`**: a continuous subsolution `w` with `w ≤ g`
outside `Ω` may be replaced by the continuous function `g` there. -/
theorem IsNonlocalUpperSub.piecewise (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) (hΩ : IsOpen Ω) {w g : E → ℝ}
    (hw : IsNonlocalUpperSub σ I f Ω w) (hwc : Continuous w) (hM : ∃ M, ∀ x, |w x| ≤ M)
    (hg : Continuous g) (hB : ∃ B, ∀ x, |g x| ≤ B) (hwg : ∀ x ∉ Ω, w x ≤ g x) :
    IsNonlocalUpperSub σ I f Ω (Ω.piecewise w g) ∧ UpperSemicontinuous (Ω.piecewise w g) := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨B, hB⟩ := hB
  have hle : w ≤ Ω.piecewise w g := le_piecewise (fun _ _ ↦ le_rfl) hwg
  have hbd (x : E) : |Ω.piecewise w g x| ≤ max M B := by
    by_cases hx : x ∈ Ω <;> simp [hx, hM, hB]
  refine ⟨hw.of_le_of_eqOn hσ0 hσ hl hI (integrableWeighted_of_abs_le hσ0
    (aestronglyMeasurable_piecewise hΩ.measurableSet hwc.continuousOn hg.aestronglyMeasurable) hbd)
    hle fun x hx ↦ (piecewise_eq_of_mem _ _ _ hx).symm, fun x c hxc ↦ ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, w y < c := hwc.continuousAt.eventually (gt_mem_nhds ((hle x).trans_lt hxc))
  by_cases hx : x ∈ Ω
  · filter_upwards [h1, hΩ.mem_nhds hx] with y hy hyΩ
    rwa [piecewise_eq_of_mem _ _ _ hyΩ]
  · have hxc : Ω.piecewise w g x < c := hxc
    rw [piecewise_eq_of_notMem _ _ _ hx] at hxc
    filter_upwards [h1, hg.continuousAt.eventually (gt_mem_nhds hxc)] with y hy1 hy2
    by_cases hy : y ∈ Ω <;> simpa [hy]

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
  have hglue (w : E → ℝ) (hw : IsNonlocalUpperSub σ I f Ω w) (hwc : Continuous w)
      (hM : ∃ M, ∀ x, |w x| ≤ M) (hwg : ∀ x ∉ Ω, w x ≤ g x) : Ω.piecewise w g ∈ S :=
    have h := hw.piecewise hσ0 hσ.le hl hI hΩ hwc hM hg ⟨B, hgB⟩ hwg
    ⟨h.1, h.2, fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx⟩
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨w₀, hw₀, hw₀c, ⟨M₀, hM₀⟩, hw₀g, -⟩ := hlow b₀ hb₀ 1 one_pos
  obtain ⟨v₀, hv₀, hv₀c, ⟨M₁, hM₁⟩, hv₀g, -⟩ := hup b₀ hb₀ 1 one_pos
  have hw₀S := hglue w₀ hw₀ hw₀c ⟨M₀, hM₀⟩ hw₀g
  have : Nonempty S := ⟨⟨_, hw₀S⟩⟩
  have hSup (v : E → ℝ) (hv : IsNonlocalLowerSuper σ I f Ω v) (hvc : Continuous v)
      (hgv : ∀ x ∉ Ω, g x ≤ v x) (w : S) (x : E) : w.1 x ≤ v x :=
    hcomp w.1 v w.2.1 hv w.2.2.1 hvc.lowerSemicontinuous
      (fun x hx ↦ (w.2.2.2 x hx).trans_le (hgv x hx)) x
  -- the supremum of the class
  set F : E → ℝ := fun x ↦ ⨆ w : S, w.1 x with hF
  have hleF (w : E → ℝ) (hw : w ∈ S) (x : E) : w x ≤ F x :=
    le_ciSup (f := fun w : S ↦ w.1 x) ⟨M₁, by
      rintro _ ⟨w, rfl⟩; exact (hSup v₀ hv₀ hv₀c hv₀g w x).trans (abs_le.1 (hM₁ x)).2⟩ ⟨w, hw⟩
  have hFle (v : E → ℝ) (hv : IsNonlocalLowerSuper σ I f Ω v) (hvc : Continuous v)
      (hgv : ∀ x ∉ Ω, g x ≤ v x) (x : E) : F x ≤ v x := ciSup_le fun w ↦ hSup v hv hvc hgv w x
  have hFM (x : E) : F x ≤ M₁ := (hFle v₀ hv₀ hv₀c hv₀g x).trans (abs_le.1 (hM₁ x)).2
  have hFm (x : E) : -max M₀ B ≤ F x := by
    refine (neg_le_of_abs_le ?_).trans (hleF _ hw₀S x)
    by_cases hx : x ∈ Ω <;> simp [hx, hM₀, hgB]
  have hFg (x : E) (hx : x ∉ Ω) : F x = g x := by
    simp only [hF]
    rw [iSup_congr fun w : S ↦ w.2.2.2 x hx, ciSup_const]
  -- its envelopes
  set U : E → ℝ := fun x ↦ limsup F (𝓝 x) with hU
  set V : E → ℝ := fun x ↦ liminf F (𝓝 x) with hV
  have hUc : UpperSemicontinuous U := upperSemicontinuous_limsup_nhds hFm hFM
  have hVc : LowerSemicontinuous V := lowerSemicontinuous_liminf_nhds hFm hFM
  have hFU (x : E) : F x ≤ U x := le_limsup_nhds hFM x
  have hVF (x : E) : V x ≤ F x := liminf_nhds_le hFm x
  have hbd {t : ℝ} (h1 : -max M₀ B ≤ t) (h2 : t ≤ M₁) : |t| ≤ max (max M₀ B) M₁ :=
    abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans h1, h2.trans (le_max_right _ _)⟩
  have hUb (x : E) : |U x| ≤ max (max M₀ B) M₁ :=
    hbd ((hFm x).trans (hFU x)) (limsup_nhds_le hFm (.of_forall hFM))
  have hVb (x : E) : |V x| ≤ max (max M₀ B) M₁ :=
    hbd (le_liminf_nhds hFM (.of_forall hFm)) ((hVF x).trans (hFM x))
  have hUg (x : E) (hx : x ∉ Ω) : U x = g x := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ((hFg x hx).symm.trans_le (hFU x))
    obtain ⟨v, hv, hvc, -, hvg, hvx⟩ := hup x hx (ε / 2) (by positivity)
    exact limsup_nhds_le hFm ((hvc.continuousAt.eventually (gt_mem_nhds
      (by linarith : v x < g x + ε))).mono fun y hy ↦ (hFle v hv hvc hvg y).trans hy.le)
  have hVg (x : E) (hx : x ∉ Ω) : V x = g x := by
    refine le_antisymm ((hVF x).trans_eq (hFg x hx)) (le_of_forall_pos_sub_le fun ε hε ↦ ?_)
    obtain ⟨w, hw, hwc, hwM, hwg, hwx⟩ := hlow x hx (ε / 2) (by positivity)
    refine le_liminf_nhds hFM ?_
    filter_upwards [hwc.continuousAt.eventually (lt_mem_nhds (by linarith : g x - ε < w x)),
      hg.continuousAt.eventually (lt_mem_nhds (by linarith : g x - ε < g x))] with y hy1 hy2
    refine le_trans ?_ (hleF _ (hglue w hw hwc hwM hwg) y)
    by_cases hy : y ∈ Ω <;> simp only [hy, piecewise_eq_of_mem, piecewise_eq_of_notMem,
      not_false_eq_true, hy1.le, hy2.le]
  -- the upper envelope is a subsolution, so it belongs to the class
  have hUsub : IsNonlocalUpperSub σ I f Ω U := by
    refine isNonlocalUpperSub_of_forall_exists hd hσ0 hσ hl hlL hI hc hΩ hf (F := S)
      (fun w hw ↦ hw.1) (integrableWeighted_of_abs_le hσ0 hUc.measurable.aestronglyMeasurable hUb)
      (hUc.upperSemicontinuousOn Ω) (fun w hw x ↦ (hleF w hw x).trans (hFU x)) fun x _ ε hε ↦ ?_
    refine (frequently_lt_of_lt_limsup_nhds hFm (sub_lt_self (U x) hε)).mono fun y hy ↦ ?_
    obtain ⟨w, hw⟩ := exists_lt_of_lt_ciSup hy
    exact ⟨w.1, w.2, hw⟩
  have hUF := hleF U ⟨hUsub, hUc, hUg⟩
  -- the lower envelope is a supersolution
  have hVsup : IsNonlocalLowerSuper σ I f Ω V := by
    by_contra hnot
    obtain ⟨w, hw, hwU, ⟨x, hx⟩, K, hKΩ, hK, hwK⟩ := exists_isNonlocalUpperSub_bump hd hσ0 hσ hl hlL
      hI hc hΩ hf hUsub (integrableWeighted_of_abs_le hσ0 hVc.measurable.aestronglyMeasurable hVb)
      (hVc.lowerSemicontinuousOn Ω) (fun x ↦ (hVF x).trans (hFU x))
      (fun x _ ε hε ↦ (frequently_lt_of_liminf_nhds_lt hFM (lt_add_of_pos_right (V x) hε)).mono
        fun y hy ↦ (hUF y).trans_lt hy) hnot
    refine absurd ((hleF w ⟨hw, fun y c hyc ↦ ?_, fun y hy ↦ (hwK y fun h ↦ hy (hKΩ h)).trans
      (hUg y hy)⟩ x).trans (hFU x)) (not_le.2 hx)
    by_cases hy : y ∈ Ω
    · simpa only [hΩ.nhdsWithin_eq hy] using hw.2.1 y hy c hyc
    · filter_upwards [hUc y c ((hwU y).trans_lt hyc),
        hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (hKΩ h)] with z hz1 hz2
      rwa [hwK z hz2]
  -- the envelopes agree
  have hUV : U = V := funext fun x ↦ le_antisymm
    (hcomp U V hUsub hVsup hUc hVc (fun y hy ↦ ((hUg y hy).trans (hVg y hy).symm).le) x)
    ((hVF x).trans (hFU x))
  exact ⟨U, continuous_iff_lower_upperSemicontinuous.2 ⟨hUV ▸ hVc, hUc⟩, ⟨_, hUb⟩,
    isNonlocalViscSol_iff.2 ⟨hUsub, hUV ▸ hVsup⟩, hUg⟩

end EllipticRegularity
