import PDEResLib.EllipticRegularity.Nonlocal.Boundary.Localization
import PDEResLib.EllipticRegularity.Nonlocal.Boundary.MultiscaleBarrier
import PDEResLib.EllipticRegularity.Nonlocal.Schauder.Nonlinear

/-!
# Global Hölder regularity for the nonlinear Dirichlet problem

Let `I` be an elliptic nonlocal operator which almost commutes with translations, let `I v = 0` in a
bounded open set `Ω` with exterior balls of a fixed radius, and `v = g` outside `Ω`. If `g` is
bounded and Hölder continuous with a small exponent `α`, then `v` is Hölder continuous on `ℝᵈ` with
the same exponent.

At the boundary points this follows from comparison with the multiscale barrier. For two arbitrary
points `x` and `x + h`, the increment `v(· + h) − v` satisfies the extremal inequality, and it is
bounded by `C |h|^α` where one of the points is outside `Ω`; the maximum principle gives the bound
everywhere. No interior estimate is used.

## Main results

* `isNonlocalLowerSuper_of_isPucciMajorized`: strict supersolutions in the integral sense.
* `exists_abs_sub_boundary_le`: the estimate at boundary points.
* `exists_abs_sub_le_of_dirichlet`: the global estimate.
-/

open MeasureTheory Metric Set
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam α A B₀ F R : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g v w : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Strict supersolutions in the integral sense are viscosity supersolutions** of `I w ≤ f`, if
`I 0 − f ≤ c`. -/
theorem isNonlocalLowerSuper_of_isPucciMajorized (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hw : Continuous w)
    (hwM : ∃ M, ∀ x, |w x| ≤ M) {c : ℝ} (h : ∀ x ∈ Ω, IsPucciMajorized σ lam Lam w x c)
    (hf : ∀ x ∈ Ω, I 0 x - f x ≤ c) : IsNonlocalLowerSuper σ I f Ω w := by
  classical
  obtain ⟨M, hM⟩ := hwM
  have hww : IntegrableWeighted σ w := integrableWeighted_of_abs_le hσ0 hw.aestronglyMeasurable hM
  refine ⟨hww, hw.lowerSemicontinuous.lowerSemicontinuousOn Ω,
    fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ ?_⟩
  have hT := isNonlocalAdmissible_piecewise hσ0 hww hN hxN hφ hM
  have h1 := (h x hx).nonlocalPucciPlus_le hd hσ0 hσ hl hlL hT
    (piecewise_le hle fun _ _ ↦ le_rfl) (by rw [piecewise_eq_of_mem _ _ _ hxN, hφx])
  have h2 := hI x hx _ 0 hT (isNonlocalAdmissible_zero hσ0 x)
  simp only [Pi.zero_apply, sub_zero] at h2
  linarith [hf x hx]

/-- **Constants can be added to subsolutions** of equations `I u ≥ f`, if `I` does not change under
the addition of constants. -/
theorem IsNonlocalUpperSub.add_const (hσ : 0 < σ) (hI : ∀ (v : E → ℝ) (c : ℝ) (x : E),
    I (fun y ↦ v y + c) x = I v x) (hv : IsNonlocalUpperSub σ I f Ω v) (c : ℝ) :
    IsNonlocalUpperSub σ I f Ω fun x ↦ v x + c := by
  classical
  refine ⟨hv.1.add (integrableWeighted_const hσ c),
    hv.2.1.add continuousOn_const.upperSemicontinuousOn,
    fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hle ↦ ?_⟩
  have h1 := hv.2.2 x hx N hN hxN hNΩ (fun y ↦ φ y - c) (hφ.sub contDiffOn_const)
    ⟨M + |c|, fun y hy ↦ (abs_sub _ _).trans (by linarith [hM y hy])⟩ (by linarith)
    fun y hy ↦ by linarith [hle y hy]
  rw [← hI _ c] at h1
  convert h1 using 2
  funext y
  by_cases hy : y ∈ N <;> simp [hy]

/-- The constant of the upper bound of the multiscale barrier is nonnegative. -/
private theorem multiscaleConst_nonneg {β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 ≤ (1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹ :=
  add_nonneg
    (inv_nonneg.2 (sub_nonneg.2 (Real.rpow_le_one (by norm_num) (by norm_num) hα.le)))
    (inv_nonneg.2 (sub_nonneg.2 (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith))))

/-- Bounded Hölder functions are bounded by truncated powers of the distance. -/
private theorem sub_le_mul_min_rpow (hα1 : α ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hA : 0 ≤ A) (hgA : ∀ x, |g x| ≤ A)
    (hgh : ∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) (y b : E) :
    g y - g b ≤ 2 * A / r₀ * min ‖y - b‖ r₀ ^ α := by
  rcases le_total ‖y - b‖ r₀ with h | h
  · rw [min_eq_left h]
    have h3 : A ≤ 2 * A / r₀ := by
      rw [le_div_iff₀ hr₀]
      nlinarith
    exact ((le_abs_self _).trans (hgh y b)).trans (by gcongr)
  · rw [min_eq_right h]
    have h3 : r₀ ≤ r₀ ^ α := by simpa using Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀1 hα1
    have h4 : 2 * A ≤ 2 * A / r₀ * r₀ ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
      gcongr
    linarith [(abs_le.1 (hgA y)).2, (abs_le.1 (hgA b)).1]

/-- **Comparison with the multiscale barrier** with `n` scales. -/
private theorem le_multiscaleBarrier_add (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hα : 0 < α) (hα1 : α ≤ 1) {ℓ β r₀ c K : ℝ} (hβ : 0 < β) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) {a b : E} (hab : dist b a = r₀) (n : ℕ)
    (hbar : ∀ x ∈ Ω, IsPucciMajorized σ lam Lam (multiscaleBarrier ℓ β α r₀ n a b) x c)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ} (hT : HasTranslationModulus σ I Ω ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hB₀ : ∀ x ∈ Ω, I 0 x ≤ B₀)
    (hv : IsNonlocalUpperSub σ I (fun _ ↦ 0) Ω v) (hvc : Continuous v) (hvg : ∀ x ∉ Ω, v x = g x)
    (hA : 0 ≤ A) (hgA : ∀ x, |g x| ≤ A) (hgh : ∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α)
    (hK : 12 * ℓ⁻¹ ^ β / r₀ * A ≤ K) (hKc : B₀ ≤ K * c) (x : E) :
    v x ≤ K * multiscaleBarrier ℓ β α r₀ n a b x +
      (g b + 6 * A / r₀ * (r₀ * (1 / 2) ^ n) ^ α) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set δ := 6 * A / r₀ * (r₀ * (1 / 2) ^ n) ^ α with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hW0 (y : E) := multiscaleBarrier_nonneg (β := β) (α := α) hℓ.le hr₀ n a b y
  have hwc : Continuous fun y ↦ K * multiscaleBarrier ℓ β α r₀ n a b y + (g b + δ) :=
    (continuous_const.mul (continuous_multiscaleBarrier hβ.le r₀ n a b)).add continuous_const
  have hwM (y : E) : |K * multiscaleBarrier ℓ β α r₀ n a b y + (g b + δ)| ≤
      K * ∑ j ∈ Finset.range (n + 1), (r₀ * (1 / 2) ^ j) ^ α + (A + δ) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans
      (add_le_add (hgA b) (abs_of_nonneg hδ).le)))
    rw [abs_of_nonneg (mul_nonneg hK0 (hW0 y))]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right
      (by positivity) ((exteriorBarrier_le hℓ.le hβ.le _).trans (Real.rpow_le_one hℓ.le hℓ1
        hβ.le))) hK0
  have hws := isNonlocalLowerSuper_of_isPucciMajorized (f := fun _ ↦ 0) hd hσ0 hσ hl.le hlL hI hwc
    ⟨_, hwM⟩ (fun x hx ↦ (hbar x hx).const_mul_add hK0 (g b + δ))
    (fun x hx ↦ by rw [sub_zero]; exact (hB₀ x hx).trans hKc)
  refine hv.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb
    continuousOn_const hws (hvc.upperSemicontinuous.upperSemicontinuousOn _)
    (hwc.lowerSemicontinuous.lowerSemicontinuousOn _) (fun y hy ↦ ?_) x
  have h3 := mul_le_mul_of_nonneg_left
    (min_rpow_le_multiscaleBarrier hℓ hℓ1 hα hα1 (β := β) hr₀ n hab y)
    (by positivity : 0 ≤ 2 * A / r₀)
  have h5 : 2 * A / r₀ * (6 * ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b y +
      3 * (r₀ * (1 / 2) ^ n) ^ α) =
        12 * ℓ⁻¹ ^ β / r₀ * A * multiscaleBarrier ℓ β α r₀ n a b y + δ := by
    rw [hδdef]
    ring
  rw [hvg y hy]
  linarith [mul_le_mul_of_nonneg_right hK (hW0 y),
    sub_le_mul_min_rpow hα1 hr₀ hr₀1 hA hgA hgh y b]

/-- **One-sided estimate at a point `b` of the boundary**. -/
private theorem sub_boundary_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hα : 0 < α) (hα1 : α ≤ 1) {ℓ β r₀ c C : ℝ} (hαβ : α < β)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hc : 0 < c) {a b : E} (hab : dist b a = r₀)
    (hbar : ∀ n : ℕ, ∀ x ∈ Ω, IsPucciMajorized σ lam Lam (multiscaleBarrier ℓ β α r₀ n a b) x c)
    (hC : C = (1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ} (hT : HasTranslationModulus σ I Ω ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hB₀ : ∀ x ∈ Ω, I 0 x ≤ B₀) (hB₀0 : 0 ≤ B₀)
    (hv : IsNonlocalUpperSub σ I (fun _ ↦ 0) Ω v) (hvc : Continuous v) (hvg : ∀ x ∉ Ω, v x = g x)
    (hA : 0 ≤ A) (hgA : ∀ x, |g x| ≤ A) (hgh : ∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) (x : E) :
    v x - g b ≤ (12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c) * (3 * C) * ‖x - b‖ ^ α := by
  set K : ℝ := 12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c with hKdef
  have hK : 0 ≤ K := by positivity
  have hKc : B₀ ≤ K * c := by
    rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hC0 : 0 ≤ C := hC ▸ multiscaleConst_nonneg hα hαβ
  have hlim : Filter.Tendsto (fun n : ℕ ↦ K * (3 * C) * ‖x - b‖ ^ α + 6 * A / r₀ *
      (r₀ * (1 / 2) ^ n) ^ α) Filter.atTop (nhds (K * (3 * C) * ‖x - b‖ ^ α)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ r₀ * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r₀
    simpa [Real.zero_rpow hα.ne'] using
      ((h1.rpow_const (.inr hα.le)).const_mul (6 * A / r₀)).const_add (K * (3 * C) * ‖x - b‖ ^ α)
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have h1 := le_multiscaleBarrier_add hd hσ0 hσ hl hlL hα hα1 (hα.trans hαβ) hℓ hℓ1 hr₀ hr₀1 hab n
    (hbar n) hI hT hΩ hΩb hB₀ hv hvc hvg hA hgA hgh (le_add_of_nonneg_right (by positivity)) hKc x
  have h2 : multiscaleBarrier ℓ β α r₀ n a b x ≤ C * (3 * ‖x - b‖ ^ α) := by
    refine (multiscaleBarrier_le hℓ.le hℓ1 hα hαβ hr₀ n hab x).trans ?_
    rw [← hC]
    exact mul_le_mul_of_nonneg_left
      (mul_rpow_le_mul_rpow (by norm_num) (norm_nonneg _) hα1) hC0
  linarith [mul_le_mul_of_nonneg_left h2 hK]

/-- **From the boundary to the exterior points**: if `v` is Hölder continuous at the boundary points
of `Ω` and has Hölder continuous exterior values, then it is Hölder continuous at the points
outside `Ω`. -/
private theorem abs_sub_le_of_frontier (hα : 0 < α) (hα1 : α ≤ 1) (hΩ : IsOpen Ω) {M : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hvg : ∀ x ∉ Ω, v x = g x)
    (hgh : ∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α)
    (hfr : ∀ b ∈ frontier Ω, ∀ x, |v x - g b| ≤ M * ‖x - b‖ ^ α) {b : E} (hb : b ∉ Ω) (x : E) :
    |v x - v b| ≤ (M + 2 * A) * ‖x - b‖ ^ α := by
  rw [hvg b hb]
  by_cases hx : x ∈ Ω
  · obtain ⟨b', hb', hxb'⟩ := exists_mem_frontier_infDist_compl_eq hΩ hx ⟨b, hb⟩
    have h1 : ‖x - b'‖ ≤ ‖x - b‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← hxb']
      exact infDist_le_dist_of_mem hb
    have h2 : ‖b' - b‖ ≤ 2 * ‖x - b‖ := by
      have := norm_sub_le (x - b) (x - b')
      rw [sub_sub_sub_cancel_left] at this
      linarith
    calc _ ≤ |v x - g b'| + |g b' - g b| := abs_sub_le _ _ _
      _ ≤ M * ‖x - b'‖ ^ α + A * ‖b' - b‖ ^ α := add_le_add (hfr b' hb' x) (hgh b' b)
      _ ≤ M * ‖x - b‖ ^ α + A * (2 * ‖x - b‖) ^ α := by gcongr
      _ ≤ M * ‖x - b‖ ^ α + A * (2 * ‖x - b‖ ^ α) := by
          gcongr
          exact mul_rpow_le_mul_rpow one_le_two (norm_nonneg _) hα1
      _ = _ := by ring
  · rw [hvg x hx]
    exact (hgh x b).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **The estimate at boundary points**: solutions of the Dirichlet problem are Hölder continuous at
the points outside `Ω`, with the exponent of the exterior data. The bound of the exponents is the
same for all orders `σ ∈ [σ₀, 2)`. -/
theorem exists_abs_sub_boundary_le (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ β : ℝ, 0 < β ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α R r₀ : ℝ), 0 < α → α ≤ 1 → α < β → 0 < r₀ →
      r₀ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (I : (E → ℝ) → E → ℝ) (ω : ℝ → ℝ) (v g : E → ℝ)
        (A B₀ : ℝ), IsOpen Ω → Ω ⊆ ball 0 R → HasUniformExteriorBalls r₀ Ω →
        IsNonlocalElliptic σ lam Lam Ω I → HasTranslationModulus σ I Ω ω →
        (∀ x ∈ Ω, |I 0 x| ≤ B₀) → 0 ≤ B₀ → IsNonlocalViscSol σ I (fun _ ↦ 0) Ω v → Continuous v →
        (∀ x ∉ Ω, v x = g x) → (∀ x, |g x| ≤ A) → (∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) →
        ∀ b ∉ Ω, ∀ x, |v x - v b| ≤ C * (A + B₀) * ‖x - b‖ ^ α := by
  obtain ⟨ℓ, β, hℓ, hℓ1, hβ, hbar⟩ :=
    exists_isPucciMajorized_multiscaleBarrier (d := d) hd hσ₀ hl hlL
  refine ⟨β, hβ, fun σ hσσ₀ hσ α R r₀ hα hα1 hαβ hr₀ hr₀1 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  obtain ⟨c, hc, hbar⟩ := hbar σ hσσ₀ hσ α (2 * R + 1) hr₀
  have hC₀ := multiscaleConst_nonneg hα hαβ
  set C₀ : ℝ := (1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹ with hC₀def
  set C₁ : ℝ := (12 * ℓ⁻¹ ^ β / r₀ + 1 / c) * (3 * C₀) with hC₁def
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + 2, by positivity, fun Ω I ω v g A B₀ hΩ hΩR hext hI hT hB₀ hB₀0 hv hvc hvg hgA hgh b
    hb x ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hgA 0)
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hΩR
  obtain ⟨hv1, hv2⟩ := isNonlocalViscSol_iff.1 hv
  have hv2' : IsNonlocalUpperSub σ (fun v x ↦ -I (fun y ↦ -v y) x) (fun _ ↦ 0) Ω
      (fun x ↦ -v x) := by simpa using hv2.neg
  -- the estimate at the points of the boundary
  have hfr (b : E) (hb : b ∈ frontier Ω) (x : E) :
      |v x - g b| ≤ C₁ * (A + B₀) * ‖x - b‖ ^ α := by
    obtain ⟨a, hab, hdisj⟩ := hext b hb
    have hbR : ‖b‖ ≤ R := by
      simpa using closure_ball_subset_closedBall (closure_mono hΩR (frontier_subset_closure hb))
    have hbar' (n : ℕ) (x : E) (hx : x ∈ Ω) :
        IsPucciMajorized σ lam Lam (multiscaleBarrier ℓ β α r₀ n a b) x c := by
      refine hbar n a b x hab (lt_dist_of_disjoint_ball hΩ hr₀ hdisj hx) ?_
      linarith [mem_ball_zero_iff.1 (hΩR hx), dist_triangle x b a, dist_le_norm_add_norm x b]
    have hK : (12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c) * (3 * C₀) ≤ C₁ * (A + B₀) := by
      have h1 : 0 ≤ (12 * ℓ⁻¹ ^ β / r₀ * B₀ + 1 / c * A) * (3 * C₀) := by positivity
      exact (le_add_of_nonneg_right h1).trans_eq (by rw [hC₁def]; ring)
    refine le_trans (abs_le'.2 ⟨?_, ?_⟩) (mul_le_mul_of_nonneg_right hK (by positivity))
    · exact sub_boundary_le hd hσ0 hσ hl hlL hα hα1 hαβ hℓ hℓ1 hr₀ hr₀1 hc hab hbar' hC₀def hI hT hΩ
        hΩb (fun x hx ↦ (le_abs_self _).trans (hB₀ x hx)) hB₀0 hv1 hvc hvg hA hgA hgh x
    · rw [neg_sub']
      exact sub_boundary_le (g := fun x ↦ -g x) hd hσ0 hσ hl hlL hα hα1 hαβ hℓ hℓ1 hr₀ hr₀1 hc
        hab hbar' hC₀def hI.neg hT.neg hΩ hΩb (fun x hx ↦ by
          simpa [Pi.zero_def] using (neg_le_abs _).trans (hB₀ x hx)) hB₀0 hv2' hvc.neg
        (fun x hx ↦ by rw [hvg x hx]) hA (fun x ↦ by rw [abs_neg]; exact hgA x)
        (fun x y ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hgh x y) x
  refine (abs_sub_le_of_frontier hα hα1 hΩ (by positivity) hA hvg hgh hfr hb x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **Global Hölder regularity for the Dirichlet problem.** Let `v` be the solution of `I v = 0` in
`Ω`, `v = g` outside `Ω`, for an elliptic operator `I` which commutes with translations by `h` up to
`F |h|^α`, with `|I 0| ≤ B₀` in `Ω`. If `|g| ≤ A` and `|g(x) − g(y)| ≤ A |x − y|^α`, then
`|v(x) − v(y)| ≤ C (A + B₀ + F) |x − y|^α` on `ℝᵈ`, for all `α` below an exponent which is the same
for all orders `σ ∈ [σ₀, 2)`. -/
theorem exists_abs_sub_le_of_dirichlet (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ β : ℝ, 0 < β ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α R r₀ : ℝ), 0 < α → α ≤ 1 → α < β → 0 < R →
      0 < r₀ → r₀ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (I : (E → ℝ) → E → ℝ) (ω : ℝ → ℝ)
        (v g : E → ℝ) (A B₀ F : ℝ), IsOpen Ω → Ω ⊆ ball 0 R → HasUniformExteriorBalls r₀ Ω →
        IsNonlocalElliptic σ lam Lam Ω I → HasTranslationModulus σ I Ω ω → 0 ≤ F →
        (∀ t, 0 ≤ t → t ≤ 2 * R → ω t ≤ F * t ^ α) → (∀ x ∈ Ω, |I 0 x| ≤ B₀) → 0 ≤ B₀ →
        IsNonlocalViscSol σ I (fun _ ↦ 0) Ω v → Continuous v → (∀ x ∉ Ω, v x = g x) →
        (∀ x, |g x| ≤ A) → (∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) →
        ∀ x y, |v x - v y| ≤ C * (A + B₀ + F) * ‖x - y‖ ^ α := by
  obtain ⟨β, hβ, hbd⟩ := exists_abs_sub_boundary_le (d := d) hd hσ₀ hl hlL
  refine ⟨β, hβ, fun σ hσσ₀ hσ α R r₀ hα hα1 hαβ hR hr₀ hr₀1 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  obtain ⟨C₁, hC₁, hbd⟩ := hbd σ hσσ₀ hσ α R r₀ hα hα1 hαβ hr₀ hr₀1
  obtain ⟨C₂, hC₂, hmax⟩ :=
    exists_le_of_isNonlocalUpperSub_nonlocalPucciPlus (d := d) hd hσ0 hσ hl hlL hR
  refine ⟨C₁ + C₂, by positivity, fun Ω I ω v g A B₀ F hΩ hΩR hext hI hT hF hω hB₀ hB₀0 hv hvc hvg
    hgA hgh ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hgA 0)
  have hbd := hbd Ω I ω v g A B₀ hΩ hΩR hext hI hT hB₀ hB₀0 hv hvc hvg hgA hgh
  obtain ⟨hv1, hv2⟩ := isNonlocalViscSol_iff.1 hv
  -- one-sided bound
  suffices h : ∀ x h : E, v (x + h) - v x ≤ (C₁ + C₂) * (A + B₀ + F) * ‖h‖ ^ α by
    intro x y
    refine abs_sub_le_iff.2 ⟨by simpa using h y (x - y), ?_⟩
    simpa [norm_sub_rev] using h x (y - x)
  intro x h
  have hh : 0 ≤ ‖h‖ ^ α := by positivity
  set D : ℝ := C₁ * (A + B₀) * ‖h‖ ^ α with hD
  have hle : D + C₂ * (F * ‖h‖ ^ α) ≤ (C₁ + C₂) * (A + B₀ + F) * ‖h‖ ^ α := by
    have h1 : 0 ≤ (C₁ * F + C₂ * (A + B₀)) * ‖h‖ ^ α := by positivity
    rw [hD]
    linarith
  set Ω' : Set E := Ω ∩ (fun z ↦ z + h) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.inter (hΩ.preimage (continuous_add_const h))
  have hsub : Ω' ⊆ Ω := inter_subset_left
  have hout (z : E) (hz : z ∉ Ω') : v (z + h) - v z + -D ≤ 0 := by
    by_cases h1 : z ∈ Ω
    · have h2 := hbd (z + h) (fun h2 ↦ hz ⟨h1, h2⟩) z
      rw [sub_add_cancel_left, norm_neg] at h2
      linarith [(abs_le.1 h2).1]
    · have h2 := hbd z h1 (z + h)
      rw [add_sub_cancel_left] at h2
      linarith [(abs_le.1 h2).2]
  have hsubsol : IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (fun _ ↦ -(F * ‖h‖ ^ α)) Ω'
      fun z ↦ v (z + h) - v z + -D := by
    refine IsNonlocalUpperSub.add_const hσ0 (fun v c x ↦ ?_) ?_ (-D)
    · simp only [nonlocalPucciPlus, secondDiff_add_const]
    have h1 : IsNonlocalUpperSub σ I (fun _ ↦ 0 - F * ‖h‖ ^ α) Ω' fun z ↦ v (z + h) :=
      hv1.comp_add_of_abs_sub_le hσ0 (fun z hz w hw ↦ by
        refine (hT.2 z hz.1 h hz.2 w hw).trans (hω _ (norm_nonneg h) ?_)
        have h2 := norm_sub_le (z + h) z
        rw [add_sub_cancel_left] at h2
        linarith [mem_ball_zero_iff.1 (hΩR hz.1), mem_ball_zero_iff.1 (hΩR hz.2)])
        fun z hz ↦ hz.2
    simpa using h1.sub_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl.le hlL (hI.mono hsub)
      ⟨hT.1, fun x hx a hxa ↦ hT.2 x (hsub hx) a (hsub hxa)⟩ hΩ' continuousOn_const
      continuousOn_const (hv2.mono hsub fun _ _ ↦ le_rfl)
  linarith [hmax 0 Ω' _ (F * ‖h‖ ^ α) (by positivity) hΩ' (hsub.trans hΩR) hsubsol
    ((by fun_prop : Continuous fun z ↦ v (z + h) - v z + -D).upperSemicontinuous
      |>.upperSemicontinuousOn _) hout x]

end EllipticRegularity
