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
  have h1 := (h x hx).nonlocalPucciPlus_le hd hσ0 hσ hl hlL hT (fun y ↦ by
    by_cases hy : y ∈ N
    · rw [piecewise_eq_of_mem _ _ _ hy]
      exact hle y hy
    · rw [piecewise_eq_of_notMem _ _ _ hy]) (by rw [piecewise_eq_of_mem _ _ _ hxN, hφx])
  have h2 := hI x hx _ 0 hT (isNonlocalAdmissible_zero hσ0 x)
  have h3 : (fun y ↦ N.piecewise φ w y - (0 : E → ℝ) y) = N.piecewise φ w := by
    funext y
    simp
  rw [h3] at h2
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

/-- **One-sided estimate at a point `b` of the boundary**. -/
private theorem sub_boundary_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hα : 0 < α) (hα1 : α ≤ 1) {ℓ β r₀ c C : ℝ} (hαβ : α < β)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hc : 0 < c) {a b : E} (hab : dist b a = r₀)
    (hbar : ∀ n : ℕ, ∀ x ∈ Ω, IsPucciMajorized σ lam Lam (multiscaleBarrier ℓ β α r₀ n a b) x c)
    (hC : (1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹ ≤ C)
    (hI : IsNonlocalElliptic σ lam Lam Ω I) {ω : ℝ → ℝ} (hT : HasTranslationModulus σ I Ω ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hB₀ : ∀ x ∈ Ω, I 0 x ≤ B₀) (hB₀0 : 0 ≤ B₀)
    (hv : IsNonlocalUpperSub σ I (fun _ ↦ 0) Ω v) (hvc : Continuous v) (hvg : ∀ x ∉ Ω, v x = g x)
    (hA : 0 ≤ A) (hgA : ∀ x, |g x| ≤ A) (hgh : ∀ x y, |g x - g y| ≤ A * ‖x - y‖ ^ α) (x : E) :
    v x - g b ≤ (12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c) * (3 * C) * ‖x - b‖ ^ α := by
  set K : ℝ := 12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c
  have hK : 0 ≤ K := by positivity
  have hKc : B₀ ≤ K * c := by
    have h1 : B₀ / c * c = B₀ := div_mul_cancel₀ _ hc.ne'
    have h2 : 0 ≤ 12 * ℓ⁻¹ ^ β / r₀ * A * c := by positivity
    simp only [K, add_mul]
    linarith
  have hβ : 0 < β := hα.trans hαβ
  have hC0 : 0 ≤ C := by
    refine (add_nonneg (inv_nonneg.2 (sub_nonneg.2 ?_)) (inv_nonneg.2 (sub_nonneg.2 ?_))).trans hC
    · exact Real.rpow_le_one (by norm_num) (by norm_num) hα.le
    · exact Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  set t := ‖x - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hW : ∀ n y, multiscaleBarrier ℓ β α r₀ n a b y ≤ 3 * C * ‖y - b‖ ^ α := fun n y ↦ by
    refine (multiscaleBarrier_le hℓ.le hℓ1 hα hαβ hr₀ n hab y).trans ?_
    have h1 : (3 * ‖y - b‖) ^ α ≤ 3 * ‖y - b‖ ^ α := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα1
    calc _ ≤ C * (3 * ‖y - b‖ ^ α) := mul_le_mul hC h1 (by positivity) hC0
      _ = _ := by ring
  have hlim : Filter.Tendsto (fun n : ℕ ↦ K * (3 * C) * t ^ α + 6 * A / r₀ *
      (r₀ * (1 / 2) ^ n) ^ α) Filter.atTop (nhds (K * (3 * C) * t ^ α)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ r₀ * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r₀
    have h2 := ((h1.rpow_const (.inr hα.le)).const_mul (6 * A / r₀)).const_add
      (K * (3 * C) * t ^ α)
    simpa [Real.zero_rpow hα.ne'] using h2
  refine ge_of_tendsto' hlim fun n ↦ ?_
  set δ := 6 * A / r₀ * (r₀ * (1 / 2) ^ n) ^ α
  have hδ : 0 ≤ δ := by positivity
  set w : E → ℝ := fun y ↦ K * multiscaleBarrier ℓ β α r₀ n a b y + (g b + δ)
  have hwc : Continuous w :=
    (continuous_const.mul (continuous_multiscaleBarrier hβ.le r₀ n a b)).add continuous_const
  have hwM : ∃ M, ∀ y, |w y| ≤ M := by
    refine ⟨K * ∑ j ∈ Finset.range (n + 1), (r₀ * (1 / 2) ^ j) ^ α + (A + δ), fun y ↦ ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans
      (add_le_add (hgA b) (abs_of_nonneg hδ).le)))
    rw [abs_of_nonneg (mul_nonneg hK (multiscaleBarrier_nonneg hℓ.le hr₀ n a b y))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hK
    exact mul_le_of_le_one_right (by positivity)
      ((exteriorBarrier_le hℓ.le hβ.le _).trans (Real.rpow_le_one hℓ.le hℓ1 hβ.le))
  have hws := isNonlocalLowerSuper_of_isPucciMajorized (f := fun _ ↦ 0) hd hσ0 hσ hl.le hlL hI hwc
    hwM (fun x hx ↦ (hbar n x hx).const_mul_add hK (g b + δ))
    (fun x hx ↦ by rw [sub_zero]; exact (hB₀ x hx).trans hKc)
  have hout : ∀ y ∉ Ω, v y ≤ w y := fun y hy ↦ by
    have h1 := min_rpow_le_multiscaleBarrier hℓ hℓ1 hα hα1 (β := β) hr₀ n hab y
    have h2 : g y - g b ≤ 2 * A / r₀ * min ‖y - b‖ r₀ ^ α := by
      rcases le_total ‖y - b‖ r₀ with h | h
      · rw [min_eq_left h]
        have h3 : A ≤ 2 * A / r₀ := by
          rw [le_div_iff₀ hr₀]
          nlinarith
        exact ((le_abs_self _).trans (hgh y b)).trans (by gcongr)
      · rw [min_eq_right h]
        have h3 : r₀ ≤ r₀ ^ α := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀1 hα1
        have h4 : 2 * A ≤ 2 * A / r₀ * r₀ ^ α := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
          gcongr
        linarith [(abs_le.1 (hgA y)).2, (abs_le.1 (hgA b)).1]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * A / r₀)
    have h4 : 12 * ℓ⁻¹ ^ β / r₀ * A * multiscaleBarrier ℓ β α r₀ n a b y ≤
        K * multiscaleBarrier ℓ β α r₀ n a b y :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (multiscaleBarrier_nonneg hℓ.le hr₀ n a b y)
    have h5 : 2 * A / r₀ * (6 * ℓ⁻¹ ^ β * multiscaleBarrier ℓ β α r₀ n a b y +
        3 * (r₀ * (1 / 2) ^ n) ^ α) =
          12 * ℓ⁻¹ ^ β / r₀ * A * multiscaleBarrier ℓ β α r₀ n a b y + δ := by
      simp only [δ]
      ring
    rw [hvg y hy]
    simp only [w]
    linarith
  have h1 := hv.le_of_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl hlL hI hT hΩ hΩb
    continuousOn_const hws (hvc.upperSemicontinuous.upperSemicontinuousOn _)
    (hwc.lowerSemicontinuous.lowerSemicontinuousOn _) hout x
  have h2 := mul_le_mul_of_nonneg_left (hW n x) hK
  simp only [w] at h1
  linarith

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
  set C₀ : ℝ := (1 - (1 / 2 : ℝ) ^ α)⁻¹ + (1 - (1 / 2 : ℝ) ^ (β - α))⁻¹ with hC₀
  have hC₀0 : 0 ≤ C₀ := add_nonneg
    (inv_nonneg.2 (sub_nonneg.2 (Real.rpow_le_one (by norm_num) (by norm_num) hα.le)))
    (inv_nonneg.2 (sub_nonneg.2 (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith))))
  set C₁ : ℝ := (12 * ℓ⁻¹ ^ β / r₀ + 1 / c) * (3 * C₀)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + 2, by positivity, fun Ω I ω v g A B₀ hΩ hΩR hext hI hT hB₀ hB₀0 hv hvc hvg hgA hgh b
    hb x ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hgA 0)
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hΩR
  obtain ⟨hv1, hv2⟩ := isNonlocalViscSol_iff.1 hv
  have hv2' : IsNonlocalUpperSub σ (fun v x ↦ -I (fun y ↦ -v y) x) (fun _ ↦ 0) Ω
      (fun x ↦ -v x) := by simpa using hv2.neg
  -- the estimate at the points of the boundary
  have hfr : ∀ b ∈ frontier Ω, ∀ x, |v x - g b| ≤ C₁ * (A + B₀) * ‖x - b‖ ^ α := fun b hb x ↦ by
    obtain ⟨a, hab, hdisj⟩ := hext b hb
    have hbR : ‖b‖ ≤ R := by
      have h1 := closure_mono hΩR (frontier_subset_closure hb)
      simpa using closure_ball_subset_closedBall h1
    have hbar' : ∀ n : ℕ, ∀ x ∈ Ω,
        IsPucciMajorized σ lam Lam (multiscaleBarrier ℓ β α r₀ n a b) x c := fun n x hx ↦ by
      refine hbar n a b x hab (lt_dist_of_disjoint_ball hΩ hr₀ hdisj hx) ?_
      have h1 := mem_ball_zero_iff.1 (hΩR hx)
      have h2 := dist_triangle x b a
      have h3 := norm_sub_le x b
      rw [← dist_eq_norm] at h3
      linarith
    have hK : (12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c) * (3 * C₀) * ‖x - b‖ ^ α ≤
        C₁ * (A + B₀) * ‖x - b‖ ^ α := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : 0 ≤ (12 * ℓ⁻¹ ^ β / r₀ * B₀ + 1 / c * A) * (3 * C₀) := by positivity
      have h2 : C₁ * (A + B₀) = (12 * ℓ⁻¹ ^ β / r₀ * A + B₀ / c) * (3 * C₀) +
          (12 * ℓ⁻¹ ^ β / r₀ * B₀ + 1 / c * A) * (3 * C₀) := by
        simp only [C₁]
        ring
      linarith
    have h1 := sub_boundary_le hd hσ0 hσ hl hlL hα hα1 hαβ hℓ hℓ1 hr₀ hr₀1 hc hab hbar' le_rfl hI
      hT hΩ hΩb (fun x hx ↦ (le_abs_self _).trans (hB₀ x hx)) hB₀0 hv1 hvc hvg hA hgA hgh x
    have hz : (fun y : E ↦ -(0 : E → ℝ) y) = 0 := by
      funext y
      simp
    have h2 := sub_boundary_le (g := fun x ↦ -g x) hd hσ0 hσ hl hlL hα hα1 hαβ hℓ hℓ1 hr₀ hr₀1 hc
      hab hbar' le_rfl hI.neg hT.neg hΩ hΩb
      (fun x hx ↦ by rw [hz]; exact (neg_le_abs _).trans (hB₀ x hx)) hB₀0 hv2' hvc.neg
      (fun x hx ↦ by rw [hvg x hx]) hA (fun x ↦ by rw [abs_neg]; exact hgA x)
      (fun x y ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hgh x y) x
    rw [abs_le]
    constructor <;> linarith
  -- arbitrary points outside
  have ht : 0 ≤ ‖x - b‖ ^ α := by positivity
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
    have h3 : ‖b' - b‖ ^ α ≤ 2 * ‖x - b‖ ^ α := by
      calc _ ≤ (2 * ‖x - b‖) ^ α := by gcongr
        _ = 2 ^ α * ‖x - b‖ ^ α := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ _ := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
    have h4 : C₁ * (A + B₀) * ‖x - b'‖ ^ α ≤ C₁ * (A + B₀) * ‖x - b‖ ^ α := by gcongr
    have h5 : A * ‖b' - b‖ ^ α ≤ A * (2 * ‖x - b‖ ^ α) := by gcongr
    have h6 := abs_sub_le (v x) (g b') (g b)
    have h7 : 0 ≤ B₀ * ‖x - b‖ ^ α := by positivity
    linarith [hfr b' hb' x, hgh b' b]
  · rw [hvg x hx]
    refine (hgh x b).trans (mul_le_mul_of_nonneg_right ?_ ht)
    have h1 : 0 ≤ C₁ * (A + B₀) := by positivity
    linarith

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
    have h1 := h y (x - y)
    have h2 := h x (y - x)
    rw [add_sub_cancel] at h1 h2
    rw [norm_sub_rev] at h2
    rw [abs_le]
    constructor <;> linarith
  intro x h
  have hh : 0 ≤ ‖h‖ ^ α := by positivity
  set D : ℝ := C₁ * (A + B₀) * ‖h‖ ^ α
  have hle : D + C₂ * (F * ‖h‖ ^ α) ≤ (C₁ + C₂) * (A + B₀ + F) * ‖h‖ ^ α := by
    have h1 : 0 ≤ (C₁ * F + C₂ * (A + B₀)) * ‖h‖ ^ α := by positivity
    simp only [D]
    linarith
  set Ω' : Set E := Ω ∩ (fun z ↦ z + h) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.inter (hΩ.preimage (continuous_add_const h))
  have hsub : Ω' ⊆ Ω := inter_subset_left
  have hout : ∀ z ∉ Ω', v (z + h) - v z + -D ≤ 0 := fun z hz ↦ by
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
    have h2 := h1.sub_isNonlocalLowerSuper_of_modulus hd hσ0 hσ hl.le hlL
      (fun x hx ↦ hI x (hsub hx)) ⟨hT.1, fun x hx a hxa ↦ hT.2 x (hsub hx) a (hsub hxa)⟩ hΩ'
      continuousOn_const continuousOn_const (IsNonlocalLowerSuper.mono hv2 hsub fun _ _ ↦ le_rfl)
    simpa using h2
  have h1 := hmax 0 Ω' _ (F * ‖h‖ ^ α) (by positivity) hΩ' (hsub.trans hΩR) hsubsol
    ((by fun_prop : Continuous fun z ↦ v (z + h) - v z + -D).upperSemicontinuous
      |>.upperSemicontinuousOn _) hout x
  linarith

end EllipticRegularity
