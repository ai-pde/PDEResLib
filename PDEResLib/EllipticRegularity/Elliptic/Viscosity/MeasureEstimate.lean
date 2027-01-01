import PDEResLib.EllipticRegularity.Elliptic.Viscosity.ABP
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Scaling
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum
import PDEResLib.Toolkit.Calculus.Convex.Alexandrov

/-!
# The basic measure estimate

For a nonnegative supersolution `u ∈ S̄(λ, Λ, f)` (Caffarelli–Cabré, Lemma 4.5):

* `measure_estimate_isPucciSuper_unit` — if `u ≥ 0` in a set `Ω ⊇ B̄_1`, `u ≤ 1` somewhere in
  `B_θ` (`θ < 1`) and `‖f‖_{L^d(Ω)} ≤ ε₀`, then `|{u ≤ M} ∩ B_r| ≥ c` (`M, ε₀, c` depend on
  `d, λ, Λ, θ, r`);
* `measure_contact_isPucciSuper_unit` — more precisely, `u` is touched from below by paraboloids of
  bounded opening on a set of measure at least `c`;
* `measure_estimate_isPucciSuper` — the same at scale `ρ` and level `t`: for `B̄_ρ(z) ⊆ Ω`,
  `u ≤ t` somewhere in `B_{θρ}(z)` and `ρ ‖f‖_{L^d(Ω)} ≤ ε₀ t`, `|{u ≤ M t} ∩ B_{rρ}(z)| ≥ c ρᵈ`.

**Proof.** The barrier (Lemma 4.1) is the Gaussian `φ = a − b exp(−μ|x|²)`, with `φ = 0` on `∂B_1`,
`φ ≤ −2` on `B_θ`, `φ ≥ −b`, and `𝓜⁺(D²φ) ≤ ξ` for a continuous `0 ≤ ξ ≤ B` vanishing outside `B_r`
(`μ` large). Then `w = u + φ ∈ S̄(f + ξ)` (`IsPucciSuper.add_contDiff`), `w ≥ 0` on `∂B_1` and
`w ≤ −1` somewhere, so ABP gives `1 ≤ C ‖(f + ξ)⁺‖_{L^d(K)}` over the contact set `K ⊆ {w ≤ 0}`.
On `K`, `u ≤ −φ ≤ b`, and `‖ξ‖_{L^d(K)} ≤ B |K ∩ B_r|^{1/d}`, so `|{u ≤ b + 1} ∩ B_r|` is bounded
below once `‖f‖_{L^d} ≤ 1/(2C)`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Lemma 4.5.
-/

open MeasureTheory Metric Filter Topology Geometry
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Adding a smooth function to a supersolution -/

/-- `D²(ψ − φ) = D²ψ − D²φ` for `ψ, φ` that are `C²` at `x`. -/
theorem hessian_sub {φ ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x) (hφ : ContDiffAt ℝ 2 φ x) :
    hessian (fun y ↦ ψ y - φ y) x = hessian ψ x - hessian φ x := by
  have hB {g : E → ℝ} (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : fderiv ℝ (fun y ↦ ψ y - φ y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ ψ y - fderiv ℝ φ y := by
    filter_upwards [hψ.eventually (by simp), hφ.eventually (by simp)] with y h1 h2
    exact fderiv_fun_sub (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero)
  ext i j
  rw [Matrix.sub_apply, hessian_apply_of_differentiableAt (hB (hψ.sub hφ)),
    hessian_apply_of_differentiableAt (hB hψ), hessian_apply_of_differentiableAt (hB hφ),
    h.fderiv_eq, fderiv_fun_sub (hB hψ) (hB hφ)]
  rfl

/-- `u ∈ S̄(λ, Λ, f)` and `φ ∈ C²` give `u + φ ∈ S̄(λ, Λ, f + 𝓜⁺(D²φ))`. -/
theorem IsPucciSuper.add_contDiff (hl : 0 < lam) (hlL : lam ≤ Lam) {f u φ : E → ℝ} {Ω : Set E}
    (hu : IsPucciSuper lam Lam f Ω u) (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x) :
    IsPucciSuper lam Lam (fun x ↦ f x + pucciPlus lam Lam (hessian φ x)) Ω
      (fun x ↦ u x + φ x) := by
  refine ⟨hu.1.add fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt,
    fun x₀ hx₀ ψ hψ he hle ↦ ?_⟩
  have h := hu.2 x₀ hx₀ (fun y ↦ ψ y - φ y) (hψ.sub (hφ x₀ hx₀)) (by simp only at he ⊢; linarith)
    (hle.mono fun y hy ↦ by simp only at hy ⊢; linarith)
  dsimp only at h ⊢
  rw [hessian_sub hψ (hφ x₀ hx₀)] at h
  have h2 := pucciMinus_add_le hl hlL (M := hessian ψ x₀ - hessian φ x₀) (N := hessian φ x₀)
  rw [sub_add_cancel] at h2
  linarith

/-! ### The Gaussian barrier -/

/-- `𝓜⁺(D²(a − b G)) ≤ −b G (4μ²λ|x|² − 2μdΛ)` for the Gaussian `G = exp(−μ|x|²)`, `b, μ ≥ 0`. -/
theorem pucciPlus_hessian_barrier_le (hl : 0 < lam) (hlL : lam ≤ Lam) {a b μ : ℝ} (hb : 0 ≤ b)
    (hμ : 0 ≤ μ) (x : E) :
    pucciPlus lam Lam (hessian (fun y ↦ -b * Real.exp (-μ * ‖y - 0‖ ^ 2) + a) x) ≤
      -b * (Real.exp (-μ * ‖x - 0‖ ^ 2) * (4 * μ ^ 2 * lam * ‖x - 0‖ ^ 2 - 2 * μ * d * Lam)) := by
  have h := le_pucciMinus_hessian_gauss hl hlL (0 : E) x hμ
  rw [hessian_const_mul_add, show (-b) • hessian (fun y ↦ Real.exp (-μ * ‖y - 0‖ ^ 2)) x =
    b • -hessian (fun y ↦ Real.exp (-μ * ‖y - 0‖ ^ 2)) x by rw [neg_smul, smul_neg],
    pucciPlus_smul hb]
  have h2 := pucciMinus_eq_neg_pucciPlus (lam := lam) (Lam := Lam)
    (M := hessian (fun y ↦ Real.exp (-μ * ‖y - 0‖ ^ 2)) x)
  nlinarith [mul_le_mul_of_nonneg_left h hb]

/-! ### The measure estimate -/

/-- The Gaussian `exp(−μ|y|²)` lies above a paraboloid of opening `2μ` which touches it at `y`. -/
theorem exp_neg_mul_norm_sq_ge {μ : ℝ} (hμ : 0 ≤ μ) (y y' : E) :
    Real.exp (-μ * ‖y‖ ^ 2) + ⟪(-(2 * μ * Real.exp (-μ * ‖y‖ ^ 2))) • y, y' - y⟫ -
      μ * ‖y' - y‖ ^ 2 ≤ Real.exp (-μ * ‖y'‖ ^ 2) := by
  set G := Real.exp (-μ * ‖y‖ ^ 2) with hG
  have hG0 : 0 < G := Real.exp_pos _
  have hG1 : G ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y‖])
  have h1 : ‖y'‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, y' - y⟫ + ‖y' - y‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have h2 : Real.exp (-μ * ‖y'‖ ^ 2) =
      G * Real.exp (-μ * (2 * ⟪y, y' - y⟫ + ‖y' - y‖ ^ 2)) := by
    rw [hG, ← Real.exp_add, h1]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-μ * (2 * ⟪y, y' - y⟫ + ‖y' - y‖ ^ 2))) hG0.le
  have h4 : G * (μ * ‖y' - y‖ ^ 2) ≤ 1 * (μ * ‖y' - y‖ ^ 2) := by gcongr
  rw [h2, real_inner_smul_left]
  linarith

/-- **The slope at contact points with the convex envelope.** If `u ≥ 0` and the sum of `u` and the
barrier `φ = −b exp(−μ |y|²) + a` agrees at `y` with the convex envelope of its negative part, then
`u(y) ≤ b`, and `u` is touched from below at `y` by a paraboloid with a bounded slope. -/
private theorem exists_slope_of_eq_convexEnvelope {b μ a : ℝ} (hb0 : 0 < b) (hμ0 : 0 < μ)
    {u φ : E → ℝ} (hu0 : ∀ y ∈ ball (0 : E) 1, 0 ≤ u y)
    (hφ : φ = fun y ↦ -b * Real.exp (-μ * ‖y - 0‖ ^ 2) + a) (hφb : ∀ y, -b ≤ φ y) {y : E}
    (hy1 : y ∈ ball (0 : E) 1) (hyΓ : u y + φ y = convexEnvelope (ball 0 3)
      ((ball (0 : E) 1).indicator fun y' ↦ -max (-(u y' + φ y')) 0) y) :
    u y ≤ b ∧ ∃ p : E, ‖p‖ ≤ b + 2 * (b * μ) ∧
      ∀ y' ∈ ball (0 : E) 1, u y + ⟪p, y' - y⟫ - b * μ * ‖y' - y‖ ^ 2 ≤ u y' := by
  have hbdd : BddBelow (((ball (0 : E) 1).indicator fun y' ↦ -max (-(u y' + φ y')) 0) ''
      ball 0 3) := by
    refine ⟨-b, ?_⟩
    rintro _ ⟨y', -, rfl⟩
    by_cases hy' : y' ∈ ball (0 : E) 1
    · rw [Set.indicator_of_mem hy', neg_le_neg_iff]
      exact max_le (by linarith [hu0 y' hy', hφb y']) hb0.le
    · rw [Set.indicator_of_notMem hy']
      linarith
  have hy3 : y ∈ ball (0 : E) 3 := ball_subset_ball (by norm_num) hy1
  obtain ⟨s, hs⟩ := (convexOn_convexEnvelope (convex_ball _ _) hbdd).exists_forall_add_inner_le
    isOpen_ball hy3
  have hle := convexEnvelope_le hbdd hy3
  rw [← hyΓ, Set.indicator_of_mem hy1] at hle
  have : u y + φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    rw [max_eq_right (by linarith)] at hle
    linarith
  refine ⟨by linarith [hφb y], s - (b * (2 * μ * Real.exp (-μ * ‖y‖ ^ 2))) • y, ?_,
    fun y' hy' ↦ ?_⟩
  · -- the slope of the supporting plane is bounded, since the envelope is nonpositive in `B_3`
    have hsv (v : E) (hv : ‖v‖ = 1) : ⟪s, v⟫ ≤ b := by
      have hz : y + v ∈ ball (0 : E) 3 := mem_ball_zero_iff.2
        (by linarith [norm_add_le y v, mem_ball_zero_iff.1 hy1])
      have h1 := ((hs _ hz).trans (convexEnvelope_le hbdd hz)).trans
        (Set.indicator_nonpos (fun _ _ ↦ neg_nonpos.2 (le_max_right _ _)) _)
      rw [← hyΓ, add_sub_cancel_left] at h1
      linarith [hφb y, hu0 y hy1]
    have hsb : ‖s‖ ≤ b := by
      rw [← innerSL_apply_norm ℝ s]
      refine ContinuousLinearMap.opNorm_le_of_unit_norm hb0.le fun v hv ↦
        abs_le.2 ⟨neg_le.1 ?_, hsv v hv⟩
      simpa using hsv (-v) (by rwa [norm_neg])
    have h3 : ‖(b * (2 * μ * Real.exp (-μ * ‖y‖ ^ 2))) • y‖ ≤ b * (2 * μ * 1) * 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h4 : Real.exp (-μ * ‖y - 0‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y - 0‖])
      rw [sub_zero] at h4
      gcongr
      exact (mem_ball_zero_iff.1 hy1).le
    linarith [norm_sub_le s ((b * (2 * μ * Real.exp (-μ * ‖y‖ ^ 2))) • y)]
  · have hy'3 : y' ∈ ball (0 : E) 3 := ball_subset_ball (by norm_num) hy'
    have h1 := (hs _ hy'3).trans (convexEnvelope_le hbdd hy'3)
    rw [← hyΓ, Set.indicator_of_mem hy'] at h1
    have h2 := le_max_left (-(u y' + φ y')) 0
    have h3 := mul_le_mul_of_nonneg_left (exp_neg_mul_norm_sq_ge hμ0.le y y') hb0.le
    rw [real_inner_smul_left] at h3
    rw [inner_sub_left, real_inner_smul_left]
    simp only [hφ, sub_zero] at h1 h2
    linarith

/-- **The barrier.** For `θ < 1` and `ρ > 0` there are `b, μ > 0` such that the function
`φ = b (exp(−μ) − exp(−μ |y|²))` satisfies `φ ≤ −2` on `B_θ` and `𝓜⁺(D²φ) ≤ ξ` for a continuous
function `0 ≤ ξ ≤ B` which vanishes outside `B_ρ`. -/
private theorem exists_gauss_barrier (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {θ ρ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < 1) (hρ : 0 < ρ) :
    ∃ b μ B : ℝ, 0 < b ∧ 0 < μ ∧ 0 < B ∧
      (∀ y ∈ ball (0 : E) θ, -b * Real.exp (-μ * ‖y - 0‖ ^ 2) + b * Real.exp (-μ) ≤ -2) ∧
      ∃ ξ : E → ℝ, Continuous ξ ∧ (∀ y, ξ y ≤ (ball (0 : E) ρ).indicator (fun _ ↦ B) y) ∧
        ∀ y, pucciPlus lam Lam (hessian (fun y ↦ -b * Real.exp (-μ * ‖y - 0‖ ^ 2) +
          b * Real.exp (-μ)) y) ≤ ξ y := by
  have hLam : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨μ, hμ0, hμρ⟩ : ∃ μ : ℝ, 0 < μ ∧ 2 * μ * lam * ρ ^ 2 = d * Lam :=
    ⟨d * Lam / (2 * lam * ρ ^ 2), by positivity, by field_simp⟩
  have he : 0 < Real.exp (-μ * θ ^ 2) - Real.exp (-μ) := by
    have hθ2 : θ ^ 2 < 1 := by nlinarith
    exact sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith [mul_lt_mul_of_pos_left hθ2 hμ0]))
  set b : ℝ := 2 / (Real.exp (-μ * θ ^ 2) - Real.exp (-μ))
  have hb0 : 0 < b := by positivity
  have hbe : b * (Real.exp (-μ * θ ^ 2) - Real.exp (-μ)) = 2 := div_mul_cancel₀ _ he.ne'
  refine ⟨b, μ, 2 * b * μ * d * Lam, hb0, hμ0, by positivity, fun y hy ↦ ?_, fun x ↦
    max (-b * (Real.exp (-μ * ‖x - 0‖ ^ 2) * (4 * μ ^ 2 * lam * ‖x - 0‖ ^ 2 - 2 * μ * d * Lam))) 0,
    by fun_prop, fun y ↦ ?_,
    fun y ↦ (pucciPlus_hessian_barrier_le hl hlL hb0.le hμ0.le y).trans (le_max_left _ _)⟩
  · have h1 : Real.exp (-μ * θ ^ 2) ≤ Real.exp (-μ * ‖y - 0‖ ^ 2) := by
      rw [Real.exp_le_exp, sub_zero, neg_mul, neg_mul, neg_le_neg_iff]
      gcongr
      exact (mem_ball_zero_iff.1 hy).le
    nlinarith [mul_le_mul_of_nonneg_left h1 hb0.le]
  · have h2 := Real.exp_pos (-μ * ‖y - 0‖ ^ 2)
    by_cases hy : y ∈ ball (0 : E) ρ
    · rw [Set.indicator_of_mem hy]
      refine max_le ?_ (by positivity)
      have h1 : Real.exp (-μ * ‖y - 0‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y - 0‖])
      have h3 : 0 ≤ b * Real.exp (-μ * ‖y - 0‖ ^ 2) * (4 * μ ^ 2 * lam * ‖y - 0‖ ^ 2) := by
        positivity
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * b * μ * d * Lam)
      linarith
    · rw [Set.indicator_of_notMem hy]
      refine max_le ?_ le_rfl
      have hy2 : ρ ^ 2 ≤ ‖y - 0‖ ^ 2 := by
        rw [mem_ball, dist_eq_norm, not_lt] at hy
        gcongr
      have h3 : 0 ≤ 4 * μ ^ 2 * lam * ‖y - 0‖ ^ 2 - 2 * μ * d * Lam := by
        have := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 4 * μ ^ 2 * lam)
        linear_combination this - 2 * μ * hμρ
      rw [neg_mul, neg_nonpos]
      positivity

/-- `1 ≤ C (1/(2C) + B V^{1/n})` gives `V ≥ (1/(2CB))ⁿ`. -/
theorem ofReal_pow_le_of_one_le {C B : ℝ} (hC : 0 < C) (hB : 0 < B) {n : ℕ} (hn : n ≠ 0)
    {V : ENNReal} (h : 1 ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (1 / (2 * C)) + ENNReal.ofReal B * V ^ (1 / (n : ℝ)))) :
    ENNReal.ofReal ((1 / (2 * C * B)) ^ n) ≤ V := by
  rcases eq_or_ne V ⊤ with rfl | hV
  · exact le_top
  lift V to NNReal using hV
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg V.coe_nonneg (by positivity),
    ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC.le, ENNReal.one_le_ofReal, mul_add, mul_one_div,
    div_mul_cancel_right₀ hC.ne'] at h
  have h1 : 1 / (2 * C * B) ≤ (V : ℝ) ^ (1 / (n : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((V : ℝ) ^ (1 / (n : ℝ))) ^ n := by gcongr
    _ = _ := by rw [one_div, Real.rpow_inv_natCast_pow V.coe_nonneg hn]

/-- **The measure of the contact set.** In the situation of the basic measure estimate, `u` is
touched from below in `B_1`, on a set of measure at least `c` in `B_r`, by paraboloids with a
bounded opening and a bounded slope. -/
theorem measure_contact_isPucciSuper_unit (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {θ r : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < 1) (hr : 0 < r) :
    ∃ M ε₀ c : ℝ, 1 < M ∧ 0 < ε₀ ∧ 0 < c ∧ ∀ (Ω : Set E) (u f : E → ℝ),
      IsPucciSuper lam Lam f Ω u → ContinuousOn f Ω → (∀ x ∈ Ω, 0 ≤ u x) →
      closedBall (0 : E) 1 ⊆ Ω → (∃ x ∈ ball (0 : E) θ, u x ≤ 1) →
      eLpNorm f d (volume.restrict Ω) ≤ ENNReal.ofReal ε₀ →
      ENNReal.ofReal c ≤ volume {y | y ∈ ball (0 : E) r ∧ u y ≤ M ∧ ∃ p : E, ‖p‖ ≤ M ∧
        ∀ y' ∈ ball (0 : E) 1, u y + ⟪p, y' - y⟫ - M / 2 * ‖y' - y‖ ^ 2 ≤ u y'} := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨C, hC, habp⟩ := abp d hd hl hlL
  obtain ⟨b, μ, B, hb0, hμ0, hB, hφθ, ξ, hξc, hξB, hφξ⟩ :=
    exists_gauss_barrier hd hl hlL hθ0 hθ (half_pos hr)
  set φ : E → ℝ := fun y ↦ -b * Real.exp (-μ * ‖y - 0‖ ^ 2) + b * Real.exp (-μ) with hφ
  have hφb : ∀ y, -b ≤ φ y := fun y ↦ by
    have h1 : Real.exp (-μ * ‖y - 0‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y - 0‖])
    have h2 : 0 < b * Real.exp (-μ) := by positivity
    simp only [hφ]
    nlinarith
  have hφC : ContDiff ℝ 2 φ := (contDiff_const.mul (contDiff_gauss (0 : E) μ)).add contDiff_const
  have hbμ : 0 < b * μ := by positivity
  refine ⟨b + 1 + 2 * (b * μ), 1 / (2 * C), (1 / (2 * C * B)) ^ d, by linarith, by positivity,
    by positivity, fun Ω u f hu hfc hu0 hΩ ⟨x₁, hx₁, hux₁⟩ hf ↦ ?_⟩
  have hB1 : ball (0 : E) 1 ⊆ Ω := ball_subset_closedBall.trans hΩ
  -- the estimate for `w = u + φ ∈ S̄(f + ξ)` with the contact set `K`
  have hw : IsPucciSuper lam Lam (fun x ↦ f x + ξ x) Ω (fun x ↦ u x + φ x) :=
    (hu.add_contDiff hl hlL fun x _ ↦ hφC.contDiffAt).mono_rhs fun x _ ↦ by gcongr; exact hφξ x
  have key := habp (fun x ↦ u x + φ x) (fun x ↦ f x + ξ x) (hw.mono hB1)
    (hw.1.mono hΩ) ((hfc.mono hΩ).add hξc.continuousOn)
    (fun y hy ↦ by
      have h1 := hu0 y (hΩ (sphere_subset_closedBall hy))
      simpa [hφ, mem_sphere_zero_iff_norm.1 hy] using h1) x₁ (ball_subset_ball hθ.le hx₁)
  set K := {y | y ∈ ball (0 : E) 1 ∧ u y + φ y = convexEnvelope (ball 0 3)
    ((ball (0 : E) 1).indicator fun y' ↦ -max (-(u y' + φ y')) 0) y}
  have hK1 : K ⊆ ball (0 : E) 1 := fun y hy ↦ hy.1
  have hrhs := eLpNorm_max_add_le (p := d) (by exact_mod_cast hd) (ENNReal.natCast_ne_top d)
    (((hfc.mono hB1).aestronglyMeasurable measurableSet_ball).mono_measure
      (Measure.restrict_mono_set volume hK1)) hξc.aestronglyMeasurable measurableSet_ball hB.le hξB
  rw [Measure.restrict_apply measurableSet_ball, ENNReal.toReal_natCast] at hrhs
  -- on `K` the function `u` is touched by paraboloids
  set A : Set E := {y | y ∈ ball (0 : E) r ∧ u y ≤ b + 1 + 2 * (b * μ) ∧
    ∃ p : E, ‖p‖ ≤ b + 1 + 2 * (b * μ) ∧ ∀ y' ∈ ball (0 : E) 1,
      u y + ⟪p, y' - y⟫ - (b + 1 + 2 * (b * μ)) / 2 * ‖y' - y‖ ^ 2 ≤ u y'}
  have hKA : volume (ball (0 : E) (r / 2) ∩ K) ≤ volume A := by
    refine measure_mono fun y ⟨hy, hyK⟩ ↦ ?_
    obtain ⟨h1, p, hp, h2⟩ := exists_slope_of_eq_convexEnvelope hb0 hμ0
      (fun y hy ↦ hu0 y (hB1 hy)) hφ hφb hyK.1 hyK.2
    refine ⟨ball_subset_ball (by linarith) hy, by linarith, p, by linarith,
      fun y' hy' ↦ le_trans ?_ (h2 y' hy')⟩
    have h3 : 0 ≤ (b + 1) * ‖y' - y‖ ^ 2 := by positivity
    linarith
  refine ofReal_pow_le_of_one_le hC hB hd.ne' ?_
  calc 1 ≤ ENNReal.ofReal (max (-(u x₁ + φ x₁)) 0) := by
        rw [ENNReal.one_le_ofReal]
        linarith [hφθ x₁ hx₁, le_max_left (-(u x₁ + φ x₁)) 0]
    _ ≤ _ := by
        refine key.trans (mul_le_mul_right (hrhs.trans ?_) _)
        gcongr
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hK1.trans hB1))).trans hf

/-- **Basic measure estimate** at unit scale (Caffarelli–Cabré, Lemma 4.5). -/
theorem measure_estimate_isPucciSuper_unit (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {θ r : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < 1) (hr : 0 < r) :
    ∃ M ε₀ c : ℝ, 1 < M ∧ 0 < ε₀ ∧ 0 < c ∧ ∀ (Ω : Set E) (u f : E → ℝ),
      IsPucciSuper lam Lam f Ω u → ContinuousOn f Ω → (∀ x ∈ Ω, 0 ≤ u x) →
      closedBall (0 : E) 1 ⊆ Ω → (∃ x ∈ ball (0 : E) θ, u x ≤ 1) →
      eLpNorm f d (volume.restrict Ω) ≤ ENNReal.ofReal ε₀ →
      ENNReal.ofReal c ≤ volume {y | y ∈ ball (0 : E) r ∧ u y ≤ M} := by
  obtain ⟨M, ε₀, c, hM, hε₀, hc, h⟩ := measure_contact_isPucciSuper_unit hd hl hlL hθ0 hθ hr
  exact ⟨M, ε₀, c, hM, hε₀, hc, fun Ω u f hu hfc hu0 hΩ hx hf ↦
    (h Ω u f hu hfc hu0 hΩ hx hf).trans (measure_mono fun y hy ↦ ⟨hy.1, hy.2.1⟩)⟩

/-- **Basic measure estimate** at scale `ρ` and level `t`. -/
theorem measure_estimate_isPucciSuper (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {θ r : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < 1) (hr : 0 < r) :
    ∃ M ε₀ c : ℝ, 1 < M ∧ 0 < ε₀ ∧ 0 < c ∧ ∀ (Ω : Set E) (u f : E → ℝ) (z : E) (ρ t : ℝ),
      0 < ρ → 0 < t → IsPucciSuper lam Lam f Ω u → ContinuousOn f Ω → (∀ x ∈ Ω, 0 ≤ u x) →
      closedBall z ρ ⊆ Ω → (∃ x ∈ ball z (θ * ρ), u x ≤ t) →
      ENNReal.ofReal ρ * eLpNorm f d (volume.restrict Ω) ≤ ENNReal.ofReal (ε₀ * t) →
      ENNReal.ofReal (c * ρ ^ d) ≤ volume {y | y ∈ ball z (r * ρ) ∧ u y ≤ M * t} := by
  obtain ⟨M, ε₀, c, hM, hε₀, hc, hunit⟩ := measure_estimate_isPucciSuper_unit hd hl hlL hθ0 hθ hr
  refine ⟨M, ε₀, c, hM, hε₀, hc, fun Ω u f z ρ t hρ ht hu hfc hu0 hΩ ⟨x, hx, hux⟩ hf ↦ ?_⟩
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_of_eLpNorm_ne_top fun h ↦ by
      rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hρ).ne'] at hf
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hf)
  rw [mul_comm] at hx
  obtain ⟨x', hx', rfl⟩ := exists_mem_ball_affine_eq hρ hx
  -- `v = u ∘ T / t ∈ S̄(ρ² f ∘ T / t)` on `T⁻¹ Ω`
  have hv := (hu.comp_affine z hρ).affine hl hlL (inv_nonneg.2 ht.le) 0
  simp only [add_zero] at hv
  have key := hunit _ _ _ hv
    (continuousOn_const.mul (continuousOn_const.mul (hfc.comp (by fun_prop) fun _ h ↦ h)))
    (fun y hy ↦ mul_nonneg (inv_nonneg.2 ht.le) (hu0 _ hy))
    (fun y hy ↦ hΩ (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hy)))
    ⟨x', hx', (inv_mul_le_one₀ ht).2 hux⟩
    (eLpNorm_inv_mul_le ht ((eLpNorm_sq_mul_comp_affine hd z hρ hfm).trans_le hf))
  rw [mul_comm c, ENNReal.ofReal_mul (by positivity), volume_eq_preimage_affine z hρ]
  refine mul_le_mul_right ?_ _
  refine key.trans (measure_mono fun y hy ↦ ⟨?_, ?_⟩)
  · rw [mul_comm r]
    exact (preimage_affine_ball_zero z hρ r).ge hy.1
  · rw [mul_comm M]
    exact (inv_mul_le_iff₀ ht).1 hy.2

end EllipticRegularity
