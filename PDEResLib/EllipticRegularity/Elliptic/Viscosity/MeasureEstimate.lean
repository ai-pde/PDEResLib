import PDEResLib.EllipticRegularity.Elliptic.Viscosity.ABP
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Scaling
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
  ext i j
  have hdiff : ∀ {g : E → ℝ}, ContDiffAt ℝ 2 g x → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    fun hg ↦ (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  have hB : ∀ {g : E → ℝ}, ContDiffAt ℝ 2 g x →
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) x := fun hg ↦
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h : (fun y ↦ fderiv ℝ (fun y ↦ ψ y - φ y) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1) -
        fderiv ℝ φ y (EuclideanSpace.single j 1) := by
    filter_upwards [hdiff hψ, hdiff hφ] with y h1 h2
    rw [(h1.hasFDerivAt.fun_sub h2.hasFDerivAt).fderiv]
    rfl
  simp only [hessian, Matrix.sub_apply]
  rw [h.fderiv_eq, ((hB hψ).hasFDerivAt.fun_sub (hB hφ).hasFDerivAt).fderiv]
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
    have hsb : ‖s‖ ≤ b := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simpa using hb0.le
      have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
      have hz : y + ‖s‖⁻¹ • s ∈ ball (0 : E) 3 := by
        rw [mem_ball_zero_iff] at hy1 ⊢
        have h1 : ‖‖s‖⁻¹ • s‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hsn.ne']
        linarith [norm_add_le y (‖s‖⁻¹ • s)]
      have h1 := (hs _ hz).trans (convexEnvelope_le hbdd hz)
      have h2 : (ball (0 : E) 1).indicator (fun y' ↦ -max (-(u y' + φ y')) 0)
          (y + ‖s‖⁻¹ • s) ≤ 0 :=
        Set.indicator_nonpos (fun _ _ ↦ neg_nonpos.2 (le_max_right _ _)) _
      rw [← hyΓ, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hsn.ne'] at h1
      linarith [hφb y, hu0 y hy1]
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
  have hLam : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨C, hC, habp⟩ := abp d hd hl hlL
  -- the barrier parameters
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set μ : ℝ := d * Lam / (2 * lam * ρ ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμρ : 2 * μ * lam * ρ ^ 2 = d * Lam := by rw [hμ]; field_simp
  set e₀ : ℝ := Real.exp (-μ) with he₀
  set e₁ : ℝ := Real.exp (-μ * θ ^ 2) with he₁
  have he : e₀ < e₁ := by
    have hθ2 : θ ^ 2 < 1 := by nlinarith
    exact Real.exp_lt_exp.2 (by nlinarith [mul_lt_mul_of_pos_left hθ2 hμ0])
  set b : ℝ := 2 / (e₁ - e₀) with hb
  have hb0 : 0 < b := div_pos two_pos (by linarith)
  have hbe : b * (e₁ - e₀) = 2 := div_mul_cancel₀ _ (by linarith)
  set φ : E → ℝ := fun y ↦ -b * Real.exp (-μ * ‖y - 0‖ ^ 2) + b * e₀ with hφ
  set B : ℝ := 2 * b * μ * d * Lam with hB
  set ξ : E → ℝ := fun x ↦
    max (-b * (Real.exp (-μ * ‖x - 0‖ ^ 2) * (4 * μ ^ 2 * lam * ‖x - 0‖ ^ 2 - 2 * μ * d * Lam))) 0
    with hξ
  have hG1 : ∀ y : E, Real.exp (-μ * ‖y - 0‖ ^ 2) ≤ 1 := fun y ↦
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y - 0‖])
  have hφb : ∀ y, -b ≤ φ y := fun y ↦ by
    have := hG1 y; have := Real.exp_pos (-μ); simp only [hφ]; nlinarith
  have hφs : ∀ y ∈ sphere (0 : E) 1, φ y = 0 := fun y hy ↦ by
    rw [mem_sphere_zero_iff_norm] at hy
    simp [hφ, hy, he₀]
  have hφθ : ∀ y ∈ ball (0 : E) θ, φ y ≤ -2 := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    have : e₁ ≤ Real.exp (-μ * ‖y - 0‖ ^ 2) := by
      rw [he₁, Real.exp_le_exp, sub_zero]
      have := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
      nlinarith [mul_le_mul_of_nonneg_left this hμ0.le]
    simp only [hφ]
    nlinarith [mul_le_mul_of_nonneg_left this hb0.le]
  have hξB : ∀ y, ξ y ≤ (ball (0 : E) ρ).indicator (fun _ ↦ B) y := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E) ρ
    · rw [Set.indicator_of_mem hy]
      refine max_le ?_ (by positivity)
      have h1 := hG1 y
      have h2 := Real.exp_pos (-μ * ‖y - 0‖ ^ 2)
      have h3 : 0 ≤ 4 * μ ^ 2 * lam * ‖y - 0‖ ^ 2 := by positivity
      have h4 := mul_nonneg (mul_nonneg hb0.le h2.le) h3
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * b * μ * d * Lam)
      simp only [hB]
      nlinarith
    · rw [Set.indicator_of_notMem hy]
      refine max_le ?_ le_rfl
      rw [mem_ball_zero_iff, not_lt] at hy
      have hy2 : ρ ^ 2 ≤ ‖y - 0‖ ^ 2 := by rw [sub_zero]; exact pow_le_pow_left₀ hρ0.le hy 2
      have : 0 ≤ 4 * μ ^ 2 * lam * ‖y - 0‖ ^ 2 - 2 * μ * d * Lam := by
        have := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 4 * μ ^ 2 * lam)
        nlinarith
      have := Real.exp_pos (-μ * ‖y - 0‖ ^ 2)
      have := mul_nonneg this.le ‹0 ≤ 4 * μ ^ 2 * lam * ‖y - 0‖ ^ 2 - 2 * μ * d * Lam›
      nlinarith
  have hξ0 : ∀ y, 0 ≤ ξ y := fun y ↦ le_max_right _ _
  have hξc : Continuous ξ := by simp only [hξ]; fun_prop
  have hφC : ∀ x, ContDiffAt ℝ 2 φ x := fun x ↦
    ((contDiff_const.mul (contDiff_gauss (0 : E) μ)).add contDiff_const).contDiffAt
  have hbμ : 0 < b * μ := by positivity
  refine ⟨b + 1 + 2 * (b * μ), 1 / (2 * C), (1 / (2 * C * B)) ^ d, by linarith, by positivity,
    by positivity,
    fun Ω u f hu hfc hu0 hΩ ⟨x₁, hx₁, hux₁⟩ hf ↦ ?_⟩
  -- `w = u + φ ∈ S̄(f + ξ)`
  have hw : IsPucciSuper lam Lam (fun x ↦ f x + ξ x) Ω (fun x ↦ u x + φ x) :=
    (hu.add_contDiff hl hlL fun x _ ↦ hφC x).mono_rhs fun x _ ↦ by
      have := pucciPlus_hessian_barrier_le hl hlL hb0.le hμ0.le (a := b * e₀) x
      simp only [hξ]
      linarith [le_max_left (-b * (Real.exp (-μ * ‖x - 0‖ ^ 2) *
        (4 * μ ^ 2 * lam * ‖x - 0‖ ^ 2 - 2 * μ * d * Lam))) 0]
  have hB1 : ball (0 : E) 1 ⊆ Ω := ball_subset_closedBall.trans hΩ
  have hx₁1 : x₁ ∈ ball (0 : E) 1 := ball_subset_ball hθ.le hx₁
  have key := habp (fun x ↦ u x + φ x) (fun x ↦ f x + ξ x) (hw.mono hB1)
    (hw.1.mono hΩ) ((hfc.mono hΩ).add hξc.continuousOn)
    (fun y hy ↦ by
      rw [hφs y hy]
      linarith [hu0 y (hΩ (sphere_subset_closedBall hy))]) x₁ hx₁1
  set K := {y | y ∈ ball (0 : E) 1 ∧ u y + φ y = convexEnvelope (ball 0 3)
    ((ball (0 : E) 1).indicator fun y' ↦ -max (-(u y' + φ y')) 0) y} with hK
  -- the left side is at least `1`
  have hlhs : (1 : ENNReal) ≤ ENNReal.ofReal (max (-(u x₁ + φ x₁)) 0) := by
    rw [ENNReal.one_le_ofReal]
    linarith [hφθ x₁ hx₁, le_max_left (-(u x₁ + φ x₁)) 0]
  -- on the contact set, `w ≤ 0`, hence `u ≤ b`
  have hKsub : K ⊆ Ω := fun y hy ↦ hB1 hy.1
  have hKu : ∀ y ∈ K, u y ≤ b ∧ ∃ p : E, ‖p‖ ≤ b + 2 * (b * μ) ∧
      ∀ y' ∈ ball (0 : E) 1, u y + ⟪p, y' - y⟫ - b * μ * ‖y' - y‖ ^ 2 ≤ u y' := fun y hy ↦
    exists_slope_of_eq_convexEnvelope hb0 hμ0 (fun y hy ↦ hu0 y (hB1 hy)) hφ hφb hy.1 hy.2
  -- the right side: `‖(f + ξ)⁺‖_{L^d(K)} ≤ ‖f‖_{L^d(Ω)} + B |K ∩ B_ρ|^{1/d}`
  have hmeasK : AEStronglyMeasurable f (volume.restrict K) :=
    ((hfc.mono hB1).aestronglyMeasurable measurableSet_ball).mono_measure
      (Measure.restrict_mono_set _ fun y hy ↦ hy.1)
  have hrhs : eLpNorm (fun y ↦ max (f y + ξ y) 0) d (volume.restrict K) ≤
      ENNReal.ofReal (1 / (2 * C)) +
        ENNReal.ofReal B * volume (ball (0 : E) ρ ∩ K) ^ (1 / (d : ℝ)) := by
    calc eLpNorm (fun y ↦ max (f y + ξ y) 0) d (volume.restrict K)
        ≤ eLpNorm ((fun y ↦ ‖f y‖) + (ball (0 : E) ρ).indicator fun _ ↦ B) d
            (volume.restrict K) := by
          have hmax : Continuous (fun y : ℝ ↦ max y 0) := continuous_id.max continuous_const
          have hmeas : AEStronglyMeasurable (fun y ↦ max (f y + ξ y) 0) (volume.restrict K) :=
            hmax.comp_aestronglyMeasurable (hmeasK.add hξc.aestronglyMeasurable)
          refine eLpNorm_mono hmeas fun y ↦ ?_
          have h1 := hξB y
          have h2 : 0 ≤ (ball (0 : E) ρ).indicator (fun _ ↦ B) y :=
            Set.indicator_nonneg (fun _ _ ↦ by positivity) y
          rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply,
            Real.norm_of_nonneg (by positivity)]
          exact max_le (by linarith [le_abs_self (f y), Real.norm_eq_abs (f y)]) (by positivity)
      _ ≤ eLpNorm (fun y ↦ ‖f y‖) d (volume.restrict K) +
            eLpNorm ((ball (0 : E) ρ).indicator fun _ ↦ B) d (volume.restrict K) :=
          eLpNorm_add_le (by exact_mod_cast hd)
      _ ≤ _ := by
          rw [eLpNorm_norm f hmeasK, eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
            (by exact_mod_cast hd.ne') (by simp),
            Measure.restrict_apply measurableSet_ball, Real.eNorm_of_nonneg (by positivity),
            ENNReal.toReal_natCast]
          gcongr
          exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hKsub)).trans hf
  -- conclude
  set A : Set E := {y | y ∈ ball (0 : E) r ∧ u y ≤ b + 1 + 2 * (b * μ) ∧
    ∃ p : E, ‖p‖ ≤ b + 1 + 2 * (b * μ) ∧ ∀ y' ∈ ball (0 : E) 1,
      u y + ⟪p, y' - y⟫ - (b + 1 + 2 * (b * μ)) / 2 * ‖y' - y‖ ^ 2 ≤ u y'} with hA
  set V := volume A
  have hKV : volume (ball (0 : E) ρ ∩ K) ≤ V := by
    refine measure_mono fun y ⟨hy, hyK⟩ ↦ ?_
    obtain ⟨h1, p, hp, h2⟩ := hKu y hyK
    refine ⟨ball_subset_ball (by rw [hρ]; linarith) hy, by linarith, p, by linarith,
      fun y' hy' ↦ le_trans ?_ (h2 y' hy')⟩
    have h3 : 0 ≤ (b + 1) * ‖y' - y‖ ^ 2 := by positivity
    linarith
  have hVsub : A ⊆ ball (0 : E) r := fun _ hy ↦ hy.1
  have hVtop : V ≠ ⊤ :=
    ((measure_mono hVsub).trans_lt (measure_ball_lt_top (x := (0 : E)) (r := r))).ne
  have hmain :
      (1 : ENNReal) ≤ ENNReal.ofReal (C * (1 / (2 * C) + B * V.toReal ^ (1 / (d : ℝ)))) := by
    refine hlhs.trans (key.trans ?_)
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (by positivity), ENNReal.ofReal_toReal hVtop]
    gcongr
    exact hrhs.trans (by gcongr)
  rw [ENNReal.one_le_ofReal] at hmain
  have hv : 1 / (2 * C * B) ≤ V.toReal ^ (1 / (d : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    nlinarith
  rw [← ENNReal.ofReal_toReal hVtop]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 / (2 * C * B)) ^ d ≤ (V.toReal ^ (1 / (d : ℝ))) ^ d :=
        pow_le_pow_left₀ (by positivity) hv d
    _ = V.toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hd'.ne',
          Real.rpow_one]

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
  set T : E → E := fun x ↦ z + ρ • x with hT
  have hTc : Continuous T := by fun_prop
  have hTz : ∀ y, T (ρ⁻¹ • (y - z)) = y := fun y ↦ by
    simp [hT, smul_smul, hρ.ne']
  have hnorm : ∀ y, ‖T y - z‖ = ρ * ‖y‖ := fun y ↦ by
    simp [hT, norm_smul, Real.norm_of_nonneg hρ.le]
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_of_eLpNorm_ne_top fun h ↦ by
      rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hρ).ne'] at hf
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hf)
  -- `v = u ∘ T / t ∈ S̄(ρ² f ∘ T / t)` on `T⁻¹ Ω`
  have hv := (hu.comp_affine z hρ).affine hl hlL (inv_nonneg.2 ht.le) 0
  have key := hunit (T ⁻¹' Ω) (fun x ↦ t⁻¹ * u (T x) + 0) (fun x ↦ t⁻¹ * (ρ ^ 2 * f (T x))) hv
    (continuousOn_const.mul (continuousOn_const.mul (hfc.comp hTc.continuousOn fun _ h ↦ h)))
    (fun y hy ↦ by have := hu0 _ hy; positivity)
    (fun y hy ↦ hΩ (by
      rw [mem_closedBall, dist_eq_norm, hnorm]
      rw [mem_closedBall_zero_iff] at hy
      nlinarith))
    ⟨ρ⁻¹ • (x - z), by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), ← dist_eq_norm,
        inv_mul_lt_iff₀ hρ, mul_comm]
      exact hx, by
      rw [hTz, add_zero, inv_mul_le_one₀ ht]; exact hux⟩
    (by
      rw [show (fun x ↦ t⁻¹ * (ρ ^ 2 * f (T x))) = (t⁻¹ * ρ ^ 2) • fun x ↦ f (z + ρ • x) by
        funext x; simp [hT, mul_assoc],
        eLpNorm_const_smul, eLpNorm_comp_affine hd z hρ (hg := hfm),
          Real.eNorm_of_nonneg (by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal (t⁻¹ * ρ ^ 2 * ρ⁻¹) * eLpNorm f d (volume.restrict Ω)
          = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal ρ * eLpNorm f d (volume.restrict Ω)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp
        _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (ε₀ * t) := by gcongr
        _ = ENNReal.ofReal ε₀ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp)
  -- transfer the measure back
  have hpre : {y | y ∈ ball (0 : E) r ∧ t⁻¹ * u (T y) + 0 ≤ M} =
      T ⁻¹' {y | y ∈ ball z (r * ρ) ∧ u y ≤ M * t} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_ball, dist_eq_norm, hnorm, sub_zero,
      add_zero, inv_mul_le_iff₀ ht]
    rw [mul_comm r ρ, mul_lt_mul_iff_right₀ hρ, mul_comm t M]
  rw [hpre, volume_preimage_affine z hρ] at key
  calc ENNReal.ofReal (c * ρ ^ d)
      ≤ ENNReal.ofReal (ρ ^ d) * (ENNReal.ofReal (ρ ^ (-(d : ℝ))) *
          volume {y | y ∈ ball z (r * ρ) ∧ u y ≤ M * t}) := by
        rw [mul_comm c, ENNReal.ofReal_mul (by positivity)]
        gcongr
    _ = volume {y | y ∈ ball z (r * ρ) ∧ u y ≤ M * t} := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hρ.le,
          Real.rpow_natCast, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

end EllipticRegularity
