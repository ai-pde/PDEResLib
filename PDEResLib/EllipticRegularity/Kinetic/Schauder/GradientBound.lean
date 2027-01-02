import PDEResLib.EllipticRegularity.Kinetic.Schauder.Operator

/-!
# The maximum principle and a gradient bound for the Kolmogorov equation

The gradient bound follows from the maximum principle for the Bernstein function `(φ p)² + 2b (φ
p)(φ³ q) + 4b² (φ³ q)² + k h²`, where `φ` is a cutoff, `p = ∂ᵥ h` and `q = ∂ₓ h`. The mixed term `p
q` gives the coercivity in `q`, since the commutator of `∂ᵥ` and `L` is `∂ₓ`.

## Main results

* `le_of_kolmogorovOp_nonpos`: the **maximum principle** on a compact set.
* `kolmogorovOp_bernstein_nonpos`: the Bernstein function is a subsolution.
* `exists_gradient_le_of_isKolmogorov`: the gradient bound at the origin.
-/

open Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- **The maximum principle.** -/
theorem le_of_kolmogorovOp_nonpos (hA : ∀ ξ, 0 ≤ inner ℝ (A ξ) ξ) {K : Set (Phase d)}
    (hK : IsCompact K) {w : Phase d → ℝ} (hw : ContinuousOn w K) {M : ℝ}
    (h : ∀ z ∈ K, w z ≤ M ∨ ContDiffAt ℝ 2 w z ∧ kolmogorovOp A w z ≤ 0 ∧
      (∀ᶠ s in 𝓝[<] 0, freeFlow z s ∈ K) ∧ ∀ᶠ v in 𝓝 z.2.2, (z.1, z.2.1, v) ∈ K) :
    ∀ z ∈ K, w z ≤ M := by
  intro z hz
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y ∈ K, |y.1| ≤ B :=
    hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z hz)
  have hBt : ∀ p ∈ K, z.1 - p.1 ≤ 2 * B + 1 := fun p hp ↦ by
    linarith only [(abs_le.1 (hB z hz)).2, (abs_le.1 (hB p hp)).1]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η := ε / (2 * B + 1)
  have hη : 0 < η := by positivity
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩
    (f := fun y ↦ w y - η * y.1)
    (hw.sub (continuous_const.mul continuous_fst).continuousOn)
  have hmax' : ∀ y ∈ K, w y - η * y.1 ≤ w p - η * p.1 := fun y hy ↦ hmax hy
  rcases h p hp with hpM | ⟨h1, h2, h3, h4⟩
  · have h6 := mul_le_mul_of_nonneg_left (hBt p hp) hη.le
    rw [div_mul_cancel₀ _ (by positivity)] at h6
    linarith [hmax' z hz]
  · exfalso
    have h5 : hessianTrace A (vFDeriv (vFDeriv w) p) ≤ 0 :=
      hessianTrace_fderiv_fderiv_nonpos_of_isLocalMax (f := fun v ↦ w (p.1, p.2.1, v)) hA
        (ContDiffAt.comp p.2.2 (f := fun v ↦ (p.1, p.2.1, v)) h1 (by fun_prop))
        (h4.mono fun v hv ↦ by simpa using hmax' _ hv)
    have h6 : DifferentiableAt ℝ (fun s ↦ w (freeFlow p s)) 0 :=
      DifferentiableAt.comp (0 : ℝ) (by simpa using h1.differentiableAt two_ne_zero)
        (by unfold freeFlow; fun_prop)
    have h7 : η ≤ flowDeriv w p := by
      refine ge_of_tendsto h6.hasDerivAt.tendsto_slope_zero_left ?_
      filter_upwards [h3, self_mem_nhdsWithin] with s hs hs0
      have h8 := hmax' _ hs
      rw [zero_add, freeFlow_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff_of_neg hs0]
      simp only [freeFlow] at h8 ⊢
      linarith
    rw [kolmogorovOp] at h2
    linarith

/-- The form `⟪A∇f, ∇g⟫ + ⟪A∇g, ∇f⟫` is linear in the first argument. -/
theorem gradForm_add_smul_left (a b : ℝ) (l l' m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    gradForm A (a • l + b • l') m = a * gradForm A l m + b * gradForm A l' m := by
  simp only [gradForm, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The form is linear in the second argument. -/
theorem gradForm_add_smul_right (a b : ℝ) (l l' m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    gradForm A m (a • l + b • l') = a * gradForm A m l + b * gradForm A m l' := by
  rw [gradForm_comm, gradForm_add_smul_left, gradForm_comm A l, gradForm_comm A l']

/-- The inequality between numbers in Bernstein's computation. -/
private theorem bernstein_scalar {p u x F M b : ℝ} (hM : 1 ≤ M) (hb : b * (432 * M) = 1)
    (hx : |x| ≤ M) (hF0 : 0 ≤ F) (hF : F ≤ M) :
    -2 * p * u + (2 * x + 15 * F) * p ^ 2 + 2 * b * ((4 * x + 7 * F) * p * u - u ^ 2) +
      b ^ 2 * (24 * x + 196 * F) * u ^ 2 ≤ 2000 * M * p ^ 2 := by
  have hb0 : 0 < b := pos_of_mul_pos_left (hb ▸ one_pos) (by positivity)
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have h1 := mul_nonneg hb0.le (sq_nonneg (u + 1728 * M * p))
  have h2 := mul_nonneg hb0.le (sq_nonneg (u - 4 * (4 * x + 7 * F) * p))
  have h3 : b * (4 * x + 7 * F) ^ 2 * p ^ 2 ≤ b * (11 * M) ^ 2 * p ^ 2 := by
    gcongr ?_ * ?_ * _
    exact sq_le_sq' (by linarith) (by linarith)
  have h4 : b ^ 2 * (24 * x + 196 * F) * u ^ 2 ≤ b ^ 2 * (220 * M) * u ^ 2 := by
    gcongr
    linarith
  have h5 : (2 * x + 15 * F) * p ^ 2 ≤ 17 * M * p ^ 2 := by
    gcongr
    linarith
  have h6 : 0 ≤ b * u ^ 2 := by positivity
  have h7 : 0 ≤ M * p ^ 2 := by positivity
  linear_combination 1 / 4 * h1 + 1 / 4 * h2 + 4 * h3 + h4 + h5 + 107 / 108 * h6 +
    109676 / 432 * h7 + (2 * p * u + 746980 / 432 * (M * p ^ 2) + 220 / 432 * (b * u ^ 2)) * hb

/-- **Bernstein's computation in `v` and `x`.** -/
theorem kolmogorovOp_bernstein_nonpos (hA : ∀ ξ, 0 ≤ inner ℝ (A ξ) ξ) {φ h p q : Phase d → ℝ}
    {y : Phase d} {M b K : ℝ} (hφ : ContDiffAt ℝ 2 φ y) (hh : ContDiffAt ℝ 2 h y)
    (hp : ContDiffAt ℝ 2 p y) (hq : ContDiffAt ℝ 2 q y) (hh0 : kolmogorovOp A h y = 0)
    (hp0 : kolmogorovOp A p y = -q y) (hq0 : kolmogorovOp A q y = 0) (hM : 1 ≤ M)
    (hb : b * (432 * M) = 1) (hφ0 : |φ y| ≤ 1) (hφL : |kolmogorovOp A φ y| ≤ M)
    (hφG : gradForm A (vFDeriv φ y) (vFDeriv φ y) ≤ M)
    (hK : 2000 * M * p y ^ 2 ≤ K * gradForm A (vFDeriv h y) (vFDeriv h y)) :
    kolmogorovOp A (fun y ↦ φ y * p y * (φ y * p y) +
      2 * b * (φ y * p y * (φ y * (φ y * (φ y * q y)))) +
      4 * b ^ 2 * (φ y * (φ y * (φ y * q y)) * (φ y * (φ y * (φ y * q y)))) +
      K * (h y * h y)) y ≤ 0 := by
  have hP := hφ.mul hp
  have hQ := hφ.mul (hφ.mul (hφ.mul hq))
  rw [kolmogorovOp_add_const_mul _ (((hP.mul hP).add (contDiffAt_const.mul (hP.mul hQ))).add
      (contDiffAt_const.mul (hQ.mul hQ))) (hh.mul hh),
    kolmogorovOp_add_const_mul _ ((hP.mul hP).add (contDiffAt_const.mul (hP.mul hQ))) (hQ.mul hQ),
    kolmogorovOp_add_const_mul _ (hP.mul hP) (hP.mul hQ), kolmogorovOp_mul hP hP,
    kolmogorovOp_mul hP hQ, kolmogorovOp_mul hQ hQ, kolmogorovOp_mul hh hh, kolmogorovOp_mul hφ hp,
    kolmogorovOp_mul hφ (hφ.mul (hφ.mul hq)), kolmogorovOp_mul hφ (hφ.mul hq),
    kolmogorovOp_mul hφ hq, vFDeriv_mul hφ hp, vFDeriv_mul hφ (hφ.mul (hφ.mul hq)),
    vFDeriv_mul hφ (hφ.mul hq), vFDeriv_mul hφ hq, hh0, hp0, hq0]
  have hform := fun l ↦ le_gradForm (lam := 0) (fun ξ ↦ by simpa using hA ξ) l
  have i0 := hform (vFDeriv φ y)
  have i1 := hform ((1 / 2 * φ y) • vFDeriv p y + (5 / 2 * p y) • vFDeriv φ y)
  have i2 := hform ((1 / 2 * φ y) • vFDeriv p y +
    (1 / 2 * p y + 2 * b * (φ y ^ 2 * q y)) • vFDeriv φ y)
  have i3 := hform ((b * φ y ^ 3) • vFDeriv q y +
    (3 * b * (φ y ^ 2 * q y) + 3 * p y) • vFDeriv φ y)
  have i4 := hform ((b * φ y ^ 3) • vFDeriv q y + (15 * b * (φ y ^ 2 * q y)) • vFDeriv φ y)
  have i5 := hform ((1 : ℝ) • (φ y • vFDeriv p y +
    (p y + 6 * b * (φ y ^ 2 * q y)) • vFDeriv φ y) + (2 * b * φ y ^ 3) • vFDeriv q y)
  have i6 := bernstein_scalar (p := p y) (u := φ y ^ 2 * q y) (x := φ y * kolmogorovOp A φ y) hM hb
    (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hφ0).trans hφL)
    (by simpa using i0) hφG
  simp only [gradForm_add_smul_left, gradForm_add_smul_right,
    gradForm_comm A (vFDeriv p y) (vFDeriv φ y), gradForm_comm A (vFDeriv q y) (vFDeriv φ y),
    gradForm_comm A (vFDeriv q y) (vFDeriv p y)] at i1 i2 i3 i4 i5 ⊢
  linear_combination i1 + i2 + i3 + i4 + 1 / 2 * i5 + i6 + hK

/-- Bounds of a smooth function and its derivatives on a compact set, uniform in `A`. -/
private theorem exists_cutoff_bound {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) {K : Set (Phase d)}
    (hK : IsCompact K) (Lam : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), ‖A‖ ≤ Lam →
      ∀ y ∈ K, |kolmogorovOp A φ y| ≤ M ∧ gradForm A (vFDeriv φ y) (vFDeriv φ y) ≤ M := by
  have h2 : ∀ y, ContDiffAt ℝ 2 φ y := fun y ↦ (hφ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨M₀, h0⟩ := hK.exists_bound_of_continuousOn (f := flowDeriv φ) (by
    simp only [funext fun y ↦ flowDeriv_eq_fderiv ((h2 y).differentiableAt two_ne_zero)]
    exact ((hφ.continuous_fderiv (by simp)).clm_apply (by fun_prop)).continuousOn)
  obtain ⟨M₁, h1⟩ := hK.exists_bound_of_continuousOn (f := vFDeriv φ) fun y _ ↦
    (contDiffAt_vFDeriv (m := 1) (h2 y) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M₂, h3⟩ := hK.exists_bound_of_continuousOn (f := vFDeriv (vFDeriv φ)) fun y _ ↦
    (contDiffAt_vFDeriv (m := 0) (contDiffAt_vFDeriv (m := 1) (h2 y) (by norm_num))
      (by norm_num)).continuousAt.continuousWithinAt
  refine ⟨max 1 (max (M₀ + d * (Lam * M₂)) (2 * Lam * M₁ ^ 2)), le_max_left _ _,
    fun A hA y hy ↦ ⟨?_, ?_⟩⟩
  · have hLam := (norm_nonneg A).trans hA
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    refine (abs_sub _ _).trans (add_le_add (h0 y hy) ((abs_hessianTrace_le _ _).trans ?_))
    rw [finrank_euclideanSpace_fin]
    gcongr
    exact h3 y hy
  · have hLam := (norm_nonneg A).trans hA
    refine ((gradForm_le hA _).trans ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    gcongr
    exact h1 y hy

/-- The closed box `[-1, 0] × B̄₁ × B̄₁`. -/
def unitBox (d : ℕ) : Set (Phase d) := Icc (-1) 0 ×ˢ closedBall 0 1 ×ˢ closedBall 0 1

/-- The cutoff function `(1 + t) (1 − |x|²) (1 − |v|²)`. -/
private def boxCutoff (y : Phase d) : ℝ := (1 + y.1) * ((1 - ‖y.2.1‖ ^ 2) * (1 - ‖y.2.2‖ ^ 2))

/-- The cutoff function is smooth. -/
private theorem contDiff_boxCutoff : ContDiff ℝ ∞ (boxCutoff (d := d)) := by
  have h1 : ContDiff ℝ ∞ fun y : Phase d ↦ ‖y.2.1‖ ^ 2 := contDiff_snd.fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun y : Phase d ↦ ‖y.2.2‖ ^ 2 := contDiff_snd.snd.norm_sq ℝ
  exact (contDiff_const.add contDiff_fst).mul ((contDiff_const.sub h1).mul (contDiff_const.sub h2))

/-- The cutoff function on the box: it is between zero and one, and the points where it is positive
are in the interior, or at the final time. -/
private theorem boxCutoff_mem {y : Phase d} (hy : y ∈ unitBox d) : |boxCutoff y| ≤ 1 ∧
    (boxCutoff y ≠ 0 → (∀ᶠ s in 𝓝[<] 0, freeFlow y s ∈ unitBox d) ∧
      ∀ᶠ v in 𝓝 y.2.2, (y.1, y.2.1, v) ∈ unitBox d) := by
  obtain ⟨⟨ht1, ht0⟩, hx, hv⟩ := hy
  rw [mem_closedBall_zero_iff] at hx hv
  have hx2 : ‖y.2.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have hv2 : ‖y.2.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [boxCutoff, abs_of_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith)
      (by linarith)))]
    refine (mul_le_of_le_one_left (mul_nonneg (by linarith) (by linarith)) (by linarith)).trans ?_
    exact (mul_le_of_le_one_left (by linarith) (by linarith [sq_nonneg ‖y.2.1‖])).trans
      (by linarith [sq_nonneg ‖y.2.2‖])
  · obtain ⟨h1, h2, h3⟩ : 1 + y.1 ≠ 0 ∧ 1 - ‖y.2.1‖ ^ 2 ≠ 0 ∧ 1 - ‖y.2.2‖ ^ 2 ≠ 0 := by
      simpa [boxCutoff, not_or] using h
    have ht : -1 < y.1 := lt_of_le_of_ne ht1 fun h ↦ h1 (by linarith)
    have hx' : ‖y.2.1‖ < 1 := lt_of_le_of_ne hx fun h ↦ h2 (by rw [h]; norm_num)
    have hv' : ‖y.2.2‖ < 1 := lt_of_le_of_ne hv fun h ↦ h3 (by rw [h]; norm_num)
    constructor
    · have c1 : ∀ᶠ s in 𝓝 (0 : ℝ), -1 < y.1 + s :=
        (by fun_prop : Continuous fun s ↦ y.1 + s).continuousAt.eventually_const_lt (by simpa)
      have c2 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖y.2.1 + s • y.2.2‖ < 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦ ‖y.2.1 + s • y.2.2‖).continuousAt.eventually_lt_const
          (by simpa)
      filter_upwards [c1.filter_mono nhdsWithin_le_nhds, c2.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s s1 s2 s3
      exact ⟨⟨s1.le, (add_neg_of_nonpos_of_neg ht0 s3).le⟩, mem_closedBall_zero_iff.2 s2.le,
        mem_closedBall_zero_iff.2 hv⟩
    · filter_upwards [continuous_norm.continuousAt.eventually_lt_const hv'] with v hv
      exact ⟨⟨ht1, ht0⟩, mem_closedBall_zero_iff.2 hx, mem_closedBall_zero_iff.2 hv.le⟩

/-- The derivative in a direction of the velocity is bounded by the quadratic form of the matrix. -/
private theorem mul_sq_fderiv_le {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) {h : Phase d → ℝ} {y : Phase d}
    (hd : DifferentiableAt ℝ h y) (e : EuclideanSpace ℝ (Fin d)) :
    2000 * fderiv ℝ h y (0, 0, e) ^ 2 ≤
      1000 / lam * ‖e‖ ^ 2 * gradForm A (vFDeriv h y) (vFDeriv h y) := by
  have h3 : fderiv ℝ h y (0, 0, e) ^ 2 ≤ (‖vFDeriv h y‖ * ‖e‖) ^ 2 := by
    rw [← vFDeriv_apply hd]
    exact sq_le_sq.2 (((vFDeriv h y).le_opNorm e).trans (le_abs_self _))
  calc _ ≤ 2000 * (‖vFDeriv h y‖ * ‖e‖) ^ 2 := by gcongr
    _ = 1000 / lam * ‖e‖ ^ 2 * (2 * lam * ‖vFDeriv h y‖ ^ 2) := by
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      exact le_gradForm hlow (vFDeriv h y)

/-- The bounds of the derivatives `p` and `q` by a bound of the Bernstein function. -/
private theorem abs_le_of_bernstein {b k N p q h n : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) (hk : 0 < k)
    (hN : 0 ≤ N) (hn : 0 ≤ n) (key : p * p + 2 * b * (p * q) + 4 * b ^ 2 * (q * q) +
      k * n ^ 2 * (h * h) ≤ k * n ^ 2 * N ^ 2) :
    |p| ≤ √k / b * N * n ∧ |q| ≤ √k / b * N * n := by
  have h2 := mul_nonneg (by positivity : 0 ≤ k * n ^ 2) (mul_self_nonneg h)
  have h3 : ∀ r : ℝ, b ^ 2 * r ^ 2 ≤ k * n ^ 2 * N ^ 2 → |r| ≤ √k / b * N * n := fun r hr ↦ by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hk.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith
  have h4 : b ^ 2 ≤ 3 / 4 := by nlinarith
  constructor <;> refine h3 _ ?_
  · refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans ?_
    nlinarith [sq_nonneg (p + 4 * b * q)]
  · nlinarith [sq_nonneg (p + b * q), sq_nonneg (b * q)]

/-- **The interior gradient bound** at the origin: a solution `h` with `|h| ≤ N` on the box
`[-1, 0] × B̄₁ × B̄₁` satisfies `|∇_v h(0)| + |∇ₓh(0)| ≤ C N`. -/
theorem exists_gradient_le_of_isKolmogorov (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) → ‖A‖ ≤ Lam →
      ∀ (U : Set (Phase d)) (h : Phase d → ℝ) (N : ℝ), IsOpen U → IsKolmogorov A h U →
      unitBox d ⊆ U → (∀ y ∈ unitBox d, |h y| ≤ N) → ∀ e,
        |fderiv ℝ h 0 (0, 0, e)| ≤ C * N * ‖e‖ ∧ |fderiv ℝ h 0 (0, e, 0)| ≤ C * N * ‖e‖ := by
  have hK : IsCompact (unitBox d) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨M, hM, hcut⟩ := exists_cutoff_bound (contDiff_boxCutoff (d := d)) hK Lam
  set b := (432 * M)⁻¹
  have hb0 : 0 < b := by positivity
  have hb : b * (432 * M) = 1 := inv_mul_cancel₀ (by positivity)
  have hb1 : b ≤ 1 / 432 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  set k := 1000 * M / lam
  have hk : 0 < k := by positivity
  refine ⟨√k / b, by positivity, fun A hlow hup U h N hU hh hsub hN e ↦ ?_⟩
  have h0 : (0 : Phase d) ∈ unitBox d := by simp [unitBox]
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 h0)
  have hq := hh.fderiv_apply hU (a := (0, e, 0)) rfl
  have hp : ∀ y ∈ U, ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ h w (0, 0, e)) y := fun y hy ↦
    ((hh.contDiffAt hU hy 3).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hφ : ∀ y, ContDiffAt ℝ 2 (boxCutoff (d := d)) y := fun y ↦
    (contDiff_boxCutoff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hhN : ∀ y ∈ unitBox d, k * ‖e‖ ^ 2 * (h y * h y) ≤ k * ‖e‖ ^ 2 * N ^ 2 := fun y hy ↦ by
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hN y hy)).1 (abs_le.1 (hN y hy)).2)
      (by positivity)
  have hP := fun y hy ↦ (hφ y).mul (hp y hy)
  have hQ := fun y (hy : y ∈ U) ↦ (hφ y).mul ((hφ y).mul ((hφ y).mul (hq.contDiffAt hU hy 2)))
  have hW := fun y hy ↦ ((((hP y hy).mul (hP y hy)).add ((contDiffAt_const (c := 2 * b)).mul
    ((hP y hy).mul (hQ y hy)))).add ((contDiffAt_const (c := 4 * b ^ 2)).mul
      ((hQ y hy).mul (hQ y hy)))).add ((contDiffAt_const (c := k * ‖e‖ ^ 2)).mul
        ((hh.contDiffAt hU hy 2).mul (hh.contDiffAt hU hy 2)))
  have key := le_of_kolmogorovOp_nonpos (M := k * ‖e‖ ^ 2 * N ^ 2)
    (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ)) hK
    (fun y hy ↦ (hW y (hsub hy)).continuousAt.continuousWithinAt) (fun y hy ↦ ?_) 0 h0
  · have h1 : boxCutoff (0 : Phase d) = 1 := by simp [boxCutoff]
    simp only [h1, one_mul] at key
    exact abs_le_of_bernstein hb0 (by linarith) hk hN0 (norm_nonneg e) key
  · rcases eq_or_ne (boxCutoff y) 0 with h1 | h1
    · left
      simpa [h1] using hhN y hy
    · have hyU := hsub hy
      refine .inr ⟨hW y hyU, ?_, (boxCutoff_mem hy).2 h1⟩
      refine kolmogorovOp_bernstein_nonpos
        (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ)) (hφ y) (hh.contDiffAt hU hyU 2)
        (hp y hyU) (hq.contDiffAt hU hyU 2) (hh.eq_zero y hyU)
        (hh.kolmogorovOp_fderiv_apply hU hyU _) (hq.eq_zero y hyU) hM hb (boxCutoff_mem hy).1
        (hcut A hup y hy).1 (hcut A hup y hy).2 ?_
      have h2 := mul_sq_fderiv_le hlam hlow ((hh.contDiffAt hU hyU 2).differentiableAt
        two_ne_zero) e
      calc _ ≤ M * (1000 / lam * ‖e‖ ^ 2 * gradForm A (vFDeriv h y) (vFDeriv h y)) := by
            linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ M)]
        _ = _ := by ring

end EllipticRegularity.Kinetic
