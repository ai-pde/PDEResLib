import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling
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
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun y : Phase d ↦ z.1 - y.1)
    (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z hz)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η := ε / (B + 1)
  have hη : 0 < η := by positivity
  have hηB : η * (B + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ (hw.sub (g := fun y ↦ η * y.1) (by fun_prop))
  have hmax' : ∀ y ∈ K, w y - η * y.1 ≤ w p - η * p.1 := fun y hy ↦ hmax hy
  rcases h p hp with hpM | ⟨h1, h2, h3, h4⟩
  · have h6 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB p hp)) hη.le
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
  simp (disch := fun_prop) only [kolmogorovOp_add_const_mul, kolmogorovOp_mul, vFDeriv_mul, hh0,
    hp0, hq0]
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
  have h := (hφ.of_le (WithTop.coe_le_coe.2 le_top)).isKineticC2On (U := univ)
  have h0 := continuousOn_univ.1 h.continuousOn_flowDeriv
  have h1 := continuousOn_univ.1 h.continuousOn_vFDeriv
  have h2 := continuousOn_univ.1 h.continuousOn_vFDeriv_two
  have hc := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    Lam).prod hK
  obtain ⟨M₁, hM₁⟩ := hc.exists_bound_of_continuousOn (f := fun q ↦ kolmogorovOp q.1 φ q.2)
    (by unfold kolmogorovOp hessianTrace; fun_prop)
  obtain ⟨M₂, hM₂⟩ := hc.exists_bound_of_continuousOn
    (f := fun q ↦ gradForm q.1 (vFDeriv φ q.2) (vFDeriv φ q.2)) (by unfold gradForm; fun_prop)
  refine ⟨max 1 (max M₁ M₂), le_max_left _ _, fun A hA y hy ↦ ?_⟩
  have hq : (A, y) ∈ closedBall 0 Lam ×ˢ K := ⟨mem_closedBall_zero_iff.2 hA, hy⟩
  exact ⟨(hM₁ _ hq).trans (by simp), (le_abs_self _).trans ((hM₂ _ hq).trans (by simp))⟩

/-- The closed box `[-1, 0] × B̄₁ × B̄₁`. -/
def unitBox (d : ℕ) : Set (Phase d) := Icc (-1) 0 ×ˢ closedBall 0 1 ×ˢ closedBall 0 1

/-- Near the points of the open unit ball in the box, the box contains the earlier points on the
free flow and the points with other velocities. -/
private theorem eventually_mem_unitBox {y : Phase d} (hy : y ∈ unitBox d) (hy1 : y ∈ ball 0 1) :
    (∀ᶠ s in 𝓝[<] 0, freeFlow y s ∈ unitBox d) ∧
      ∀ᶠ v in 𝓝 y.2.2, (y.1, y.2.1, v) ∈ unitBox d := by
  have hbox : ∀ q ∈ ball (0 : Phase d) 1, q.1 ≤ 0 → q ∈ unitBox d := fun q hq h ↦ by
    obtain ⟨h1, h2, h3⟩ := norm_phase_le_iff.1 (mem_ball_zero_iff.1 hq).le
    exact ⟨⟨(abs_le.1 h1).1, h⟩, mem_closedBall_zero_iff.2 h2, mem_closedBall_zero_iff.2 h3⟩
  constructor
  · filter_upwards [nhdsWithin_le_nhds (((continuous_freeFlow y).tendsto' 0 y
      (freeFlow_zero y)).eventually (isOpen_ball.mem_nhds hy1)), self_mem_nhdsWithin] with s h1 h2
    exact hbox _ h1 (add_nonpos hy.1.2 (le_of_lt h2))
  · have hc' : Continuous fun v ↦ ((y.1, y.2.1, v) : Phase d) := by fun_prop
    exact (hc'.continuousAt.eventually (isOpen_ball.mem_nhds hy1)).mono fun v h ↦ hbox _ h hy.1.2

/-- The derivative in a direction of the velocity is bounded by the quadratic form of the matrix. -/
private theorem mul_sq_fderiv_le {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hlow : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A ξ) ξ) {h : Phase d → ℝ} {y : Phase d}
    (hd : DifferentiableAt ℝ h y) (e : EuclideanSpace ℝ (Fin d)) :
    2000 * M * fderiv ℝ h y (0, 0, e) ^ 2 ≤
      1000 * M / lam * ‖e‖ ^ 2 * gradForm A (vFDeriv h y) (vFDeriv h y) := by
  rw [← vFDeriv_apply hd, ← sq_abs]
  calc _ ≤ 2000 * M * (‖vFDeriv h y‖ * ‖e‖) ^ 2 := by gcongr; exact (vFDeriv h y).le_opNorm e
    _ = 1000 * M / lam * ‖e‖ ^ 2 * (2 * lam * ‖vFDeriv h y‖ ^ 2) := by
      field_simp
      ring
    _ ≤ _ := by gcongr; exact le_gradForm hlow (vFDeriv h y)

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
  let φ : ContDiffBump (0 : Phase d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨M, hM, hcut⟩ := exists_cutoff_bound φ.contDiff hK Lam
  set b := (432 * M)⁻¹
  have hb0 : 0 < b := by positivity
  have hb : b * (432 * M) = 1 := inv_mul_cancel₀ (by positivity)
  set k := 1000 * M / lam
  have hk : 0 < k := by positivity
  refine ⟨√k / b, by positivity, fun A hlow hup U h N hU hh hsub hN e ↦ ?_⟩
  have hA : ∀ ξ, 0 ≤ inner ℝ (A ξ) ξ := fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow ξ)
  have h0 : (0 : Phase d) ∈ unitBox d := by simp [unitBox]
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 h0)
  have hφ : ∀ y, ContDiffAt ℝ 2 φ y := fun y ↦ φ.contDiffAt
  have hh2 := fun y hy ↦ hh.contDiffAt hU (z := y) hy 2
  have hp : ∀ y ∈ U, ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ h w (0, 0, e)) y := fun y hy ↦
    ((hh.contDiffAt hU hy 3).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hq := hh.fderiv_apply hU (a := (0, e, 0)) rfl
  have hP := fun y hy ↦ (hφ y).mul (hp y hy)
  have hQ := fun y (hy : y ∈ U) ↦ (hφ y).mul ((hφ y).mul ((hφ y).mul (hq.contDiffAt hU hy 2)))
  have hW := fun y hy ↦ ((((hP y hy).mul (hP y hy)).add ((contDiffAt_const (c := 2 * b)).mul
    ((hP y hy).mul (hQ y hy)))).add ((contDiffAt_const (c := 4 * b ^ 2)).mul
      ((hQ y hy).mul (hQ y hy)))).add ((contDiffAt_const (c := k * ‖e‖ ^ 2)).mul
        ((hh2 y hy).mul (hh2 y hy)))
  have key := le_of_kolmogorovOp_nonpos (M := k * ‖e‖ ^ 2 * N ^ 2) hA hK
    (fun y hy ↦ (hW y (hsub hy)).continuousAt.continuousWithinAt) (fun y hy ↦ ?_) 0 h0
  · simp only [φ.eventuallyEq_one.eq_of_nhds, one_mul, Pi.one_apply] at key
    exact abs_le_of_bernstein hb0 (by nlinarith) hk hN0 (norm_nonneg e) key
  · by_cases hy1 : y ∈ ball 0 1
    · have hyU := hsub hy
      refine .inr ⟨hW y hyU, ?_, eventually_mem_unitBox hy hy1⟩
      exact kolmogorovOp_bernstein_nonpos hA (hφ y) (hh2 y hyU) (hp y hyU) (hq.contDiffAt hU hyU 2)
        (hh.eq_zero y hyU) (hh.kolmogorovOp_fderiv_apply hU hyU _) (hq.eq_zero y hyU) hM hb
        ((abs_of_nonneg φ.nonneg).trans_le φ.le_one) (hcut A hup y hy).1 (hcut A hup y hy).2
        (mul_sq_fderiv_le hlam (by positivity) hlow ((hh2 y hyU).differentiableAt two_ne_zero) e)
    · left
      have h1 : φ y = 0 := φ.zero_of_le_dist (not_lt.1 hy1)
      have h2 : h y * h y ≤ N ^ 2 := by nlinarith [abs_le.1 (hN y hy)]
      simpa [h1] using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ k * ‖e‖ ^ 2)

end EllipticRegularity.Kinetic
