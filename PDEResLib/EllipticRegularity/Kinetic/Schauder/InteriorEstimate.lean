import PDEResLib.EllipticRegularity.Foundations.Mechanisms.WeightedAbsorption
import PDEResLib.EllipticRegularity.Kinetic.Schauder.FrozenCoefficients

/-!
# Interior Schauder estimates for kinetic equations

The second-order derivatives on the right side of the estimate at one point are absorbed with
weights in the distance of the boundary. The comparison of the Taylor polynomials at two points
gives the Hölder continuity of `∇ᵥ² f` and `(∂ₜ + v·∇ₓ) f`.

## Main results

* `exists_weighted_hessian_le`: the weighted bound of the second-order derivatives.
* `exists_kinetic_schauder_estimate`: the **interior Schauder estimate** on the cylinders
  `Q_R(z₀)`, `R ≤ 1`.

## References

* C. Imbert, C. Mouhot, *The Schauder estimate in kinetic theory with application to a toy nonlinear
  model*, Ann. H. Lebesgue 4 (2021).
-/

open MeasureTheory Metric Set EllipticRegularity.Parabolic
open scoped Topology

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- A small kinetic cylinder around a point `z` of the unit ball is contained in the past part of
the ball with twice the radius. -/
theorem cyl_subset_closedBall {z : Phase d} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr1 : r ≤ 1) :
    cyl z r ⊆ closedBall z (2 * r) ∩ {y | y.1 ≤ z.1} := by
  intro y hy
  obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hy
  have hr : 0 < r := (norm_nonneg _).trans_lt h4
  have hr2 : r ^ 2 ≤ r := pow_le_of_le_one hr.le hr1 two_ne_zero
  have hr3 : r ^ 3 ≤ r := pow_le_of_le_one hr.le hr1 three_ne_zero
  have ht : |y.1 - z.1| ≤ r ^ 2 := abs_le.2 ⟨by linarith, by nlinarith⟩
  have hx : ‖(y.1 - z.1) • z.2.2‖ ≤ r ^ 2 * 1 := by
    rw [norm_smul]
    exact mul_le_mul ht ((norm_phase_le_iff.1 hz).2.2) (norm_nonneg _) (sq_nonneg r)
  refine ⟨mem_closedBall_iff_norm.2 (norm_phase_le_iff.2 ⟨ht.trans (by linarith), ?_,
    h4.le.trans (by linarith)⟩), h2⟩
  exact (norm_le_norm_sub_add (y.2.1 - z.2.1) ((y.1 - z.1) • z.2.2)).trans (by linarith)

/-- The unit cylinder is the past part of the unit ball. -/
theorem mem_cyl_zero_one_iff {y : Phase d} : y ∈ cyl 0 1 ↔ ‖y‖ < 1 ∧ y.1 ≤ 0 := by
  rw [mem_cyl, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff, Real.norm_eq_abs, abs_lt]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero, one_pow, zero_sub]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, by linarith⟩, h3, h4⟩, h2⟩,
    fun ⟨⟨⟨h1, _⟩, h3, h4⟩, h2⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Interpolation of the gradient** in the velocity: if `|f| ≤ S` and `|∇ᵥ² f| ≤ M` on the past
part of the ball `B_δ(z)`, then `δ |∇ᵥ f| ≤ 2S/τ + τ δ² M` at the points of the past part of
`B_{δ/2}(z)`, for `τ ≤ 1/2`. -/
theorem IsKineticC2On.mul_norm_vFDeriv_le {f : Phase d → ℝ} {U : Set (Phase d)}
    (hf : IsKineticC2On f U) (hU : IsOpen U) {z y : Phase d} {δ τ S M : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 2) (hsub : closedBall z δ ∩ {y | y.1 ≤ 0} ⊆ U)
    (h0 : ∀ y ∈ closedBall z δ ∩ {y | y.1 ≤ 0}, |f y| ≤ S)
    (h2 : ∀ y ∈ closedBall z δ ∩ {y | y.1 ≤ 0}, ‖vFDeriv (vFDeriv f) y‖ ≤ M)
    (hy : y ∈ closedBall z (δ / 2) ∩ {y | y.1 ≤ 0}) :
    δ * ‖vFDeriv f y‖ ≤ 2 * S / τ + τ * (δ ^ 2 * M) := by
  have hmem : ∀ w ∈ closedBall y.2.2 (τ * δ),
      (y.1, y.2.1, w) ∈ closedBall z δ ∩ {y : Phase d | y.1 ≤ 0} := fun w hw ↦ by
    have h3 : ((y.1, y.2.1, w) : Phase d) ∈ closedBall y (δ / 2) := by
      have h4 : dist w y.2.2 ≤ δ / 2 := (mem_closedBall.1 hw).trans (by nlinarith)
      simpa [Prod.dist_eq, hδ.le] using h4
    exact ⟨closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy.1]) h3, hy.2⟩
  have h3 : ∀ w ∈ closedBall y.2.2 (τ * δ),
      δ ^ 2 * ‖fderiv ℝ (fderiv ℝ fun w ↦ f (y.1, y.2.1, w)) w‖ ≤ δ ^ 2 * M := fun w hw ↦ by
    have h4 : ‖vFDeriv (vFDeriv f) (y.1, y.2.1, w)‖ ≤ M := h2 _ (hmem w hw)
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
  exact mul_norm_fderiv_le_of_closedBall (f := fun w ↦ f (y.1, y.2.1, w))
    (hf.contDiffOn_slice hU y.1 y.2.1) (hU.preimage (by fun_prop)) hτ hδ
    (fun w hw ↦ hsub (hmem w hw)) (fun w hw ↦ h0 _ (hmem w hw)) h3

/-- **The absorption step** at the distance `δ` of the boundary. -/
theorem exists_sq_mul_norm_le (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (z : Phase d) (δ Φ S M : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → closedBall z δ ∩ {y | y.1 ≤ 0} ⊆ U →
      IsKineticSchauderSolution (closedBall z δ ∩ {y | y.1 ≤ 0}) α lam Lam κ Φ S A b c g f →
      ‖z‖ ≤ 1 → z.1 ≤ 0 → 0 < δ → δ ≤ 1 → 0 < Φ →
      (∀ y ∈ closedBall z δ ∩ {y | y.1 ≤ 0}, ‖vFDeriv (vFDeriv f) y‖ ≤ M) →
      δ ^ 2 * ‖vFDeriv (vFDeriv f) z‖ ≤ C * (S + Φ) + (1 / 2) ^ (2 + 1) * (δ ^ 2 * M) := by
  obtain ⟨C₀, hC₀, hloc⟩ := exists_kinetic_local_estimate d hα hα1 hlam Lam hκ
  obtain ⟨τ, σ, C, hτ, hτ1, hσ, hσ1, hC, habs⟩ := exists_absorption_scale hα
    (by positivity : 0 < 4 * C₀) (by positivity : (0 : ℝ) < (1 / 2) ^ (2 + 1))
  refine ⟨C * (1 + 2 / τ), by positivity,
    fun U z δ Φ S M A b c g f hU hf hsub h hz1 hz hδ hδ1 hΦ hM ↦ ?_⟩
  have hzδ : z ∈ closedBall z δ ∩ {y | y.1 ≤ 0} := ⟨mem_closedBall_self hδ.le, hz⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hzδ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzδ)
  have hcyl : cyl z (2 * (σ / 2 * δ)) ⊆ closedBall z (δ / 2) ∩ {y | y.1 ≤ 0} := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := cyl_subset_closedBall hz1 (by nlinarith) hy
    exact ⟨closedBall_subset_closedBall (by nlinarith) h1, h2.trans hz⟩
  have hcyl' := hcyl.trans (inter_subset_inter_left _ (closedBall_subset_closedBall
    (half_le_self hδ.le)))
  -- the estimate at one point, with the interpolation of the gradient
  have h1 := (hloc U z (σ / 2 * δ) Φ S ((2 * S / (σ * τ) + σ * τ * (δ ^ 2 * M)) / δ) M A b c g f hU
    hf (hcyl'.trans hsub) (h.mono hcyl') (by positivity) (by nlinarith) hΦ (fun y hy ↦
      (le_div_iff₀' hδ).2 (hf.mul_norm_vFDeriv_le hU hδ (by positivity) (by nlinarith) hsub h.abs_le
        hM (hcyl hy))) fun y hy ↦ hM y (hcyl' hy)).1
  have h2 : (σ / 2 * δ) ^ α ≤ σ ^ α := by
    gcongr
    nlinarith
  have h3 : σ / 2 * δ * ((2 * S / (σ * τ) + σ * τ * (δ ^ 2 * M)) / δ) =
      2 / τ * S / 2 + σ ^ 2 * τ * (δ ^ 2 * M) / 2 := by field_simp
  refine (habs (S := (1 + 2 / τ) * S) (by positivity) hΦ.le (P := δ ^ 2 * M) (by positivity)
    ?_).trans ?_
  · calc _ = 4 * ((σ / 2 * δ) ^ 2 * ‖vFDeriv (vFDeriv f) z‖) := by ring
      _ ≤ 4 * (C₀ * (S + Φ + (2 / τ * S / 2 + σ ^ 2 * τ * (δ ^ 2 * M) / 2) +
          (σ / 2 * δ) ^ 2 * σ ^ α * M)) := by
        rw [← h3]
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) zero_le_four
        gcongr
      _ ≤ _ := by
        rw [Real.rpow_add hσ, Real.rpow_two, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h4 : 0 ≤ 2 / τ * S / 2 + σ ^ 2 * (8 * ((1 + 2 / τ) * S) / τ) +
          3 / 2 * (σ ^ 2 * τ * (δ ^ 2 * M)) + 3 / 4 * (σ ^ 2 * σ ^ α * (δ ^ 2 * M)) := by positivity
        linarith
  · rw [mul_assoc C]
    gcongr
    linarith [(by positivity : 0 ≤ 2 / τ * Φ)]

/-- **The weighted interior estimate** of the second-order derivatives: a solution with `|f| ≤ S` on
the unit cylinder satisfies `(1 − |z|)² |∇ᵥ² f(z)| ≤ C (S + Φ)`. -/
theorem exists_weighted_hessian_le (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (Φ S : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl 0 1 ⊆ U →
      IsKineticSchauderSolution (cyl 0 1) α lam Lam κ Φ S A b c g f → 0 < Φ →
      ∀ z ∈ cyl 0 1, (1 - ‖z‖) ^ 2 * ‖vFDeriv (vFDeriv f) z‖ ≤ C * (S + Φ) := by
  obtain ⟨C, hC, hstep⟩ := exists_sq_mul_norm_le d hα hα1 hlam Lam hκ
  refine ⟨4 * (2 ^ (2 + 1) * C), by positivity, fun U Φ S A b c g f hU hf hsub h hΦ z hz ↦ ?_⟩
  obtain ⟨hz1, hz0⟩ := mem_cyl_zero_one_iff.1 hz
  -- the radius in the middle between `|z|` and one
  obtain ⟨R, hR⟩ : ∃ R, ‖z‖ = 2 * R - 1 := ⟨(1 + ‖z‖) / 2, by ring⟩
  have hsubR : closedBall 0 R ∩ {y : Phase d | y.1 ≤ 0} ⊆ cyl 0 1 := fun y hy ↦
    mem_cyl_zero_one_iff.2 ⟨(mem_closedBall_zero_iff.1 hy.1).trans_lt (by linarith), hy.2⟩
  obtain ⟨K, hK⟩ := ((isCompact_closedBall 0 R).inter_right (isClosed_le continuous_fst
    continuous_const)).exists_bound_of_continuousOn
      (hf.continuousOn_vFDeriv_two.mono (hsubR.trans hsub))
  have h1 := le_of_local_absorption (Ω := {y : Phase d | y.1 ≤ 0}) (x₀ := 0) (R := R) (k := 2)
    (a := C * (S + Φ)) (g := fun y ↦ ‖vFDeriv (vFDeriv f) y‖) (fun _ _ ↦ norm_nonneg _)
    (fun y hy ↦ hK y ⟨ball_subset_closedBall hy.1, hy.2⟩) (fun y hy δ M hδ hδR hM ↦ by
      have h2 : closedBall y δ ∩ {y : Phase d | y.1 ≤ 0} ⊆ cyl 0 1 := fun w hw ↦ hsubR
        ⟨closedBall_subset_closedBall' (by linarith) hw.1, hw.2⟩
      rw [dist_zero_right] at hδR
      have hy1 := mem_ball_zero_iff.1 hy.1
      exact hstep U y δ Φ S M A b c g f hU hf (h2.trans hsub) (h.mono h2) (by linarith) hy.2 hδ
        (by linarith [norm_nonneg y]) hΦ hM) z ⟨mem_ball_zero_iff.2 (by linarith), hz0⟩
  rw [dist_zero_right, hR] at h1
  rw [hR]
  linarith

/-- A number is bounded by its difference from the trace `tr(A B)` and the norm of `B`. -/
private theorem abs_le_add_norm {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {Λ : ℝ} (hA : ‖A‖ ≤ Λ)
    (s : ℝ) : |s| ≤ |s - hessianTrace A B| + d * Λ * ‖B‖ := by
  have h := mul_abs_hessianTrace_le zero_le_one hA (one_mul ‖B‖).le
  linarith [abs_sub_abs_le_abs_sub s (hessianTrace A B)]

/-- The bounds of the derivatives at the points of the unit cylinder with `|z| ≤ 3/4`. -/
theorem exists_kinetic_derivatives_le (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (Φ S : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl 0 1 ⊆ U →
      IsKineticSchauderSolution (cyl 0 1) α lam Lam κ Φ S A b c g f → 0 < Φ →
      ∀ z, ‖z‖ ≤ 3 / 4 → z.1 ≤ 0 → ‖vFDeriv f z‖ ≤ C * (S + Φ) ∧
        ‖vFDeriv (vFDeriv f) z‖ ≤ C * (S + Φ) ∧ |flowDeriv f z| ≤ C * (S + Φ) := by
  obtain ⟨C, hC, hw⟩ := exists_weighted_hessian_le d hα hα1 hlam Lam hκ
  set K := 64 * C + 32 with hK
  refine ⟨K + (κ * K + κ + 1 + d * max Lam 0 * K), by positivity,
    fun U Φ S A b c g f hU hf hsub h hΦ z hz hz0 ↦ ?_⟩
  have hzmem : z ∈ cyl 0 1 := mem_cyl_zero_one_iff.2 ⟨by linarith, hz0⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hzmem)
  have hmem : ∀ y ∈ closedBall z (1 / 8) ∩ {y : Phase d | y.1 ≤ 0}, ‖y‖ ≤ 7 / 8 ∧ y ∈ cyl 0 1 :=
    fun y hy ↦ by
      have h1 : ‖y‖ ≤ 7 / 8 := by
        linarith [norm_le_norm_add_norm_sub' y z, mem_closedBall_iff_norm.1 hy.1]
      exact ⟨h1, mem_cyl_zero_one_iff.2 ⟨by linarith, hy.2⟩⟩
  have h2 : ∀ y ∈ closedBall z (1 / 8) ∩ {y : Phase d | y.1 ≤ 0},
      ‖vFDeriv (vFDeriv f) y‖ ≤ 64 * (C * (S + Φ)) := fun y hy ↦ by
    have h3 := hw U Φ S A b c g f hU hf hsub h hΦ y (hmem y hy).2
    have h4 : (1 / 8) ^ 2 * ‖vFDeriv (vFDeriv f) y‖ ≤ C * (S + Φ) :=
      le_trans (by gcongr; linarith [(hmem y hy).1]) h3
    linarith
  have hzball : z ∈ closedBall z (1 / 8 / 2) ∩ {y : Phase d | y.1 ≤ 0} :=
    ⟨mem_closedBall_self (by norm_num), hz0⟩
  have h1 := hf.mul_norm_vFDeriv_le hU (by norm_num) (by norm_num) le_rfl
    (fun y hy ↦ hsub (hmem y hy).2) (fun y hy ↦ h.abs_le y (hmem y hy).2) h2 hzball
  have hCN : 0 ≤ C * (S + Φ) := by positivity
  have h3 : ‖vFDeriv f z‖ ≤ K * (S + Φ) := by linarith
  have h4 : ‖vFDeriv (vFDeriv f) z‖ ≤ K * (S + Φ) := by
    linarith [h2 z ⟨mem_closedBall_self (by norm_num), hz0⟩]
  have h5 := abs_le_add_norm (B := vFDeriv (vFDeriv f) z) ((h.upper z hzmem).trans
    (le_max_left Lam 0)) (flowDeriv f z)
  have h6 := h.abs_kolmogorovOp_le hzmem h3
  have h7 : d * max Lam 0 * ‖vFDeriv (vFDeriv f) z‖ ≤ d * max Lam 0 * (K * (S + Φ)) := by gcongr
  have h8 : 0 ≤ (κ * K + κ + 1 + d * max Lam 0 * K) * (S + Φ) := by positivity
  rw [kolmogorovOp] at h6
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [(by positivity : 0 ≤ κ * Φ + S + K * (S + Φ))]

/-- A Hölder bound at small scales and a bound of the function give a Hölder bound. -/
theorem isKineticHolderOn_of_le {F : Type*} [NormedAddCommGroup F] {g : Phase d → F}
    {V : Set (Phase d)} {α K P r₀ : ℝ} (hα : 0 ≤ α) (hr₀ : 0 < r₀) (hK : 0 ≤ K)
    (hP : ∀ y ∈ V, ‖g y‖ ≤ P)
    (h : ∀ z ∈ V, ∀ r, 0 < r → r ≤ r₀ → ∀ y ∈ cyl z r ∩ V, ‖g y - g z‖ ≤ K * r ^ α) :
    IsKineticHolderOn g V α (K + 2 * P / r₀ ^ α) := by
  intro z hz r hr y hy
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP z hz)
  rw [add_mul]
  rcases le_total r r₀ with h1 | h1
  · exact (h z hz r hr h1 y hy).trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine (norm_sub_le_of_le (hP y hy.2) (hP z hz)).trans ?_
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (by positivity)).2 (Real.rpow_le_rpow hr₀.le h1 hα))

/-- **Approximation by the Taylor polynomial** at the points of the half cylinder: the estimate at
one point for the radii up to `1/16`. -/
theorem exists_kinetic_taylor_approx (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (Φ S : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl 0 1 ⊆ U →
      IsKineticSchauderSolution (cyl 0 1) α lam Lam κ Φ S A b c g f → 0 < Φ →
      ∀ z, ‖z‖ ≤ 1 / 2 → z.1 ≤ 0 →
        (∀ r, 0 < r → r ≤ 1 / 16 → ∀ y ∈ cyl z r,
          |kolmogorovOp (A z) f y - kolmogorovOp (A z) f z| ≤ C * (S + Φ) * r ^ α) ∧
        ∃ a, ∀ r, 0 < r → r ≤ 1 / 16 → ∀ y ∈ cyl z r,
          |f y - kinPoly z (f z) (vFDeriv f z) (vFDeriv (vFDeriv f) z) a y| ≤
            C * (S + Φ) * r ^ (2 + α) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_kinetic_derivatives_le d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hloc⟩ := exists_kinetic_local_estimate d hα hα1 hlam Lam hκ
  refine ⟨C₂ * (1 + 1 / 16 * C₁ + (1 / 16) ^ 2 * (1 / 16) ^ α * C₁) * 16 ^ (2 + α), by positivity,
    fun U Φ S A b c g f hU hf hsub h hΦ z hz hz0 ↦ ?_⟩
  have hz1 : ∀ y ∈ cyl z (2 * (1 / 16)), ‖y‖ ≤ 3 / 4 ∧ y.1 ≤ 0 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := cyl_subset_closedBall (by linarith) (by norm_num) hy
    exact ⟨by linarith [norm_le_norm_add_norm_sub' y z, mem_closedBall_iff_norm.1 h1],
      h2.trans hz0⟩
  have hz2 : cyl z (2 * (1 / 16)) ⊆ cyl 0 1 := fun y hy ↦
    mem_cyl_zero_one_iff.2 ⟨by linarith [(hz1 y hy).1], (hz1 y hy).2⟩
  have hbd' := fun y hy ↦ hbd U Φ S A b c g f hU hf hsub h hΦ y (hz1 y hy).1 (hz1 y hy).2
  obtain ⟨-, h1, a, h2⟩ := hloc U z (1 / 16) Φ S _ _ A b c g f hU hf (hz2.trans hsub) (h.mono hz2)
    (by norm_num) (by norm_num) hΦ (fun y hy ↦ (hbd' y hy).1) fun y hy ↦ (hbd' y hy).2.1
  have hpow : ∀ r β : ℝ, 0 < r → (r / (1 / 16)) ^ β = 16 ^ β * r ^ β := fun r β hr ↦ by
    rw [← Real.mul_rpow (by norm_num) hr.le]
    ring_nf
  refine ⟨fun r hr hr1 y hy ↦ ?_, a, fun r hr hr1 y hy ↦ (h2 r hr hr1 y hy).trans_eq ?_⟩
  · have h3 := h1 r hr hr1 y hy
    rw [hpow r α hr] at h3
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    linarith
  · rw [hpow r _ hr]
    ring

/-- **Variation of the second-order derivatives** between the points of the half cylinder at small
kinetic distances. -/
theorem exists_kinetic_derivatives_sub_le (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (Φ S : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl 0 1 ⊆ U →
      IsKineticSchauderSolution (cyl 0 1) α lam Lam κ Φ S A b c g f → 0 < Φ →
      ∀ z, ‖z‖ ≤ 1 / 2 → z.1 ≤ 0 → ∀ r, 0 < r → r ≤ 1 / 32 → ∀ y ∈ cyl z r, ‖y‖ ≤ 1 / 2 →
        ‖vFDeriv (vFDeriv f) y - vFDeriv (vFDeriv f) z‖ ≤ C * (S + Φ) * r ^ α ∧
        |flowDeriv f y - flowDeriv f z| ≤ C * (S + Φ) * r ^ α := by
  obtain ⟨C, hC, happ⟩ := exists_kinetic_taylor_approx d hα hα1 hlam Lam hκ
  obtain ⟨K, hK, hcoeff⟩ := exists_kinPoly_coeff_sub_le d
  set E := K * (C * 2 ^ (2 + α) + C) with hE
  refine ⟨E + (C + d * max Lam 0 * E), by positivity,
    fun U Φ S A b c g f hU hf hsub h hΦ z hz hz0 r hr hr1 y hy hy1 ↦ ?_⟩
  have hmem : ∀ w : Phase d, ‖w‖ ≤ 1 / 2 → w.1 ≤ 0 → w ∈ cyl 0 1 := fun w hw hw0 ↦
    mem_cyl_zero_one_iff.2 ⟨by linarith, hw0⟩
  have hy0 : y.1 ≤ 0 := (mem_cyl.1 hy).2.1.trans hz0
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z (hmem z hz hz0))
  obtain ⟨h1, a, h2⟩ := happ U Φ S A b c g f hU hf hsub h hΦ z hz hz0
  obtain ⟨-, a', h3⟩ := happ U Φ S A b c g f hU hf hsub h hΦ y hy1 hy0
  have h4 : ‖vFDeriv (vFDeriv f) y - vFDeriv (vFDeriv f) z‖ ≤ E * (S + Φ) * r ^ α := by
    rw [norm_sub_rev]
    refine le_of_mul_le_mul_left ((hcoeff z y r _ _ _ _ _ _ f _ _ _ _ hy
      (hf.vFDeriv_symm hU (hsub (hmem z hz hz0))) (hf.vFDeriv_symm hU (hsub (hmem y hy1 hy0)))
      (h2 (2 * r) (by positivity) (by linarith)) (h3 r hr (by linarith))).2.trans_eq ?_)
      (by positivity : 0 < r ^ 2)
    rw [Real.mul_rpow two_pos.le hr.le, Real.rpow_add hr, Real.rpow_two]
    ring
  have h5 := abs_le_add_norm (B := vFDeriv (vFDeriv f) y - vFDeriv (vFDeriv f) z)
    ((h.upper z (hmem z hz hz0)).trans (le_max_left Lam 0)) (flowDeriv f y - flowDeriv f z)
  have h6 := h1 r hr (by linarith) y hy
  rw [hessianTrace_sub, sub_sub_sub_comm] at h5
  have h7 : d * max Lam 0 * ‖vFDeriv (vFDeriv f) y - vFDeriv (vFDeriv f) z‖ ≤
      d * max Lam 0 * (E * (S + Φ) * r ^ α) := by gcongr
  refine ⟨h4.trans ?_, (h5.trans (add_le_add h6 h7)).trans ?_⟩
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · linarith [(by positivity : 0 ≤ E * (S + Φ) * r ^ α)]

/-- The interior Schauder estimate on the unit cylinder, for a positive bound of the right side. -/
private theorem exists_kinetic_schauder_unit (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (Φ S : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl 0 1 ⊆ U →
      IsKineticSchauderSolution (cyl 0 1) α lam Lam κ Φ S A b c g f → 0 < Φ →
      (∀ z ∈ cyl 0 (1 / 2), ‖vFDeriv f z‖ ≤ C * (S + Φ) ∧
        ‖vFDeriv (vFDeriv f) z‖ ≤ C * (S + Φ) ∧ |flowDeriv f z| ≤ C * (S + Φ)) ∧
      IsKineticHolderOn (vFDeriv (vFDeriv f)) (cyl 0 (1 / 2)) α (C * (S + Φ)) ∧
      IsKineticHolderOn (flowDeriv f) (cyl 0 (1 / 2)) α (C * (S + Φ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_kinetic_derivatives_le d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hosc⟩ := exists_kinetic_derivatives_sub_le d hα hα1 hlam Lam hκ
  refine ⟨C₁ + (C₂ + 2 * C₁ / (1 / 32) ^ α), by positivity,
    fun U Φ S A b c g f hU hf hsub h hΦ ↦ ?_⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le 0 (self_mem_cyl 0 one_pos))
  have hV : ∀ z ∈ cyl (0 : Phase d) (1 / 2), ‖z‖ ≤ 1 / 2 ∧ z.1 ≤ 0 := fun z hz ↦
    ⟨norm_le_of_mem_cyl_zero (by norm_num) hz, (mem_cyl.1 hz).2.1⟩
  have hb := fun z hz ↦ hbd U Φ S A b c g f hU hf hsub h hΦ z (by linarith [(hV z hz).1])
    (hV z hz).2
  have ho := fun z hz r hr hr1 y (hy : y ∈ cyl z r ∩ cyl 0 (1 / 2)) ↦
    hosc U Φ S A b c g f hU hf hsub h hΦ z (hV z hz).1 (hV z hz).2 r hr hr1 y hy.1 (hV y hy.2).1
  have h1 : C₁ * (S + Φ) ≤ (C₁ + (C₂ + 2 * C₁ / (1 / 32) ^ α)) * (S + Φ) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h2 : C₂ * (S + Φ) + 2 * (C₁ * (S + Φ)) / (1 / 32) ^ α ≤
      (C₁ + (C₂ + 2 * C₁ / (1 / 32) ^ α)) * (S + Φ) := by
    rw [add_mul, add_mul C₂, div_mul_eq_mul_div, mul_assoc 2 C₁]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨fun z hz ↦ ⟨(hb z hz).1.trans h1, (hb z hz).2.1.trans h1, (hb z hz).2.2.trans h1⟩, ?_, ?_⟩
  · exact (isKineticHolderOn_of_le hα.le (by norm_num) (by positivity) (fun z hz ↦ (hb z hz).2.1)
      fun z hz r hr hr1 y hy ↦ (ho z hz r hr hr1 y hy).1).mono_const h2
  · exact (isKineticHolderOn_of_le hα.le (by norm_num) (by positivity) (fun z hz ↦ (hb z hz).2.2)
      fun z hz r hr hr1 y hy ↦ (ho z hz r hr hr1 y hy).2).mono_const h2

/-- **The interior Schauder estimate for kinetic equations.** Let `f` be a solution of
`(∂ₜ + v·∇ₓ) f − tr(A ∇ᵥ² f) = b·∇ᵥ f + c f + g` on `Q_R(z₀)`, `R ≤ 1`, with `|f| ≤ S`, where the
matrix `A` is elliptic and `A`, `b`, `c`, `g` are bounded and Hölder continuous for the kinetic
scaling, `g` with the constant `Φ`. On `Q_{R/2}(z₀)`, the functions `R ∇ᵥ f`, `R² ∇ᵥ² f` and
`R² (∂ₜ + v·∇ₓ) f` are bounded by `C (S + R² Φ)`, and `∇ᵥ² f` and `(∂ₜ + v·∇ₓ) f` are Hölder
continuous with the constant `C (S + R² Φ) R^{-2-α}`. -/
theorem exists_kinetic_schauder_estimate (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Phase d)) (z₀ : Phase d) (R Φ S : ℝ)
      (A : Phase d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Phase d → EuclideanSpace ℝ (Fin d)) (c g f : Phase d → ℝ), IsOpen U →
      IsKineticC2On f U → cyl z₀ R ⊆ U → 0 < R → R ≤ 1 →
      IsKineticSchauderSolution (cyl z₀ R) α lam Lam κ Φ S A b c g f →
      (∀ z ∈ cyl z₀ (R / 2), R * ‖vFDeriv f z‖ ≤ C * (S + R ^ 2 * Φ) ∧
        R ^ 2 * ‖vFDeriv (vFDeriv f) z‖ ≤ C * (S + R ^ 2 * Φ) ∧
        R ^ 2 * |flowDeriv f z| ≤ C * (S + R ^ 2 * Φ)) ∧
      ∀ z ∈ cyl z₀ (R / 2), ∀ r, 0 < r → ∀ y ∈ cyl z r ∩ cyl z₀ (R / 2),
        R ^ 2 * ‖vFDeriv (vFDeriv f) y - vFDeriv (vFDeriv f) z‖ ≤
          C * (S + R ^ 2 * Φ) * (r / R) ^ α ∧
        R ^ 2 * |flowDeriv f y - flowDeriv f z| ≤ C * (S + R ^ 2 * Φ) * (r / R) ^ α := by
  obtain ⟨C, hC, hest⟩ := exists_kinetic_schauder_unit d hα hα1 hlam Lam hκ
  refine ⟨C, hC, fun U z₀ R Φ S A b c g f hU hf hsub hR hR1 h ↦ ?_⟩
  set T := (kinetic d).map z₀ R with hT
  have hcyl : ∀ {r y}, T y ∈ cyl z₀ (R * r) ↔ y ∈ cyl 0 r := kinetic_map_mem_cyl_zero_iff z₀ _ hR
  have hcyl1 : T ⁻¹' cyl z₀ R = cyl 0 1 := ext fun y ↦ by rw [← hcyl, mul_one, mem_preimage]
  have hhalf : ∀ {y}, T y ∈ cyl z₀ (R / 2) → y ∈ cyl 0 (1 / 2) := fun hy ↦
    hcyl.1 (by rwa [mul_one_div])
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (h.abs_rhs_le z₀ (self_mem_cyl z₀ hR))
  have h1 := h.comp_map hα.le hκ hΦ z₀ hR hR1
  rw [← hT, hcyl1] at h1
  have h2 : ∀ ε : ℝ, 0 < ε → _ := fun ε hε ↦
    hest _ _ S _ _ _ _ _ (hU.preimage (contDiff_kinetic_map z₀ R).continuous) (hf.comp_map z₀ R)
      (hcyl1 ▸ preimage_mono hsub) (h1.mono_rhs (le_add_of_nonneg_right hε.le))
      (add_pos_of_nonneg_of_pos (by positivity) hε)
  have hlim : ∀ X K : ℝ, (∀ ε, 0 < ε → X ≤ C * (S + (R ^ 2 * Φ + ε)) * K) →
      X ≤ C * (S + R ^ 2 * Φ) * K := fun X K hX ↦ by
    have h3 : Continuous fun ε : ℝ ↦ C * (S + (R ^ 2 * Φ + ε)) * K := by fun_prop
    exact ge_of_tendsto' ((h3.tendsto' 0 _ (by rw [add_zero])).comp
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ hX _ (by positivity)
  have hR2 : 0 ≤ R ^ 2 := by positivity
  constructor
  · intro z hz
    obtain ⟨y, rfl⟩ := (kinetic d).surjective_map z₀ R hR z
    have h3 := fun ε hε ↦ (h2 ε hε).1 y (hhalf hz)
    simp only [vFDeriv_comp_map, vFDeriv_vFDeriv_comp_map, flowDeriv_comp_map, norm_smul, abs_mul,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hR2, abs_of_nonneg hR2] at h3
    rw [← mul_one (C * _)]
    exact ⟨hlim _ 1 fun ε hε ↦ (h3 ε hε).1.trans_eq (mul_one _).symm,
      hlim _ 1 fun ε hε ↦ (h3 ε hε).2.1.trans_eq (mul_one _).symm,
      hlim _ 1 fun ε hε ↦ (h3 ε hε).2.2.trans_eq (mul_one _).symm⟩
  · intro z hz r hr w hw
    obtain ⟨y, rfl⟩ := (kinetic d).surjective_map z₀ R hR z
    obtain ⟨x, rfl⟩ := (kinetic d).surjective_map z₀ R hR w
    have hx : x ∈ cyl y (r / R) ∩ cyl 0 (1 / 2) := ⟨(kinetic_map_mem_cyl_iff z₀ y x hR).1 (by
      rw [mul_div_cancel₀ _ hR.ne']; exact hw.1), hhalf hw.2⟩
    have h3 := fun ε hε ↦ (h2 ε hε).2.1 y (hhalf hz) (r / R) (by positivity) x hx
    have h4 := fun ε hε ↦ (h2 ε hε).2.2 y (hhalf hz) (r / R) (by positivity) x hx
    simp only [vFDeriv_vFDeriv_comp_map, flowDeriv_comp_map, ← smul_sub, ← mul_sub, norm_smul,
      norm_mul, Real.norm_of_nonneg hR2, Real.norm_eq_abs (_ - _)] at h3 h4
    exact ⟨hlim _ _ h3, hlim _ _ h4⟩

end EllipticRegularity.Kinetic
