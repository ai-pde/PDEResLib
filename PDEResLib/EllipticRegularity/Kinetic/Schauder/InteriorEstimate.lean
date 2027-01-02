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
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
  have ht : |y.1 - z.1| ≤ r ^ 2 := abs_le.2 ⟨by linarith, by nlinarith⟩
  have hv : ‖z.2.2‖ ≤ 1 := (norm_snd_le z.2).trans ((norm_snd_le z).trans hz)
  have hx : ‖y.2.1 - z.2.1‖ ≤ r ^ 3 + r ^ 2 * 1 := by
    rw [← sub_add_cancel (y.2.1 - z.2.1) ((y.1 - z.1) • z.2.2)]
    refine norm_add_le_of_le h3.le ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  refine ⟨mem_closedBall_iff_norm.2 (max_le ?_ (max_le ?_ ?_)), h2⟩
  · exact (show ‖(y - z).1‖ ≤ r ^ 2 from ht).trans (by linarith)
  · exact (show ‖(y - z).2.1‖ ≤ _ from hx).trans (by linarith)
  · exact (show ‖(y - z).2.2‖ ≤ r from h4.le).trans (by linarith)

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
      rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      exact max_le (by positivity) (max_le (by positivity) ((mem_closedBall.1 hw).trans
        (by nlinarith)))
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
  set C := max C₀ 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨σ, hσ, hσ1, hCσ⟩ := exists_mul_rpow_le_mul_rpow hα C (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (0 : ℝ) < 1 / 8)
  rw [Real.rpow_zero, mul_one] at hCσ
  set τ := σ / (16 * C) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := (div_le_self hσ.le (by linarith)).trans (by linarith)
  refine ⟨C * (1 + 32 * C) / σ ^ 2, by positivity,
    fun U z δ Φ S M A b c g f hU hf hsub h hz1 hz hδ hδ1 hΦ hM ↦ ?_⟩
  have hzδ : z ∈ closedBall z δ ∩ {y | y.1 ≤ 0} := ⟨mem_closedBall_self hδ.le, hz⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le z hzδ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hzδ)
  have hcyl : cyl z (2 * (σ * δ)) ⊆ closedBall z (δ / 2) ∩ {y | y.1 ≤ 0} := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := cyl_subset_closedBall hz1 (by nlinarith) hy
    exact ⟨closedBall_subset_closedBall (by nlinarith) h1, h2.trans hz⟩
  have hcyl' := hcyl.trans (inter_subset_inter_left _ (closedBall_subset_closedBall
    (half_le_self hδ.le)))
  have h1 := (hloc U z (σ * δ) Φ S ((2 * S / τ + τ * (δ ^ 2 * M)) / δ) M A b c g f hU hf
    (hcyl'.trans hsub) (h.mono hcyl') (by positivity) (by nlinarith) hΦ (fun y hy ↦
      (le_div_iff₀' hδ).2 (hf.mul_norm_vFDeriv_le hU hδ hτ0 hτ1 hsub h.abs_le hM (hcyl hy)))
    fun y hy ↦ hM y (hcyl' hy)).1
  have h2 : (σ * δ) ^ α * M ≤ σ ^ α * M := by
    gcongr
    exact mul_le_of_le_one_right hσ.le hδ1
  have h3 : σ * δ * ((2 * S / τ + τ * (δ ^ 2 * M)) / δ) =
      32 * C * S + σ ^ 2 * (δ ^ 2 * M) / (16 * C) := by
    rw [hτ]
    field_simp
    ring
  have h4 : C * (σ ^ 2 * δ ^ 2 * (σ ^ α * M)) ≤ 1 / 16 * (σ ^ 2 * (δ ^ 2 * M)) := by
    linarith [mul_le_mul_of_nonneg_right hCσ (by positivity : 0 ≤ σ ^ 2 * (δ ^ 2 * M))]
  have h5 : σ ^ 2 * (δ ^ 2 * ‖vFDeriv (vFDeriv f) z‖) ≤
      C * (S + Φ + (32 * C * S + σ ^ 2 * (δ ^ 2 * M) / (16 * C)) +
        σ ^ 2 * δ ^ 2 * (σ ^ α * M)) := by
    rw [← mul_assoc, ← mul_pow, ← h3]
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity))
    rw [mul_assoc ((σ * δ) ^ 2)]
    gcongr
  have h6 : C * (σ ^ 2 * (δ ^ 2 * M) / (16 * C)) = 1 / 16 * (σ ^ 2 * (δ ^ 2 * M)) := by
    field_simp
  refine le_of_mul_le_mul_left (h5.trans ?_) (by positivity : 0 < σ ^ 2)
  have h7 : σ ^ 2 * (C * (1 + 32 * C) / σ ^ 2 * (S + Φ)) = C * (1 + 32 * C) * (S + Φ) := by
    field_simp
  rw [mul_add (σ ^ 2), h7]
  have h8 : 0 ≤ C * C * Φ := by positivity
  linarith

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
  set R := (1 + ‖z‖) / 2 with hR
  have hR1 : R < 1 := by linarith
  have hsubR : closedBall 0 R ∩ {y : Phase d | y.1 ≤ 0} ⊆ cyl 0 1 := fun y hy ↦
    mem_cyl_zero_one_iff.2 ⟨(mem_closedBall_zero_iff.1 hy.1).trans_lt hR1, hy.2⟩
  have hK : IsCompact (closedBall 0 R ∩ {y : Phase d | y.1 ≤ 0}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_fst continuous_const)
  obtain ⟨K, hK⟩ := hK.exists_bound_of_continuousOn
    (hf.continuousOn_vFDeriv_two.mono (hsubR.trans hsub))
  have h1 := le_of_local_absorption (Ω := {y : Phase d | y.1 ≤ 0}) (x₀ := 0) (R := R) (k := 2)
    (a := C * (S + Φ)) (g := fun y ↦ ‖vFDeriv (vFDeriv f) y‖) (fun _ _ ↦ norm_nonneg _)
    (fun y hy ↦ hK y ⟨ball_subset_closedBall hy.1, hy.2⟩) (fun y hy δ M hδ hδR hM ↦ by
      rw [dist_zero_right] at hδR
      have h2 : closedBall y δ ∩ {y : Phase d | y.1 ≤ 0} ⊆ cyl 0 1 := fun w hw ↦ hsubR
        ⟨closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith) hw.1, hw.2⟩
      have hy1 := mem_ball_zero_iff.1 hy.1
      exact hstep U y δ Φ S M A b c g f hU hf (h2.trans hsub) (h.mono h2) (by linarith) hy.2 hδ
        (by linarith [norm_nonneg y]) hΦ hM) z ⟨mem_ball_zero_iff.2 (by linarith), hz0⟩
  rw [dist_zero_right, show R - ‖z‖ = (1 - ‖z‖) / 2 by rw [hR]; ring] at h1
  calc _ = 4 * (((1 - ‖z‖) / 2) ^ 2 * ‖vFDeriv (vFDeriv f) z‖) := by ring
    _ ≤ 4 * (2 ^ (2 + 1) * (C * (S + Φ))) := by gcongr
    _ = _ := by ring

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
  set C₁ := 64 * C + 32 with hC₁
  refine ⟨C₁ + (κ * C₁ + κ + 1 + d * max Lam 0 * C₁), by positivity,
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
    have h4 : (1 / 8 : ℝ) ^ 2 ≤ (1 - ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [(hmem y hy).1]) 2
    linarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg (vFDeriv (vFDeriv f) y))]
  have h1 := hf.mul_norm_vFDeriv_le hU (by norm_num) (by norm_num) le_rfl
    (fun y hy ↦ hsub (hmem y hy).2) (fun y hy ↦ h.abs_le y (hmem y hy).2) h2
    ⟨mem_closedBall_self (by norm_num), hz0⟩
  have hN : 0 ≤ S + Φ := by positivity
  have hCN : 0 ≤ C * (S + Φ) := by positivity
  have h3 : ‖vFDeriv f z‖ ≤ C₁ * (S + Φ) := by
    rw [hC₁]
    linarith
  have h4 : ‖vFDeriv (vFDeriv f) z‖ ≤ C₁ * (S + Φ) := by
    rw [hC₁]
    linarith [h2 z ⟨mem_closedBall_self (by norm_num), hz0⟩]
  have hle : C₁ * (S + Φ) ≤
      (C₁ + (κ * C₁ + κ + 1 + d * max Lam 0 * C₁)) * (S + Φ) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨h3.trans hle, h4.trans hle, ?_⟩
  have h5 := h.abs_kolmogorovOp_le hzmem h3
  have h6 := mul_abs_hessianTrace_le zero_le_one ((h.upper z hzmem).trans (le_max_left Lam 0))
    ((one_mul _).trans_le h4)
  rw [one_mul] at h6
  rw [show flowDeriv f z = kolmogorovOp (A z) f z + hessianTrace (A z) (vFDeriv (vFDeriv f) z) by
    rw [kolmogorovOp]; ring]
  refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
  have h7 : 0 ≤ κ * Φ + S + C₁ * (S + Φ) := by positivity
  linarith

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
  refine ⟨C₂ * (1 + 2 * C₁) * 16 ^ 3, by positivity,
    fun U Φ S A b c g f hU hf hsub h hΦ z hz hz0 ↦ ?_⟩
  have hz1 : ∀ y ∈ cyl z (2 * (1 / 16)), ‖y‖ ≤ 3 / 4 ∧ y.1 ≤ 0 := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := cyl_subset_closedBall (by linarith) (by norm_num) hy
    exact ⟨by linarith [norm_le_norm_add_norm_sub' y z, mem_closedBall_iff_norm.1 h1],
      h2.trans hz0⟩
  have hz2 : cyl z (2 * (1 / 16)) ⊆ cyl 0 1 := fun y hy ↦
    mem_cyl_zero_one_iff.2 ⟨by linarith [(hz1 y hy).1], (hz1 y hy).2⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h.abs_le 0 (self_mem_cyl 0 one_pos))
  have hbd' := fun y hy ↦ hbd U Φ S A b c g f hU hf hsub h hΦ y (hz1 y hy).1 (hz1 y hy).2
  obtain ⟨-, h1, a, h2⟩ := hloc U z (1 / 16) Φ S _ _ A b c g f hU hf (hz2.trans hsub) (h.mono hz2)
    (by norm_num) (by norm_num) hΦ (fun y hy ↦ (hbd' y hy).1) fun y hy ↦ (hbd' y hy).2.1
  set N := S + Φ with hN
  set Q := N + 1 / 16 * (C₁ * N) + (1 / 16) ^ 2 * (1 / 16) ^ α * (C₁ * N) with hQ
  have hN0 : 0 ≤ N := by positivity
  have hQ1 : Q ≤ (1 + 2 * C₁) * N := by
    have h3 : (1 / 16 : ℝ) ^ α * (C₁ * N) ≤ 1 * (C₁ * N) := by
      gcongr
      exact Real.rpow_le_one (by norm_num) (by norm_num) hα.le
    have h4 : 0 ≤ C₁ * N := by positivity
    rw [hQ]
    linarith
  have hpow : ∀ r β K : ℝ, 0 < r → (16 : ℝ) ^ β ≤ K →
      C₂ * Q * (r / (1 / 16)) ^ β ≤ C₂ * (1 + 2 * C₁) * N * r ^ β * K := by
    intro r β K hr hK
    rw [div_div_eq_mul_div, div_one, Real.mul_rpow hr.le (by norm_num)]
    calc C₂ * Q * (r ^ β * 16 ^ β) ≤ C₂ * ((1 + 2 * C₁) * N) * (r ^ β * K) := by gcongr
      _ = _ := by ring
  refine ⟨fun r hr hr1 y hy ↦ ?_, a, fun r hr hr1 y hy ↦ ?_⟩
  · have h3 := (h1 r hr hr1 y hy).trans (hpow r α 16 hr (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hα1.le))
    linarith
  · refine ((h2 r hr hr1 y hy).trans (hpow r _ (16 ^ 3) hr ?_)).trans_eq (by ring)
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
      (by push_cast; linarith : 2 + α ≤ (3 : ℕ))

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
  set E := K * (9 * C) with hE
  refine ⟨E + (C + d * max Lam 0 * E), by positivity,
    fun U Φ S A b c g f hU hf hsub h hΦ z hz hz0 r hr hr1 y hy hy1 ↦ ?_⟩
  have hmem : ∀ w : Phase d, ‖w‖ ≤ 1 / 2 → w.1 ≤ 0 → w ∈ cyl 0 1 := fun w hw hw0 ↦
    mem_cyl_zero_one_iff.2 ⟨by linarith, hw0⟩
  have hy0 : y.1 ≤ 0 := (mem_cyl.1 hy).2.1.trans hz0
  have hN : 0 ≤ S + Φ := by
    linarith [(abs_nonneg _).trans (h.abs_le 0 (self_mem_cyl 0 one_pos))]
  obtain ⟨h1, a, h2⟩ := happ U Φ S A b c g f hU hf hsub h hΦ z hz hz0
  obtain ⟨-, a', h3⟩ := happ U Φ S A b c g f hU hf hsub h hΦ y hy1 hy0
  have hpow : ∀ s : ℝ, 0 < s → s ^ (2 + α) = s ^ 2 * s ^ α := fun s hs ↦ by
    rw [Real.rpow_add hs, Real.rpow_two]
  have h4 : ‖vFDeriv (vFDeriv f) y - vFDeriv (vFDeriv f) z‖ ≤ E * (S + Φ) * r ^ α := by
    have h5 := (hcoeff z y r _ _ _ _ _ _ f _ _ _ _ hy
      (hf.vFDeriv_symm hU (hsub (hmem z hz hz0))) (hf.vFDeriv_symm hU (hsub (hmem y hy1 hy0)))
      (h2 (2 * r) (by positivity) (by linarith)) (h3 r hr (by linarith))).2
    have h6 : (2 * r) ^ (2 + α) ≤ 8 * (r ^ 2 * r ^ α) := by
      rw [hpow _ (by positivity), Real.mul_rpow two_pos.le hr.le]
      have h7 : (2 : ℝ) ^ α ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le
      have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ r ^ 2 * r ^ α)
      linarith
    rw [norm_sub_rev]
    refine le_of_mul_le_mul_left (h5.trans ?_) (by positivity : 0 < r ^ 2)
    rw [hpow r hr]
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ K * (C * (S + Φ)))
    rw [hE]
    linarith
  have h5 := h1 r hr (by linarith) y hy
  have h6 := mul_abs_hessianTrace_le zero_le_one
    ((h.upper z (hmem z hz hz0)).trans (le_max_left Lam 0)) ((one_mul _).trans_le h4)
  have h7 : 0 ≤ (S + Φ) * r ^ α := by positivity
  have h8 : 0 ≤ (C + d * max Lam 0 * E) * ((S + Φ) * r ^ α) := by positivity
  refine ⟨h4.trans (by linarith), ?_⟩
  rw [one_mul, hessianTrace_sub] at h6
  have h9 : flowDeriv f y - flowDeriv f z = kolmogorovOp (A z) f y - kolmogorovOp (A z) f z +
      (hessianTrace (A z) (vFDeriv (vFDeriv f) y) -
        hessianTrace (A z) (vFDeriv (vFDeriv f) z)) := by
    rw [kolmogorovOp, kolmogorovOp]
    ring
  have h10 : 0 ≤ E * ((S + Φ) * r ^ α) := by positivity
  rw [h9]
  refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
  linarith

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
  have hN : 0 ≤ S + Φ := by
    linarith [(abs_nonneg _).trans (h.abs_le 0 (self_mem_cyl 0 one_pos))]
  have hV : ∀ z ∈ cyl (0 : Phase d) (1 / 2), ‖z‖ ≤ 1 / 2 ∧ z.1 ≤ 0 := fun z hz ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hz
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at h1 h2 h3 h4
    exact ⟨norm_phase_le_iff.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, h4.le⟩, h2⟩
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
  have hT0 : T 0 = z₀ := by simp [hT, kinetic]
  have hcyl : ∀ r, T ⁻¹' cyl z₀ (R * r) = cyl 0 r := fun r ↦ by
    ext y
    rw [← hT0]
    exact kinetic_map_mem_cyl_iff z₀ 0 y hR
  have hsurj : ∀ z, ∃ y, T y = z := (kinetic d).surjective_map z₀ R hR
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (h.abs_rhs_le z₀ (self_mem_cyl z₀ hR))
  have hcyl1 : T ⁻¹' cyl z₀ R = cyl 0 1 := by simpa using hcyl 1
  have h1 := h.comp_map hα.le hκ hΦ z₀ hR hR1
  rw [← hT, hcyl1] at h1
  have h2 : ∀ ε : ℝ, 0 < ε → _ := fun ε hε ↦
    hest _ _ S _ _ _ _ _ (hU.preimage (contDiff_kinetic_map z₀ R).continuous) (hf.comp_map z₀ R)
      (hcyl1 ▸ preimage_mono hsub) (h1.mono_rhs (le_add_of_nonneg_right hε.le))
      (add_pos_of_nonneg_of_pos (by positivity) hε)
  have hlim : ∀ X K : ℝ, (∀ ε, 0 < ε → X ≤ C * (S + (R ^ 2 * Φ + ε)) * K) →
      X ≤ C * (S + R ^ 2 * Φ) * K := fun X K hX ↦ by
    have h3 : Continuous fun ε : ℝ ↦ C * (S + (R ^ 2 * Φ + ε)) * K := by fun_prop
    refine ge_of_tendsto (x := 𝓝[>] 0)
      ((h3.tendsto' 0 _ (by rw [add_zero])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hX ε hε
  have hhalf : ∀ {y}, T y ∈ cyl z₀ (R / 2) → y ∈ cyl 0 (1 / 2) := fun {y} hy ↦ by
    rw [← hcyl]
    simpa [div_eq_mul_inv] using hy
  have hR2 : 0 ≤ R ^ 2 := by positivity
  constructor
  · intro z hz
    obtain ⟨y, rfl⟩ := hsurj z
    have h3 := fun ε hε ↦ (h2 ε hε).1 y (hhalf hz)
    simp only [vFDeriv_comp_map, vFDeriv_vFDeriv_comp_map, flowDeriv_comp_map, norm_smul, abs_mul,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hR2, abs_of_nonneg hR2] at h3
    refine ⟨?_, ?_, ?_⟩
    · simpa using hlim _ 1 fun ε hε ↦ (h3 ε hε).1.trans_eq (mul_one _).symm
    · simpa using hlim _ 1 fun ε hε ↦ (h3 ε hε).2.1.trans_eq (mul_one _).symm
    · simpa using hlim _ 1 fun ε hε ↦ (h3 ε hε).2.2.trans_eq (mul_one _).symm
  · intro z hz r hr w hw
    obtain ⟨y, rfl⟩ := hsurj z
    obtain ⟨x, rfl⟩ := hsurj w
    have hx : x ∈ cyl y (r / R) ∩ cyl 0 (1 / 2) := ⟨(kinetic_map_mem_cyl_iff z₀ y x hR).1 (by
      rw [mul_div_cancel₀ _ hR.ne']; exact hw.1), hhalf hw.2⟩
    have h3 := fun ε hε ↦ (h2 ε hε).2.1 y (hhalf hz) (r / R) (by positivity) x hx
    have h4 := fun ε hε ↦ (h2 ε hε).2.2 y (hhalf hz) (r / R) (by positivity) x hx
    simp only [vFDeriv_vFDeriv_comp_map, flowDeriv_comp_map, ← smul_sub, ← mul_sub, norm_smul,
      norm_mul, Real.norm_of_nonneg hR2, Real.norm_eq_abs (_ - _)] at h3 h4
    exact ⟨hlim _ _ h3, hlim _ _ h4⟩

end EllipticRegularity.Kinetic
