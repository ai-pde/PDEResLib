import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesPertWc

/-!
# Hölder-type bounds for the Mikado perturbations (Lemmas 4.6, 4.7, 4.9)

* `eLpNorm_coef_dbump_le_ep`: `‖b · a · dbump_ep m‖_{L^r} ≤ K a μ^{−d/r} K_d^d` when `|b| ≤ K`;
* uniform bounds for the coefficients and the oscillation `ψⱼ`;
* `eLpNorm_ϑ_one_le`, `eLpNorm_q_le_ep`, `eLpNorm_w_le_pt`, `eLpNorm_pd_w_le_pt`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig.Base

variable {n : ℕ} (B : Base n)

/-- Uniform bounds for a finite family of smooth periodic coefficients and their first
derivatives. -/
theorem exists_bound_coef_ep {α : Type*} [Fintype α] {F : α → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hF : ∀ a, IsSmoothPeriodic (F a)) :
    ∃ K, 0 ≤ K ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |F a t x| ≤ K ∧ (∀ i, |pd i (F a t) x| ≤ K)
      ∧ ‖fderiv ℝ (F a t) x‖ ≤ K := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_bound_pdIter_ep hF 1
  choose D hD0 hD using fun a => (hF a).exists_bound_fderiv 0 1
  refine ⟨K₁ + ∑ a, D a, add_nonneg hK₁0 (Finset.sum_nonneg fun a _ => hD0 a),
    fun a t ht x => ⟨?_, fun i => ?_, ?_⟩⟩
  · have := hK₁ a t ht 0 0 (by norm_num) x
    have : 0 ≤ ∑ a, D a := Finset.sum_nonneg fun a _ => hD0 a
    exact (hK₁ a t ht 0 0 (by norm_num) x).trans (by linarith)
  · have h := hK₁ a t ht i 1 le_rfl x
    rw [pdIter_succ, pdIter_zero] at h
    have : 0 ≤ ∑ a, D a := Finset.sum_nonneg fun a _ => hD0 a
    exact h.trans (by linarith)
  · have h2 : D a ≤ ∑ a, D a := Finset.single_le_sum (f := D) (fun a _ => hD0 a)
      (Finset.mem_univ _)
    exact (hD a t ht x).trans (by linarith)

/-- `‖b · a · dbump_ep m‖_{L^r} ≤ K a μ^{−d/r} K_d^d` when `|b| ≤ K`, `m ≤ N + 2`. -/
theorem eLpNorm_coef_dbump_le_ep (Q : Params n) {b : (Fin (n + 1) → ℝ) → ℝ} (hbp : IsPeriodic b)
    (hbc : Continuous b) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |b x| ≤ K) {m : Fin (n + 1) → ℕ}
    (hm : ∀ i, m i ≤ B.N + 2) {a : ℝ} (ha : 0 ≤ a) (c : Fin (n + 1) → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun x => b x * (a * dbump_ep B.P.φ m Q.μ Q.lam c x)) (ENNReal.ofReal r)
        (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (K * (a * Q.μ ^ (-(B.dR / r)) * B.Kd_ep ^ (n + 1))) := by
  refine (eLpNorm_mul_le_of_abs_le hbp hbc hK0 hK _).trans ?_
  refine ofReal_mul_le_ofReal_ep hK0 ?_
  have e : (fun x => a * dbump_ep B.P.φ m Q.μ Q.lam c x) = a • dbump_ep B.P.φ m Q.μ Q.lam c := rfl
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal ha]
  have h := eLpNorm_dbump_le_ep (Profile.isBumpProfile B.P) Q.two_le_μ Q.lam_ne c hr
    B.abs_deriv_le_Kd_ep hm
  refine (ofReal_mul_le_ofReal_ep ha h).trans (le_of_eq ?_)
  unfold dR; ring_nf

theorem abs_psi_le_ep (Q : Params n) (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    |B.psi Q j x| ≤ Real.sqrt 2 := by
  unfold psi
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have := abs_oscDir_le (σ := B.σ j) (θ := 0) Q.ν_ne 0 x
  rw [pow_zero] at this
  calc Real.sqrt 2 * |oscDir (B.σ j) Q.ν 0 0 x| ≤ Real.sqrt 2 * 1 := by gcongr
    _ = _ := mul_one _

theorem abs_pd_psi_le_ep (Q : Params n) (j i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    |pd i (B.psi Q j) x| ≤ Real.sqrt 2 * (2 * Real.pi * Q.ν) := by
  have e : B.psi Q j = Real.sqrt 2 • oscDir (B.σ j) Q.ν 0 0 := rfl
  rw [e, pd_const_smul ((contDiff_oscDir _ _ _ _).differentiable (by simp))]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have := abs_pd_oscDir_le (σ := B.σ j) (θ := 0) Q.ν_ne i 0 x
  rw [pow_zero, mul_one] at this
  gcongr

theorem abs_dbump_le_Kd_ep (Q : Params n) {m : Fin (n + 1) → ℕ} (hm : ∀ i, m i ≤ B.N + 2)
    (c : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    |dbump_ep B.P.φ m Q.μ Q.lam c x| ≤ B.Kd_ep ^ (n + 1) :=
  abs_dbump_le_ep B.abs_deriv_le_Kd_ep hm _ c x

theorem zero_le_N2_ep : ∀ i : Fin (n + 1), (0 : Fin (n + 1) → ℕ) i ≤ B.N + 2 := fun _ => by simp

/-- `|∫ f| ≤ ‖f‖_{L¹}`. -/
theorem abs_integral_le_eLpNorm_one_ep {f : (Fin (n + 1) → ℝ) → ℝ} (hc : Continuous f) :
    |∫ x, f x ∂(vol (Fin (n + 1)))| ≤ (eLpNorm f 1 (vol (Fin (n + 1)))).toReal := by
  rw [Torus.eLpNorm_one_eq hc, ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)]
  exact abs_integral_le_integral_abs

/-! ### `ϑ` in `L¹` and `q` in `L^r` -/

theorem eLpNorm_ϑ_le_ep {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |B.cA j t x| ≤ K) (Q : Params n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (B.ϑ Q t) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
          ((K * Real.sqrt 2) * (Q.μ ^ B.a * Q.μ ^ (-(B.dR / r)) * B.Kd_ep ^ (n + 1)))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hμ := Q.μ_pos
  have hsm : ∀ j, IsSmoothPeriodic fun t x => B.cA j t x * B.psi Q j x := fun j =>
    (B.cA_smooth j).mul (B.psi_smooth Q j)
  have e : B.ϑ Q t = fun x => ∑ j, (B.cA j t x * B.psi Q j x) *
      (Q.μ ^ B.a * dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x) := by
    funext x
    unfold ϑ Θ
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Phi_eq_dbump_ep]; ring
  rw [e]
  refine (Torus.eLpNorm_fun_sum_le _ (fun j _ => ((hsm j).continuous_slice t).mul
    (continuous_const.mul (contDiff_dbump_ep (Profile.isBumpProfile B.P) Q.two_le_μ _ _ _).continuous))
    hr1).trans ?_
  rw [← Torus.sum_const_ofReal]
  refine Finset.sum_le_sum fun j _ => ?_
  exact B.eLpNorm_coef_dbump_le_ep Q ((hsm j).periodic t) ((hsm j).continuous_slice t)
    (by positivity) (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hK j t ht x) (B.abs_psi_le_ep Q j x) (abs_nonneg _) hK0)
    B.zero_le_N2_ep (by positivity) _ hr

theorem eLpNorm_q_le_ep {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |B.cA j t x * B.cB j t x| ≤ K) (Q : Params n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (B.q Q t) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((K * 2 * B.Kd_ep ^ (n + 1)) *
          (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) * Q.μ ^ (-(B.dR / r)) * B.Kd_ep ^ (n + 1)))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hμ := Q.μ_pos
  have hom := Q.om_pos
  have hsm : ∀ j, IsSmoothPeriodic fun t x =>
      B.cA j t x * B.cB j t x * (B.psi Q j x * B.psi Q j x) * B.Phi Q j t x := fun j =>
    (((B.cA_smooth j).mul (B.cB_smooth j)).mul ((B.psi_smooth Q j).mul (B.psi_smooth Q j))).mul
      (B.Phi_smooth Q j)
  have e : B.q Q t = fun x => ∑ j,
      (B.cA j t x * B.cB j t x * (B.psi Q j x * B.psi Q j x) * B.Phi Q j t x) *
      (Q.om⁻¹ * (Q.μ ^ B.a * Q.μ ^ B.b) *
        dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x) := by
    funext x
    unfold q Qcor
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Phi_eq_dbump_ep]; ring
  rw [e]
  refine (Torus.eLpNorm_fun_sum_le _ (fun j _ => ((hsm j).continuous_slice t).mul
    (continuous_const.mul (contDiff_dbump_ep (Profile.isBumpProfile B.P) Q.two_le_μ _ _ _).continuous))
    hr1).trans ?_
  rw [← Torus.sum_const_ofReal]
  refine Finset.sum_le_sum fun j _ => ?_
  refine B.eLpNorm_coef_dbump_le_ep Q ((hsm j).periodic t) ((hsm j).continuous_slice t)
    (by have := B.Kd_nonneg_ep; positivity) (fun x => ?_) B.zero_le_N2_ep (by positivity) _ hr
  have h1 := hK j t ht x
  have h2 : |B.psi Q j x * B.psi Q j x| ≤ 2 := by
    rw [abs_mul]
    have := B.abs_psi_le_ep Q j x
    calc |B.psi Q j x| * |B.psi Q j x| ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul this this (abs_nonneg _) (Real.sqrt_nonneg 2)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : |B.Phi Q j t x| ≤ B.Kd_ep ^ (n + 1) := B.abs_dbump_le_Kd_ep Q B.zero_le_N2_ep _ x
  rw [abs_mul, abs_mul]
  have := B.Kd_nonneg_ep
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hK0) h3 (abs_nonneg _) (by positivity)

/-! ### `w` in `W^{1,p̃}` -/

theorem w_eq_ep (Q : Params n) (t : ℝ) : B.w Q t = fun x => ∑ j,
    ((B.cB j t x * B.psi Q j x) *
      (Q.μ ^ B.b * dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x)) • unitVec j := by
  funext x
  unfold w W gW
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, Phi_eq_dbump_ep]
  congr 1
  ring

theorem eLpNorm_w_le_ep {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |B.cB j t x| ≤ K) (Q : Params n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (B.w Q t) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
          ((K * Real.sqrt 2) * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r)) * B.Kd_ep ^ (n + 1)))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hμ := Q.μ_pos
  have hsm : ∀ j, IsSmoothPeriodic fun t x => B.cB j t x * B.psi Q j x := fun j =>
    (B.cB_smooth j).mul (B.psi_smooth Q j)
  have hTc : ∀ j, Continuous fun x => (B.cB j t x * B.psi Q j x) *
      (Q.μ ^ B.b * dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x) := fun j =>
    ((hsm j).continuous_slice t).mul
      (continuous_const.mul (contDiff_dbump_ep (Profile.isBumpProfile B.P) Q.two_le_μ _ _ _).continuous)
  rw [w_eq_ep]
  refine (eLpNorm_fun_sum_le_ep Finset.univ (fun j _ => (hTc j).smul continuous_const)
    hr1).trans ?_
  rw [← Torus.sum_const_ofReal]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (eLpNorm_smul_unitVec_le _ j _).trans ?_
  exact B.eLpNorm_coef_dbump_le_ep Q ((hsm j).periodic t) ((hsm j).continuous_slice t)
    (by positivity) (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hK j t ht x) (B.abs_psi_le_ep Q j x) (abs_nonneg _) hK0)
    B.zero_le_N2_ep (by positivity) _ hr

theorem eLpNorm_pd_w_le_ep {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |B.cB j t x| ≤ K ∧ ∀ i, |pd i (B.cB j t) x| ≤ K)
    (Q : Params n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) (i : Fin (n + 1)) :
    eLpNorm (pd i (B.w Q t)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) *
          ((K * Real.sqrt 2 * (1 + 2 * Real.pi * Q.ν)) *
              (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r)) * B.Kd_ep ^ (n + 1))
            + (K * Real.sqrt 2) * (Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ) * Q.μ ^ (-(B.dR / r))
              * B.Kd_ep ^ (n + 1)))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hμ := Q.μ_pos
  have hlam := Q.lam_pos
  have hπ := Real.pi_pos
  have hP := Profile.isBumpProfile B.P
  have hsm : ∀ j, IsSmoothPeriodic fun t x => B.cB j t x * B.psi Q j x := fun j =>
    (B.cB_smooth j).mul (B.psi_smooth Q j)
  have hD := fun (j : Fin (n + 1)) (m : Fin (n + 1) → ℕ) =>
    contDiff_dbump_ep (d := n + 1) hP Q.two_le_μ m Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j)
  have hT : ∀ j, ContDiff ℝ ∞ fun x => (B.cB j t x * B.psi Q j x) *
      (Q.μ ^ B.b * dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x) := fun j =>
    ((hsm j).contDiff_slice t).mul (contDiff_const.mul (hD j 0))
  rw [w_eq_ep, pd_sum Finset.univ (F := fun j x => ((B.cB j t x * B.psi Q j x) *
      (Q.μ ^ B.b * dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x)) • unitVec j)
    (fun j _ => ((hT j).smul contDiff_const).differentiable (by simp))]
  simp_rw [pd_smul_const ((hT _).differentiable (by simp))]
  have hc : ∀ j, Continuous fun x => pd i (fun x => (B.cB j t x * B.psi Q j x) *
      (Q.μ ^ B.b * dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x)) x
        • unitVec j := fun j =>
    (continuous_pd (hT j) (by simp) i).smul continuous_const
  refine (eLpNorm_fun_sum_le_ep Finset.univ (fun j _ => hc j) hr1).trans ?_
  rw [← Torus.sum_const_ofReal]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (eLpNorm_smul_unitVec_le _ j _).trans ?_
  have hb := (hsm j).contDiff_slice t
  have hbp := (hsm j).periodic t
  rw [pd_term_dbump_ep hP Q.two_le_μ _ _ (hb.differentiable (by simp))]
  have hpb : ∀ x, |pd i (fun x => B.cB j t x * B.psi Q j x) x|
      ≤ K * Real.sqrt 2 * (1 + 2 * Real.pi * Q.ν) := by
    intro x
    have hcd : Differentiable ℝ (B.cB j t) :=
      ((B.cB_smooth j).contDiff_slice t).differentiable (by simp)
    have hpd : Differentiable ℝ (B.psi Q j) := (B.psi_contDiff Q j).differentiable (by simp)
    have e : (fun x => B.cB j t x * B.psi Q j x) = B.cB j t * B.psi Q j := rfl
    rw [e, pd_mul hcd hpd]
    simp only [Pi.add_apply, Pi.mul_apply]
    have h1 := (hK j t ht x).2 i
    have h2 := B.abs_psi_le_ep Q j x
    have h3 := (hK j t ht x).1
    have h4 := B.abs_pd_psi_le_ep Q j i x
    calc |pd i (B.cB j t) x * B.psi Q j x + B.cB j t x * pd i (B.psi Q j) x|
        ≤ |pd i (B.cB j t) x| * |B.psi Q j x| + |B.cB j t x| * |pd i (B.psi Q j) x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ K * Real.sqrt 2 + K * (Real.sqrt 2 * (2 * Real.pi * Q.ν)) := by
          gcongr
      _ = _ := by ring
  refine (eLpNorm_add_le
    ((continuous_pd hb (by simp) i).mul (continuous_const.mul (hD j 0).continuous)).aestronglyMeasurable
    (((hsm j).continuous_slice t).mul (continuous_const.mul (hD j _).continuous)).aestronglyMeasurable
    hr1).trans ?_
  have hKd := B.Kd_nonneg_ep
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · exact B.eLpNorm_coef_dbump_le_ep Q (hbp.pd i) (continuous_pd hb (by simp) i)
      (by positivity) hpb B.zero_le_N2_ep (by positivity) _ hr
  · have h := B.eLpNorm_coef_dbump_le_ep Q hbp ((hsm j).continuous_slice t)
      (K := K * Real.sqrt 2) (by positivity) (fun x => by
        rw [abs_mul]
        exact mul_le_mul (hK j t ht x).1 (B.abs_psi_le_ep Q j x) (abs_nonneg _) hK0)
      (m := Function.update 0 i ((0 : Fin (n + 1) → ℕ) i + 1))
      (fun l => by
        by_cases h : l = i
        · subst h; simp
        · simp [Function.update_of_ne h])
      (a := Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ)) (by positivity)
      (mshift ((Q.lam : ℝ) * Q.om) t j) hr
    exact h

/-! ### Improved Hölder for `ϑ` and `w` (Lemmas 4.5, 4.8) -/

/-- The Mikado profile at unit frequency: `Θⱼ(t, x) = gUnit_ep(λ x)`. -/
noncomputable def gUnit_ep (Q : Params n) (e : ℝ) (j : Fin (n + 1)) (t : ℝ) (y : Fin (n + 1) → ℝ) :
    ℝ :=
  Q.μ ^ e * gbump B.φs Q.μ ((1 : ℕ) : ℝ) (mshift ((Q.lam : ℝ) * Q.om) t j) y *
    (Real.sqrt 2 * oscDir (B.σ j) Q.νr 0 0 y)

theorem gUnit_lam_ep (Q : Params n) (e : ℝ) (j : Fin (n + 1)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    B.gUnit_ep Q e j t ((Q.lam : ℝ) • x) = Q.μ ^ e * B.Phi Q j t x * B.psi Q j x := by
  simp only [gUnit_ep, Phi, psi, gbump, oscDir, oscPrim, Params.ν, Pi.smul_apply, smul_eq_mul,
    Nat.cast_one, one_mul, Nat.cast_mul]
  ring_nf

theorem isPeriodic_gUnit_ep (Q : Params n) (e : ℝ) (j : Fin (n + 1)) (t : ℝ) :
    IsPeriodic (B.gUnit_ep Q e j t) := by
  intro m y
  simp only [gUnit_ep]
  rw [isPeriodic_gbump 1 _ m y, isPeriodic_oscDir _ _ _ _ m y]

theorem continuous_gUnit_ep (Q : Params n) (e : ℝ) (j : Fin (n + 1)) (t : ℝ) :
    Continuous (B.gUnit_ep Q e j t) :=
  (continuous_const.mul (contDiff_gbump B.φs_bump Q.two_le_μ _ _).continuous).mul
    (continuous_const.mul (contDiff_oscDir _ _ _ _).continuous)

theorem eLpNorm_gUnit_le_ep (Q : Params n) (j : Fin (n + 1)) (t : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (B.gUnit_ep Q (B.dR / r) j t) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Real.sqrt 2 * Kφ B.P ^ (n + 1)) := by
  have hμ := Q.μ_pos
  have e : B.gUnit_ep Q (B.dR / r) j t = fun y => (Real.sqrt 2 * oscDir (B.σ j) Q.νr 0 0 y) *
      (Q.μ ^ (B.dR / r) * gbump B.φs Q.μ ((1 : ℕ) : ℝ) (mshift ((Q.lam : ℝ) * Q.om) t j) y) := by
    funext y; simp only [gUnit_ep]; ring
  rw [e]
  have hO : ∀ y, |Real.sqrt 2 * oscDir (B.σ j) Q.νr 0 0 y| ≤ Real.sqrt 2 := fun y => by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have := abs_oscDir_le (σ := B.σ j) (θ := 0) Q.νr_ne 0 y
    rw [pow_zero] at this
    calc Real.sqrt 2 * |oscDir (B.σ j) Q.νr 0 0 y| ≤ Real.sqrt 2 * 1 := by gcongr
      _ = _ := mul_one _
  refine (eLpNorm_mul_le_of_abs_le (φ := fun y => Real.sqrt 2 * oscDir (B.σ j) Q.νr 0 0 y)
    (fun m y => by
      show Real.sqrt 2 * oscDir (B.σ j) Q.νr 0 0 (y + latticePt m) = _
      rw [isPeriodic_oscDir _ _ _ _ m y])
    (continuous_const.mul (contDiff_oscDir _ _ _ _).continuous) (Real.sqrt_nonneg 2) hO _).trans ?_
  refine ofReal_mul_le_ofReal_ep (Real.sqrt_nonneg 2) ?_
  have e2 : (fun y => Q.μ ^ (B.dR / r) *
      gbump B.φs Q.μ ((1 : ℕ) : ℝ) (mshift ((Q.lam : ℝ) * Q.om) t j) y)
      = Q.μ ^ (B.dR / r) • gbump B.φs Q.μ ((1 : ℕ) : ℝ) (mshift ((Q.lam : ℝ) * Q.om) t j) := rfl
  rw [e2, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
  have h := eLpNorm_gbump_le B.φs_bump Q.two_le_μ one_ne_zero
    (mshift ((Q.lam : ℝ) * Q.om) t j) hr (K := Kφ B.P) (fun i s => abs_φ_le_Kφ B.P s)
  refine (ofReal_mul_le_ofReal_ep (by positivity) h).trans (le_of_eq ?_)
  congr 1
  rw [← mul_assoc, ← Real.rpow_add hμ]
  unfold dR
  rw [add_neg_cancel, Real.rpow_zero, one_mul]

/-- One oscillating term (improved Hölder): for periodic `C¹` `f` with `|f|, ‖Df‖ ≤ K`,
`‖f μ^{d/r} Φⱼ ψⱼ‖_{L^r} ≤ (‖f‖_{L^r} + (2 r K^r)^{1/r} λ^{−1/r}) √2 K_φ^d`. -/
theorem eLpNorm_coef_mikado_le_ep (Q : Params n) (j : Fin (n + 1)) (t : ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) {r : ℝ} (hr : 1 ≤ r)
    {e : ℝ} (he : e = B.dR / r) {K : ℝ} (hK0 : 0 ≤ K) (hfK : ∀ x, |f x| ≤ K)
    (hDK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    eLpNorm (fun x => f x * (Q.μ ^ e * B.Phi Q j t x * B.psi Q j x)) (ENNReal.ofReal r)
        (vol (Fin (n + 1)))
      ≤ (eLpNorm f (ENNReal.ofReal r) (vol (Fin (n + 1)))
          + ENNReal.ofReal ((2 * (r * K ^ (r - 1) * K)) ^ (1 / r) * (Q.lam : ℝ) ^ (-r⁻¹)))
        * ENNReal.ofReal (Real.sqrt 2 * Kφ B.P ^ (n + 1)) := by
  subst he
  have hr0 : 0 < r := by linarith
  have hlam := Q.lam_pos
  have e : (fun x => f x * (Q.μ ^ (B.dR / r) * B.Phi Q j t x * B.psi Q j x))
      = fun x => f x * B.gUnit_ep Q (B.dR / r) j t ((Q.lam : ℝ) • x) := by
    funext x; rw [gUnit_lam_ep]
  rw [e]
  refine (eLpNorm_mul_nsmul_le hf hfc (B.isPeriodic_gUnit_ep Q _ j t) (B.continuous_gUnit_ep Q _ j t)
    hr Q.lam_ne).trans ?_
  rw [← add_mul]
  refine mul_le_mul' (add_le_add le_rfl ?_) (B.eLpNorm_gUnit_le_ep Q j t hr)
  have hM : supNorm f ≤ K := supNorm_le hK0 fun x => by rw [Real.norm_eq_abs]; exact hfK x
  have hD : supNorm (fderiv ℝ f) ≤ K := supNorm_le hK0 hDK
  have hM0 : 0 ≤ supNorm f := supNorm_nonneg f
  have hD0 : 0 ≤ supNorm (fderiv ℝ f) := supNorm_nonneg _
  rw [Torus.ofReal_rpow_one_div (by positivity) hr0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 * (r * supNorm f ^ (r - 1) * supNorm (fderiv ℝ f)) / Q.lam) ^ (1 / r)
      ≤ (2 * (r * K ^ (r - 1) * K) / Q.lam) ^ (1 / r) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        gcongr
    _ = (2 * (r * K ^ (r - 1) * K)) ^ (1 / r) * (Q.lam : ℝ) ^ (-r⁻¹) := by
        rw [Real.div_rpow (by positivity) hlam.le, Real.rpow_neg hlam.le, div_eq_mul_inv,
          one_div]

theorem eLpNorm_cA_le_ep (j : Fin (n + 1)) (t : ℝ) :
    eLpNorm (B.cA j t) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (B.η * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹) := by
  have hp := B.p_pos
  have hcR : Continuous fun x => B.R₀ t x j :=
    (continuous_apply j).comp (B.s₀.R_smooth.continuous_slice t)
  have e : B.cA j t = B.η • fun x => spow (1 / B.p) B.ε_pos (B.R₀ t x j) := rfl
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal B.η_pos.le]
  refine ofReal_mul_le_ofReal_ep B.η_pos.le ?_
  refine (Torus.eLpNorm_spow_le hcR B.one_lt_p.le B.ε_pos).trans ?_
  have hne := (B.s₀.R_smooth.periodic t).eLpNorm_ne_top (B.s₀.R_smooth.continuous_slice t) 1
  calc eLpNorm (fun x => B.R₀ t x j) 1 (vol (Fin (n + 1))) ^ (1 / B.p)
      ≤ eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / B.p) :=
        ENNReal.rpow_le_rpow (Torus.eLpNorm_apply_le _ j 1) (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
          (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, one_div]

theorem eLpNorm_cB_le_ep (j : Fin (n + 1)) (t : ℝ) :
    eLpNorm (B.cB j t) (ENNReal.ofReal B.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (B.η⁻¹ * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹) := by
  have hp := B.p'_pos
  have hcR : Continuous fun x => B.R₀ t x j :=
    (continuous_apply j).comp (B.s₀.R_smooth.continuous_slice t)
  have e : B.cB j t = B.η⁻¹ • fun x => apow (1 / B.p') B.ε_pos (B.R₀ t x j) := rfl
  have hη : 0 ≤ B.η⁻¹ := inv_nonneg.2 B.η_pos.le
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal hη]
  refine ofReal_mul_le_ofReal_ep hη ?_
  refine (Torus.eLpNorm_apow_le hcR B.one_lt_p'.le B.ε_pos).trans ?_
  have hne := (B.s₀.R_smooth.periodic t).eLpNorm_ne_top (B.s₀.R_smooth.continuous_slice t) 1
  calc eLpNorm (fun x => B.R₀ t x j) 1 (vol (Fin (n + 1))) ^ (1 / B.p')
      ≤ eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1))) ^ (1 / B.p') :=
        ENNReal.rpow_le_rpow (Torus.eLpNorm_apply_le _ j 1) (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
          (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, one_div]

end ConvexIntegration.ModenaSattig.Base
