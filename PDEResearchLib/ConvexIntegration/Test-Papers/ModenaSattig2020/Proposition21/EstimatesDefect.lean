import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesPert
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesDefectTools

/-!
# Estimates on the new defect field (Section 5)

All constants `C` depend only on the base data `B : Base n` and are uniform in `Q : Params n`
and `t ∈ [0, 1]`; `oscErr = Σ_{k=1}^N (λμ/ν)^k + (λμ)^{N+1}/ν^N`.

* `Rχ_bound` (**Lemma 5.1**): `‖R_χ(t)‖_{L¹} ≤ δ/2`;
* `exists_Rtime₁_bound` (**Lemma 5.2**): `‖R_time,1(t)‖_{L¹} ≤ C/ω`;
* `exists_Rquadr₁_bound`, `exists_Rquadr₂_bound` (**Lemma 5.3**): `‖R_quadr,1(t)‖_{L¹} ≤ C λμ/ν`
  and `‖R_quadr,2(t)‖_{L¹} ≤ C/λ`;
* `exists_Rlin_bound` (**Lemma 5.4**): `‖R_lin(t)‖_{L¹} ≤ C (μ^{−a} + μ^{−b})`;
* `exists_Rtime₂_bound` (**Lemma 5.5**): `‖R_time,2(t)‖_{L¹} ≤ C (ω/μ^b) oscErr`;
* `exists_Rq_bound` (**Lemma 5.6**): `‖R_q(t)‖_{L¹} ≤ C μ^b/ω`;
* `exists_Rcorr_bound` (**Lemma 5.7**): `‖R_corr(t)‖_{L¹} ≤ C (1 + μ^b/ω) oscErr`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig.Base

variable {n : ℕ} (B : Base n)

/-- Uniform bounds of the derivatives `∂_{σ j}^i` (`i ≤ M`) of a family of slow coefficients. -/
theorem exists_bound_pdIter {G : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hG : ∀ j, IsSmoothPeriodic (G j)) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i ≤ M, ∀ x, |pdIter (B.σ j) i (G j t) x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fintype (α := Fin (n + 1) × Fin (M + 1))
    (F := fun a t => pdIter (B.σ a.1) a.2 (G a.1 t)) fun a => (hG a.1).pdIter _ _
  exact ⟨C, hC0, fun j t ht i hi x => hC (j, ⟨i, by omega⟩) t ht x⟩

theorem quadr_ineq {D A Λ ν : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hΛ : 1 ≤ Λ) (hν : 0 < ν) :
    D * (A / Λ) * (Λ / (2 * ν) + Λ ^ 2 / (2 * ν)) ≤ D * A * (Λ / ν) := by
  have hΛ0 : 0 < Λ := by linarith
  rw [show D * (A / Λ) * (Λ / (2 * ν) + Λ ^ 2 / (2 * ν)) = D * A * ((1 + Λ) / (2 * ν)) by
    field_simp]
  have h3 : (1 + Λ) / (2 * ν) ≤ Λ / ν := by
    rw [div_le_div_iff₀ (by positivity) hν]
    nlinarith
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hD hA)

theorem oscErr_nonneg (Q : Params n) : 0 ≤ B.oscErr Q := by
  unfold oscErr
  have := Q.μ_pos
  have := Q.lam_pos
  have : (0 : ℝ) ≤ Q.ν := Nat.cast_nonneg _
  positivity

/-- **Lemma 5.1**. -/
theorem Rχ_bound (t : ℝ) : (eLpNorm (B.Rχ t) 1 (vol (Fin (n + 1)))).toReal ≤ B.δ / 2 := by
  have hε := B.ε_pos
  have h2ε : 2 * B.ε ≤ B.δ / 2 := by
    have hd := B.dR_pos
    have h1 : 1 ≤ B.dR := by linarith [B.two_le_dR]
    have hδ := B.δ_pos
    unfold ε
    rw [show 2 * (B.δ / (4 * B.dR)) = (B.δ / 2) / B.dR by field_simp; ring]
    exact div_le_self (by positivity) h1
  have hpt : ∀ x, ‖B.Rχ t x‖ ≤ 2 * B.ε := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have e : B.Rχ t x i = B.cAB i t x - B.R₀ t x i := by
      simp [Rχ, Finset.sum_apply, unitVec_apply]
    have ecab : B.cAB i t x = coeffCutoff B.ε_pos (B.R₀ t x i) ^ 2 * B.R₀ t x i := by
      rw [← spow_mul_apow B.ε_pos B.conj]
      simp only [cAB, cA, cB]
      field_simp [B.η_pos.ne']
    rw [e, ecab, Real.norm_eq_abs]
    set r := B.R₀ t x i
    by_cases hr : 2 * B.ε ≤ |r|
    · rw [coeffCutoff.eq_one_of_abs_ge B.ε_pos hr]
      simp
      linarith
    · push Not at hr
      have h0 := coeffCutoff.nonneg B.ε_pos r
      have h1 := coeffCutoff.le_one B.ε_pos r
      have hζ : |coeffCutoff B.ε_pos r ^ 2 - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      calc |coeffCutoff B.ε_pos r ^ 2 * r - r| = |coeffCutoff B.ε_pos r ^ 2 - 1| * |r| := by
            rw [← abs_mul]; ring_nf
        _ ≤ 1 * |r| := by gcongr
        _ ≤ 2 * B.ε := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by linarith [B.δ_pos]) ?_
  exact (eLpNorm_le_of_forall_le hpt).trans (ENNReal.ofReal_le_ofReal h2ε)

/-- **Lemma 5.2**. -/
theorem exists_Rtime₁_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rtime₁ Q t) 1 (vol (Fin (n + 1)))).toReal ≤ C / Q.om := by
  obtain ⟨K, hK1, hK⟩ := B.exists_profile_bound
  obtain ⟨Kt, hKt0, hKt⟩ := exists_bound_fintype fun j => (B.cAB_smooth j).dt
  refine ⟨((n + 1 : ℕ) : ℝ) * (2 * (((n + 1 : ℕ) : ℝ) * (2 * Kt * (2 * K ^ 2) ^ (n + 1)))),
    by positivity, fun Q t ht => ?_⟩
  have hom := Q.om_pos
  have hh := IsSmoothPeriodic.sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
    (B.cAB_smooth j).dt.mul (B.Qcor_smooth Q j)
  have hL1 := eLpNorm_fun_sum_le_ofReal
    (F := fun j y => dt (B.cAB j) t y * B.Qcor Q j t y)
    (fun j => (((B.cAB_smooth j).dt.mul (B.Qcor_smooth Q j)).continuous_slice t))
    (fun j => B.eLpNorm_mul_Qcor_le Q hK1 hK j t hKt0 fun y => hKt j t ht y)
  have h := eLpNorm_antidiv_le_ofReal (hh.periodic t) (hh.continuous_slice t)
    (by positivity) hL1
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  simp only [Fintype.card_fin]
  field_simp

/-- **Lemma 5.3**, very fast part. -/
theorem exists_Rquadr₁_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rquadr₁ Q t) 1 (vol (Fin (n + 1)))).toReal
      ≤ C * ((Q.lam : ℝ) * Q.μ / Q.ν) := by
  obtain ⟨K, hK1, hK⟩ := B.exists_profile_bound
  obtain ⟨Kq, hKq0, hKq⟩ := B.exists_bound_pdIter (fun j => (B.cAB_smooth j).pd j) 1
  set A := 2 * Kq * (2 * K ^ 2) ^ (n + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) * A), by positivity, fun Q t ht => ?_⟩
  have hμ0 := Q.μ_pos
  have hΛ : 1 ≤ (Q.lam : ℝ) * Q.μ := by nlinarith [Q.one_le_lam, Q.one_le_μ]
  have hν : (0 : ℝ) < Q.ν := by exact_mod_cast Nat.pos_of_ne_zero Q.ν_ne
  have hc0 : 0 ≤ Q.μ ^ B.a * Q.μ ^ B.b := by positivity
  have hj : ∀ j, eLpNorm (dirAntidiv (B.σ j) (2 * Q.ν) 0 1
      (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)))
      1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (2 * ((n + 1 : ℕ) : ℝ) * A
        * ((Q.lam : ℝ) * Q.μ / Q.ν)) := by
    intro j
    have hF := ((B.cAB_smooth j).pd j).mul (B.Phi_sq_smooth Q j (Q.μ ^ B.a * Q.μ ^ B.b))
    have eF : (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2))
        = fun y => ((Q.μ ^ B.a * Q.μ ^ B.b) * pd j (B.cAB j t) y)
          * gbump B.φsq Q.μ Q.lam (mshift (Q.lam * Q.om) t j) y := by
      funext y; rw [← B.Phi_sq]; ring
    have hbs := ((B.cAB_smooth j).pd j).contDiff_slice t
    have hb : ∀ k ≤ 1, eLpNorm (pdIter (B.σ j) k
        (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)))
        1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (A * ((Q.lam : ℝ) * Q.μ) ^ k) := by
      intro k hk
      rw [eF]
      have h := eLpNorm_pdIter_mul_gbump_le B.φsq_bump Q.two_le_μ Q.lam_ne hΛ
        (mshift (Q.lam * Q.om) t j) (B.σ j) (N := 1) (by positivity) (B.abs_φsq_le hK1 hK)
        (B.deriv_φsq_le hK1 hK (B.σ j))
        (b := fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * pd j (B.cAB j t) y) (contDiff_const.mul hbs)
        ((IsPeriodic.const _).mul (((B.cAB_smooth j).pd j).periodic t)) (mul_nonneg hc0 hKq0)
        (fun i hi x => by
          rw [pdIter_const_mul hbs, abs_mul, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left (hKq j t ht i hi x) hc0) hk
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have e := B.μab_mul_μd Q
      have h2k : (2 : ℝ) ^ k ≤ 2 := by
        calc (2 : ℝ) ^ k ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hk
          _ = 2 := pow_one 2
      have hΛk : 0 ≤ ((Q.lam : ℝ) * Q.μ) ^ k := by positivity
      calc 2 ^ k * (Q.μ ^ B.a * Q.μ ^ B.b * Kq)
            * (Q.μ ^ (-((n + 1 : ℕ) : ℝ)) * (2 * K ^ 2) ^ (n + 1)) * ((Q.lam : ℝ) * Q.μ) ^ k
          = 2 ^ k * Kq * (2 * K ^ 2) ^ (n + 1) * ((Q.lam : ℝ) * Q.μ) ^ k
            * (Q.μ ^ B.a * Q.μ ^ B.b * Q.μ ^ (-((n + 1 : ℕ) : ℝ))) := by ring
        _ = 2 ^ k * Kq * (2 * K ^ 2) ^ (n + 1) * ((Q.lam : ℝ) * Q.μ) ^ k := by rw [e, mul_one]
        _ ≤ 2 * Kq * (2 * K ^ 2) ^ (n + 1) * ((Q.lam : ℝ) * Q.μ) ^ k := by gcongr
        _ = _ := by rw [hA]
    have h := eLpNorm_dirAntidiv_le_ofReal (σ := B.σ j) (θ := 0) Q.two_ν_ne
      (hF.periodic t) (hF.contDiff_slice t) hA0 (by positivity) hb
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact quadr_ineq (by positivity) hA0 hΛ hν
  have h := eLpNorm_fun_sum_le_ofReal
    (F := fun j x => dirAntidiv (B.σ j) (2 * Q.ν) 0 1
      (fun y => pd j (B.cAB j t) y * ((Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2)) x)
    (fun j => (contDiff_dirAntidiv ((((B.cAB_smooth j).pd j).mul
      (B.Phi_sq_smooth Q j (Q.μ ^ B.a * Q.μ ^ B.b))).contDiff_slice t)).continuous) hj
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  simp only [Fintype.card_fin]
  ring

/-- **Lemma 5.3**, fast part. -/
theorem exists_Rquadr₂_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rquadr₂ Q t) 1 (vol (Fin (n + 1)))).toReal ≤ C / Q.lam := by
  obtain ⟨K, hK1, hK⟩ := B.exists_profile_bound
  obtain ⟨Kc, hKc0, hKc⟩ := exists_bound_finset (Finset.univ : Finset (Fin (n + 1)))
    (S := Icc (0 : ℝ) 1) (f := fun j t => c1Norm (pd j (B.cAB j t)))
    fun j => exists_bound_c1Norm ((B.cAB_smooth j).pd j) 0 1
  set G := (2 * K ^ 2) ^ (n + 1) + 1 with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (4 * Kc * G)), by positivity,
    fun Q t ht => ?_⟩
  have hμ0 := Q.μ_pos
  have hlam := Q.lam_pos
  have hc0 : 0 ≤ Q.μ ^ B.a * Q.μ ^ B.b := by positivity
  have hj : ∀ j, eLpNorm (bilinearAntidiv (pd j (B.cAB j t))
      (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1)) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Kc * G / Q.lam)) := by
    intro j
    set c0 := mshift (d := n + 1) (Q.lam * Q.om) t j
    set g : (Fin (n + 1) → ℝ) → ℝ :=
      fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * gbump B.φsq Q.μ ((1 : ℕ) : ℝ) c0 y - 1 with hg
    have eg : (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1)
        = fun y => g ((Q.lam : ℝ) • y) := by
      funext y
      rw [B.Phi_sq]
      simp only [hg, gbump, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
      rfl
    have hgc : Continuous g :=
      (continuous_const.mul (contDiff_gbump B.φsq_bump Q.two_le_μ _ c0).continuous).sub
        continuous_const
    have hgp : IsPeriodic g :=
      ((IsPeriodic.const _).mul (isPeriodic_gbump 1 c0)).sub (IsPeriodic.const _)
    have hgL : eLpNorm g 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal G := by
      have h1 := eLpNorm_le_of_abs_le_mul_gbump B.φsq_bump Q.two_le_μ one_ne_zero c0
        (B.abs_φsq_le hK1 hK) hc0
        (f := fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * gbump B.φsq Q.μ ((1 : ℕ) : ℝ) c0 y)
        (fun y => by rw [abs_mul, abs_of_nonneg hc0])
      have h2 : eLpNorm (fun _ : Fin (n + 1) → ℝ => (1 : ℝ)) 1 (vol (Fin (n + 1)))
          ≤ ENNReal.ofReal 1 := eLpNorm_le_of_forall_le fun _ => by simp
      have e := B.μab_mul_μd Q
      calc eLpNorm g 1 (vol (Fin (n + 1)))
          ≤ eLpNorm (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * gbump B.φsq Q.μ ((1 : ℕ) : ℝ) c0 y) 1
              (vol (Fin (n + 1))) + eLpNorm (fun _ : Fin (n + 1) → ℝ => (1 : ℝ)) 1
              (vol (Fin (n + 1))) :=
            eLpNorm_sub_le (continuous_const.mul
              (contDiff_gbump B.φsq_bump Q.two_le_μ _ c0).continuous).aestronglyMeasurable
              continuous_const.aestronglyMeasurable le_rfl
        _ ≤ ENNReal.ofReal ((Q.μ ^ B.a * Q.μ ^ B.b) * (Q.μ ^ (-((n + 1 : ℕ) : ℝ))
              * (2 * K ^ 2) ^ (n + 1))) + ENNReal.ofReal 1 := add_le_add h1 h2
        _ = ENNReal.ofReal G := by
            rw [← ENNReal.ofReal_add (by positivity) zero_le_one, hG]
            congr 1
            rw [← mul_assoc, e, one_mul]
    have hfs := ((B.cAB_smooth j).pd j)
    have hfc1 : ContDiff ℝ 1 (pd j (B.cAB j t)) :=
      (hfs.contDiff_slice t).of_le (by exact_mod_cast le_top)
    rw [eg]
    refine (eLpNorm_le_sum_eLpNorm_apply (continuous_bilinearAntidiv hfc1
      (hgc.comp (continuous_const_smul _))) le_rfl).trans
      (sum_fin_le_ofReal (by positivity) fun k => ?_)
    refine (eLpNorm_bilinearAntidiv_nsmul_le (hfs.periodic t) hfc1 hgp hgc le_rfl
      ENNReal.one_ne_top Q.lam_ne k).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hlam]
    calc ENNReal.ofReal (4 * c1Norm (pd j (B.cAB j t)))
          * (ENNReal.ofReal (Q.lam : ℝ)⁻¹ * eLpNorm g 1 (vol (Fin (n + 1))))
        ≤ ENNReal.ofReal (4 * Kc) * (ENNReal.ofReal (Q.lam : ℝ)⁻¹ * ENNReal.ofReal G) := by
          gcongr
          exact hKc j (Finset.mem_univ j) t ht
      _ = ENNReal.ofReal (4 * Kc * G / Q.lam) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have h := eLpNorm_fun_sum_le_ofReal
    (F := fun j x => bilinearAntidiv (pd j (B.cAB j t))
      (fun y => (Q.μ ^ B.a * Q.μ ^ B.b) * B.Phi Q j t y ^ 2 - 1) x)
    (fun j => continuous_bilinearAntidiv
      ((((B.cAB_smooth j).pd j).contDiff_slice t).of_le (by exact_mod_cast le_top))
      (((B.Phi_sq_smooth Q j (Q.μ ^ B.a * Q.μ ^ B.b)).sub
        (IsSmoothPeriodic.const (1 : ℝ))).continuous_slice t)) hj
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  simp only [Fintype.card_fin]
  field_simp

/-- **Lemma 5.4**. -/
theorem exists_Rlin_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rlin Q t) 1 (vol (Fin (n + 1)))).toReal
      ≤ C * (Q.μ ^ (-B.a) + Q.μ ^ (-B.b)) := by
  obtain ⟨K, hK1, hK⟩ := B.exists_profile_bound
  obtain ⟨Kt, hKt0, hKt⟩ := exists_bound_fintype fun j => (B.cA_smooth j).dt
  obtain ⟨Ka, hKa0, hKa⟩ := exists_bound_fintype fun j => B.cA_smooth j
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_fintype fun j => B.cB_smooth j
  obtain ⟨Ku, hKu0, hKu⟩ := B.s₀.u_smooth.exists_bound_nonneg 0 1
  obtain ⟨Kρ, hKρ0, hKρ⟩ := B.s₀.ρ_smooth.exists_bound_nonneg 0 1
  set d : ℝ := ((n + 1 : ℕ) : ℝ) with hd
  set X1 := d * (2 * (d * (Kt * Real.sqrt 2 * K ^ (n + 1)))) with hX1
  set X2 := Ku * (d * (Ka * Real.sqrt 2 * K ^ (n + 1))) with hX2
  set X3 := Kρ * (d * (Kb * Real.sqrt 2 * K ^ (n + 1))) with hX3
  have hX10 : 0 ≤ X1 := by positivity
  have hX20 : 0 ≤ X2 := by positivity
  have hX30 : 0 ≤ X3 := by positivity
  refine ⟨X1 + X2 + X3, by positivity, fun Q t ht => ?_⟩
  have hμ0 := Q.μ_pos
  have hma : 0 ≤ Q.μ ^ (-B.a) := Real.rpow_nonneg hμ0.le _
  have hmb : 0 ≤ Q.μ ^ (-B.b) := Real.rpow_nonneg hμ0.le _
  have ea := B.μa_mul_μd Q
  have eb := B.μb_mul_μd Q
  -- the pieces `c Θⱼ` and `c gWⱼ`
  have hΘ : ∀ j {c : (Fin (n + 1) → ℝ) → ℝ} {Kc : ℝ}, 0 ≤ Kc → (∀ y, |c y| ≤ Kc) →
      eLpNorm (fun y => c y * B.Θ Q j t y) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (Kc * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.b)) := by
    intro j c Kc hKc hc
    refine (B.eLpNorm_mul_Phi_psi_le Q hK j t B.a hKc hc).trans (le_of_eq ?_)
    congr 1
    rw [← ea]; ring
  have hgW : ∀ j {c : (Fin (n + 1) → ℝ) → ℝ} {Kc : ℝ}, 0 ≤ Kc → (∀ y, |c y| ≤ Kc) →
      eLpNorm (fun y => c y * B.gW Q j t y) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (Kc * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.a)) := by
    intro j c Kc hKc hc
    refine (B.eLpNorm_mul_Phi_psi_le Q hK j t B.b hKc hc).trans (le_of_eq ?_)
    congr 1
    rw [← eb]; ring
  -- first term
  have hh := IsSmoothPeriodic.sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
    (B.cA_smooth j).dt.mul (B.Θ_smooth Q j)
  have hL1 := eLpNorm_fun_sum_le_ofReal
    (F := fun j y => dt (B.cA j) t y * B.Θ Q j t y)
    (fun j => (((B.cA_smooth j).dt.mul (B.Θ_smooth Q j)).continuous_slice t))
    (fun j => hΘ j hKt0 fun y => hKt j t ht y)
  have h1 := eLpNorm_antidiv_le_ofReal (hh.periodic t) (hh.continuous_slice t)
    (by positivity) hL1
  -- second term
  have hϑ := eLpNorm_fun_sum_le_ofReal
    (F := fun j y => B.cA j t y * B.Θ Q j t y)
    (fun j => (((B.cA_smooth j).mul (B.Θ_smooth Q j)).continuous_slice t))
    (fun j => hΘ j hKa0 fun y => hKa j t ht y)
  have h2 : eLpNorm (fun x => B.ϑ Q t x • B.u₀ t x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (X2 * Q.μ ^ (-B.b)) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := B.ϑ Q t) (c := Ku)
      (Eventually.of_forall fun x => ?_) 1).trans ?_
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hKu t ht x) (norm_nonneg _)
    · calc ENNReal.ofReal Ku * eLpNorm (B.ϑ Q t) 1 (vol (Fin (n + 1)))
          ≤ ENNReal.ofReal Ku * ENNReal.ofReal (Fintype.card (Fin (n + 1))
              * (Ka * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.b))) := by gcongr; exact hϑ
        _ = _ := by
            rw [← ENNReal.ofReal_mul hKu0]
            congr 1
            simp only [Fintype.card_fin, hX2, hd]
            ring
  -- third term
  have hw := eLpNorm_fun_sum_le_ofReal
    (F := fun j y => B.cB j t y • B.W Q j t y)
    (fun j => (((B.cB_smooth j).smul (B.W_smooth Q j)).continuous_slice t))
    (X := Kb * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.a)) fun j => by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun y => B.cB j t y * B.gW Q j t y)
        (c := 1) (Eventually.of_forall fun x => ?_) 1).trans ?_
      · rw [one_mul, W, norm_smul, norm_smul, norm_mul, ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (norm_unitVec_le j)
      · rw [ENNReal.ofReal_one, one_mul]
        exact hgW j hKb0 fun y => hKb j t ht y
  have h3 : eLpNorm (fun x => B.ρ₀ t x • B.w Q t x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (X3 * Q.μ ^ (-B.a)) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := B.w Q t) (c := Kρ)
      (Eventually.of_forall fun x => ?_) 1).trans ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hKρ t ht x) (norm_nonneg _)
    · calc ENNReal.ofReal Kρ * eLpNorm (B.w Q t) 1 (vol (Fin (n + 1)))
          ≤ ENNReal.ofReal Kρ * ENNReal.ofReal (Fintype.card (Fin (n + 1))
              * (Kb * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.a))) := by gcongr; exact hw
        _ = _ := by
            rw [← ENNReal.ofReal_mul hKρ0]
            congr 1
            simp only [Fintype.card_fin, hX3, hd]
            ring
  -- sum
  have hc1 : Continuous (antidiv fun y => ∑ j, dt (B.cA j) t y * B.Θ Q j t y) :=
    continuous_antidiv (hh.continuous_slice t)
  have hc2 : Continuous fun x => B.ϑ Q t x • B.u₀ t x :=
    ((B.ϑ_smooth Q).smul B.s₀.u_smooth).continuous_slice t
  have hc3 : Continuous fun x => B.ρ₀ t x • B.w Q t x :=
    (B.s₀.ρ_smooth.smul (B.w_smooth Q)).continuous_slice t
  have e : B.Rlin Q t = (antidiv fun y => ∑ j, dt (B.cA j) t y * B.Θ Q j t y)
      + (fun x => B.ϑ Q t x • B.u₀ t x) + (fun x => B.ρ₀ t x • B.w Q t x) := rfl
  have hsum : eLpNorm (B.Rlin Q t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (d * (2 * (Fintype.card (Fin (n + 1))
          * (Kt * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.b)))))
        + ENNReal.ofReal (X2 * Q.μ ^ (-B.b)) + ENNReal.ofReal (X3 * Q.μ ^ (-B.a)) := by
    rw [e]
    refine (eLpNorm_add_le (hc1.add hc2).aestronglyMeasurable hc3.aestronglyMeasurable
      le_rfl).trans (add_le_add ?_ h3)
    exact (eLpNorm_add_le hc1.aestronglyMeasurable hc2.aestronglyMeasurable le_rfl).trans
      (add_le_add h1 h2)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hsum.trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fintype.card_fin]
  have : d * (2 * (((n + 1 : ℕ) : ℝ) * (Kt * Real.sqrt 2 * K ^ (n + 1) * Q.μ ^ (-B.b))))
      = X1 * Q.μ ^ (-B.b) := by rw [hX1, hd]; ring
  rw [this]
  nlinarith [mul_nonneg hX10 hma, mul_nonneg hX20 hma, mul_nonneg hX30 hmb]

/-- **Lemma 5.5**. -/
theorem exists_Rtime₂_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rtime₂ Q t) 1 (vol (Fin (n + 1)))).toReal
      ≤ C * (Q.om / Q.μ ^ B.b) * B.oscErr Q := by
  obtain ⟨K, hK1, hK⟩ := B.exists_profile_bound
  obtain ⟨Ka, hKa0, hKa⟩ := B.exists_bound_pdIter (fun j => B.cA_smooth j) B.N
  set d : ℝ := ((n + 1 : ℕ) : ℝ) with hd
  set C0 := 2 ^ B.N * Ka * K ^ (n + 1) with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨d * (Real.sqrt 2 * (2 * d * C0)), by positivity, fun Q t ht => ?_⟩
  have hμ0 := Q.μ_pos
  have hom := Q.om_pos
  have hlam := Q.lam_pos
  have hΛ : 1 ≤ (Q.lam : ℝ) * Q.μ := by nlinarith [Q.one_le_lam, Q.one_le_μ]
  have hΛ0 : 0 < (Q.lam : ℝ) * Q.μ := by linarith
  have hS : 0 ≤ B.oscErr Q := by
    unfold oscErr
    have : (0 : ℝ) ≤ Q.ν := Nat.cast_nonneg _
    positivity
  have hK0 : 0 ≤ K := by linarith
  set c := -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a with hc
  have hca : |c| = (Q.lam : ℝ) * Q.om * Q.μ * Q.μ ^ B.a := by
    rw [hc, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  set A := 2 ^ B.N * (|c| * Ka) * (Q.μ ^ (-((n + 1 : ℕ) : ℝ)) * K ^ (n + 1)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAΛ : A / ((Q.lam : ℝ) * Q.μ) = C0 * (Q.om / Q.μ ^ B.b) := by
    have ea := B.μa_mul_μd Q
    rw [hA, hca, hC0]
    have hb0 : 0 < Q.μ ^ B.b := Real.rpow_pos_of_pos hμ0 _
    calc 2 ^ B.N * ((Q.lam : ℝ) * Q.om * Q.μ * Q.μ ^ B.a * Ka)
          * (Q.μ ^ (-((n + 1 : ℕ) : ℝ)) * K ^ (n + 1)) / ((Q.lam : ℝ) * Q.μ)
        = 2 ^ B.N * Ka * K ^ (n + 1) * Q.om * (Q.μ ^ B.a * Q.μ ^ (-((n + 1 : ℕ) : ℝ))) := by
          field_simp
      _ = _ := by rw [ea, Real.rpow_neg hμ0.le]; field_simp
  have hj : ∀ j, eLpNorm (dirAntidiv (B.σ j) Q.ν 0 B.N
      (fun y => -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y))
      1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (2 * d * C0 * (Q.om / Q.μ ^ B.b) * B.oscErr Q) := by
    intro j
    have hF := ((B.cA_smooth j).const_smul (-((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a)).mul
      (B.PhiD_smooth Q j)
    have hcs := (B.cA_smooth j).contDiff_slice t
    have hb : ∀ k ≤ B.N, eLpNorm (pdIter (B.σ j) k
        (fun y => -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y))
        1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (A * ((Q.lam : ℝ) * Q.μ) ^ k) := by
      intro k hk
      have h := eLpNorm_pdIter_mul_gbump_le (B.φsD_bump j) Q.two_le_μ Q.lam_ne hΛ
        (mshift (Q.lam * Q.om) t j) (B.σ j) (N := B.N) hK0 (B.abs_φsD_le hK j)
        (B.deriv_φsD_le hK j) (b := fun y => c * B.cA j t y) (contDiff_const.mul hcs)
        ((IsPeriodic.const _).mul ((B.cA_smooth j).periodic t))
        (mul_nonneg (abs_nonneg c) hKa0)
        (fun i hi x => by
          rw [pdIter_const_mul hcs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hKa j t ht i hi x) (abs_nonneg _)) hk
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2k : (2 : ℝ) ^ k ≤ 2 ^ B.N := pow_le_pow_right₀ (by norm_num) hk
      rw [hA]
      have : 0 ≤ |c| * Ka * (Q.μ ^ (-((n + 1 : ℕ) : ℝ)) * K ^ (n + 1))
          * ((Q.lam : ℝ) * Q.μ) ^ k := by positivity
      nlinarith
    have h := eLpNorm_dirAntidiv_le_ofReal (σ := B.σ j) (θ := 0) Q.ν_ne
      (hF.periodic t) (hF.contDiff_slice t) hA0 hΛ0 hb
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [hAΛ]
    unfold oscErr
    ring
  have h := eLpNorm_fun_sum_le_ofReal
    (F := fun j x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
      (fun y => -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) x)
    (fun j => (contDiff_dirAntidiv (σ := B.σ j) (m := Q.ν) (θ := 0) (N := B.N)
      (f := fun y => -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y)
      ((((B.cA_smooth j).const_smul (-((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a)).mul
        (B.PhiD_smooth Q j)).contDiff_slice t)).continuous.const_smul (Real.sqrt 2))
    (X := Real.sqrt 2 * (2 * d * C0 * (Q.om / Q.μ ^ B.b) * B.oscErr Q)) fun j => by
      rw [show (fun x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
          (fun y => -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y) x)
          = Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N
          (fun y => -((Q.lam : ℝ) * Q.om * Q.μ) * Q.μ ^ B.a * B.cA j t y * B.PhiD Q j t y)
          from rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg 2),
        ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
      gcongr
      exact hj j
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  simp only [Fintype.card_fin, hd]
  ring

/-- **Lemma 5.6**. -/
theorem exists_Rq_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rq Q t) 1 (vol (Fin (n + 1)))).toReal ≤ C * Q.μ ^ B.b / Q.om := by
  obtain ⟨K, hK1, hK⟩ := B.exists_profile_bound
  obtain ⟨Kab, hKab0, hKab⟩ := exists_bound_fintype fun j => B.cAB_smooth j
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_fintype fun j => B.cB_smooth j
  obtain ⟨Ku, hKu0, hKu⟩ := B.s₀.u_smooth.exists_bound_nonneg 0 1
  set D := ((n + 1 : ℕ) : ℝ) * (Kb * (K ^ (n + 1) * Real.sqrt 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  set Y := ((n + 1 : ℕ) : ℝ) * (2 * Kab * (2 * K ^ 2) ^ (n + 1)) with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨(Ku + D) * Y, by positivity, fun Q t ht => ?_⟩
  have hom := Q.om_pos
  have hμb : 1 ≤ Q.μ ^ B.b := Real.one_le_rpow Q.one_le_μ B.b_pos.le
  have hq := eLpNorm_fun_sum_le_ofReal
    (F := fun j y => B.cA j t y * B.cB j t y * B.Qcor Q j t y)
    (fun j => (((B.cAB_smooth j).mul (B.Qcor_smooth Q j)).continuous_slice t))
    (fun j => B.eLpNorm_mul_Qcor_le Q hK1 hK j t hKab0 fun y => hKab j t ht y)
  have hw : ∀ x, ‖B.w Q t x‖ ≤ D * Q.μ ^ B.b := by
    intro x
    refine (norm_sum_le _ _).trans ?_
    have hφ := B.abs_φs_le hK
    calc ∑ j, ‖B.cB j t x • B.W Q j t x‖ ≤ ∑ _j : Fin (n + 1),
          Kb * (Q.μ ^ B.b * K ^ (n + 1) * Real.sqrt 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, W, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : ‖(unitVec j : Fin (n + 1) → ℝ)‖ ≤ 1 := norm_unitVec_le j
          have h2 : |B.gW Q j t x| ≤ Q.μ ^ B.b * K ^ (n + 1) * Real.sqrt 2 := by
            rw [gW, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg Q.μ_pos.le _)]
            have := abs_gbump_le hφ (Q.lam : ℝ) (mshift (Q.lam * Q.om) t j) x (μ := Q.μ)
            have hμ0 := Real.rpow_nonneg Q.μ_pos.le B.b
            gcongr
            · exact this
            · exact B.abs_psi_le Q j x
          calc |B.cB j t x| * (|B.gW Q j t x| * ‖(unitVec j : Fin (n + 1) → ℝ)‖)
              ≤ Kb * ((Q.μ ^ B.b * K ^ (n + 1) * Real.sqrt 2) * 1) := by
                gcongr
                · exact hKb j t ht x
            _ = _ := by ring
      _ = D * Q.μ ^ B.b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
          push_cast; ring
  have hM : ∀ x, ‖B.Rq Q t x‖ ≤ (Ku + D) * Q.μ ^ B.b * ‖B.q Q t x‖ := by
    intro x
    rw [Rq, norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖B.u₀ t x + B.w Q t x‖ ≤ Ku + D * Q.μ ^ B.b :=
          (norm_add_le _ _).trans (add_le_add (hKu t ht x) (hw x))
      _ ≤ (Ku + D) * Q.μ ^ B.b := by nlinarith
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall hM) 1
    (μ := vol (Fin (n + 1)))
  have hq' : eLpNorm (B.q Q t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Fintype.card (Fin (n + 1)) * (2 * Kab * (2 * K ^ 2) ^ (n + 1) / Q.om)) :=
    hq
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ?_)
  calc ENNReal.ofReal ((Ku + D) * Q.μ ^ B.b) * eLpNorm (B.q Q t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal ((Ku + D) * Q.μ ^ B.b)
        * ENNReal.ofReal (Fintype.card (Fin (n + 1)) * (2 * Kab * (2 * K ^ 2) ^ (n + 1) / Q.om)) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Fintype.card_fin, hY]
        field_simp

/-- **Lemma 5.7**. -/
theorem exists_Rcorr_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.Rcorr Q t) 1 (vol (Fin (n + 1)))).toReal
      ≤ C * (1 + Q.μ ^ B.b / Q.om) * B.oscErr Q := by
  obtain ⟨Cϑ, hCϑ0, hCϑ⟩ := B.exists_ϑ_bound
  obtain ⟨Cq, hCq0, hCq⟩ := B.exists_q_bound
  obtain ⟨Cw, hCw0, hCw⟩ := B.exists_wc_bound
  obtain ⟨Kρ, hKρ0, hKρ⟩ := B.s₀.ρ_smooth.exists_bound_nonneg 0 1
  obtain ⟨KR, hKR0, hKR⟩ := B.s₀.R_smooth.exists_bound_nonneg 0 1
  have hM0 : 0 ≤ Mconst B.P n / 2 * B.η := by
    have := Mconst_pos B.P n; have := B.η_pos; positivity
  set E1 := Kρ + (Mconst B.P n / 2 * B.η * (1 + KR) + Cϑ) with hE1
  have hE10 : 0 ≤ E1 := by positivity
  refine ⟨(E1 + Cq) * Cw, by positivity, fun Q t ht => ?_⟩
  have hom := Q.om_pos
  have hμb : 0 ≤ Q.μ ^ B.b / Q.om := div_nonneg (Real.rpow_nonneg Q.μ_pos.le _) hom.le
  have hS : 0 ≤ B.oscErr Q := B.oscErr_nonneg Q
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal B.p) (ENNReal.ofReal B.p') :=
    Real.HolderConjugate.ennrealOfReal
      ⟨by rw [inv_one]; simpa [one_div] using B.conj, B.p_pos, B.p'_pos⟩
  have hP1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal B.p) := ENNReal.one_le_ofReal.2 B.one_lt_p.le
  have hρs := B.s₀.ρ_smooth
  have hϑs := B.ϑ_smooth Q
  have hqs := B.q_smooth Q
  have hwcs := B.wc_smooth Q
  have hadd : ∀ {f g : (Fin (n + 1) → ℝ) → ℝ}, IsPeriodic f → Continuous f → IsPeriodic g →
      Continuous g → (eLpNorm (fun x => f x + g x) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal
        ≤ (eLpNorm f (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal + (eLpNorm g (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal := by
    intro f g hf hfc hg hgc
    rw [← ENNReal.toReal_add (hf.eLpNorm_ne_top hfc (ENNReal.ofReal B.p)) (hg.eLpNorm_ne_top hgc (ENNReal.ofReal B.p))]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top hfc (ENNReal.ofReal B.p),
      hg.eLpNorm_ne_top hgc (ENNReal.ofReal B.p)⟩) (eLpNorm_add_le hfc.aestronglyMeasurable
        hgc.aestronglyMeasurable hP1)
  -- the density factor
  have hρ : (eLpNorm (B.ρ₀ t) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal ≤ Kρ :=
    ENNReal.toReal_le_of_le_ofReal hKρ0 (eLpNorm_le_of_forall_le (hKρ t ht))
  have hR : (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ≤ KR :=
    ENNReal.toReal_le_of_le_ofReal hKR0 (eLpNorm_le_of_forall_le (hKR t ht))
  have hRp : (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹ ≤ 1 + KR := by
    set X := (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal
    have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
    have hpinv0 : 0 ≤ B.p⁻¹ := inv_nonneg.2 B.p_pos.le
    have hpinv1 : B.p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ B.one_lt_p.le
    by_cases hX1 : X ≤ 1
    · linarith [Real.rpow_le_one hX0 hX1 hpinv0]
    · push Not at hX1
      have := Real.rpow_le_rpow_of_exponent_le hX1.le hpinv1
      rw [Real.rpow_one] at this
      linarith
  have hlamp : (Q.lam : ℝ) ^ (-B.p⁻¹) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos Q.one_le_lam (neg_nonpos.2 (inv_nonneg.2 B.p_pos.le))
  have hϑb := hCϑ Q t ht
  have hqb := hCq Q t ht
  have hφ : (eLpNorm (fun x => B.ρ₀ t x + B.ϑ Q t x + B.q Q t x) (ENNReal.ofReal B.p)
      (vol (Fin (n + 1)))).toReal ≤ (E1 + Cq) * (1 + Q.μ ^ B.b / Q.om) := by
    have h1 := hadd ((hρs.periodic t).add (hϑs.periodic t))
      ((hρs.continuous_slice t).add (hϑs.continuous_slice t)) (hqs.periodic t)
      (hqs.continuous_slice t)
    have h2 := hadd (hρs.periodic t) (hρs.continuous_slice t) (hϑs.periodic t)
      (hϑs.continuous_slice t)
    have h3 : Mconst B.P n / 2 * B.η
        * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹
        ≤ Mconst B.P n / 2 * B.η * (1 + KR) := mul_le_mul_of_nonneg_left hRp hM0
    have h4 : Cϑ * (Q.lam : ℝ) ^ (-B.p⁻¹) ≤ Cϑ := by nlinarith
    have h5 : Cq * Q.μ ^ B.b / Q.om = Cq * (Q.μ ^ B.b / Q.om) := by ring
    have h6 : (eLpNorm (fun x => B.ρ₀ t x + B.ϑ Q t x + B.q Q t x) (ENNReal.ofReal B.p)
        (vol (Fin (n + 1)))).toReal ≤ E1 + Cq * (Q.μ ^ B.b / Q.om) := by
      calc _ ≤ (eLpNorm (fun x => B.ρ₀ t x + B.ϑ Q t x) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal
            + (eLpNorm (B.q Q t) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal := h1
        _ ≤ _ := by rw [hE1]; linarith
    nlinarith [mul_nonneg hE10 hμb]
  -- Hölder
  have eR : B.Rcorr Q t = (fun x => B.ρ₀ t x + B.ϑ Q t x + B.q Q t x) • B.wc Q t := rfl
  have hH : eLpNorm (B.Rcorr Q t) 1 (vol (Fin (n + 1)))
      ≤ eLpNorm (fun x => B.ρ₀ t x + B.ϑ Q t x + B.q Q t x) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))
        * eLpNorm (B.wc Q t) (ENNReal.ofReal B.p') (vol (Fin (n + 1))) := by
    rw [eR]
    exact eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal B.p) (q := ENNReal.ofReal B.p')
      (r := 1) (hwcs.continuous_slice t).aestronglyMeasurable
      ((((hρs.add hϑs).add hqs)).continuous_slice t).aestronglyMeasurable
  have hfin1 := (((hρs.add hϑs).add hqs).periodic t).eLpNorm_ne_top
    (((hρs.add hϑs).add hqs).continuous_slice t) (ENNReal.ofReal B.p)
  have hfin2 := (hwcs.periodic t).eLpNorm_ne_top (hwcs.continuous_slice t) (ENNReal.ofReal B.p')
  have hT := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hH
  rw [ENNReal.toReal_mul] at hT
  refine hT.trans ?_
  have hw := hCw Q t ht
  calc (eLpNorm (fun x => B.ρ₀ t x + B.ϑ Q t x + B.q Q t x) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal
        * (eLpNorm (B.wc Q t) (ENNReal.ofReal B.p') (vol (Fin (n + 1)))).toReal
      ≤ ((E1 + Cq) * (1 + Q.μ ^ B.b / Q.om)) * (Cw * B.oscErr Q) :=
        mul_le_mul hφ hw ENNReal.toReal_nonneg (by positivity)
    _ = _ := by ring

end ConvexIntegration.ModenaSattig.Base
