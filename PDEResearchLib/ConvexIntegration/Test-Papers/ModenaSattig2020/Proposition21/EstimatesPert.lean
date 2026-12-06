import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesPertMikado

/-!
# Estimates on the perturbations (Section 4.3)

All constants `C` depend only on the base data `B : Base n` and are uniform in the parameters
`Q : Params n` and in `t ∈ [0, 1]`. With `M = Mconst P n = 2 d √2 K_φ^d`:

* `exists_ϑ_bound` (**Lemma 4.5**): `‖ϑ(t)‖_{L^p} ≤ (M/2) η ‖R₀(t)‖_{L¹}^{1/p} + C λ^{−1/p}`
  (improved Hölder `eLpNorm_mul_nsmul_le`, since `Θⱼ(t, ·)` is `1/λ`-periodic);
* `exists_q_bound` (**Lemma 4.6**): `‖q(t)‖_{L^p} ≤ C μ^b / ω`;
* `exists_ϑc_bound`, `exists_qc_bound` (**Lemma 4.7**): `|ϑ_c(t)| ≤ C μ^{−b}`, `|q_c(t)| ≤ C/ω`;
* `exists_w_bound` (**Lemma 4.8**): `‖w(t)‖_{L^{p'}} ≤ (M/2) η⁻¹ ‖R₀(t)‖_{L¹}^{1/p'} + C λ^{−1/p'}`;
* `exists_w_w1p_bound` (**Lemma 4.9**): `‖w(t)‖_{W^{1,p̃}} ≤ C (λμ + ν) / μ^{1+ϵ}`;
* `exists_wc_bound` (**Lemma 4.11**): `‖w_c(t)‖_{L^{p'}} ≤ C · oscErr`;
* `exists_wc_w1p_bound` (**Lemma 4.12**): `‖w_c(t)‖_{W^{1,p̃}} ≤ C (λμ + ν) / μ^{1+ϵ} · oscErr`;

where `oscErr = Σ_{k=1}^N (λμ/ν)^k + (λμ)^{N+1}/ν^N` (`Base.oscErr`). The bump norms come from
`eLpNorm_gbump_le` and `iterate_pd_gbump`, the bounds on `R_N` from `eLpNorm_dirAntidiv_le`,
`eLpNorm_pd_dirAntidiv_le` and the Leibniz bound `eLpNorm_pdIter_mul_le` (Lemma 4.10).

The helper lemmas are in `EstimatesPertTools.lean` (general bump / Leibniz / `R_N` tools),
`EstimatesPertFW.lean` (Lemma 4.10, `exists_bound_fW_ep`), `EstimatesPertWc.lean` (bounds on `w_c`)
and `EstimatesPertMikado.lean` (Hölder and improved Hölder bounds for `ϑ, q, w`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig.Base

variable {n : ℕ} (B : Base n)

/-- **Lemma 4.5**. -/
theorem exists_ϑ_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.ϑ Q t) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal
      ≤ Mconst B.P n / 2 * B.η * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p⁻¹
        + C * (Q.lam : ℝ) ^ (-B.p⁻¹) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_coef_ep (fun j => B.cA_smooth j)
  have hp := B.p_pos
  set E := (2 * (B.p * K ^ (B.p - 1) * K)) ^ (1 / B.p) with hE
  have hE0 : 0 ≤ E := by positivity
  have hKφ : 0 ≤ Real.sqrt 2 * Kφ B.P ^ (n + 1) := by
    have := one_le_Kφ B.P; positivity
  refine ⟨((n + 1 : ℕ) : ℝ) * (E * (Real.sqrt 2 * Kφ B.P ^ (n + 1))), by positivity,
    fun Q t ht => ?_⟩
  have hlam := Q.lam_pos
  set R := (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal with hR
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hη := B.η_pos
  have hr1 : 1 ≤ ENNReal.ofReal B.p := ENNReal.one_le_ofReal.2 B.one_lt_p.le
  have hbound : eLpNorm (B.ϑ Q t) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((B.η * R ^ B.p⁻¹ + E * (Q.lam : ℝ) ^ (-B.p⁻¹))
        * (Real.sqrt 2 * Kφ B.P ^ (n + 1)))) := by
    show eLpNorm (fun x => ∑ j, B.cA j t x * (Q.μ ^ B.a * B.Phi Q j t x * B.psi Q j x)) _ _ ≤ _
    refine (Torus.eLpNorm_fun_sum_le _ (fun j _ =>
      ((B.cA_smooth j).continuous_slice t).mul ((B.Θ_smooth Q j).continuous_slice t)) hr1).trans ?_
    rw [← Torus.sum_const_ofReal]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (B.eLpNorm_coef_mikado_le_ep Q j t ((B.cA_smooth j).periodic t)
      (((B.cA_smooth j).contDiff_slice t).of_le (by exact_mod_cast le_top)) B.one_lt_p.le rfl hK0
      (fun x => (hK j t ht x).1) (fun x => (hK j t ht x).2.2)).trans ?_
    calc _ ≤ (ENNReal.ofReal (B.η * R ^ B.p⁻¹) + ENNReal.ofReal (E * (Q.lam : ℝ) ^ (-B.p⁻¹)))
          * ENNReal.ofReal (Real.sqrt 2 * Kφ B.P ^ (n + 1)) := by
          gcongr
          exact B.eLpNorm_cA_le_ep j t
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hM := Mconst_pos B.P n
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound.trans (le_of_eq ?_))
  congr 1
  unfold Mconst
  ring

/-- **Lemma 4.6**. -/
theorem exists_q_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.q Q t) (ENNReal.ofReal B.p) (vol (Fin (n + 1)))).toReal
      ≤ C * Q.μ ^ B.b / Q.om := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_coef_ep (fun j => B.cAB_smooth j)
  have hKd := B.Kd_nonneg_ep
  refine ⟨((n + 1 : ℕ) : ℝ) * (K * 2 * B.Kd_ep ^ (n + 1)) * B.Kd_ep ^ (n + 1), by positivity,
    fun Q t ht => ?_⟩
  have hμ := Q.μ_pos
  have hom := Q.om_pos
  have h := B.eLpNorm_q_le_ep hK0 (fun j t ht x => (hK j t ht x).1) Q ht B.one_lt_p.le
  have h1 : Q.μ ^ B.a * Q.μ ^ (-(B.dR / B.p)) = 1 := by
    rw [← Real.rpow_add hμ]; unfold a; rw [add_neg_cancel, Real.rpow_zero]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  linear_combination (((n + 1 : ℕ) : ℝ) * (K * 2 * B.Kd_ep ^ (n + 1)) * Q.om⁻¹ * Q.μ ^ B.b
    * B.Kd_ep ^ (n + 1)) * h1

/-- **Lemma 4.7**, density corrector. -/
theorem exists_ϑc_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    |B.ϑc Q t| ≤ C * Q.μ ^ (-B.b) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_coef_ep (fun j => B.cA_smooth j)
  have hKd := B.Kd_nonneg_ep
  refine ⟨((n + 1 : ℕ) : ℝ) * (K * Real.sqrt 2) * B.Kd_ep ^ (n + 1), by positivity,
    fun Q t ht => ?_⟩
  have hμ := Q.μ_pos
  have h := B.eLpNorm_ϑ_le_ep hK0 (fun j t ht x => (hK j t ht x).1) Q ht le_rfl
  rw [ENNReal.ofReal_one] at h
  have h1 : Q.μ ^ B.a * Q.μ ^ (-(B.dR / 1)) = Q.μ ^ (-B.b) := by
    rw [← Real.rpow_add hμ, div_one]
    congr 1
    linarith [B.a_add_b]
  unfold ϑc
  rw [abs_neg]
  refine (abs_integral_le_eLpNorm_one_ep ((B.ϑ_smooth Q).continuous_slice t)).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  rw [h1]
  ring

/-- **Lemma 4.7**, quadratic corrector. -/
theorem exists_qc_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    |B.qc Q t| ≤ C / Q.om := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_coef_ep (fun j => B.cAB_smooth j)
  have hKd := B.Kd_nonneg_ep
  refine ⟨((n + 1 : ℕ) : ℝ) * (K * 2 * B.Kd_ep ^ (n + 1)) * B.Kd_ep ^ (n + 1), by positivity,
    fun Q t ht => ?_⟩
  have hμ := Q.μ_pos
  have hom := Q.om_pos
  have h := B.eLpNorm_q_le_ep hK0 (fun j t ht x => (hK j t ht x).1) Q ht le_rfl
  rw [ENNReal.ofReal_one] at h
  have h1 : Q.μ ^ B.a * Q.μ ^ B.b * Q.μ ^ (-(B.dR / 1)) = 1 := by
    rw [← Real.rpow_add hμ, ← Real.rpow_add hμ, div_one, B.a_add_b, add_neg_cancel,
      Real.rpow_zero]
  unfold qc
  rw [abs_neg]
  refine (abs_integral_le_eLpNorm_one_ep ((B.q_smooth Q).continuous_slice t)).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  linear_combination (((n + 1 : ℕ) : ℝ) * (K * 2 * B.Kd_ep ^ (n + 1)) * Q.om⁻¹
    * B.Kd_ep ^ (n + 1)) * h1

/-- **Lemma 4.8**. -/
theorem exists_w_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.w Q t) (ENNReal.ofReal B.p') (vol (Fin (n + 1)))).toReal
      ≤ Mconst B.P n / 2 * B.η⁻¹ * (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal ^ B.p'⁻¹
        + C * (Q.lam : ℝ) ^ (-B.p'⁻¹) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_coef_ep (fun j => B.cB_smooth j)
  have hp := B.p'_pos
  set E := (2 * (B.p' * K ^ (B.p' - 1) * K)) ^ (1 / B.p') with hE
  have hE0 : 0 ≤ E := by positivity
  have hKφ : 0 ≤ Real.sqrt 2 * Kφ B.P ^ (n + 1) := by
    have := one_le_Kφ B.P; positivity
  refine ⟨((n + 1 : ℕ) : ℝ) * (E * (Real.sqrt 2 * Kφ B.P ^ (n + 1))), by positivity,
    fun Q t ht => ?_⟩
  have hlam := Q.lam_pos
  set R := (eLpNorm (B.R₀ t) 1 (vol (Fin (n + 1)))).toReal with hR
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hη : 0 < B.η⁻¹ := inv_pos.2 B.η_pos
  have hr1 : 1 ≤ ENNReal.ofReal B.p' := ENNReal.one_le_ofReal.2 B.one_lt_p'.le
  have e : B.w Q t = fun x => ∑ j,
      (B.cB j t x * (Q.μ ^ B.b * B.Phi Q j t x * B.psi Q j x)) • unitVec j := by
    funext x
    unfold w W gW
    simp only [smul_smul]
  have hbound : eLpNorm (B.w Q t) (ENNReal.ofReal B.p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((B.η⁻¹ * R ^ B.p'⁻¹ + E * (Q.lam : ℝ) ^ (-B.p'⁻¹))
        * (Real.sqrt 2 * Kφ B.P ^ (n + 1)))) := by
    rw [e]
    refine (eLpNorm_fun_sum_le_ep Finset.univ (fun j _ =>
      (((B.cB_smooth j).continuous_slice t).mul ((B.gW_smooth Q j).continuous_slice t)).smul
        continuous_const) hr1).trans ?_
    rw [← Torus.sum_const_ofReal]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (eLpNorm_smul_unitVec_le _ j _).trans ?_
    refine (B.eLpNorm_coef_mikado_le_ep Q j t ((B.cB_smooth j).periodic t)
      (((B.cB_smooth j).contDiff_slice t).of_le (by exact_mod_cast le_top)) B.one_lt_p'.le rfl
      hK0 (fun x => (hK j t ht x).1) (fun x => (hK j t ht x).2.2)).trans ?_
    calc _ ≤ (ENNReal.ofReal (B.η⁻¹ * R ^ B.p'⁻¹) + ENNReal.ofReal (E * (Q.lam : ℝ) ^ (-B.p'⁻¹)))
          * ENNReal.ofReal (Real.sqrt 2 * Kφ B.P ^ (n + 1)) := by
          gcongr
          exact B.eLpNorm_cB_le_ep j t
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hM := Mconst_pos B.P n
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound.trans (le_of_eq ?_))
  congr 1
  unfold Mconst
  ring

/-- **Lemma 4.9**. -/
theorem exists_w_w1p_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    w1pNorm (ENNReal.ofReal B.pt) (B.w Q t)
      ≤ C * ((Q.lam : ℝ) * Q.μ + Q.ν) / Q.μ ^ (1 + B.ϵ) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_coef_ep (fun j => B.cB_smooth j)
  have hKd := B.Kd_nonneg_ep
  have hπ := Real.pi_pos
  have hd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((n + 1 : ℕ) : ℝ) * (K * Real.sqrt 2) * B.Kd_ep ^ (n + 1) *
    (1 + ((n + 1 : ℕ) : ℝ) * (2 + 2 * Real.pi)), by positivity, fun Q t ht => ?_⟩
  have hμ := Q.μ_pos
  have hlam := Q.lam_pos
  have hΛ := Q.one_le_lamμ_ep
  have hν : (0 : ℝ) ≤ Q.ν := Nat.cast_nonneg _
  have hpt : 1 ≤ B.pt := B.one_le_pt
  have h0 := B.eLpNorm_w_le_ep hK0 (fun j t ht x => (hK j t ht x).1) Q ht hpt
  have h1 := B.eLpNorm_pd_w_le_ep hK0 (fun j t ht x => ⟨(hK j t ht x).1, (hK j t ht x).2.1⟩) Q ht hpt
  have hX : Q.μ ^ B.b * Q.μ ^ (-(B.dR / B.pt)) = (Q.μ ^ (1 + B.ϵ))⁻¹ := by
    rw [← Real.rpow_add hμ, ← Real.rpow_neg hμ.le]
    congr 1
    unfold ϵ
    ring
  set X := (Q.μ ^ (1 + B.ϵ))⁻¹ with hXdef
  have hX0 : 0 ≤ X := by positivity
  set Λ := (Q.lam : ℝ) * Q.μ with hΛdef
  set d := ((n + 1 : ℕ) : ℝ) with hddef
  have e0 : Q.μ ^ B.b * Q.μ ^ (-(B.dR / B.pt)) * B.Kd_ep ^ (n + 1) = X * B.Kd_ep ^ (n + 1) := by
    rw [hX]
  have e1 : Q.μ ^ B.b * Λ * Q.μ ^ (-(B.dR / B.pt)) * B.Kd_ep ^ (n + 1)
      = Λ * (X * B.Kd_ep ^ (n + 1)) := by
    rw [← hX]; ring
  rw [e0] at h0
  rw [e0, e1] at h1
  refine (w1pNorm_le_of_le (by positivity) (by positivity) h0 h1).trans ?_
  rw [← hddef, div_eq_mul_inv _ (Q.μ ^ (1 + B.ϵ)), ← hXdef]
  have hY : 0 ≤ d * (K * Real.sqrt 2) * B.Kd_ep ^ (n + 1) * X := by positivity
  have : 1 + d * (1 + 2 * Real.pi * Q.ν + Λ) ≤ (1 + d * (2 + 2 * Real.pi)) * (Λ + Q.ν) := by
    nlinarith [mul_nonneg hd hν, mul_nonneg (mul_nonneg hd hπ.le) hν, mul_nonneg hd hπ.le,
      mul_le_mul_of_nonneg_left hΛ hd, mul_le_mul_of_nonneg_left hΛ (mul_nonneg hd hπ.le)]
  calc _ = d * (K * Real.sqrt 2) * B.Kd_ep ^ (n + 1) * X * (1 + d * (1 + 2 * Real.pi * Q.ν + Λ)) := by
        ring
    _ ≤ d * (K * Real.sqrt 2) * B.Kd_ep ^ (n + 1) * X * ((1 + d * (2 + 2 * Real.pi)) * (Λ + Q.ν)) :=
        mul_le_mul_of_nonneg_left this hY
    _ = _ := by ring

/-- **Lemma 4.11**. -/
theorem exists_wc_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    (eLpNorm (B.wc Q t) (ENNReal.ofReal B.p') (vol (Fin (n + 1)))).toReal ≤ C * B.oscErr Q := by
  obtain ⟨C, hC0, hC⟩ := B.exists_bound_fW_ep
  have hd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((n + 1 : ℕ) : ℝ) * (Real.sqrt 2 * ((1 + 2 * ((n + 1 : ℕ) : ℝ)) * C)), by positivity,
    fun Q t ht => ?_⟩
  have hμ := Q.μ_pos
  have h := B.eLpNorm_wc_le_ep hC0 hC Q ht B.one_lt_p'.le
  have h1 : Q.μ ^ B.b * Q.μ ^ (-(B.dR / B.p')) = 1 := by
    rw [← Real.rpow_add hμ]; unfold b; rw [add_neg_cancel, Real.rpow_zero]
  rw [h1] at h
  have := B.oscErr_nonneg_ep Q
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  ring

/-- **Lemma 4.12**. -/
theorem exists_wc_w1p_bound : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    w1pNorm (ENNReal.ofReal B.pt) (B.wc Q t)
      ≤ C * ((Q.lam : ℝ) * Q.μ + Q.ν) / Q.μ ^ (1 + B.ϵ) * B.oscErr Q := by
  obtain ⟨C, hC0, hC⟩ := B.exists_bound_fW_ep
  have hπ := Real.pi_pos
  have hd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((n + 1 : ℕ) : ℝ) * (Real.sqrt 2 * ((1 + 2 * ((n + 1 : ℕ) : ℝ)) * C)) *
    (1 + ((n + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi)), by positivity, fun Q t ht => ?_⟩
  have hμ := Q.μ_pos
  have hlam := Q.lam_pos
  have hΛ := Q.one_le_lamμ_ep
  have hν : (0 : ℝ) ≤ Q.ν := Nat.cast_nonneg _
  have hpt : 1 ≤ B.pt := B.one_le_pt
  have hosc := B.oscErr_nonneg_ep Q
  have h0 := B.eLpNorm_wc_le_ep hC0 hC Q ht hpt
  have h1 := B.eLpNorm_pd_wc_le_ep hC0 hC Q ht hpt
  have hX : Q.μ ^ B.b * Q.μ ^ (-(B.dR / B.pt)) = (Q.μ ^ (1 + B.ϵ))⁻¹ := by
    rw [← Real.rpow_add hμ, ← Real.rpow_neg hμ.le]
    congr 1
    unfold ϵ
    ring
  rw [hX] at h0 h1
  set X := (Q.μ ^ (1 + B.ϵ))⁻¹ with hXdef
  have hX0 : 0 ≤ X := by positivity
  set Λ := (Q.lam : ℝ) * Q.μ with hΛdef
  set d := ((n + 1 : ℕ) : ℝ) with hddef
  refine (w1pNorm_le_of_le (by positivity) (by positivity) h0 h1).trans ?_
  rw [← hddef, div_eq_mul_inv _ (Q.μ ^ (1 + B.ϵ)), ← hXdef]
  have hY : 0 ≤ d * (Real.sqrt 2 * ((1 + 2 * d) * C)) * X * B.oscErr Q := by positivity
  have : 1 + d * ((1 + 2 * Real.pi) * (Λ + Q.ν)) ≤ (1 + d * (1 + 2 * Real.pi)) * (Λ + Q.ν) := by
    nlinarith
  calc _ = d * (Real.sqrt 2 * ((1 + 2 * d) * C)) * X * B.oscErr Q *
        (1 + d * ((1 + 2 * Real.pi) * (Λ + Q.ν))) := by ring
    _ ≤ d * (Real.sqrt 2 * ((1 + 2 * d) * C)) * X * B.oscErr Q *
        ((1 + d * (1 + 2 * Real.pi)) * (Λ + Q.ν)) := mul_le_mul_of_nonneg_left this hY
    _ = _ := by ring

end ConvexIntegration.ModenaSattig.Base
