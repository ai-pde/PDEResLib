import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesPertTools

/-!
# Lemma 4.10: derivative bounds for `fⱼ = ∂ⱼ(bⱼ μ^b Φⱼ)`

`exists_bound_fW_ep`: uniformly in the parameters and `t ∈ [0, 1]`, for `k ≤ N` and `r ≥ 1`,
`‖∂_σ^k fⱼ‖_{L^r} ≤ C μ^{b − d/r} (λμ)^{k+1}` and `‖∂_σ^k ∂ᵢ fⱼ‖_{L^r} ≤ C μ^{b − d/r} (λμ)^{k+2}`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig.Base

variable {n : ℕ} (B : Base n) (Q : Params n)

/-- A bound for the derivatives of `φ` up to order `N + 2`. -/
noncomputable def Kd_ep : ℝ :=
  (exists_bound_iterate_deriv_ep (Profile.isBumpProfile B.P) (B.N + 2)).choose

theorem one_le_Kd_ep : 1 ≤ B.Kd_ep :=
  (exists_bound_iterate_deriv_ep (Profile.isBumpProfile B.P) (B.N + 2)).choose_spec.1

theorem Kd_nonneg_ep : 0 ≤ B.Kd_ep := zero_le_one.trans B.one_le_Kd_ep

theorem abs_deriv_le_Kd_ep : ∀ k ≤ B.N + 2, ∀ s, |deriv^[k] B.P.φ s| ≤ B.Kd_ep :=
  (exists_bound_iterate_deriv_ep (Profile.isBumpProfile B.P) (B.N + 2)).choose_spec.2

theorem _root_.ConvexIntegration.ModenaSattig.Params.one_le_lamμ_ep : (1 : ℝ) ≤ Q.lam * Q.μ := by
  nlinarith [Q.one_le_lam, Q.one_le_μ]

theorem Phi_eq_dbump_ep (j : Fin (n + 1)) (t : ℝ) :
    B.Phi Q j t = dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) := rfl

theorem PhiD_eq_dbump_ep (j : Fin (n + 1)) (t : ℝ) :
    B.PhiD Q j t
      = dbump_ep B.P.φ (Function.update 0 j 1) Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) := by
  have e : Function.update B.φs j (deriv B.P.φ)
      = fun i => deriv^[Function.update (0 : Fin (n + 1) → ℕ) j 1 i] B.P.φ := by
    funext i
    by_cases h : i = j
    · subst h; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl
  funext x
  unfold PhiD dbump_ep
  rw [e]

/-- The `L^r` bound of one term `b · a · dbump_ep m` for `k ≤ N`, `m ≤ 2`. -/
theorem eLpNorm_pdIter_term_le_base_ep {b : (Fin (n + 1) → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbp : IsPeriodic b) (j σ : Fin (n + 1)) (t : ℝ) {k : ℕ} (hk : k ≤ B.N) {Bc : ℝ}
    (hBc : 0 ≤ Bc) (hbB : ∀ i ≤ B.N, ∀ x, |pdIter σ i b x| ≤ Bc) {m : Fin (n + 1) → ℕ}
    (hm : ∀ i, m i ≤ 2) {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (pdIter σ k fun x =>
        b x * (a * dbump_ep B.P.φ m Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x))
        (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (2 ^ B.N * Bc * B.Kd_ep ^ (n + 1) * (a * Q.μ ^ (-(B.dR / r)))
          * ((Q.lam : ℝ) * Q.μ) ^ k) := by
  have h := eLpNorm_pdIter_term_le_ep (Profile.isBumpProfile B.P) Q.two_le_μ Q.lam_ne
    Q.one_le_lamμ_ep (mshift ((Q.lam : ℝ) * Q.om) t j) hb hbp σ k hBc
    (fun i hi x => hbB i (hi.trans hk) x) B.Kd_nonneg_ep B.abs_deriv_le_Kd_ep
    (m := m) (fun i => by have := hm i; omega) a hr
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg ha]
  have hμ := Q.μ_pos
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ B.N := pow_le_pow_right₀ (by norm_num) hk
  have hX : 0 ≤ Bc * (a * Q.μ ^ (-(((n + 1 : ℕ) : ℝ) / r)) * B.Kd_ep ^ (n + 1))
      * ((Q.lam : ℝ) * Q.μ) ^ k := by
    have := B.Kd_nonneg_ep; have := Q.lam_pos; positivity
  calc 2 ^ k * Bc * (a * Q.μ ^ (-(((n + 1 : ℕ) : ℝ) / r)) * B.Kd_ep ^ (n + 1))
        * ((Q.lam : ℝ) * Q.μ) ^ k
      = 2 ^ k * (Bc * (a * Q.μ ^ (-(((n + 1 : ℕ) : ℝ) / r)) * B.Kd_ep ^ (n + 1))
        * ((Q.lam : ℝ) * Q.μ) ^ k) := by ring
    _ ≤ 2 ^ B.N * (Bc * (a * Q.μ ^ (-(((n + 1 : ℕ) : ℝ) / r)) * B.Kd_ep ^ (n + 1))
        * ((Q.lam : ℝ) * Q.μ) ^ k) := mul_le_mul_of_nonneg_right h2 hX
    _ = _ := by unfold dR; ring

theorem fW_eq_ep (j : Fin (n + 1)) (t : ℝ) :
    B.fW Q j t = fun x =>
      pd j (B.cB j t) x * (Q.μ ^ B.b *
          dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x)
        + B.cB j t x * ((Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ)) *
          dbump_ep B.P.φ (Function.update 0 j ((0 : Fin (n + 1) → ℕ) j + 1)) Q.μ Q.lam
            (mshift ((Q.lam : ℝ) * Q.om) t j) x) := by
  unfold fW
  rw [Phi_eq_dbump_ep]
  exact pd_term_dbump_ep (Profile.isBumpProfile B.P) Q.two_le_μ _ _
    (((B.cB_smooth j).contDiff_slice t).differentiable (by simp)) _ _ j

theorem pd_fW_eq_ep (j i : Fin (n + 1)) (t : ℝ) :
    pd i (B.fW Q j t) = fun x =>
      (pd i (pd j (B.cB j t)) x * (Q.μ ^ B.b *
          dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x)
        + pd j (B.cB j t) x * ((Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ)) *
          dbump_ep B.P.φ (Function.update 0 i ((0 : Fin (n + 1) → ℕ) i + 1)) Q.μ Q.lam
            (mshift ((Q.lam : ℝ) * Q.om) t j) x))
      + (pd i (B.cB j t) x * ((Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ)) *
          dbump_ep B.P.φ (Function.update 0 j ((0 : Fin (n + 1) → ℕ) j + 1)) Q.μ Q.lam
            (mshift ((Q.lam : ℝ) * Q.om) t j) x)
        + B.cB j t x * ((Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ) * ((Q.lam : ℝ) * Q.μ)) *
          dbump_ep B.P.φ (Function.update (Function.update 0 j ((0 : Fin (n + 1) → ℕ) j + 1)) i
            (Function.update (0 : Fin (n + 1) → ℕ) j ((0 : Fin (n + 1) → ℕ) j + 1) i + 1)) Q.μ Q.lam
            (mshift ((Q.lam : ℝ) * Q.om) t j) x)) := by
  have hP := Profile.isBumpProfile B.P
  have hc := (B.cB_smooth j).contDiff_slice t
  have hc1 := contDiff_pd_smooth hc j
  have hD := fun m : Fin (n + 1) → ℕ =>
    contDiff_dbump_ep (d := n + 1) hP Q.two_le_μ m Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j)
  rw [fW_eq_ep]
  have e : (fun x =>
      pd j (B.cB j t) x * (Q.μ ^ B.b *
          dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x)
        + B.cB j t x * ((Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ)) *
          dbump_ep B.P.φ (Function.update 0 j ((0 : Fin (n + 1) → ℕ) j + 1)) Q.μ Q.lam
            (mshift ((Q.lam : ℝ) * Q.om) t j) x))
      = (fun x => pd j (B.cB j t) x * (Q.μ ^ B.b *
          dbump_ep B.P.φ 0 Q.μ Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j) x))
        + (fun x => B.cB j t x * ((Q.μ ^ B.b * ((Q.lam : ℝ) * Q.μ)) *
          dbump_ep B.P.φ (Function.update 0 j ((0 : Fin (n + 1) → ℕ) j + 1)) Q.μ Q.lam
            (mshift ((Q.lam : ℝ) * Q.om) t j) x)) := rfl
  rw [e, pd_add ((hc1.mul (contDiff_const.mul (hD _))).differentiable (by simp))
    ((hc.mul (contDiff_const.mul (hD _))).differentiable (by simp)),
    pd_term_dbump_ep hP Q.two_le_μ _ _ (hc1.differentiable (by simp)),
    pd_term_dbump_ep hP Q.two_le_μ _ _ (hc.differentiable (by simp))]
  rfl

theorem update_zero_le_two_ep (j i : Fin (n + 1)) :
    ∀ l, Function.update (Function.update (0 : Fin (n + 1) → ℕ) j ((0 : Fin (n + 1) → ℕ) j + 1))
      i (Function.update (0 : Fin (n + 1) → ℕ) j ((0 : Fin (n + 1) → ℕ) j + 1) i + 1) l ≤ 2 := by
  intro l
  have h1 : ∀ l', Function.update (0 : Fin (n + 1) → ℕ) j ((0 : Fin (n + 1) → ℕ) j + 1) l' ≤ 1 := by
    intro l'
    by_cases h : l' = j
    · subst h; simp
    · simp [Function.update_of_ne h]
  by_cases h : l = i
  · subst h; simp only [Function.update_self]; have := h1 l; omega
  · rw [Function.update_of_ne h]; have := h1 l; omega

theorem update_zero_le_one_ep (j : Fin (n + 1)) :
    ∀ l, Function.update (0 : Fin (n + 1) → ℕ) j ((0 : Fin (n + 1) → ℕ) j + 1) l ≤ 2 := by
  intro l
  by_cases h : l = j
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- **Lemma 4.10**: `‖∂_σ^k fⱼ‖_{L^r} ≤ C μ^{b−d/r} (λμ)^{k+1}`,
`‖∂_σ^k ∂ᵢ fⱼ‖_{L^r} ≤ C μ^{b−d/r} (λμ)^{k+2}` for `k ≤ N`. -/
theorem exists_bound_fW_ep : ∃ C, 0 ≤ C ∧ ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ j : Fin (n + 1), ∀ r : ℝ, 1 ≤ r → ∀ k ≤ B.N,
      eLpNorm (pdIter (B.σ j) k (B.fW Q j t)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))) * ((Q.lam : ℝ) * Q.μ) ^ (k + 1))
      ∧ ∀ i, eLpNorm (pdIter (B.σ j) k (pd i (B.fW Q j t))) (ENNReal.ofReal r)
          (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))) *
          ((Q.lam : ℝ) * Q.μ) ^ (k + 2)) := by
  obtain ⟨B1, hB10, hB1⟩ := exists_bound_pdIter_ep (fun j => B.cB_smooth j) B.N
  obtain ⟨B2, hB20, hB2⟩ := exists_bound_pdIter_ep (fun j => (B.cB_smooth j).pd j) B.N
  obtain ⟨B3, hB30, hB3⟩ := exists_bound_pdIter_ep
    (fun p : Fin (n + 1) × Fin (n + 1) => (B.cB_smooth p.1).pd p.2) B.N
  obtain ⟨B4, hB40, hB4⟩ := exists_bound_pdIter_ep
    (fun p : Fin (n + 1) × Fin (n + 1) => ((B.cB_smooth p.1).pd p.1).pd p.2) B.N
  set Bc := B1 + B2 + B3 + B4 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨4 * (2 ^ B.N * Bc * B.Kd_ep ^ (n + 1)), by have := B.Kd_nonneg_ep; positivity,
    fun Q t ht j r hr k hk => ?_⟩
  have hP := Profile.isBumpProfile B.P
  have hc := (B.cB_smooth j).contDiff_slice t
  have hcp := (B.cB_smooth j).periodic t
  have hD := fun m : Fin (n + 1) → ℕ =>
    contDiff_dbump_ep (d := n + 1) hP Q.two_le_μ m Q.lam (mshift ((Q.lam : ℝ) * Q.om) t j)
  have hμ := Q.μ_pos
  have hΛ := Q.one_le_lamμ_ep
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  set Λ := (Q.lam : ℝ) * Q.μ with hΛdef
  set X := Q.μ ^ (-(B.dR / r)) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hb0 : 0 ≤ Q.μ ^ B.b := by positivity
  set Z := 2 ^ B.N * Bc * B.Kd_ep ^ (n + 1) with hZ
  have hZ0 : 0 ≤ Z := by have := B.Kd_nonneg_ep; positivity
  -- the four coefficient bounds
  have hb1 : ∀ i ≤ B.N, ∀ x, |pdIter (B.σ j) i (B.cB j t) x| ≤ Bc := fun i hi x =>
    (hB1 j t ht _ i hi x).trans (by linarith)
  have hb2 : ∀ i ≤ B.N, ∀ x, |pdIter (B.σ j) i (pd j (B.cB j t)) x| ≤ Bc := fun i hi x =>
    (hB2 j t ht _ i hi x).trans (by linarith)
  have hb3 : ∀ l, ∀ i ≤ B.N, ∀ x, |pdIter (B.σ j) i (pd l (B.cB j t)) x| ≤ Bc := fun l i hi x =>
    (hB3 (j, l) t ht _ i hi x).trans (by linarith)
  have hb4 : ∀ l, ∀ i ≤ B.N, ∀ x, |pdIter (B.σ j) i (pd l (pd j (B.cB j t))) x| ≤ Bc :=
    fun l i hi x => (hB4 (j, l) t ht _ i hi x).trans (by linarith)
  have hT := fun {b : (Fin (n + 1) → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) (hbp : IsPeriodic b)
      (hbB : ∀ i ≤ B.N, ∀ x, |pdIter (B.σ j) i b x| ≤ Bc) {m : Fin (n + 1) → ℕ}
      (hm : ∀ i, m i ≤ 2) {a : ℝ} (ha : 0 ≤ a) =>
    B.eLpNorm_pdIter_term_le_base_ep Q hb hbp j (B.σ j) t hk hBc0 hbB hm ha hr
  constructor
  · rw [fW_eq_ep]
    refine (eLpNorm_pdIter_add_le_ep ((contDiff_pd_smooth hc j).mul (contDiff_const.mul (hD _)))
      (hc.mul (contDiff_const.mul (hD _))) k hr1 (by positivity) (by positivity)
      (hT (contDiff_pd_smooth hc j) (hcp.pd j) hb2 (fun _ => by simp) hb0)
      (hT hc hcp hb1 (update_zero_le_one_ep j) (by positivity))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e1 : Z * (Q.μ ^ B.b * X) * Λ ^ k + Z * (Q.μ ^ B.b * Λ * X) * Λ ^ k
        = (Z * Q.μ ^ B.b * X * Λ ^ k) * (1 + Λ) := by ring
    have e2 : 4 * Z * (Q.μ ^ B.b * X) * Λ ^ (k + 1) = (Z * Q.μ ^ B.b * X * Λ ^ k) * (4 * Λ) := by
      ring
    rw [e1, e2]
    have : 0 ≤ Z * Q.μ ^ B.b * X * Λ ^ k := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  · intro i
    rw [pd_fW_eq_ep]
    have hc1 := contDiff_pd_smooth hc j
    refine (eLpNorm_pdIter_add_le_ep
      (((contDiff_pd_smooth hc1 i).mul (contDiff_const.mul (hD _))).add
        (hc1.mul (contDiff_const.mul (hD _))))
      (((contDiff_pd_smooth hc i).mul (contDiff_const.mul (hD _))).add
        (hc.mul (contDiff_const.mul (hD _)))) k hr1 (by positivity) (by positivity)
      (eLpNorm_pdIter_add_le_ep ((contDiff_pd_smooth hc1 i).mul (contDiff_const.mul (hD _)))
        (hc1.mul (contDiff_const.mul (hD _))) k hr1 (by positivity) (by positivity)
        (hT (contDiff_pd_smooth hc1 i) ((hcp.pd j).pd i) (hb4 i) (fun _ => by simp) hb0)
        (hT hc1 (hcp.pd j) hb2 (update_zero_le_one_ep i) (by positivity)))
      (eLpNorm_pdIter_add_le_ep ((contDiff_pd_smooth hc i).mul (contDiff_const.mul (hD _)))
        (hc.mul (contDiff_const.mul (hD _))) k hr1 (by positivity) (by positivity)
        (hT (contDiff_pd_smooth hc i) (hcp.pd i) (hb3 i) (update_zero_le_one_ep j)
          (by positivity))
        (hT hc hcp hb1 (update_zero_le_two_ep j i) (by positivity)))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e1 : Z * (Q.μ ^ B.b * X) * Λ ^ k + Z * (Q.μ ^ B.b * Λ * X) * Λ ^ k
        + (Z * (Q.μ ^ B.b * Λ * X) * Λ ^ k + Z * (Q.μ ^ B.b * Λ * Λ * X) * Λ ^ k)
        = (Z * Q.μ ^ B.b * X * Λ ^ k) * (1 + Λ + Λ + Λ * Λ) := by ring
    have e2 : 4 * Z * (Q.μ ^ B.b * X) * Λ ^ (k + 2)
        = (Z * Q.μ ^ B.b * X * Λ ^ k) * (4 * (Λ * Λ)) := by ring
    rw [e1, e2]
    have : 0 ≤ Z * Q.μ ^ B.b * X * Λ ^ k := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) this

end ConvexIntegration.ModenaSattig.Base
