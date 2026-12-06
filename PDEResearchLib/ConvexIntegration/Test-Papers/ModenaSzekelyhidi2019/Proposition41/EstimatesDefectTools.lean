import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Setup
import PDEResearchLib.ConvexIntegration.Library.Diffeo.Oscillation

/-!
# Tools for the estimates of the new defect field

Uniform bounds of smooth families, `L¹` bounds of the bilinear antidivergence of vector type,
`L¹` norms of the Mikado blocks, and the bounds of the pieces `R_ψ`, `R_Nash`, `R_corr` of the
new defect field (Lemmas 6.3, 6.6, 6.7 of Modena–Székelyhidi 2019).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

/-! ### Generic tools -/

section tools

variable {d : ℕ}

end tools

/-! ### `L¹` norms of the Mikado blocks -/

section blocks

variable {n : ℕ} (P : Profile) {μ : ℝ}

theorem L1_const (hμ : 0 < μ) :
    (μ⁻¹ * ∫ s, |P.φ s| ^ (1 : ℝ)) ^ ((n : ℝ) / 1) = cΘ P n * μ ^ (-(n : ℝ)) := by
  simp only [Real.rpow_one, div_one]
  rw [Real.mul_rpow (inv_nonneg.2 hμ.le) (integral_nonneg fun _ => abs_nonneg _),
    Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le, Real.rpow_natCast, cΘ]
  ring

theorem eLpNorm_pipe_one (hμ : 2 ≤ μ) (j : Fin (n + 1)) :
    eLpNorm (pipe P μ j) 1 (vol (Fin (n + 1))) = ENNReal.ofReal (cΘ P n * μ ^ (-(n : ℝ))) := by
  have h := eLpNorm_pipe P hμ j (r := 1) le_rfl
  rw [ENNReal.ofReal_one, L1_const P (by linarith)] at h
  exact h

theorem eLpNorm_Wvec_one_le (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) :
    eLpNorm (Wvec (n := n) P μ l) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (cΘ P n * μ ^ (-(n : ℝ)))) := by
  have h := eLpNorm_Wvec_le (n := n) P hμ hl (r := 1) le_rfl
  rw [ENNReal.ofReal_one, L1_const P (by linarith)] at h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact h

theorem integral_abs_Θ (hμ : 2 ≤ μ) (j : Fin (n + 1)) :
    ∫ y, |Θ P μ j y| ∂(vol (Fin (n + 1))) = cΘ P n := by
  have h := eLpNorm_Θ_one P hμ j
  rw [Torus.eLpNorm_one_eq (contDiff_Θ P hμ j).continuous] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => abs_nonneg _)
    (cΘ_nonneg P)).1 h

theorem eLpNorm_θw_sub_one_le' (hμ : 2 ≤ μ) (j : Fin (n + 1)) :
    eLpNorm (fun y => θw P μ j y - 1) 1 (vol (Fin (n + 1))) ≤ 2 := by
  have h := eLpNorm_θw_sub_one_le P hμ (l := 1) one_ne_zero j
  simpa using h

theorem rpow_neg_nonneg {m : ℝ} (hm : 0 < m) : 0 ≤ m ^ (-(n : ℝ)) := Real.rpow_nonneg hm.le _

end blocks

/-! ### Parameters -/

section params

theorem inv_l_le (l : Fin 2 → ℕ) (i : Fin 2) : (l i : ℝ)⁻¹ ≤ (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ := by
  fin_cases i
  · simp only [Fin.zero_eta]; linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (l 1))]
  · simp only [Fin.mk_one]; linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (l 0))]

theorem m_rpow_le {n : ℕ} (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i) (i : Fin 2) :
    m i ^ (-(n : ℝ)) ≤ m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)) := by
  have h0 := Real.rpow_nonneg (hm 0).le (-(n : ℝ))
  have h1 := Real.rpow_nonneg (hm 1).le (-(n : ℝ))
  fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

end params

namespace StepData

variable {n : ℕ} (D : StepData n)

theorem m_pos {m : Fin 2 → ℝ} (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (i : Fin 2) : 0 < m i := by
  linarith [two_le_m hm i]

/-! ### Uniform bounds of the flow maps -/

theorem exists_bound_normDinv_all :
    ∃ C, 0 ≤ C ∧ ∀ k ∈ Finset.range D.N, ∀ t ∈ Icc (0 : ℝ) 1, (D.Φ k t).normDinv ≤ C :=
  exists_bound_finset _ fun k => (D.Φ k).exists_bound_normDinv 0 1

theorem exists_bound_normD_all :
    ∃ C, 0 ≤ C ∧ ∀ k ∈ Finset.range D.N, ∀ t ∈ Icc (0 : ℝ) 1, (D.Φ k t).normD ≤ C :=
  exists_bound_finset _ fun k => (D.Φ k).exists_bound_normD 0 1

theorem zeta_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : k ∈ Finset.range D.N) :
    zeta D.N k t ≤ 1 := zeta_le_one D.N_pos ht hk

/-! ### `R_ψ` (Lemma 6.3) -/

theorem eLpNorm_Rψ_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (D.Rψ t) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal (D.δ / 4) := by
  have hs := sum_zeta_sq D.N_pos ht
  have e : D.Rψ t = -((1 - D.ψ.ψ t ^ 2) • D.s₀.R t) := by
    funext x; simp [Rψ, hs]
  rw [e, eLpNorm_neg, eLpNorm_const_smul]
  have h0 : 0 ≤ 1 - D.ψ.ψ t ^ 2 := by nlinarith [D.ψ.nonneg t, D.ψ.le_one t]
  rw [Real.enorm_eq_ofReal h0]
  have hfin : eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1))) ≠ ⊤ :=
    (D.s₀.R_smooth.periodic t).eLpNorm_ne_top (D.s₀.R_smooth.continuous_slice t) 1
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul h0]
  exact ENNReal.ofReal_le_ofReal (D.ψ.one_sub_sq_mul_le D.δ_pos t)

/-! ### `‖w(t)‖_{L¹}` -/

variable {l : Fin 2 → ℕ} {m : Fin 2 → ℝ}

theorem eLpNorm_wk_le (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ k ∈ Finset.range D.N, ∀ t ∈ Icc (0 : ℝ) 1, (D.Φ k t).normDinv ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : k ∈ Finset.range D.N) :
    eLpNorm (D.wk l m k t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (D.η⁻¹ * (C * (((n + 1 : ℕ) : ℝ)
          * (cΘ D.P n * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))))))) := by
  have hη := D.η_pos
  have hcΘ := cΘ_nonneg D.P (n := n)
  have hψ0 := D.ψ.nonneg t
  have hψ1 := D.ψ.le_one t
  have hζ0 := zeta_nonneg (N := D.N) k t
  have hζ1 := D.zeta_le ht hk
  have hμ := two_le_m hm (par k)
  have hc : ‖D.η⁻¹ * D.ψ.ψ t * zeta D.N k t‖ₑ ≤ ENNReal.ofReal D.η⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (by positivity)]
    calc D.η⁻¹ * D.ψ.ψ t * zeta D.N k t ≤ D.η⁻¹ * 1 * 1 := by gcongr
      _ = D.η⁻¹ := by ring
  have hpb : eLpNorm ((D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k)))) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal C * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (cΘ D.P n * m (par k) ^ (-(n : ℝ)))) := by
    refine ((D.Φ k t).eLpNorm_pullback_le (isPeriodic_Wvec D.P _ _) ENNReal.one_ne_top).trans ?_
    gcongr
    · exact hC k hk t ht
    · exact eLpNorm_Wvec_one_le D.P hμ (hl _)
  have hrp := m_rpow_le (n := n) m (m_pos hm) (par k)
  have hr0 := Real.rpow_nonneg (m_pos hm (par k)).le (-(n : ℝ))
  calc eLpNorm (D.wk l m k t) 1 (vol (Fin (n + 1)))
      = ‖D.η⁻¹ * D.ψ.ψ t * zeta D.N k t‖ₑ
          * eLpNorm ((D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k)))) 1 (vol (Fin (n + 1))) := by
        rw [show D.wk l m k t = (D.η⁻¹ * D.ψ.ψ t * zeta D.N k t)
          • (D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k))) from rfl, eLpNorm_const_smul]
    _ ≤ ENNReal.ofReal D.η⁻¹ * (ENNReal.ofReal C
          * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (cΘ D.P n * m (par k) ^ (-(n : ℝ))))) :=
        mul_le_mul' hc hpb
    _ = ENNReal.ofReal (D.η⁻¹ * (C * (((n + 1 : ℕ) : ℝ) * (cΘ D.P n * m (par k) ^ (-(n : ℝ)))))) := by
        rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

theorem eLpNorm_w_le (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ k ∈ Finset.range D.N, ∀ t ∈ Icc (0 : ℝ) 1, (D.Φ k t).normDinv ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (D.w l m t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (D.N * (D.η⁻¹ * (C * (((n + 1 : ℕ) : ℝ)
          * (cΘ D.P n * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)))))))) := by
  have hmeas : ∀ k ∈ Finset.range D.N,
      AEStronglyMeasurable (D.wk l m k t) (vol (Fin (n + 1))) := fun k _ =>
    ((D.wk_smooth hm k).continuous_slice t).aestronglyMeasurable
  have e : D.w l m t = ∑ k ∈ Finset.range D.N, D.wk l m k t := by
    funext x; simp [w, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le hmeas le_rfl).trans ?_
  refine (Finset.sum_le_sum fun k hk => D.eLpNorm_wk_le hm hl hC0 hC ht hk).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-! ### `R_Nash` (Lemma 6.6) -/

theorem exists_RNash_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (D.RNash l m t) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (K * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)))) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_bound_normDinv_all
  obtain ⟨Kρ, hKρ0, hKρ⟩ := D.s₀.ρ_smooth.exists_bound_nonneg 0 1
  have hη := D.η_pos
  have hcΘ := cΘ_nonneg D.P (n := n)
  refine ⟨Kρ * (D.N * (D.η⁻¹ * (C * (((n + 1 : ℕ) : ℝ) * cΘ D.P n)))), by positivity,
    fun l m hm hl t ht => ?_⟩
  have h1 : eLpNorm (D.RNash l m t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal Kρ * eLpNorm (D.w l m t) 1 (vol (Fin (n + 1))) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 1
    simp only [RNash, norm_smul]
    exact mul_le_mul_of_nonneg_right (hKρ t ht x) (norm_nonneg _)
  calc eLpNorm (D.RNash l m t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal Kρ * eLpNorm (D.w l m t) 1 (vol (Fin (n + 1))) := h1
    _ ≤ ENNReal.ofReal Kρ * ENNReal.ofReal (D.N * (D.η⁻¹ * (C * (((n + 1 : ℕ) : ℝ)
          * (cΘ D.P n * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)))))))) := by
        gcongr; exact D.eLpNorm_w_le hm hl hC0 hC ht
    _ = _ := by
        rw [← ENNReal.ofReal_mul hKρ0]
        congr 1
        ring

/-! ### `R_corr` (Lemma 6.7) -/

theorem abs_ϑc_le_inv (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) {Kc : ℝ}
    (hKc0 : 0 ≤ Kc) (hKc : ∀ k ∈ Finset.range D.N, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      supNorm (fderiv ℝ (D.coef k j t)) ≤ Kc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |D.ϑc l m t| ≤ D.N * (((n + 1 : ℕ) : ℝ) * (2 * Kc * cΘ D.P n)) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) := by
  have hcΘ := cΘ_nonneg D.P (n := n)
  have hint : ∀ k ∈ Finset.range D.N, Integrable (D.ϑk l m k t) (vol (Fin (n + 1))) := fun k _ =>
    integrable_vol_of_continuous ((D.ϑk_smooth hm k).continuous_slice t)
  -- one term
  have hterm : ∀ k ∈ Finset.range D.N, ∀ j : Fin (n + 1),
      |∫ y, D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) ∂(vol (Fin (n + 1)))|
        ≤ 2 * Kc * cΘ D.P n * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) := by
    intro k hk j
    have hμ := two_le_m hm (par k)
    have hcs := D.coef_smooth k j
    have hL : ∀ x y, |D.coef k j t x - D.coef k j t y| ≤ Kc * ‖x - y‖ := fun x y =>
      (Torus.IsPeriodic.abs_sub_le_supNorm_fderiv_mul (hcs.periodic t) ((hcs.contDiff_slice t).of_le
        (by exact_mod_cast le_top)) x y).trans
        (mul_le_mul_of_nonneg_right (hKc k hk j t ht) (norm_nonneg _))
    have h := abs_integral_mul_nsmul_le_of_integral_eq_zero (hcs.continuous_slice t) hKc0 hL
      (isPeriodic_Θ D.P j) (contDiff_Θ D.P hμ j).continuous (integral_Θ D.P (by have := D.hn; omega)
        hμ j) (hl (par k))
    rw [integral_abs_Θ D.P hμ j] at h
    refine h.trans ?_
    have hinv := inv_l_le l (par k)
    calc 2 * Kc / (l (par k) : ℝ) * cΘ D.P n = 2 * Kc * cΘ D.P n * (l (par k) : ℝ)⁻¹ := by ring
      _ ≤ _ := by gcongr
  have hk : ∀ k ∈ Finset.range D.N, |∫ x, D.ϑk l m k t x ∂(vol (Fin (n + 1)))|
      ≤ ((n + 1 : ℕ) : ℝ) * (2 * Kc * cΘ D.P n) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) := by
    intro k hk
    have e : ∫ x, D.ϑk l m k t x ∂(vol (Fin (n + 1))) = ∫ y, D.θt l m k t y ∂(vol (Fin (n + 1))) :=
      (D.Φ k t).integral_comp ((D.θt_smooth hm k).periodic t)
    rw [e]
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), Integrable
        (fun y => D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y)) (vol (Fin (n + 1))) :=
      fun j _ => integrable_vol_of_continuous
        (((D.coef_smooth k j).mul (D.Θnsmul_smooth hm k j)).continuous_slice t)
    rw [show (fun y => D.θt l m k t y) = fun y => ∑ j, D.coef k j t y
      * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) from rfl, integral_finset_sum _ hi]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∫ y, D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) ∂(vol (Fin (n + 1)))|
        ≤ ∑ _j : Fin (n + 1), 2 * Kc * cΘ D.P n * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) :=
          Finset.sum_le_sum fun j _ => hterm k hk j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have e : D.ϑc l m t = -∑ k ∈ Finset.range D.N, ∫ x, D.ϑk l m k t x ∂(vol (Fin (n + 1))) := by
    rw [ϑc, ← integral_finset_sum _ hint]
    rfl
  rw [e, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range D.N, |∫ x, D.ϑk l m k t x ∂(vol (Fin (n + 1)))|
      ≤ ∑ _k ∈ Finset.range D.N,
          ((n + 1 : ℕ) : ℝ) * (2 * Kc * cΘ D.P n) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) :=
        Finset.sum_le_sum hk
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem exists_bound_supNorm_fderiv_coef : ∃ Kc, 0 ≤ Kc ∧ ∀ k ∈ Finset.range D.N, ∀ j,
    ∀ t ∈ Icc (0 : ℝ) 1, supNorm (fderiv ℝ (D.coef k j t)) ≤ Kc := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_finset (Finset.range D.N ×ˢ (Finset.univ : Finset (Fin (n + 1))))
    (S := Icc (0 : ℝ) 1) (f := fun a t => supNorm (fderiv ℝ (D.coef a.1 a.2 t)))
    fun a => exists_bound_supNorm_fderiv (D.coef_smooth a.1 a.2) 0 1
  exact ⟨K, hK0, fun k hk j t ht => hK (k, j) (Finset.mem_product.2 ⟨hk, Finset.mem_univ j⟩) t ht⟩

theorem exists_Rcorr_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (D.Rcorr l m t) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) := by
  obtain ⟨Kc, hKc0, hKc⟩ := D.exists_bound_supNorm_fderiv_coef
  have hη := D.η_pos
  have hcΘ := cΘ_nonneg D.P (n := n)
  have hP := pipeMax_nonneg D.P (n + 1)
  refine ⟨D.N * (((n + 1 : ℕ) : ℝ) * (2 * Kc * cΘ D.P n)) * (4 * pipeMax D.P (n + 1) / D.η),
    by positivity, fun l m hm hl t ht => ?_⟩
  have hϑc := D.abs_ϑc_le_inv hm hl hKc0 hKc ht
  have hinv : 0 ≤ (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ := by positivity
  refine (eLpNorm_le_of_forall_le fun x => ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq rfl))
  · rw [Rcorr, norm_smul, Real.norm_eq_abs]
    calc |D.ϑc l m t| * ‖D.w l m t x‖
        ≤ (D.N * (((n + 1 : ℕ) : ℝ) * (2 * Kc * cΘ D.P n)) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹))
          * (4 * pipeMax D.P (n + 1) / D.η) :=
          mul_le_mul hϑc (D.norm_w_le l m ht x) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end StepData

end ConvexIntegration.NonRenormalized
