import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.EstimatesDefectTools

/-!
# The pieces `R_quadr`, `R_transport` and `R_int` of the new defect field

Lemmas 6.4 and 6.5 (improved antidivergence, `≲ 1/λ`) and Lemma 6.1 (the interaction of the
two time cutoffs, by the improved Hölder inequality with a diffeomorphism) of
Modena–Székelyhidi (2019).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

namespace StepData

variable {n : ℕ} (D : StepData n)

/-! ### Uniform bounds of the slow coefficients -/

theorem exists_bound_c1Norm_Rt : ∃ K, 0 ≤ K ∧ ∀ k ∈ Finset.range D.N, ∀ j : Fin (n + 1),
    ∀ t ∈ Icc (0 : ℝ) 1, c1Norm (pd j fun y => D.Rt k t y j) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_finset (Finset.range D.N ×ˢ (Finset.univ : Finset (Fin (n + 1))))
    (S := Icc (0 : ℝ) 1) (f := fun a t => c1Norm (pd a.2 fun y => D.Rt a.1 t y a.2))
    fun a => exists_bound_c1Norm (((D.Rt_smooth a.1).apply a.2).pd a.2) 0 1
  exact ⟨K, hK0, fun k hk j t ht => hK (k, j) (Finset.mem_product.2 ⟨hk, Finset.mem_univ j⟩) t ht⟩

theorem exists_bound_c1Norm_F : ∃ K, 0 ≤ K ∧ ∀ k ∈ Finset.range D.N, ∀ j : Fin (n + 1),
    ∀ t ∈ Icc (0 : ℝ) 1, c1Norm (D.F k j t) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_finset (Finset.range D.N ×ˢ (Finset.univ : Finset (Fin (n + 1))))
    (S := Icc (0 : ℝ) 1) (f := fun a t => c1Norm (D.F a.1 a.2 t))
    fun a => exists_bound_c1Norm (D.F_smooth a.1 a.2) 0 1
  exact ⟨K, hK0, fun k hk j t ht => hK (k, j) (Finset.mem_product.2 ⟨hk, Finset.mem_univ j⟩) t ht⟩

theorem exists_bound_coef : ∃ K, 0 ≤ K ∧ ∀ k ∈ Finset.range D.N, ∀ j : Fin (n + 1),
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, |D.coef k j t y| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_finset (Finset.range D.N ×ˢ (Finset.univ : Finset (Fin (n + 1))))
    (S := Icc (0 : ℝ) 1) (f := fun a t => supNorm (D.coef a.1 a.2 t))
    fun a => (D.coef_smooth a.1 a.2).exists_bound_supNorm 0 1
  refine ⟨K, hK0, fun k hk j t ht y => ?_⟩
  have h := hK (k, j) (Finset.mem_product.2 ⟨hk, Finset.mem_univ j⟩) t ht
  rw [← Real.norm_eq_abs]
  exact (((D.coef_smooth k j).periodic t).norm_le_supNorm ((D.coef_smooth k j).continuous_slice t)
    y).trans h

variable {l : Fin 2 → ℕ} {m : Fin 2 → ℝ}

/-! ### `R_quadr` (Lemma 6.4) -/

theorem eLpNorm_Rq_le (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) {Kq : ℝ}
    (hKq0 : 0 ≤ Kq) (hKq : ∀ k ∈ Finset.range D.N, ∀ j : Fin (n + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      c1Norm (pd j fun y => D.Rt k t y j) ≤ Kq) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : ℕ}
    (hk : k ∈ Finset.range D.N) :
    eLpNorm (D.Rq l m k t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (4 * Kq)
          * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) * 2)) := by
  have hμ := two_le_m hm (par k)
  have hj : ∀ j : Fin (n + 1), eLpNorm (fun y => bilinearAntidiv (pd j fun y => D.Rt k t y j)
      (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) y) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Kq) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) * 2) := by
    intro j
    have hfs := ((D.Rt_smooth k).apply j).pd j
    have hb := eLpNorm_bilinearAntidiv_vec_le (hfs.periodic t)
      ((hfs.contDiff_slice t).of_le (by exact_mod_cast le_top))
      (g := fun y => θw D.P (m (par k)) j y - 1) ((isPeriodic_θw D.P _ j).sub (IsPeriodic.const 1))
      ((contDiff_θw D.P hμ j).continuous.sub continuous_const) (hl (par k))
    refine hb.trans ?_
    have h1 := hKq k hk j t ht
    have h2 := inv_l_le l (par k)
    have hc0 := c1Norm_nonneg (pd j fun y => D.Rt k t y j)
    calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * c1Norm (pd j fun y => D.Rt k t y j))
          * (l (par k) : ℝ)⁻¹) * eLpNorm (fun y => θw D.P (m (par k)) j y - 1) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Kq) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹))
          * ENNReal.ofReal 2 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr))
            (by rw [ENNReal.ofReal_ofNat]; exact eLpNorm_θw_sub_one_le' D.P hμ j)
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have e : D.Rq l m k t = ∑ j, fun y => bilinearAntidiv (pd j fun y => D.Rt k t y j)
      (fun y => θw D.P (m (par k)) j ((l (par k) : ℝ) • y) - 1) y := by
    funext y; simp [Rq, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (fun j _ => ?_) le_rfl).trans ?_
  · exact (continuous_bilinearAntidiv (((((D.Rt_smooth k).apply j).pd j).contDiff_slice t).of_le
      (by exact_mod_cast le_top)) (((contDiff_θw D.P hμ j).comp (contDiff_const_smul _)).continuous.sub
      continuous_const)).aestronglyMeasurable
  refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem exists_Rquadr_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (D.Rquadr l m t) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_bound_normDinv_all
  obtain ⟨Kq, hKq0, hKq⟩ := D.exists_bound_c1Norm_Rt
  refine ⟨D.N * (C * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (4 * Kq) * 2))), by positivity,
    fun l m hm hl t ht => ?_⟩
  have hinv : 0 ≤ (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ := by positivity
  have hk : ∀ k ∈ Finset.range D.N, eLpNorm ((D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2)
      • (D.Φ k t).pullback (D.Rq l m k t)) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (C * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (4 * Kq)
          * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) * 2))) := by
    intro k hk
    have hc : ‖D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (by positivity)]
      have h1 := D.ψ.le_one t
      have h0 := D.ψ.nonneg t
      have h2 := D.zeta_le ht hk
      have h3 := zeta_nonneg (N := D.N) k t
      have : D.ψ.ψ t ^ 2 ≤ 1 := by nlinarith
      have : zeta D.N k t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (D.ψ.ψ t), sq_nonneg (zeta D.N k t)]
    rw [eLpNorm_const_smul]
    calc ‖D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2‖ₑ
          * eLpNorm ((D.Φ k t).pullback (D.Rq l m k t)) 1 (vol (Fin (n + 1)))
        ≤ 1 * (ENNReal.ofReal C * eLpNorm (D.Rq l m k t) 1 (vol (Fin (n + 1)))) := by
          gcongr
          refine ((D.Φ k t).eLpNorm_pullback_le ((D.Rq_smooth hm k).periodic t)
            ENNReal.one_ne_top).trans ?_
          gcongr; exact hC k hk t ht
      _ ≤ 1 * (ENNReal.ofReal C * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (4 * Kq)
          * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) * 2))) := by
          gcongr; exact D.eLpNorm_Rq_le hm hl hKq0 hKq ht hk
      _ = _ := by rw [one_mul, ← ENNReal.ofReal_mul hC0]
  have e : D.Rquadr l m t = ∑ k ∈ Finset.range D.N,
      ((D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • (D.Φ k t).pullback (D.Rq l m k t)) := by
    funext x; simp [Rquadr, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (fun k _ => ?_) le_rfl).trans ?_
  · exact (continuous_const.smul ((D.Φ k t).continuous_pullback
      ((D.Rq_smooth hm k).continuous_slice t))).aestronglyMeasurable
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-! ### `R_transport` (Lemma 6.5) -/

theorem exists_Rtr_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (D.Rtr l m t) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_bound_normDinv_all
  obtain ⟨Kt, hKt0, hKt⟩ := D.exists_bound_c1Norm_F
  have hcΘ := cΘ_nonneg D.P (n := n)
  refine ⟨D.N * (((n + 1 : ℕ) : ℝ) * (C * (((n + 1 : ℕ) : ℝ) * (4 * Kt) * cΘ D.P n))),
    by positivity, fun l m hm hl t ht => ?_⟩
  have hinv : 0 ≤ (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ := by positivity
  have hkj : ∀ k ∈ Finset.range D.N, ∀ j : Fin (n + 1), eLpNorm ((D.Φ k t).pullback
      (fun y => bilinearAntidiv (D.F k j t) (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y))
      1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (C * (((n + 1 : ℕ) : ℝ) * (4 * Kt) * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)
          * cΘ D.P n)) := by
    intro k hk j
    have hμ := two_le_m hm (par k)
    have hFs := D.F_smooth k j
    have hb := eLpNorm_bilinearAntidiv_vec_le (hFs.periodic t)
      ((hFs.contDiff_slice t).of_le (by exact_mod_cast le_top)) (isPeriodic_Θ D.P (μ := m (par k)) j)
      (contDiff_Θ D.P hμ j).continuous (hl (par k))
    rw [eLpNorm_Θ_one D.P hμ j] at hb
    have h1 := hKt k hk j t ht
    have h2 := inv_l_le l (par k)
    have hc0 := c1Norm_nonneg (D.F k j t)
    calc eLpNorm ((D.Φ k t).pullback (fun y => bilinearAntidiv (D.F k j t)
          (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y)) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal C * eLpNorm (fun y => bilinearAntidiv (D.F k j t)
          (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y) 1 (vol (Fin (n + 1))) := by
          refine ((D.Φ k t).eLpNorm_pullback_le ((D.Btr_smooth hm k j).periodic t)
            ENNReal.one_ne_top).trans ?_
          gcongr; exact hC k hk t ht
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (4 * Kt)
          * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) * ENNReal.ofReal (cΘ D.P n)) := by
          gcongr
          exact hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) le_rfl)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0]
  have e : D.Rtr l m t = ∑ k ∈ Finset.range D.N, ∑ j, (D.Φ k t).pullback
      (fun y => bilinearAntidiv (D.F k j t) (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y) := by
    funext x; simp [Rtr, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (fun k _ => ?_) le_rfl).trans ?_
  · exact Finset.aestronglyMeasurable_sum _ fun j _ => ((D.Φ k t).continuous_pullback
      ((D.Btr_smooth hm k j).continuous_slice t)).aestronglyMeasurable
  have hk : ∀ k ∈ Finset.range D.N, eLpNorm (∑ j, (D.Φ k t).pullback
      (fun y => bilinearAntidiv (D.F k j t) (fun z => Θ D.P (m (par k)) j ((l (par k) : ℝ) • z)) y))
      1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (C * (((n + 1 : ℕ) : ℝ) * (4 * Kt)
          * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) * cΘ D.P n))) := by
    intro k hk
    refine (eLpNorm_sum_le (fun j _ => ((D.Φ k t).continuous_pullback
      ((D.Btr_smooth hm k j).continuous_slice t)).aestronglyMeasurable) le_rfl).trans ?_
    refine (Finset.sum_le_sum fun j _ => hkj k hk j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end StepData

end ConvexIntegration.NonRenormalized
