import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.EstimatesDefectPieces

/-!
# The interaction term `R_int` (Lemma 6.1)

`R_int = Σ_{k ≠ k'} ϑₖ wₖ'`. Pairs of equal parity do not overlap in time; for a pair of
different parity the product of a Mikado density at the scale `(λ', μ')` and a Mikado field at the
scale `(λ'', μ'')` (or conversely) is estimated by the improved Hölder inequality with a
diffeomorphism (`SDiff.eLpNorm_mul_comp_nsmul_le`), the faster oscillation `λ''` being the one
composed with the diffeomorphism.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

variable {n : ℕ}

theorem Kint_nonneg (P : Profile) (μ : ℝ) : 0 ≤ Kint P n μ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)

theorem supNorm_fderiv_Θ_le_Kint (P : Profile) (μ : ℝ) (j : Fin (n + 1)) :
    supNorm (fderiv ℝ (Θ P μ j)) ≤ Kint P n μ :=
  (le_add_of_nonneg_right (supNorm_nonneg _)).trans
    (Finset.single_le_sum (f := fun j : Fin (n + 1) => supNorm (fderiv ℝ (Θ P μ j)) + supNorm (fderiv ℝ (pipe P μ j)))
      (fun _ _ => add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) (Finset.mem_univ j))

theorem supNorm_fderiv_pipe_le_Kint (P : Profile) (μ : ℝ) (j : Fin (n + 1)) :
    supNorm (fderiv ℝ (pipe P μ j)) ≤ Kint P n μ :=
  (le_add_of_nonneg_left (supNorm_nonneg _)).trans
    (Finset.single_le_sum (f := fun j : Fin (n + 1) => supNorm (fderiv ℝ (Θ P μ j)) + supNorm (fderiv ℝ (pipe P μ j)))
      (fun _ _ => add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) (Finset.mem_univ j))

theorem par_eq_zero_or_one (k : ℕ) : par k = 0 ∨ par k = 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

theorem zeta_mul_eq_zero_of_par_eq {N k k' : ℕ} (h : par k = par k') (hkk : k ≠ k') (t : ℝ) :
    zeta N k t * zeta N k' t = 0 := by
  have h' : k % 2 = k' % 2 := congrArg Fin.val h
  rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
  · exact zeta_mul_zeta_eq_zero (by omega) t
  · rw [mul_comm]; exact zeta_mul_zeta_eq_zero (by omega) t

/-- The improved Hölder estimate for a product of a slow and a fast building block composed with
two diffeomorphisms. -/
theorem eLpNorm_abs_mul_abs_le {Φs Φf : Torus.SDiff (Fin (n + 1))} {f₀ g : (Fin (n + 1) → ℝ) → ℝ}
    (hf₀ : IsPeriodic f₀) (hf₀c : ContDiff ℝ 1 f₀) (hg : IsPeriodic g) (hgc : Continuous g)
    {ls lf : ℕ} (hls : ls ≠ 0) (hlf : lf ≠ 0) {S CD C A B : ℝ} (hS0 : 0 ≤ S) (hCD0 : 0 ≤ CD)
    (hC0 : 0 ≤ C) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hS : supNorm (fderiv ℝ f₀) ≤ S) (hCD : Φs.normD ≤ CD)
    (hC : Φf.normDinv ≤ C) (hA : eLpNorm f₀ 1 (vol (Fin (n + 1))) = ENNReal.ofReal A)
    (hB : eLpNorm g 1 (vol (Fin (n + 1))) = ENNReal.ofReal B) :
    eLpNorm (fun x => |f₀ ((ls : ℝ) • Φs x)| * |g ((lf : ℝ) • Φf x)|) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (A * B + 2 * (ls * S * CD * C) / lf * B) := by
  set f : (Fin (n + 1) → ℝ) → ℝ := fun x => f₀ ((ls : ℝ) • Φs x) with hfdef
  have hfp : IsPeriodic f := Φs.isPeriodic_comp (hf₀.nsmul ls)
  have hfc : ContDiff ℝ 1 f :=
    (hf₀c.comp (contDiff_const_smul _)).comp (Φs.contDiff.of_le (by exact_mod_cast le_top))
  have e : eLpNorm (fun x => |f₀ ((ls : ℝ) • Φs x)| * |g ((lf : ℝ) • Φf x)|) 1 (vol (Fin (n + 1)))
      = eLpNorm (fun x => f x * g ((lf : ℝ) • Φf x)) 1 (vol (Fin (n + 1))) := by
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
    simp [hfdef, abs_mul]
  rw [e]
  have h := Φf.eLpNorm_mul_comp_nsmul_le hfp hfc hg hgc (p := 1) le_rfl hlf
  simp only [ENNReal.ofReal_one, sub_self, Real.rpow_zero, one_mul, mul_one, div_one,
    ENNReal.rpow_one] at h
  have hfA : eLpNorm f 1 (vol (Fin (n + 1))) = ENNReal.ofReal A := by
    rw [hfdef, Φs.eLpNorm_comp (f := fun y => f₀ ((ls : ℝ) • y)) (hf₀.nsmul ls) ENNReal.one_ne_top,
      Torus.eLpNorm_nsmul hf₀ hls ENNReal.one_ne_top, hA]
  have hDf : supNorm (fderiv ℝ f) ≤ ls * S * CD := by
    have h1 := Φs.supNorm_fderiv_comp_le (f := fun y => f₀ ((ls : ℝ) • y)) (hf₀.nsmul ls)
      (hf₀c.comp (contDiff_const_smul _))
    have h2 := supNorm_fderiv_nsmul_le hf₀ hf₀c ls
    calc supNorm (fderiv ℝ f) ≤ supNorm (fderiv ℝ fun y => f₀ ((ls : ℝ) • y)) * Φs.normD := h1
      _ ≤ (ls * S) * CD := by
          gcongr
          · exact Φs.normD_nonneg
          · exact h2.trans (by gcongr)
  rw [hfA, hB] at h
  refine h.trans ?_
  have hlf' : (0 : ℝ) < lf := by exact_mod_cast Nat.pos_of_ne_zero hlf
  have hprod : supNorm (fderiv ℝ f) * Φf.normDinv ≤ ls * S * CD * C :=
    mul_le_mul hDf hC Φf.normDinv_nonneg (by positivity)
  have hle : 2 * (supNorm (fderiv ℝ f) * Φf.normDinv) / lf ≤ 2 * (ls * S * CD * C) / lf :=
    div_le_div_of_nonneg_right (by linarith) hlf'.le
  calc ENNReal.ofReal A * ENNReal.ofReal B
        + ENNReal.ofReal (2 * (supNorm (fderiv ℝ f) * Φf.normDinv) / lf) * ENNReal.ofReal B
      ≤ ENNReal.ofReal A * ENNReal.ofReal B
        + ENNReal.ofReal (2 * (ls * S * CD * C) / lf) * ENNReal.ofReal B :=
        add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

namespace StepData

variable (D : StepData n) {l : Fin 2 → ℕ} {m : Fin 2 → ℝ}

/-- The pointwise bound of one interaction. -/
theorem norm_ϑk_smul_wk_le {Kco C : ℝ} (hKco0 : 0 ≤ Kco) (hC0 : 0 ≤ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {k k' : ℕ} (hk' : k' ∈ Finset.range D.N)
    (hKco : ∀ j y, |D.coef k j t y| ≤ Kco) (hC : (D.Φ k' t).normDinv ≤ C) (x : Fin (n + 1) → ℝ) :
    ‖D.ϑk l m k t x • D.wk l m k' t x‖
      ≤ Kco * (D.η⁻¹ * C) * ∑ j, ∑ j', (|Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)|
          * |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)|) := by
  have hη := D.η_pos
  have h1 : ‖D.ϑk l m k t x‖ ≤ Kco * ∑ j, |Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)| := by
    simp only [ϑk, θt]
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hKco j _) (abs_nonneg _)
  have hW : ‖Wvec D.P (m (par k')) (l (par k')) (D.Φ k' t x)‖
      ≤ ∑ j', |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun j' => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum
        (f := fun j' => |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j')
  have h2 : ‖D.wk l m k' t x‖
      ≤ D.η⁻¹ * C * ∑ j', |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)| := by
    rw [wk, norm_smul, Real.norm_eq_abs]
    have hc : |D.η⁻¹ * D.ψ.ψ t * zeta D.N k' t| ≤ D.η⁻¹ := by
      have h0 := D.ψ.nonneg t
      have h1 := D.ψ.le_one t
      have h2 := zeta_nonneg (N := D.N) k' t
      have h3 := D.zeta_le ht hk'
      rw [abs_of_nonneg (by positivity)]
      calc D.η⁻¹ * D.ψ.ψ t * zeta D.N k' t ≤ D.η⁻¹ * 1 * 1 := by gcongr
        _ = D.η⁻¹ := by ring
    have hp := ((D.Φ k' t).norm_pullback_le (Wvec D.P (m (par k')) (l (par k'))) x).trans
      (mul_le_mul hC hW (norm_nonneg _) hC0)
    calc |D.η⁻¹ * D.ψ.ψ t * zeta D.N k' t|
          * ‖(D.Φ k' t).pullback (Wvec D.P (m (par k')) (l (par k'))) x‖
        ≤ D.η⁻¹ * (C * ∑ j', |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)|) :=
          mul_le_mul hc hp (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [norm_smul]
  calc ‖D.ϑk l m k t x‖ * ‖D.wk l m k' t x‖
      ≤ (Kco * ∑ j, |Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)|)
        * (D.η⁻¹ * C * ∑ j', |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)|) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_mul_mul_comm, Finset.sum_mul_sum]

/-- The `L¹` bound of one interaction. -/
theorem eLpNorm_ϑk_smul_wk_le (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0)
    {Kco C CD : ℝ} (hKco0 : 0 ≤ Kco) (hC0 : 0 ≤ C) (hCD0 : 0 ≤ CD)
    (hKco : ∀ k ∈ Finset.range D.N, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, |D.coef k j t y| ≤ Kco)
    (hC : ∀ k ∈ Finset.range D.N, ∀ t ∈ Icc (0 : ℝ) 1, (D.Φ k t).normDinv ≤ C)
    (hCD : ∀ k ∈ Finset.range D.N, ∀ t ∈ Icc (0 : ℝ) 1, (D.Φ k t).normD ≤ CD)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k k' : ℕ} (hk : k ∈ Finset.range D.N)
    (hk' : k' ∈ Finset.range D.N) (hkk : k ≠ k') :
    eLpNorm (fun x => D.ϑk l m k t x • D.wk l m k' t x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (Kco * (D.η⁻¹ * C) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)
          * ((cΘ D.P n ^ 2 + 2 * CD * C * cΘ D.P n) * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
            + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ)))))) := by
  have hη := D.η_pos
  have hcΘ := cΘ_nonneg D.P (n := n)
  have hm0 := m_pos hm 0
  have hm1 := m_pos hm 1
  have hr0 := Real.rpow_nonneg hm0.le (-(n : ℝ))
  have hr1 := Real.rpow_nonneg hm1.le (-(n : ℝ))
  have hKi := Kint_nonneg D.P (n := n) (m 0)
  have hE : 0 ≤ m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)) + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) := by
    positivity
  set E := m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)) + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) with hEdef
  have hKp : 0 ≤ cΘ D.P n ^ 2 + 2 * CD * C * cΘ D.P n := by positivity
  -- non-overlapping pairs
  by_cases hz : zeta D.N k t * zeta D.N k' t = 0
  · have h0 : (fun x => D.ϑk l m k t x • D.wk l m k' t x) = 0 := by
      funext x
      rcases mul_eq_zero.1 hz with h | h
      · simp [ϑk, θt, coef, h]
      · simp [wk, h]
    rw [h0, eLpNorm_zero]
    exact bot_le
  have hpar : par k ≠ par k' := fun h => hz (zeta_mul_eq_zero_of_par_eq h hkk t)
  -- the bound of one product of building blocks
  have hprod : ∀ j j' : Fin (n + 1),
      eLpNorm (fun x => |Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)|
        * |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)|) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal ((cΘ D.P n ^ 2 + 2 * CD * C * cΘ D.P n) * E) := by
    intro j j'
    have hμ0 := two_le_m hm 0
    have hμ1 := two_le_m hm 1
    have hl0 : (0 : ℝ) < l 0 := by exact_mod_cast Nat.pos_of_ne_zero (hl 0)
    have hl1 : (0 : ℝ) < l 1 := by exact_mod_cast Nat.pos_of_ne_zero (hl 1)
    have hr1le : m 1 ^ (-(n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp)
    have hr0le : m 0 ^ (-(n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp)
    have hfrac : 0 ≤ (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) := by positivity
    rcases par_eq_zero_or_one k with hpk | hpk <;> rcases par_eq_zero_or_one k' with hpk' | hpk'
    · exact absurd (hpk.trans hpk'.symm) hpar
    · -- `k` slow (density at scale 0), `k'` fast (field at scale 1)
      rw [hpk, hpk']
      have h := eLpNorm_abs_mul_abs_le (Φs := D.Φ k t) (Φf := D.Φ k' t) (f₀ := Θ D.P (m 0) j)
        (g := pipe D.P (m 1) j') (isPeriodic_Θ D.P j)
        ((contDiff_Θ D.P hμ0 j).of_le (by exact_mod_cast le_top)) (IsPeriodic.pipe D.P _ j')
        (continuous_pipe D.P hμ1 j') (hl 0) (hl 1) hKi hCD0 hC0 hcΘ
        (mul_nonneg hcΘ hr1) (supNorm_fderiv_Θ_le_Kint D.P (m 0) j) (hCD k hk t ht)
        (hC k' hk' t ht) (eLpNorm_Θ_one D.P hμ0 j) (eLpNorm_pipe_one D.P hμ1 j')
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have e1 : cΘ D.P n * (cΘ D.P n * m 1 ^ (-(n : ℝ)))
          + 2 * ((l 0 : ℕ) * Kint D.P n (m 0) * CD * C) / (l 1 : ℕ) * (cΘ D.P n * m 1 ^ (-(n : ℝ)))
          = cΘ D.P n ^ 2 * m 1 ^ (-(n : ℝ))
            + 2 * CD * C * cΘ D.P n * m 1 ^ (-(n : ℝ)) * ((l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ)) := by
        field_simp
      rw [e1, hEdef]
      have := mul_le_mul_of_nonneg_left hr1le (by positivity : 0 ≤ 2 * CD * C * cΘ D.P n
        * ((l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ)))
      nlinarith [sq_nonneg (cΘ D.P n), mul_nonneg (mul_nonneg (mul_nonneg hCD0 hC0) hcΘ) hfrac,
        mul_nonneg (sq_nonneg (cΘ D.P n)) hr0, mul_nonneg (sq_nonneg (cΘ D.P n)) hfrac,
        mul_nonneg (mul_nonneg (mul_nonneg hCD0 hC0) hcΘ) hr0,
        mul_nonneg (mul_nonneg (mul_nonneg hCD0 hC0) hcΘ) hr1]
    · -- `k` fast (density at scale 1), `k'` slow (field at scale 0)
      rw [hpk, hpk']
      have h := eLpNorm_abs_mul_abs_le (Φs := D.Φ k' t) (Φf := D.Φ k t) (f₀ := pipe D.P (m 0) j')
        (g := Θ D.P (m 1) j) (IsPeriodic.pipe D.P _ j')
        ((contDiff_pipe D.P hμ0 j').of_le (by exact_mod_cast le_top)) (isPeriodic_Θ D.P j)
        (contDiff_Θ D.P hμ1 j).continuous (hl 0) (hl 1) hKi hCD0 hC0
        (mul_nonneg hcΘ hr0) hcΘ (supNorm_fderiv_pipe_le_Kint D.P (m 0) j') (hCD k' hk' t ht)
        (hC k hk t ht) (eLpNorm_pipe_one D.P hμ0 j') (eLpNorm_Θ_one D.P hμ1 j)
      have e : eLpNorm (fun x => |Θ D.P (m 1) j ((l 1 : ℝ) • D.Φ k t x)|
          * |pipe D.P (m 0) j' ((l 0 : ℝ) • D.Φ k' t x)|) 1 (vol (Fin (n + 1)))
          = eLpNorm (fun x => |pipe D.P (m 0) j' ((l 0 : ℝ) • D.Φ k' t x)|
            * |Θ D.P (m 1) j ((l 1 : ℝ) • D.Φ k t x)|) 1 (vol (Fin (n + 1))) := by
        congr 1; funext x; ring
      rw [e]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have e1 : cΘ D.P n * m 0 ^ (-(n : ℝ)) * cΘ D.P n
          + 2 * ((l 0 : ℕ) * Kint D.P n (m 0) * CD * C) / (l 1 : ℕ) * cΘ D.P n
          = cΘ D.P n ^ 2 * m 0 ^ (-(n : ℝ))
            + 2 * CD * C * cΘ D.P n * ((l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ)) := by
        field_simp
      rw [e1, hEdef]
      nlinarith [sq_nonneg (cΘ D.P n), mul_nonneg (mul_nonneg (mul_nonneg hCD0 hC0) hcΘ) hfrac,
        mul_nonneg (sq_nonneg (cΘ D.P n)) hr1, mul_nonneg (sq_nonneg (cΘ D.P n)) hfrac,
        mul_nonneg (mul_nonneg (mul_nonneg hCD0 hC0) hcΘ) hr0,
        mul_nonneg (mul_nonneg (mul_nonneg hCD0 hC0) hcΘ) hr1]
    · exact absurd (hpk.trans hpk'.symm) hpar
  -- integrate the pointwise bound
  set K1 := Kco * (D.η⁻¹ * C) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set a : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j j' x =>
    |Θ D.P (m (par k)) j ((l (par k) : ℝ) • D.Φ k t x)|
      * |pipe D.P (m (par k')) j' ((l (par k') : ℝ) • D.Φ k' t x)| with ha
  have hac : ∀ j j', Continuous (a j j') := fun j j' => by
    have hμk := two_le_m hm (par k)
    have hμk' := two_le_m hm (par k')
    exact ((contDiff_Θ D.P hμk j).continuous.comp ((continuous_const_smul _).comp
      (D.Φ k t).continuous)).abs.mul ((continuous_pipe D.P hμk' j').comp
      ((continuous_const_smul _).comp (D.Φ k' t).continuous)).abs
  have hpt : ∀ x, ‖D.ϑk l m k t x • D.wk l m k' t x‖ ≤ (K1 • ∑ j, ∑ j', a j j') x := by
    intro x
    have := D.norm_ϑk_smul_wk_le (l := l) (m := m) hKco0 hC0 ht hk' (fun j y => hKco k hk j t ht y)
      (hC k' hk' t ht) x
    simpa [ha, Finset.sum_apply, hK1] using this
  calc eLpNorm (fun x => D.ϑk l m k t x • D.wk l m k' t x) 1 (vol (Fin (n + 1)))
      ≤ eLpNorm (K1 • ∑ j, ∑ j', a j j') 1 (vol (Fin (n + 1))) := eLpNorm_mono_real hpt
    _ = ENNReal.ofReal K1 * eLpNorm (∑ j, ∑ j', a j j') 1 (vol (Fin (n + 1))) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hK10]
    _ ≤ ENNReal.ofReal K1 * ∑ j, ∑ j', eLpNorm (a j j') 1 (vol (Fin (n + 1))) := by
        gcongr
        refine (eLpNorm_sum_le (fun j _ => Finset.aestronglyMeasurable_sum _ fun j' _ =>
          (hac j j').aestronglyMeasurable) le_rfl).trans (Finset.sum_le_sum fun j _ => ?_)
        exact eLpNorm_sum_le (fun j' _ => (hac j j').aestronglyMeasurable) le_rfl
    _ ≤ ENNReal.ofReal K1 * ∑ _j : Fin (n + 1), ∑ _j' : Fin (n + 1),
          ENNReal.ofReal ((cΘ D.P n ^ 2 + 2 * CD * C * cΘ D.P n) * E) := by
        gcongr with j _ j' _
        exact hprod j j'
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hK10]

/-- **Lemma 6.1**: the interaction term. -/
theorem exists_Rint_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (D.Rint l m t) 1 (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (K * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
          + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_bound_normDinv_all
  obtain ⟨CD, hCD0, hCD⟩ := D.exists_bound_normD_all
  obtain ⟨Kco, hKco0, hKco⟩ := D.exists_bound_coef
  have hη := D.η_pos
  have hcΘ := cΘ_nonneg D.P (n := n)
  set Kp := cΘ D.P n ^ 2 + 2 * CD * C * cΘ D.P n with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨D.N * (D.N * (Kco * (D.η⁻¹ * C) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * Kp)))),
    by positivity, fun l m hm hl t ht => ?_⟩
  have hm0 := m_pos hm 0
  have hm1 := m_pos hm 1
  have hKi := Kint_nonneg D.P (n := n) (m 0)
  have hE : 0 ≤ m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)) + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) := by
    have := Real.rpow_nonneg hm0.le (-(n : ℝ))
    have := Real.rpow_nonneg hm1.le (-(n : ℝ))
    positivity
  set E := m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)) + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) with hEdef
  set B := Kco * (D.η⁻¹ * C) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (Kp * E))) with hB
  have hB0 : 0 ≤ B := by positivity
  have e : D.Rint l m t = ∑ k ∈ Finset.range D.N, ∑ k' ∈ (Finset.range D.N).erase k,
      fun x => D.ϑk l m k t x • D.wk l m k' t x := by
    funext x; simp [Rint, Finset.sum_apply]
  have hmeas : ∀ k k', AEStronglyMeasurable (fun x => D.ϑk l m k t x • D.wk l m k' t x)
      (vol (Fin (n + 1))) := fun k k' =>
    (((D.ϑk_smooth hm k).continuous_slice t).smul
      ((D.wk_smooth hm k').continuous_slice t)).aestronglyMeasurable
  rw [e]
  refine (eLpNorm_sum_le (fun k _ => Finset.aestronglyMeasurable_sum _ fun k' _ => hmeas k k')
    le_rfl).trans ?_
  have hk : ∀ k ∈ Finset.range D.N, eLpNorm (∑ k' ∈ (Finset.range D.N).erase k,
      fun x => D.ϑk l m k t x • D.wk l m k' t x) 1 (vol (Fin (n + 1)))
      ≤ D.N * ENNReal.ofReal B := by
    intro k hk
    refine (eLpNorm_sum_le (fun k' _ => hmeas k k') le_rfl).trans ?_
    calc ∑ k' ∈ (Finset.range D.N).erase k, eLpNorm (fun x => D.ϑk l m k t x • D.wk l m k' t x) 1
          (vol (Fin (n + 1)))
        ≤ ∑ _k' ∈ (Finset.range D.N).erase k, ENNReal.ofReal B := by
          refine Finset.sum_le_sum fun k' hk' => ?_
          have hk'' := Finset.mem_erase.1 hk'
          exact D.eLpNorm_ϑk_smul_wk_le hm hl hKco0 hC0 hCD0 hKco hC hCD ht hk hk''.2
            hk''.1.symm
      _ ≤ ∑ _k' ∈ Finset.range D.N, ENNReal.ofReal B :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = D.N * ENNReal.ofReal B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hB]
  ring

end StepData

end ConvexIntegration.NonRenormalized
