import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Setup
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits

/-!
# The estimates of the perturbations (Section 5.3)

For `t ∈ [0, 1]` and admissible parameters `l : Fin 2 → ℕ` (`λ', λ''`), `m : Fin 2 → ℝ`
(`μ', μ''`), with constants `K` depending only on the step data (not on `l, m`):

* `exists_ϑ_bound` (Lemma 5.3): `‖ϑ(t)‖_{L¹} ≤ η ψ(t) (4 d ‖φ‖_{L¹}ⁿ ‖R₀(t)‖_{L¹} + K (1/λ' + 1/λ''))`;
* `abs_ϑc_le` (Lemma 5.4): `|ϑ_c(t)| ≤ ‖ϑ(t)‖_{L¹}`;
* `exists_w1p_bound` (Lemma 5.6): `‖w(t)‖_{W^{1,p}} ≤ K (S_p(λ', μ') + S_p(λ'', μ''))` with
  `S_p(λ, μ) = d (μ⁻¹ ‖φ‖_p^p)^{n/p} + d² λ μ^{1 − n/p} c'_p`;

Here `d = n + 1`. The `C⁰` bound of `w` (Lemma 5.5) is `StepData.norm_w_le` in `Setup.lean`; the
estimate of the new defect is in `EstimatesDefect.lean`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

/-! ### Generic helpers -/

section helpers

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

end helpers

section w1p

variable {d : ℕ}

end w1p

namespace StepData

variable {n : ℕ} (D : StepData n)

/-- **Lemma 5.3.** -/
theorem exists_ϑ_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal
        ≤ D.η * D.ψ.ψ t * (4 * ((n + 1 : ℕ) : ℝ) * cΘ D.P n * D.N0 t
          + K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) := by
  have hc0 : 0 ≤ cΘ D.P n := pow_nonneg (integral_nonneg fun _ => abs_nonneg _) _
  choose L hL using fun (k : ℕ) (j : Fin (n + 1)) =>
    ((D.Rt_smooth k).apply j).exists_bound_fderiv 0 1
  set K : ℝ := ∑ k ∈ Finset.range D.N, ∑ j, 2 * L k j * cΘ D.P n with hK
  have hK0 : 0 ≤ K :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => by have := (hL k j).1; positivity
  refine ⟨K, hK0, fun l m hm hl t ht => ?_⟩
  have hη := D.η_pos
  have hψ0 := D.ψ.nonneg t
  have hN0 : 0 ≤ D.N0 t := ENNReal.toReal_nonneg
  set inv : ℝ := (l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ with hinvdef
  have hinv : ∀ i : Fin 2, (l i : ℝ)⁻¹ ≤ inv := by
    intro i
    have h0 : (0 : ℝ) ≤ (l 0 : ℝ)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (l 1 : ℝ)⁻¹ := by positivity
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h | h <;> rw [h, hinvdef] <;> linarith
  -- the bound for one index `k`
  have hk : ∀ k ∈ Finset.range D.N, (eLpNorm (D.ϑk l m k t) 1 (vol (Fin (n + 1)))).toReal
      ≤ D.η * D.ψ.ψ t * zeta D.N k t * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)
        + ∑ j, 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹) := by
    intro k hk
    have hζ0 := zeta_nonneg (N := D.N) k t
    set c : ℝ := D.η * D.ψ.ψ t * zeta D.N k t with hc
    have hcn : 0 ≤ c := by positivity
    have hlk : l (par k) ≠ 0 := hl (par k)
    have hμk : 2 ≤ m (par k) := two_le_m hm (par k)
    -- Φ-invariance
    have e1 : (eLpNorm (D.ϑk l m k t) 1 (vol (Fin (n + 1)))).toReal
        = (eLpNorm (D.θt l m k t) 1 (vol (Fin (n + 1)))).toReal := by
      rw [show D.ϑk l m k t = fun x => D.θt l m k t (D.Φ k t x) from rfl,
        (D.Φ k t).eLpNorm_comp ((D.θt_smooth hm k).periodic t) ENNReal.one_ne_top]
    rw [e1]
    -- the sum over `j`
    have hsum := toReal_eLpNorm_sum_le (ι := Fin (n + 1)) (p := 1) Finset.univ
      (F := fun j y => D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y))
      (fun j _ => ((D.coef_smooth k j).mul (D.Θnsmul_smooth hm k j)).continuous_slice t)
      (fun j _ => ((D.coef_smooth k j).mul (D.Θnsmul_smooth hm k j)).periodic t) le_rfl
    refine hsum.trans ?_
    rw [show c * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)
        + ∑ j, 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹)
        = ∑ j : Fin (n + 1), c * (2 * D.N0 t * cΘ D.P n + 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹)
        by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]]
    by_cases hζ : zeta D.N k t = 0
    · have : c = 0 := by rw [hc, hζ, mul_zero]
      have hz : ∀ j, (fun y => D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y)) = 0 :=
        fun j => by funext y; simp [coef, hζ]
      simp only [hz, eLpNorm_zero, ENNReal.toReal_zero, Finset.sum_const_zero, this, zero_mul]
      rfl
    have hD := (D.normD_le k (Finset.mem_range.1 hk) t hζ).1
    -- `‖R̃ₖ(t)‖_{L¹} ≤ 2 ‖R₀(t)‖_{L¹}`
    have hR : (eLpNorm (D.Rt k t) 1 (vol (Fin (n + 1)))).toReal ≤ 2 * D.N0 t := by
      have e2 : eLpNorm (D.Rt k t) 1 (vol (Fin (n + 1)))
          = eLpNorm (fun x => fderiv ℝ (D.Φ k t) x (D.s₀.R t x)) 1 (vol (Fin (n + 1))) := by
        rw [← (D.Φ k t).eLpNorm_comp ((D.Rt_smooth k).periodic t) ENNReal.one_ne_top]
        congr 1
        funext x
        simp [Rt]
      have h3 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := vol (Fin (n + 1))) (c := 2)
        (f := fun x => fderiv ℝ (D.Φ k t) x (D.s₀.R t x)) (g := D.s₀.R t)
        (Eventually.of_forall fun x =>
          ((fderiv ℝ (D.Φ k t) x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (((D.Φ k t).norm_fderiv_le x).trans hD) (norm_nonneg _)))
        1
      have hfin : eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1))) ≠ ⊤ :=
        (D.s₀.R_smooth.periodic t).eLpNorm_ne_top (D.s₀.R_smooth.continuous_slice t) 1
      rw [e2]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
      rfl
    refine Finset.sum_le_sum fun j _ => ?_
    set f : (Fin (n + 1) → ℝ) → ℝ := fun y => D.Rt k t y j with hf
    have hfp : IsPeriodic f := ((D.Rt_smooth k).apply j).periodic t
    have hfc : ContDiff ℝ 1 f :=
      (((D.Rt_smooth k).apply j).contDiff_slice t).of_le (by exact_mod_cast le_top)
    have hfL : supNorm (fderiv ℝ f) ≤ L k j := supNorm_le (hL k j).1 fun x => (hL k j).2 t ht x
    have hf1 : (eLpNorm f 1 (vol (Fin (n + 1)))).toReal ≤ 2 * D.N0 t :=
      (ENNReal.toReal_mono ((D.Rt_smooth k).periodic t |>.eLpNorm_ne_top
        ((D.Rt_smooth k).continuous_slice t) 1) (Torus.eLpNorm_apply_le (D.Rt k t) j 1)).trans hR
    have hΘ : (eLpNorm (Θ D.P (m (par k)) j) 1 (vol (Fin (n + 1)))).toReal = cΘ D.P n := by
      rw [eLpNorm_Θ_one D.P hμk j]; exact ENNReal.toReal_ofReal hc0
    -- pull out the constant
    have e3 : (fun y => D.coef k j t y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y))
        = c • fun y => f y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y) := by
      funext y; simp only [coef, Pi.smul_apply, smul_eq_mul, hc, hf]; ring
    rw [e3, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hcn,
      ENNReal.toReal_ofReal hcn]
    have hH := toReal_eLpNorm_mul_nsmul_le hfp hfc (isPeriodic_Θ D.P j)
      (contDiff_Θ D.P hμk j).continuous hlk
    rw [hΘ] at hH
    have hl' : (0 : ℝ) < l (par k) := by exact_mod_cast Nat.pos_of_ne_zero hlk
    have hL0 := (hL k j).1
    calc c * (eLpNorm (fun y => f y * Θ D.P (m (par k)) j ((l (par k) : ℝ) • y)) 1
          (vol (Fin (n + 1)))).toReal
        ≤ c * ((eLpNorm f 1 (vol (Fin (n + 1)))).toReal * cΘ D.P n
          + 2 * supNorm (fderiv ℝ f) / (l (par k) : ℝ) * cΘ D.P n) :=
          mul_le_mul_of_nonneg_left hH hcn
      _ ≤ c * (2 * D.N0 t * cΘ D.P n + 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hcn
          · exact mul_le_mul_of_nonneg_right hf1 hc0
          · rw [div_eq_mul_inv]
            have : 2 * supNorm (fderiv ℝ f) * (l (par k) : ℝ)⁻¹ * cΘ D.P n
                ≤ 2 * L k j * (l (par k) : ℝ)⁻¹ * cΘ D.P n := by gcongr
            linarith
      _ = _ := by ring
  -- summing over `k`
  have hϑ := toReal_eLpNorm_sum_le (ι := Fin (n + 1)) (p := 1) (Finset.range D.N)
    (F := fun k => D.ϑk l m k t) (fun k _ => (D.ϑk_smooth hm k).continuous_slice t)
    (fun k _ => (D.ϑk_smooth hm k).periodic t) le_rfl
  have e4 : (fun x => ∑ k ∈ Finset.range D.N, D.ϑk l m k t x) = D.ϑ l m t := rfl
  rw [e4] at hϑ
  refine hϑ.trans ((Finset.sum_le_sum hk).trans ?_)
  have hζsum := sum_zeta_le_two D.N_pos ht
  have hterm : ∀ k ∈ Finset.range D.N, D.η * D.ψ.ψ t * zeta D.N k t
      * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n) + ∑ j, 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹)
      ≤ D.η * D.ψ.ψ t * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)) * zeta D.N k t
        + D.η * D.ψ.ψ t * ∑ j, 2 * L k j * cΘ D.P n * inv := by
    intro k hk
    have hζ0 := zeta_nonneg (N := D.N) k t
    have hζ1 := zeta_le_one D.N_pos ht hk
    have hj : zeta D.N k t * ∑ j, 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹
        ≤ ∑ j, 2 * L k j * cΘ D.P n * inv := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hL0 := (hL k j).1
      have h1 : 0 ≤ 2 * L k j * cΘ D.P n := by positivity
      have h2 : (0 : ℝ) ≤ (l (par k) : ℝ)⁻¹ := by positivity
      calc zeta D.N k t * (2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹)
          ≤ 1 * (2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹) := by gcongr
        _ ≤ 2 * L k j * cΘ D.P n * inv := by rw [one_mul]; gcongr; exact hinv _
    have hηψ : 0 ≤ D.η * D.ψ.ψ t := by positivity
    calc D.η * D.ψ.ψ t * zeta D.N k t
          * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)
            + ∑ j, 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹)
        = D.η * D.ψ.ψ t * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)) * zeta D.N k t
          + D.η * D.ψ.ψ t * (zeta D.N k t * ∑ j, 2 * L k j * cΘ D.P n * (l (par k) : ℝ)⁻¹) := by
          ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : 0 ≤ D.η * D.ψ.ψ t * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)) := by positivity
  have hKinv : ∑ k ∈ Finset.range D.N, ∑ j, 2 * L k j * cΘ D.P n * inv = K * inv := by
    rw [hK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  rw [hKinv]
  have : D.η * D.ψ.ψ t * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n))
      * ∑ k ∈ Finset.range D.N, zeta D.N k t
      ≤ D.η * D.ψ.ψ t * (((n + 1 : ℕ) : ℝ) * (2 * D.N0 t * cΘ D.P n)) * 2 :=
    mul_le_mul_of_nonneg_left hζsum hA
  nlinarith

/-- **Lemma 5.4** (in the crude form used for (39a)). -/
theorem abs_ϑc_le (l : Fin 2 → ℕ) (m : Fin 2 → ℝ) (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i)
    (t : ℝ) : |D.ϑc l m t| ≤ (eLpNorm (D.ϑ l m t) 1 (vol (Fin (n + 1)))).toReal := by
  have hc : Continuous (D.ϑ l m t) := (D.ϑ_smooth hm).continuous_slice t
  rw [ϑc, abs_neg, Torus.eLpNorm_one_eq hc,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]
  exact abs_integral_le_integral_abs

/-- **Lemma 5.6.** -/
theorem exists_w1p_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ p : ℝ, 1 ≤ p →
      ∀ t ∈ Icc (0 : ℝ) 1, w1pNorm (ENNReal.ofReal p) (D.w l m t)
        ≤ K * (Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1)) := by
  choose K2 hK2 using fun k => (D.Φ k).exists_bound_normD2inv 0 1
  set K2s : ℝ := ∑ k ∈ Finset.range D.N, K2 k with hK2s
  have hK2s0 : 0 ≤ K2s := Finset.sum_nonneg fun k _ => (hK2 k).1
  set C : ℝ := 2 + ((n + 1 : ℕ) : ℝ) * 2 * (2 + K2s) with hC
  have hC0 : 0 ≤ C := by positivity
  have hη := D.η_pos
  refine ⟨D.N * (D.η⁻¹ * C), by positivity, fun l m hm hl p hp t ht => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn1 : 1 ≤ n := by have := D.hn; omega
  -- nonnegativity of `Sw`
  have hSw0 : ∀ i : Fin 2, 0 ≤ Sw D.P n p (l i) (m i) := by
    intro i
    have hμ : 0 < m i := by linarith [two_le_m hm i]
    have h1 : 0 ≤ (m i)⁻¹ * ∫ s, |D.P.φ s| ^ p :=
      mul_nonneg (inv_nonneg.2 hμ.le) (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    have h2 : 0 ≤ ((m i)⁻¹ * ∫ s, |D.P.φ s| ^ p) ^ ((n : ℝ) / p) := Real.rpow_nonneg h1 _
    have h3 : 0 ≤ m i ^ (1 - (n : ℝ) / p) := Real.rpow_nonneg hμ.le _
    have h4 := cpd_nonneg D.P (n := n) p
    unfold Sw
    positivity
  have hSwk : ∀ k, Sw D.P n p (l (par k)) (m (par k))
      ≤ Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1) := by
    intro k
    have h0 := hSw0 0
    have h1 := hSw0 1
    rcases Fin.exists_fin_two.1 ⟨par k, rfl⟩ with h | h <;> rw [h] <;> linarith
  -- one index `k`
  have hk : ∀ k ∈ Finset.range D.N, w1pNorm (ENNReal.ofReal p) (D.wk l m k t)
      ≤ D.η⁻¹ * C * (Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1)) := by
    intro k hk
    have hμk : 2 ≤ m (par k) := two_le_m hm (par k)
    have hlk : l (par k) ≠ 0 := hl (par k)
    set V := (D.Φ k t).pullback (Wvec D.P (m (par k)) (l (par k))) with hV
    have hWc := contDiff_Wvec (n := n) D.P hμk (l (par k))
    have hWp := isPeriodic_Wvec (n := n) D.P (m (par k)) (l (par k))
    have hVd : Differentiable ℝ V :=
      ((D.Φ k t).contDiff_pullback_smooth hWc).differentiable (by simp)
    have e : D.wk l m k t = fun x => (D.η⁻¹ * D.ψ.ψ t * zeta D.N k t) • V x := rfl
    rw [e, w1pNorm_const_smul _ hVd]
    have hRHS : 0 ≤ D.η⁻¹ * C * (Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1)) := by
      have := hSw0 0; have := hSw0 1; positivity
    by_cases hζ : zeta D.N k t = 0
    · simp [hζ, hRHS]
    have hD := D.normD_le k (Finset.mem_range.1 hk) t hζ
    have hζ0 := zeta_nonneg (N := D.N) k t
    have hζ1 := zeta_le_one D.N_pos ht hk
    have hψ0 := D.ψ.nonneg t
    have hψ1 := D.ψ.le_one t
    have hcoef : |D.η⁻¹ * D.ψ.ψ t * zeta D.N k t| ≤ D.η⁻¹ := by
      rw [abs_of_nonneg (by positivity)]
      calc D.η⁻¹ * D.ψ.ψ t * zeta D.N k t ≤ D.η⁻¹ * 1 * 1 := by gcongr
        _ = D.η⁻¹ := by ring
    -- the pullback bound
    have hpb := (D.Φ k t).w1pNorm_pullback_le hWp (hWc.of_le (by exact_mod_cast le_top)) hp1 hpt
    have hCk : (D.Φ k t).normDinv + Fintype.card (Fin (n + 1)) * (D.Φ k t).normD
        * ((D.Φ k t).normDinv + (D.Φ k t).normD2inv) ≤ C := by
      have h2 : (D.Φ k t).normD2inv ≤ K2s :=
        ((hK2 k).2 t ht).trans (Finset.single_le_sum (f := K2) (fun k _ => (hK2 k).1) hk)
      have hD1 : (D.Φ k t).normD ≤ 2 := hD.1
      have hD2 : (D.Φ k t).normDinv ≤ 2 := hD.2
      have h0 := (D.Φ k t).normD_nonneg
      have h0' := (D.Φ k t).normDinv_nonneg
      have h0'' := (D.Φ k t).normD2inv_nonneg
      rw [Fintype.card_fin, hC]
      have hc : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hc ⊢
      have : ((n : ℝ) + 1) * (D.Φ k t).normD * ((D.Φ k t).normDinv + (D.Φ k t).normD2inv)
          ≤ ((n : ℝ) + 1) * 2 * (2 + K2s) := by gcongr
      linarith
    -- the norms of the Mikado field
    have hA : (eLpNorm (Wvec D.P (m (par k)) (l (par k))) (ENNReal.ofReal p)
        (vol (Fin (n + 1)))).toReal
        ≤ ((n + 1 : ℕ) : ℝ) * ((m (par k))⁻¹ * ∫ s, |D.P.φ s| ^ p) ^ ((n : ℝ) / p) := by
      have h := eLpNorm_Wvec_le (n := n) D.P hμk hlk hp
      have hnn : 0 ≤ ((m (par k))⁻¹ * ∫ s, |D.P.φ s| ^ p) ^ ((n : ℝ) / p) :=
        Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (by linarith))
          (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ENNReal.ofReal_ne_top) h).trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn]
    have hB : (eLpNorm (fderiv ℝ (Wvec D.P (m (par k)) (l (par k)))) (ENNReal.ofReal p)
        (vol (Fin (n + 1)))).toReal
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (l (par k) : ℝ) * (m (par k) ^ (1 - (n : ℝ) / p) * cpd D.P n p) := by
      have h := eLpNorm_fderiv_Wvec_le (n := n) D.P hn1 hμk hlk hp
      have hnn : 0 ≤ m (par k) ^ (1 - (n : ℝ) / p) * cpd D.P n p :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (cpd_nonneg D.P p)
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)) h).trans
        (le_of_eq ?_)
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn]
      ring
    have hAB : (eLpNorm (Wvec D.P (m (par k)) (l (par k))) (ENNReal.ofReal p)
        (vol (Fin (n + 1)))).toReal + (eLpNorm (fderiv ℝ (Wvec D.P (m (par k)) (l (par k))))
        (ENNReal.ofReal p) (vol (Fin (n + 1)))).toReal ≤ Sw D.P n p (l (par k)) (m (par k)) := by
      unfold Sw; linarith
    have hw0 : 0 ≤ w1pNorm (ENNReal.ofReal p) V := w1pNorm_nonneg _ _
    have hAB0 : 0 ≤ (eLpNorm (Wvec D.P (m (par k)) (l (par k))) (ENNReal.ofReal p)
        (vol (Fin (n + 1)))).toReal + (eLpNorm (fderiv ℝ (Wvec D.P (m (par k)) (l (par k))))
        (ENNReal.ofReal p) (vol (Fin (n + 1)))).toReal := by positivity
    calc |D.η⁻¹ * D.ψ.ψ t * zeta D.N k t| * w1pNorm (ENNReal.ofReal p) V
        ≤ D.η⁻¹ * (C * Sw D.P n p (l (par k)) (m (par k))) := by
          refine mul_le_mul hcoef (hpb.trans ?_) hw0 (inv_nonneg.2 hη.le)
          exact mul_le_mul hCk hAB hAB0 hC0
      _ ≤ D.η⁻¹ * (C * (Sw D.P n p (l 0) (m 0) + Sw D.P n p (l 1) (m 1))) := by
          gcongr; exact hSwk k
      _ = _ := by ring
  have hs := w1pNorm_sum_le hp1 (Finset.range D.N) (v := fun k => D.wk l m k t)
    (fun k _ => ((D.wk_smooth hm k).contDiff_slice t).of_le (by exact_mod_cast le_top))
    (fun k _ => (D.wk_smooth hm k).periodic t)
  have e2 : (fun x => ∑ k ∈ Finset.range D.N, D.wk l m k t x) = D.w l m t := rfl
  rw [e2] at hs
  refine hs.trans ((Finset.sum_le_sum hk).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end StepData

end ConvexIntegration.NonRenormalized
