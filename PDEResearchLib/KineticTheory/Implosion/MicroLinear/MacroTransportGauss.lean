import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ProjTransport
import PDEResearchLib.KineticTheory.Implosion.Spaces.FMComparableAux

/-!
# (6.8d): uniform Gaussian bounds for the pieces of `V·∇_X F_M`

Helpers for `macro_transport_term_le` (`MacroForcing.lean`). With `cᵢ = wc W i` and
`F_M = Σᵢ cᵢΦᵢ`, `V·∇_X F_M = Σ_{(o, i)} ∂^o cᵢ · Gₒᵢ` (`ft_FM_eq`), where `G_{(k, i)} = VₖΦᵢ`,
`G_{(none, i)} = V·∇_XΦᵢ`; `P_M` commutes with the multiplication by functions of `X`
(`projMacro_sum_mulX`). This file proves uniform (over siblings and `s ≥ 0`) Gaussian bounds
`|D_{a,b}Gₒᵢ|, |D_{a,b}P_M Gₒᵢ| ≲ wₒ ⟨V̊⟩^N M₁^{1/2}` with the scale `w_{(k, i)} = C̄_s`,
`w_{(none, i)} = C̄_s φ₁⁻¹` (`Dab_Gf_le`, `Dab_projMacro_Gf_le`), from the generic
`projMacro_gauss_le` (the coefficients `⟨G, Φₗ⟩_V` have weighted derivatives `≲ w`,
`iv_coef_le`).

These helpers are also used by `CrossTerms/Split.lean` (namespace `CrossAux`), which keeps
its own `Gf`, `ft_FM_eq` (derived from `MacroTr.ft_FM_eq`) and `projMicro_sum_mulX`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_le_one_add bracket_pos norm_le_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace MacroTr

open SymCalc PhaseCalc

/-! ### Velocity integrals of Gaussian functions -/
/-- `⟨w⟩^N µ(w)` is bounded. -/
theorem bracket_pow_mu_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Vel 3, bracket w ^ N * mu w ≤ C := by
  obtain ⟨C1, hC1⟩ := FMAux.bracket_pow_sqrt_mu_le N
  refine ⟨max C1 0 * √muConst, by positivity, fun w => ?_⟩
  have hm0 : 0 ≤ mu w := by unfold mu maxwellian; positivity
  have hJ := bracket_pos w
  calc bracket w ^ N * mu w = (bracket w ^ N * √(mu w)) * √(mu w) := by
        rw [mul_assoc, Real.mul_self_sqrt hm0]
    _ ≤ max C1 0 * √muConst := by
        gcongr
        · exact (hC1 w).trans (le_max_left _ _)
        · exact FMAux.mu_le w

/-- A global bound `|D_{a,0}h| ≤ K⟨V̊⟩^N M₁` gives `⟨W⟩⁴|∂^a_X h(Y, W)| ≲ 1` locally uniformly. -/
theorem gauss_local_decay (B' : Background) (s : ℝ) (h : PhaseFn) (a : MI) {K : ℝ} {N : ℕ}
    (hD : ∀ Y V, |B'.Dab Wt s a 0 h Y V| ≤ K * bracket (B'.Vring s Y V) ^ N * B'.M1 s Y V)
    (X₀ : Vel 3) : ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W, bracket W ^ 4 * |pdXV a 0 h Y W| ≤ C := by
  obtain ⟨cφ, hcφ, hφ⟩ := FMAux.lower_on_ball Wt.contDiff.continuous (phi_pos Wt) X₀
  obtain ⟨cC, hcC, hCs⟩ := FMAux.lower_on_ball (SpAux.contDiff_Cs B' s).continuous
    (fun X => B'.Cs_pos s X) X₀
  obtain ⟨U, hU⟩ := (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn
    (f := B'.Ubar) B'.P.contDiff_vel.continuous.continuousOn
  obtain ⟨CM, hCM⟩ := (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn
    (f := B'.Cs s) (SpAux.contDiff_Cs B' s).continuous.continuousOn
  obtain ⟨Cμ, hCμ0, hCμ⟩ := bracket_pow_mu_le (N + 4)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU X₀ (Metric.mem_closedBall_self zero_le_one))
  have hCM0 : 0 ≤ CM := (norm_nonneg _).trans (hCM X₀ (Metric.mem_closedBall_self zero_le_one))
  set A := 1 + U + CM
  set K' : ℝ := max K 0
  refine ⟨A ^ 4 * K' * (cC⁻¹ ^ 3 * Cμ) / cφ ^ a.abs, fun Y hY W => ?_⟩
  have hYc := Metric.ball_subset_closedBall hY
  have hC := B'.Cs_pos s Y
  have hφY := phi_pos Wt Y
  set j := bracket (B'.Vring s Y W)
  have hj1 : 1 ≤ j := one_le_bracket _
  have hJW : bracket W ≤ A * j := by
    have e : W = B'.Ubar Y + B'.Cs s Y • B'.Vring s Y W := by
      rw [Vring, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]; abel
    have hn : ‖W‖ ≤ U + CM * j := by
      have h1 : ‖B'.Cs s Y • B'.Vring s Y W‖ ≤ CM * j := by
        rw [norm_smul]
        exact mul_le_mul (hCM Y hYc) (norm_le_bracket _) (norm_nonneg _) hCM0
      calc ‖W‖ = ‖B'.Ubar Y + B'.Cs s Y • B'.Vring s Y W‖ := by rw [← e]
        _ ≤ ‖B'.Ubar Y‖ + ‖B'.Cs s Y • B'.Vring s Y W‖ := norm_add_le _ _
        _ ≤ U + CM * j := add_le_add (hU Y hYc) h1
    calc bracket W ≤ 1 + ‖W‖ := bracket_le_one_add W
      _ ≤ A * j := by simp only [A]; nlinarith
  have hM : B'.M1 s Y W ≤ cC⁻¹ ^ 3 * mu (B'.Vring s Y W) := by
    rw [B'.M1_eq_mu]
    have hcc : (B'.Cs s Y)⁻¹ ≤ cC⁻¹ := inv_anti₀ hcC (hCs Y hY)
    have hmu0 : 0 ≤ mu (B'.Vring s Y W) := by unfold mu maxwellian; positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 hC.le) hcc 3) hmu0
  have h1 : |B'.Dab Wt s a 0 h Y W| ≤ K' * j ^ N * B'.M1 s Y W :=
    (hD Y W).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0)
      (pow_nonneg (by linarith) _)) (B'.M1_pos s Y W).le)
  have hDab : |B'.Dab Wt s a 0 h Y W| = Wt.φ Y ^ a.abs * |pdXV a 0 h Y W| := by
    rw [Dab, abs_mul, abs_mul, abs_of_pos (pow_pos hφY _), FMAux.miabs_zero, pow_zero, abs_one,
      mul_one]
  have hden : cφ ^ a.abs ≤ Wt.φ Y ^ a.abs := by gcongr; exact hφ Y hY
  have hpos : 0 < cφ ^ a.abs := by positivity
  have hK0 : 0 ≤ K' := le_max_right _ _
  have hJ0 : 0 ≤ bracket W ^ 4 := by have := bracket_pos W; positivity
  rw [le_div_iff₀ hpos]
  have hmuj := hCμ (B'.Vring s Y W)
  calc bracket W ^ 4 * |pdXV a 0 h Y W| * cφ ^ a.abs
      ≤ bracket W ^ 4 * (Wt.φ Y ^ a.abs * |pdXV a 0 h Y W|) := by
        have h3 : |pdXV a 0 h Y W| * cφ ^ a.abs ≤ Wt.φ Y ^ a.abs * |pdXV a 0 h Y W| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hden (abs_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 hJ0
    _ ≤ (A * j) ^ 4 * (K' * j ^ N * (cC⁻¹ ^ 3 * mu (B'.Vring s Y W))) := by
        rw [← hDab]
        have hW0 : (0 : ℝ) ≤ bracket W := (bracket_pos W).le
        exact mul_le_mul (pow_le_pow_left₀ hW0 hJW 4)
          (h1.trans (mul_le_mul_of_nonneg_left hM (by positivity))) (abs_nonneg _)
          (by positivity)
    _ = A ^ 4 * K' * cC⁻¹ ^ 3 * (j ^ (N + 4) * mu (B'.Vring s Y W)) := by ring
    _ ≤ A ^ 4 * K' * cC⁻¹ ^ 3 * Cμ := by gcongr
    _ = _ := by ring

/-- **Velocity integrals of Gaussian functions are smooth** (`LDX`), given bounds
`|D_{a,0}h| ≤ K_a⟨V̊⟩^{N_a}M₁` for all `a`. -/
theorem LDX_gauss (B' : Background) (s : ℝ) {h : PhaseFn} (hS : Sm h)
    (hD : ∀ a : MI, ∃ K : ℝ, ∃ N : ℕ, ∀ Y V,
      |B'.Dab Wt s a 0 h Y V| ≤ K * bracket (B'.Vring s Y V) ^ N * B'.M1 s Y V) :
    FMAux.LDX h := by
  refine ⟨hS, fun l X₀ => ?_⟩
  obtain ⟨K, N, hK⟩ := hD (cnt l)
  obtain ⟨C, hC⟩ := gauss_local_decay Wt B' s h (cnt l) hK X₀
  refine ⟨C, fun Y hY W => ?_⟩
  rw [FMAux.ddL_eX_slice hS, FMAux.dXL_slice_eq hS]
  exact hC Y hY W

/-- **Weighted derivatives of a velocity integral**: `|φ₁^{|t|} ∂^t ∫ h dV| ≤ K I_N` when
`|D_{t,0}h| ≤ K⟨V̊⟩^{2N}M₁` at the point `X`. -/
theorem iv_coef_le (B' : Background) (s : ℝ) {h : PhaseFn} (hL : FMAux.LDX h)
    (t : List (Fin 3)) {K : ℝ} (hK0 : 0 ≤ K) {N : ℕ} (X : Vel 3)
    (hD : ∀ V, |B'.Dab Wt s (cnt t) 0 h X V| ≤
      K * bracket (B'.Vring s X V) ^ (2 * N) * B'.M1 s X V) :
    |Wt.φ X ^ t.length * dXL t (FMAux.Iv h) X| ≤
      K * (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)).toReal := by
  have hS := hL.1
  have e : Wt.φ X ^ t.length * dXL t (FMAux.Iv h) X = ∫ V, B'.Dab Wt s (cnt t) 0 h X V := by
    rw [hL.dXL_Iv, FMAux.Iv, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    show Wt.φ X ^ t.length * ddL (t.map eX) h X V = _
    rw [FMAux.ddL_eX_slice hS, FMAux.dXL_slice_eq hS]
    simp only [Dab, miabs_cnt, FMAux.miabs_zero, pow_zero, mul_one]
  rw [e]
  have hI := FMAux.lintegral_Vring_sqrtM1 B' s X N
  have hIt := FMAux.lintegral_bracket_pow_mu_lt_top N
  have key : ENNReal.ofReal |∫ V, B'.Dab Wt s (cnt t) 0 h X V| ≤ ENNReal.ofReal K *
      ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w) := by
    calc ENNReal.ofReal |∫ V, B'.Dab Wt s (cnt t) 0 h X V|
        = ‖∫ V, B'.Dab Wt s (cnt t) 0 h X V‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ V, ‖B'.Dab Wt s (cnt t) 0 h X V‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ V, ENNReal.ofReal K *
            ENNReal.ofReal ((bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V)) ^ 2) := by
          refine lintegral_mono fun V => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK0]
          refine ENNReal.ofReal_le_ofReal ((hD V).trans (le_of_eq ?_))
          rw [mul_pow, Real.sq_sqrt (B'.M1_pos s X V).le, ← pow_mul, mul_comm N 2]
          ring
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI]
  have hI0 : (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)) =
      ENNReal.ofReal (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)).toReal :=
    (ENNReal.ofReal_toReal hIt.ne).symm
  rw [hI0, ← ENNReal.ofReal_mul hK0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 ENNReal.toReal_nonneg)] at key
  exact key

/-! ### Gaussian-bounded phase functions -/


/-! ### The Leibniz rule for `mulX` with Gaussian factors -/

/-- If `m ≤ n`, then `FMAux.En Wt m w X` is bounded above by `FMAux.En Wt n w X`. -/
theorem En_mono {m n : ℕ} (h : m ≤ n) (w : Vel 3 → ℝ) (X : Vel 3) :
    FMAux.En Wt m w X ≤ FMAux.En Wt n w X := by
  unfold FMAux.En
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The rest of the Leibniz expansion**: `|D_{a,b}(wH) − φ₁^{|a|}∂^a w D_{0,b}H| ≤
2^{|a|} K E ⟨V̊⟩^N M₁^{1/2}` when `|D_p H| ≤ K⟨V̊⟩^N M₁^{1/2}` at `X` (`|p| ≤ |a| + |b|`) and
`|φ₁^{|t|}∂^t w(X)| ≤ E` for `|t| < |a|` (cf. `Dab_mulX_gauss_le`). -/
theorem Dab_mulX_rest_le (B' : Background) (s : ℝ) {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w)
    {H : PhaseFn} (hH : Sm H) (a b : MI) {K E : ℝ} (hE0 : 0 ≤ E) {N : ℕ} (X : Vel 3)
    (hK : ∀ p ∈ miPairs (a.abs + b.abs), ∀ V,
      |B'.Dab Wt s p.1 p.2 H X V| ≤ K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V))
    (hE : ∀ t : List (Fin 3), t.length < a.abs → |Wt.φ X ^ t.length * dXL t w X| ≤ E)
    (V : Vel 3) :
    |B'.Dab Wt s a b (mulX w H) X V - (Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V| ≤
      2 ^ a.abs * K * E * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := by
  rw [FMAux.Dab_mulX_eq B' Wt s hw hH a b X V, add_sub_cancel_left]
  obtain ⟨G, hGd⟩ : ∃ G, G = K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hGd ▸ (abs_nonneg _).trans (hK (0, 0) (mem_miPairs.2 (by
    simp [FMAux.miabs_zero])) V)
  have h2 : ∀ j : Fin (partsNR (lX a)).length,
      |(Wt.φ X ^ ((partsNR (lX a))[j.1]).1.length * dXL ((partsNR (lX a))[j.1]).1 w X) *
        B'.Dab Wt s (cnt ((partsNR (lX a))[j.1]).2) b H X V| ≤ E * G := by
    intro j
    obtain ⟨-, h2, h3⟩ := partsNR_spec (lX a) _ (List.getElem_mem j.2)
    rw [length_lX] at h3
    have hab := congrArg MI.abs h2
    rw [miabs_add, miabs_cnt, miabs_cnt, cnt_lX] at hab
    rw [abs_mul, hGd]
    exact mul_le_mul (hE _ h3) (hK (cnt ((partsNR (lX a))[j.1]).2, b)
      (mem_miPairs.2 (by show (cnt _).abs + b.abs ≤ _; rw [miabs_cnt]; omega)) V)
      (abs_nonneg _) hE0
  have hn : ((partsNR (lX a)).length : ℝ) ≤ 2 ^ a.abs := by
    have := length_partsNR (lX a)
    have h : (partsNR (lX a)).length ≤ 2 ^ a.abs := by rw [length_lX] at this; omega
    exact_mod_cast h
  have hEG : 0 ≤ E * G := mul_nonneg hE0 hG0
  calc |∑ j : Fin (partsNR (lX a)).length,
          (Wt.φ X ^ ((partsNR (lX a))[j.1]).1.length * dXL ((partsNR (lX a))[j.1]).1 w X) *
            B'.Dab Wt s (cnt ((partsNR (lX a))[j.1]).2) b H X V|
      ≤ ∑ _j : Fin (partsNR (lX a)).length, E * G :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h2 j)
    _ = (partsNR (lX a)).length * (E * G) := by simp
    _ ≤ 2 ^ a.abs * (E * G) := by gcongr
    _ = _ := by rw [hGd]; ring

/-- `|D_{a,b}(wH)| ≤ (1 + 2^{|a|}) K E ⟨V̊⟩^N M₁^{1/2}` when `|φ₁^{|t|}∂^t w(X)| ≤ E`,
`|t| ≤ |a|` (bound at one `X`). -/
theorem Dab_mulX_le (B' : Background) (s : ℝ) {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w)
    {H : PhaseFn} (hH : Sm H) (a b : MI) {K E : ℝ} (hE0 : 0 ≤ E) {N : ℕ} (X : Vel 3)
    (hK : ∀ p ∈ miPairs (a.abs + b.abs), ∀ V,
      |B'.Dab Wt s p.1 p.2 H X V| ≤ K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V))
    (hE : ∀ t : List (Fin 3), t.length ≤ a.abs → |Wt.φ X ^ t.length * dXL t w X| ≤ E)
    (V : Vel 3) :
    |B'.Dab Wt s a b (mulX w H) X V| ≤
      (1 + 2 ^ a.abs) * K * E * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := by
  have hr := Dab_mulX_rest_le Wt B' s hw hH a b hE0 X hK (fun t ht => hE t ht.le) V
  obtain ⟨G, hGd⟩ : ∃ G, G = K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hGd ▸ (abs_nonneg _).trans (hK (0, 0) (mem_miPairs.2 (by
    simp [FMAux.miabs_zero])) V)
  have h1 : |(Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V| ≤ E * G := by
    rw [abs_mul, hGd]
    refine mul_le_mul ?_ (hK (0, b) (mem_miPairs.2 (by simp [FMAux.miabs_zero])) V)
      (abs_nonneg _) hE0
    have h := hE (lX a) (by rw [length_lX])
    rwa [length_lX] at h
  have hr' : |B'.Dab Wt s a b (mulX w H) X V -
      (Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V| ≤ 2 ^ a.abs * (E * G) := by
    refine hr.trans (le_of_eq ?_); rw [hGd]; ring
  calc |B'.Dab Wt s a b (mulX w H) X V|
      ≤ |(Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V| +
        |B'.Dab Wt s a b (mulX w H) X V -
          (Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V| := by
        have := abs_add_le ((Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V)
          (B'.Dab Wt s a b (mulX w H) X V -
            (Wt.φ X ^ a.abs * dXL (lX a) w X) * B'.Dab Wt s 0 b H X V)
        rwa [add_sub_cancel] at this
    _ ≤ E * G + 2 ^ a.abs * (E * G) := add_le_add h1 hr'
    _ = _ := by rw [hGd]; ring

/-- `|D_{a,b}(wH)| ≤ (1 + 2^{|a|}) K √E_{|a|}(w) ⟨V̊⟩^N M₁^{1/2}` (bound at one `X`). -/
theorem Dab_mulX_gauss_le (B' : Background) (s : ℝ) {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w)
    {H : PhaseFn} (hH : Sm H) (a b : MI) {K : ℝ} {N : ℕ} (X : Vel 3)
    (hK : ∀ p ∈ miPairs (a.abs + b.abs), ∀ V,
      |B'.Dab Wt s p.1 p.2 H X V| ≤ K * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V))
    (V : Vel 3) :
    |B'.Dab Wt s a b (mulX w H) X V| ≤ (1 + 2 ^ a.abs) * K *
      √(FMAux.En Wt a.abs w X) * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) :=
  Dab_mulX_le Wt B' s hw hH a b (Real.sqrt_nonneg _) X hK (fun t ht => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (FMAux.le_En Wt w X ht)) V

/-- `E_m(w)(X)` is bounded when every weighted derivative of `w` is bounded at `X`. -/
theorem En_le_of_bdd {w : Vel 3 → ℝ} (m : ℕ) (X : Vel 3) (C : List (Fin 3) → ℝ)
    (hC : ∀ t, |Wt.φ X ^ t.length * dXL t w X| ≤ C t) :
    FMAux.En Wt m w X ≤ ∑ j ∈ Finset.range (m + 1), ∑ r : Fin j → Fin 3, C (List.ofFn r) ^ 2 := by
  unfold FMAux.En
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => ?_
  have := hC (List.ofFn r)
  rw [List.length_ofFn] at this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2


/-! ### `P_M` of a Gaussian symbol -/

/-- **`P_M` of a Gaussian symbol of order `≲ w(X)⟨V̊⟩ⁿM₁^{1/2}`** (`w` bounded): uniformly over
siblings and `s ≥ 0`, `|D_{a,b}P_M G| ≲ w(X)⟨V̊⟩^{2(|a|+|b|+2)}M₁^{1/2}` (the coefficients
`⟨G, Φₗ⟩_V` have weighted derivatives `≲ w`, `iv_coef_le`; cf. `CrossAux.gaussB_projMicro`). -/
theorem projMacro_gauss_le {m G : Idx → PhaseFn} (hG : GaussSym B Wt m G)
    {w : Idx → Vel 3 → ℝ} {K0 Kw : ℝ} {n : ℕ} (hK0 : 0 ≤ K0) (hw0 : ∀ j X, 0 ≤ w j X)
    (hwb : ∀ j, SpAux.Adm B j → ∀ X, w j X ≤ Kw)
    (hm : ∀ j, SpAux.Adm B j → ∀ X V, m j X V ≤ K0 * w j X * jv j X V ^ n * √(j.1.M1 j.2 X V))
    (a b : MI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s a b (B'.projMacro s (G (B', s))) X V| ≤
        K * w (B', s) X * bracket (B'.Vring s X V) ^ (2 * (a.abs + b.abs + 2)) * √(B'.M1 s X V) :=
            by
  choose Cp hCp0 hCp using fun (l : Fin 5) (a' : MI) =>
    GaussSym.Dab_le (hG.mul (gsym_basis B Wt l)) a' 0
  choose KB hKB0 hKB using fun (l : Fin 5) (p : MI × MI) => FMAux.Dab_basis_le B Wt l p.1 p.2
  set Iμ : ℕ → ℝ := fun N => (∫⁻ u : Vel 3, ENNReal.ofReal (bracket u ^ (2 * N) * mu u)).toReal
  have hIμ0 : ∀ N, 0 ≤ Iμ N := fun N => ENNReal.toReal_nonneg
  set Ew : Fin 5 → ℝ := fun l => ∑ j ∈ Finset.range (a.abs + 1), ∑ r : Fin j → Fin 3,
    (Cp l (cnt (List.ofFn r)) * K0 * Iμ ((cnt (List.ofFn r)).abs + n + 2)) ^ 2
  have hEw0 : ∀ l, 0 ≤ Ew l := fun l => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  set KBl : Fin 5 → ℝ := fun l => ∑ p ∈ miPairs (a.abs + b.abs), KB l p
  have hKBl0 : ∀ l, 0 ≤ KBl l := fun l => Finset.sum_nonneg fun p _ => hKB0 l p
  refine ⟨∑ l, (1 + 2 ^ a.abs) * KBl l * √(Ew l),
    Finset.sum_nonneg fun l _ => by have := hKBl0 l; positivity, fun B' hB' s hs X V => ?_⟩
  have hadm : SpAux.Adm B (B', s) := ⟨hB', hs⟩
  set g0 := G (B', s)
  have hg0 : Sm g0 := hG.smooth _ hadm
  -- the products `g₀Φₗ`
  have hprod : ∀ (l : Fin 5) (a' : MI) (Y W : Vel 3),
      |B'.Dab Wt s a' 0 (fun Y W => g0 Y W * B'.basis l s Y W) Y W| ≤
        Cp l a' * K0 * w (B', s) Y * bracket (B'.Vring s Y W) ^ (2 * (a'.abs + n + 2)) *
          B'.M1 s Y W := by
    intro l a' Y W
    refine (hCp l a' B' hB' s hs Y W).trans ?_
    have hmY := hm (B', s) hadm Y W
    simp only [jv, vr] at hmY ⊢
    have hj := one_le_bracket (B'.Vring s Y W)
    have hM := B'.M1_pos s Y W
    have hq : √(B'.M1 s Y W) * √(B'.M1 s Y W) = B'.M1 s Y W := Real.mul_self_sqrt hM.le
    have hw := hw0 (B', s) Y
    have hC := hCp0 l a'
    calc Cp l a' * bracket (B'.Vring s Y W) ^ (MI.abs 0 + 2 * a'.abs) * (m (B', s) Y W *
          (bracket (B'.Vring s Y W) ^ 2 * √(B'.M1 s Y W)))
        ≤ Cp l a' * bracket (B'.Vring s Y W) ^ (MI.abs 0 + 2 * a'.abs) * ((K0 * w (B', s) Y *
            bracket (B'.Vring s Y W) ^ n * √(B'.M1 s Y W)) *
              (bracket (B'.Vring s Y W) ^ 2 * √(B'.M1 s Y W))) := by gcongr
      _ = Cp l a' * K0 * w (B', s) Y * bracket (B'.Vring s Y W) ^ (2 * a'.abs + n + 2) *
            (√(B'.M1 s Y W) * √(B'.M1 s Y W)) := by rw [FMAux.miabs_zero]; ring
      _ ≤ _ := by
          rw [hq]
          gcongr
          omega
  have hL : ∀ l : Fin 5, FMAux.LDX (fun Y W => g0 Y W * B'.basis l s Y W) := fun l =>
    LDX_gauss Wt B' s (hg0.mul (FMAux.sm_basis B' l s)) fun a' =>
      ⟨Cp l a' * K0 * Kw, 2 * (a'.abs + n + 2), fun Y W => (hprod l a' Y W).trans (by
        have := hwb (B', s) hadm Y; have := hCp0 l a'
        have := (B'.M1_pos s Y W).le; have := bracket_pos (B'.Vring s Y W)
        gcongr)⟩
  set cl : Fin 5 → Vel 3 → ℝ := fun l => FMAux.Iv (fun Y W => g0 Y W * B'.basis l s Y W)
  have hcl : ∀ l, ContDiff ℝ ∞ (cl l) := fun l => (hL l).contDiff
  have hEn : ∀ l, FMAux.En Wt a.abs (cl l) X ≤ w (B', s) X ^ 2 * Ew l := by
    intro l
    refine (En_le_of_bdd Wt a.abs X (fun t => Cp l (cnt t) * K0 * Iμ ((cnt t).abs + n + 2) *
      w (B', s) X) fun t => ?_).trans (le_of_eq ?_)
    · have hc0 : 0 ≤ Cp l (cnt t) * K0 * w (B', s) X := by
        have := hCp0 l (cnt t); have := hw0 (B', s) X; positivity
      refine (iv_coef_le Wt B' s (hL l) t hc0 X (N := (cnt t).abs + n + 2) fun W => ?_).trans
        (le_of_eq (by ring))
      refine (hprod l (cnt t) X W).trans (le_of_eq ?_)
      ring
    · simp only [Ew, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      ring
  -- `P_M g₀ = Σₗ cₗ Φₗ`
  have hP : B'.projMacro s g0 = fun X V => ∑ l, mulX (cl l) (B'.basis l s) X V := by
    funext X V
    simp only [projMacro, pairV, mulX, cl, FMAux.Iv]
  have hS : ∀ l, Sm (mulX (cl l) (B'.basis l s)) := fun l =>
    (FMAux.sm_basis B' l s).mulX (hcl l)
  rw [hP, FMAux.Dab_finsum B' Wt s Finset.univ hS a b X V]
  have hw := hw0 (B', s) X
  obtain ⟨J, hJ⟩ : ∃ J, J = bracket (B'.Vring s X V) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJ ▸ (bracket_pos _).le
  have hl : ∀ l, |B'.Dab Wt s a b (mulX (cl l) (B'.basis l s)) X V| ≤
      (1 + 2 ^ a.abs) * KBl l * √(Ew l) * w (B', s) X * J ^ (2 * (a.abs + b.abs + 2)) *
        √(B'.M1 s X V) := by
    intro l
    refine (Dab_mulX_gauss_le Wt B' s (hcl l) (FMAux.sm_basis B' l s) a b X
      (K := KBl l) (N := 2 * (a.abs + b.abs + 2)) (fun p hp W => ?_) V).trans ?_
    rotate_left
    · rw [← hJ]
      have hE := Real.sqrt_le_sqrt (hEn l)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw] at hE
      have := hKBl0 l
      have hM := Real.sqrt_nonneg (B'.M1 s X V)
      have hJn : 0 ≤ J ^ (2 * (a.abs + b.abs + 2)) := pow_nonneg hJ0 _
      have h1 : (1 + 2 ^ a.abs) * KBl l * √(FMAux.En Wt a.abs (cl l) X) ≤
          (1 + 2 ^ a.abs) * KBl l * (w (B', s) X * √(Ew l)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      calc (1 + 2 ^ a.abs) * KBl l * √(FMAux.En Wt a.abs (cl l) X) *
            J ^ (2 * (a.abs + b.abs + 2)) * √(B'.M1 s X V)
          ≤ (1 + 2 ^ a.abs) * KBl l * (w (B', s) X * √(Ew l)) *
            J ^ (2 * (a.abs + b.abs + 2)) * √(B'.M1 s X V) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hJn) hM
        _ = _ := by ring
    · refine (hKB l p B' hB' s hs X W).trans ?_
      have hp' := mem_miPairs_iff_ml.1 hp
      have hj := one_le_bracket (B'.Vring s X W)
      have h1 : KB l p ≤ KBl l := Finset.single_le_sum (f := fun p => KB l p)
        (fun p _ => hKB0 l p) hp
      have h2 : bracket (B'.Vring s X W) ^ (2 * (p.1.abs + p.2.abs + 2)) ≤
          bracket (B'.Vring s X W) ^ (2 * (a.abs + b.abs + 2)) := pow_le_pow_right₀ hj (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (pow_nonneg (bracket_pos _).le _)
        (hKBl0 l)) (Real.sqrt_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hl l).trans
    (le_of_eq ?_))
  simp only [Finset.sum_mul, hJ]

/-! ### The kernels `VₖΦᵢ`, `V·∇_XΦᵢ` -/


/-- `V·∇_X Φᵢ` is a symbol of order `φ₁⁻¹C̄_s⟨V̊⟩⁵M₁^{1/2}`. -/
theorem gsym_FTPhi (i : Fin 5) :
    GaussSym B Wt (fun j X V => (Wt.φ X)⁻¹ * j.1.Cs j.2 X * jv j X V ^ 5 * √(j.1.M1 j.2 X V))
      (fun j => freeTransport (j.1.basis i j.2)) := by
  have hd : ∀ k : Fin 3, GaussSym B Wt
      (fun j X V => jv j X V ^ 2 * √(j.1.M1 j.2 X V) / gX Wt j X V)
      (fun j => pdX k (j.1.basis i j.2)) := fun k =>
    (gsym_basis B Wt i).pdX k fun j _ X V => by
      have := phi_pos Wt X; have := jv_pos j X V; simp only [gX]; positivity
  have hs := PhaseSpace.IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    (gsym_coordV B Wt k).mul (hd k)
  have h := hs.congr_order (m' := fun j X V =>
    (Wt.φ X)⁻¹ * j.1.Cs j.2 X * jv j X V ^ 5 * √(j.1.M1 j.2 X V)) fun j _ X V => by
      have := phi_pos Wt X; have := jv_pos j X V
      simp only [gX]
      field_simp
  exact h.congr fun j _ X V => (freeTransport_eq_sum _ X V).symm


/-- The Gaussian kernels `V·∇_XΦᵢ` (`t = (none, i)`) and `VₖΦᵢ` (`t = (some k, i)`) (as
`CrossAux.Gf`). -/
def Gf (t : Option (Fin 3) × Fin 5) : Idx → PhaseFn := fun j =>
  t.1.elim (freeTransport (j.1.basis t.2 j.2)) fun k => mulV k (j.1.basis t.2 j.2)

/-- Their scales: `C̄_s φ₁⁻¹` for `V·∇_XΦᵢ`, `C̄_s` for `VₖΦᵢ`. -/
def scG (t : Option (Fin 3) × Fin 5) (j : Idx) (X : Vel 3) : ℝ :=
  t.1.elim (j.1.Cs j.2 X * (Wt.φ X)⁻¹) fun _ => j.1.Cs j.2 X

/-- `scG Wt t j X` is nonnegative. -/
theorem scG_nonneg (t : Option (Fin 3) × Fin 5) (j : Idx) (X : Vel 3) : 0 ≤ scG Wt t j X := by
  have := Cs_pos' j X; have := phi_pos Wt X
  obtain ⟨o, i⟩ := t
  cases o <;> simp only [scG, Option.elim] <;> positivity

/-- The coefficient `scG` is uniformly bounded over `t`, admissible indices, and spatial points.
-/
theorem scG_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t j, SpAux.Adm B j → ∀ X, scG Wt t j X ≤ K := by
  obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨Kc + Kc * cφ⁻¹, by positivity, fun t j hj X => ?_⟩
  have hCs := (hb j.1 hj.1 j.2 X).2 hj.2
  have hφ' : (Wt.φ X)⁻¹ ≤ cφ⁻¹ :=
    inv_anti₀ hcφ ((le_mul_of_one_le_right hcφ.le (one_le_bracket X)).trans (hφ X).1)
  have := Cs_pos' j X; have := phi_pos Wt X
  obtain ⟨o, i⟩ := t
  cases o with
  | none =>
    simp only [scG, Option.elim]
    calc j.1.Cs j.2 X * (Wt.φ X)⁻¹ ≤ Kc * cφ⁻¹ := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ Kc by linarith]
  | some k =>
    simp only [scG, Option.elim]
    have : 0 ≤ Kc * cφ⁻¹ := by positivity
    linarith

/-- The family `Gf t` has a Gaussian symbol majorant controlled by `scG`, the fifth power of the
velocity bracket, and the square root of the Maxwellian. -/
theorem gsym_Gf (t : Option (Fin 3) × Fin 5) : ∃ (m : Idx → PhaseFn),
    GaussSym B Wt m (Gf t) ∧
    ∀ j : Idx, SpAux.Adm B j → ∀ X V, m j X V ≤ 1 * scG Wt t j X * jv j X V ^ 5 *
      √(j.1.M1 j.2 X V) := by
  obtain ⟨o, i⟩ := t
  cases o with
  | none =>
    refine ⟨_, gsym_FTPhi B Wt i, fun j hj X V => le_of_eq ?_⟩
    simp only [scG, Option.elim]; ring
  | some k =>
    refine ⟨_, gsym_VPhi B Wt i k, fun j hj X V => ?_⟩
    simp only [scG, Option.elim]
    have := Cs_pos' j X; have hj1 := one_le_jv j X V
    have hM := Real.sqrt_nonneg (j.1.M1 j.2 X V)
    calc j.1.Cs j.2 X * jv j X V ^ 3 * √(j.1.M1 j.2 X V)
        ≤ 1 * j.1.Cs j.2 X * jv j X V ^ 5 * √(j.1.M1 j.2 X V) := by
          rw [one_mul]; gcongr; norm_num

/-- `|D_{a,b}Gₜ| ≲ wₜ⟨V̊⟩^{2(|a|+|b|)+9}M₁^{1/2}`. -/
theorem Dab_Gf_le (t : Option (Fin 3) × Fin 5) (a b : MI) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s a b (Gf t (B', s)) X V| ≤
        K * scG Wt t (B', s) X * bracket (B'.Vring s X V) ^ (2 * (a.abs + b.abs) + 9) *
          √(B'.M1 s X V) := by
  obtain ⟨m, hG, hm⟩ := gsym_Gf B Wt t
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le hG a b
  refine ⟨C, hC, fun B' hB' s hs X V => (h B' hB' s hs X V).trans ?_⟩
  have hmX := hm (B', s) ⟨hB', hs⟩ X V
  simp only [jv, vr] at hmX
  have hj := one_le_bracket (B'.Vring s X V)
  have hM := Real.sqrt_nonneg (B'.M1 s X V)
  have hsc := scG_nonneg Wt t (B', s) X
  calc C * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs) * m (B', s) X V
      ≤ C * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs) * (1 * scG Wt t (B', s) X *
          bracket (B'.Vring s X V) ^ 5 * √(B'.M1 s X V)) := by gcongr
    _ = C * scG Wt t (B', s) X * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs + 5) *
          √(B'.M1 s X V) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr <;> omega

/-- `|D_{a,b}P_M Gₜ| ≲ wₜ⟨V̊⟩^{2(|a|+|b|)+9}M₁^{1/2}`. -/
theorem Dab_projMacro_Gf_le (t : Option (Fin 3) × Fin 5) (a b : MI) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
      |B'.Dab Wt s a b (B'.projMacro s (Gf t (B', s))) X V| ≤
        K * scG Wt t (B', s) X * bracket (B'.Vring s X V) ^ (2 * (a.abs + b.abs) + 9) *
          √(B'.M1 s X V) := by
  obtain ⟨m, hG, hm⟩ := gsym_Gf B Wt t
  obtain ⟨Kw, -, hKw⟩ := scG_le B Wt
  obtain ⟨K, hK0, h⟩ := projMacro_gauss_le B Wt hG zero_le_one (fun j X => scG_nonneg Wt t j X)
    (hKw t) hm a b
  refine ⟨K, hK0, fun B' hB' s hs X V => (h B' hB' s hs X V).trans ?_⟩
  have hj := one_le_bracket (B'.Vring s X V)
  have := scG_nonneg Wt t (B', s) X
  have := Real.sqrt_nonneg (B'.M1 s X V)
  gcongr; omega

include Wt in
/-- `Gₜ Φₗ` is locally dominated (so integrable in `V`, with smooth moments). -/
theorem ldx_Gf_basis (t : Option (Fin 3) × Fin 5) {B' : Background} (hB' : B.Sibling B') {s : ℝ}
    (hs : 0 ≤ s) (l : Fin 5) :
    FMAux.LDX (fun Y W => Gf t (B', s) Y W * B'.basis l s Y W) := by
  obtain ⟨m, hG, hm⟩ := gsym_Gf B Wt t
  obtain ⟨Kw, -, hKw⟩ := scG_le B Wt
  have hadm : SpAux.Adm B (B', s) := ⟨hB', hs⟩
  refine LDX_gauss Wt B' s ((hG.smooth _ hadm).mul (FMAux.sm_basis B' l s)) fun a => ?_
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (hG.mul (gsym_basis B Wt l)) a 0
  refine ⟨C * Kw, MI.abs 0 + 2 * a.abs + 5 + 2, fun X V => (h B' hB' s hs X V).trans ?_⟩
  have hmX := hm (B', s) hadm X V
  simp only [jv, vr] at hmX ⊢
  have hM := B'.M1_pos s X V
  have hq : √(B'.M1 s X V) * √(B'.M1 s X V) = B'.M1 s X V := Real.mul_self_sqrt hM.le
  have hj := bracket_pos (B'.Vring s X V)
  have hsc := hKw t (B', s) hadm X
  have hsc0 := scG_nonneg Wt t (B', s) X
  calc C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs) * (m (B', s) X V *
        (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V)))
      ≤ C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs) * ((Kw *
          bracket (B'.Vring s X V) ^ 5 * √(B'.M1 s X V)) *
            (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V))) := by
        gcongr
        refine hmX.trans ?_
        gcongr
        rw [one_mul]; exact hsc
    _ = C * Kw * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * a.abs + 5 + 2) *
          (√(B'.M1 s X V) * √(B'.M1 s X V)) := by rw [pow_add, pow_add, pow_add, pow_add]; ring
    _ = _ := by rw [hq]

/-- `P_M` commutes with the multiplication by functions of `X` and is additive on summands whose
products with the `Φₗ` are integrable (the `P_M` version of `CrossAux.projMicro_sum_mulX`). -/
theorem projMacro_sum_mulX (B' : Background) (s : ℝ) {ι : Type*} [Fintype ι]
    (w : ι → Vel 3 → ℝ) (G : ι → PhaseFn)
    (hG : ∀ t l X, Integrable fun V => G t X V * B'.basis l s X V) (X V : Vel 3) :
    B'.projMacro s (fun X V => ∑ t, w t X * G t X V) X V =
      ∑ t, mulX (w t) (B'.projMacro s (G t)) X V := by
  have hp : ∀ l, pairV (fun V => ∑ t, w t X * G t X V) (B'.basis l s X) =
      ∑ t, w t X * pairV (G t X) (B'.basis l s X) := by
    intro l
    unfold pairV
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun t _ => ((hG t l X).const_mul (w t X)).congr
      (Filter.Eventually.of_forall fun V => by ring)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
  simp only [projMacro, hp, mulX, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring


/-- `V·∇_X F_M(W) = Σ_{(o, i)} ∂^o cᵢ · Gₒᵢ`. -/
theorem ft_FM_eq (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W)
    (X V : Vel 3) :
    freeTransport (B'.FM s W) X V = ∑ t : Option (Fin 3) × Fin 5,
      dXL t.1.toList (FMAux.wc W t.2) X * Gf t (B', s) X V := by
  have hc := fun i => FMAux.contDiff_wc hW i
  have hΦ := fun i => FMAux.contDiff_sliceX (FMAux.sm_basis B' i s) V
  have e : (fun Y => B'.FM s W Y V) = fun Y => ∑ i, FMAux.wc W i Y * B'.basis i s Y V :=
    funext fun Y => B'.FM_eq_sum s W Y V
  unfold freeTransport
  rw [e, fderiv_fun_sum (u := Finset.univ)
    (A := fun i Y => FMAux.wc W i Y * B'.basis i s Y V) fun i _ =>
      (((hc i).differentiable (by simp)) X).mul (((hΦ i).differentiable (by simp)) X)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_option,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (((hc i).differentiable (by simp)) X) (((hΦ i).differentiable (by simp)) X)]
  simp only [add_apply, smul_apply, smul_eq_mul, Gf, Option.elim, Option.toList, mulV]
  have hd : fderiv ℝ (FMAux.wc W i) X V =
      ∑ k : Fin 3, V k * fderiv ℝ (FMAux.wc W i) X (EuclideanSpace.single k 1) := by
    conv_lhs => rw [Background.vec_eq_sum V, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hd, Finset.mul_sum]
  have e2 : ∀ k, dXL [k] (FMAux.wc W i) X =
      fderiv ℝ (FMAux.wc W i) X (EuclideanSpace.single k 1) := fun k => rfl
  simp only [e2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The split -/

end MacroTr

end Background

end KineticTheory.Implosion
