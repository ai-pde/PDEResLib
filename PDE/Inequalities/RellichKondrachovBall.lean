import Mathlib.Analysis.Normed.Module.Connected
import PDE.FunctionSpaces.SobolevSpace.SobolevExtensionBall
import PDE.FunctionSpaces.SobolevSpace.ConstantOfZeroGradient
import PDE.Methods.Galerkin.Basis.RellichKondrachov

/-!
# Rellich–Kondrachov compactness and the Poincaré–Wirtinger inequality on the ball

Throughout, `B = Metric.ball (0 : Fin d → ℝ) 1` is the sup-norm unit ball `(-1,1)ᵈ` of the
library's model `ℝᵈ = (Fin d → ℝ)` (see `SobolevExtensionBall.lean` for the choice of model), and
`H¹(B) = HkU d 1 B _ = W^{1,2}(B)` is the *full* Sobolev space (no boundary condition).

* `Sobolev.rellich_kondrachov_ball`: **Rellich–Kondrachov for `H¹(B)`** — every bounded sequence in
  `H¹(B)` has a subsequence whose `L²(B)`-projections converge in `L²(B)`.
  Proof: extend by reflection to `W^{1,2}(ℝᵈ)` with support in `{‖x‖ < 3}`
  (`exists_extension_ball`), restrict to the ball `U' = {‖x‖ < 5}` where the restrictions lie in
  `H¹₀(U')` (`restrict_mem_WkpU0`), apply the `H¹₀`-compactness theorem `rellich_kondrachov`, and
  restrict back to `B` (the `L²(B)`-distance is dominated by the `L²(U')`-distance).
* `Sobolev.poincare_mean_zero_ball`: `‖u‖_{L²(B)} ≤ C Σᵢ ‖∂ᵢu‖_{L²(B)}` for `u ∈ H¹(B)` with
  `∫_B u = 0`; by contradiction from compactness: a normalized minimizing sequence converges in
  `L²` to a limit with zero weak gradient, hence constant (`WkpU.exists_ae_eq_const_of_weakDeriv_zero`
  on the connected ball), hence zero by the mean-zero condition, contradicting `‖·‖_{L²} = 1`.
* `Sobolev.poincare_wirtinger_ball`: **Poincaré–Wirtinger**
  `‖u − ⨍_B u‖_{L²(B)} ≤ C Σᵢ ‖∂ᵢu‖_{L²(B)}` for all `u ∈ H¹(B)`.
* `Sobolev.tendsto_toLp_of_weak_ball`: a weakly convergent sequence in `H¹(B)` converges strongly
  in `L²(B)` (weak convergence in `H¹` is expressed through the `L²`-pairings of the function and
  its weak derivatives).

The gradient norm is written as `Σᵢ ‖∂ᵢu‖_{L²(B)}` (`WkpU.derivtoLp u 1 le_rfl (fun _ => i)`),
which is equivalent to `‖∇u‖_{L²(B)} = (Σᵢ ‖∂ᵢu‖²)^{1/2}` up to the factor `√d`.
-/

open MeasureTheory ENNReal Filter Topology Set
open scoped InnerProductSpace

namespace Sobolev

variable {d : ℕ+}

/-! ## Auxiliary `Lp` bookkeeping -/

theorem WkpU.dist_toLp_eq {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (f g : WkpU d k p U hU) :
    dist (WkpU.toLp f) (WkpU.toLp g)
      = (eLpNorm (⇑(f - g) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [dist_eq_norm, ← WkpU.toLp_sub, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (WkpU.memLp (f - g)).coeFn_toLp

theorem WkpU.norm_toLp_eq_toReal {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (f : WkpU d k p U hU) :
    ‖WkpU.toLp f‖ = (eLpNorm (⇑f : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (WkpU.memLp f).coeFn_toLp

theorem WkpU.norm_derivtoLp_eq_toReal {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (f : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖WkpU.derivtoLp f n hn s‖
      = (eLpNorm (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (WkpU.weakDeriv_memLp f n hn s).coeFn_toLp

/-! ## Rellich–Kondrachov on the ball -/

/-- **Rellich–Kondrachov compactness for `H¹(B)`**, `B = (-1,1)ᵈ` the sup-norm unit ball: every
bounded sequence in `H¹(B)` has a subsequence whose `L²(B)`-projections converge in `L²(B)`. -/
theorem rellich_kondrachov_ball
    (u : ℕ → HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (m : ℕ → ℕ) (a : Lp ℝ 2 (μU d (Metric.ball (0 : Fin d → ℝ) 1))), StrictMono m ∧
      Tendsto (fun j => WkpU.toLp (u (m j))) atTop (𝓝 a) := by
  obtain ⟨CE, hCE0, hE⟩ := exists_extension_ball (d := d) (p := 2)
  choose E hE_ae hE_zero hE_norm using hE
  have hU' : IsOpen (Metric.ball (0 : Fin d → ℝ) 5) := Metric.isOpen_ball
  have hU'b : Bornology.IsBounded (Metric.ball (0 : Fin d → ℝ) 5) := Metric.isBounded_ball
  have hρU : Metric.closedBall (0 : Fin d → ℝ) (3 + 1) ⊆ Metric.ball 0 5 :=
    Metric.closedBall_subset_ball (by norm_num)
  set w : ℕ → H1U0 d (Metric.ball (0 : Fin d → ℝ) 5) hU' := fun n =>
    ⟨WkpU.restrict hU' (E (u n)),
      restrict_mem_WkpU0 hU' ENNReal.ofNat_ne_top (E (u n)) (hE_zero (u n)) hρU⟩ with hw
  have hwbdd : ∀ n, ‖w n‖ ≤ CE * C := fun n => by
    calc ‖w n‖ = ‖WkpU.restrict hU' (E (u n))‖ := rfl
      _ ≤ ‖E (u n)‖ := WkpU.norm_restrict_le hU' _
      _ ≤ CE * ‖u n‖ := hE_norm (u n)
      _ ≤ CE * C := mul_le_mul_of_nonneg_left (hbdd n) hCE0
  obtain ⟨m, a', hm, ha'⟩ := rellich_kondrachov hU'b w hwbdd
  have hsub : Metric.ball (0 : Fin d → ℝ) 1 ⊆ Metric.ball 0 5 :=
    Metric.ball_subset_ball (by norm_num)
  have hdist : ∀ j l, dist (WkpU.toLp (u j)) (WkpU.toLp (u l))
      ≤ dist (WkpU.toLp (w j).val) (WkpU.toLp (w l).val) := by
    intro j l
    rw [WkpU.dist_toLp_eq, WkpU.dist_toLp_eq]
    refine ENNReal.toReal_mono (WkpU.memLp _).eLpNorm_lt_top.ne ?_
    have hae : (⇑(u j - u l) : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d (Metric.ball 0 1)] ⇑((w j).val - (w l).val) := by
      have h1 := WkpU.coeFn_sub' (u j) (u l)
      have h2 := ae_mono (Measure.restrict_mono hsub le_rfl)
        (WkpU.coeFn_sub' (w j).val (w l).val)
      have h3 := ae_mono (Measure.restrict_mono hsub le_rfl) (WkpU.restrict_coe hU' (E (u j)))
      have h4 := ae_mono (Measure.restrict_mono hsub le_rfl) (WkpU.restrict_coe hU' (E (u l)))
      filter_upwards [h1, h2, h3, h4, hE_ae (u j), hE_ae (u l)] with x hx1 hx2 hx3 hx4 hx5 hx6
      rw [hx1, hx2]
      show (u j : (Fin d → ℝ) → ℝ) x - (u l : (Fin d → ℝ) → ℝ) x
        = (WkpU.restrict hU' (E (u j)) : (Fin d → ℝ) → ℝ) x
          - (WkpU.restrict hU' (E (u l)) : (Fin d → ℝ) → ℝ) x
      rw [hx3, hx4, hx5, hx6]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have hcauchy : CauchySeq (fun j => WkpU.toLp (u (m j))) := by
    have hc' : CauchySeq (fun j => WkpU.toLp (w (m j)).val) := ha'.cauchySeq
    rw [Metric.cauchySeq_iff] at hc' ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc' ε hε
    exact ⟨N, fun j hj l hl => lt_of_le_of_lt (hdist (m j) (m l)) (hN j hj l hl)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨m, a, hm, ha⟩

/-! ## Poincaré–Wirtinger on the ball -/

theorem WkpU.derivtoLp_smul {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (c : ℝ) (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (c • u) n hn s = c • WkpU.derivtoLp u n hn s := by
  simp only [WkpU.derivtoLp]
  apply Lp.ext
  filter_upwards [(WkpU.weakDeriv_memLp (c • u) n hn s).coeFn_toLp,
    (WkpU.weakDeriv_memLp u n hn s).coeFn_toLp,
    Lp.coeFn_smul c ((WkpU.weakDeriv_memLp u n hn s).toLp _),
    WkpU.weakDeriv_smul c u n hn s] with x h1 h2 h3 h4
  simp only [h3, Pi.smul_apply, smul_eq_mul, h1, h4, h2]

theorem WkpU.derivtoLp_eq_zero_of_ae {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d)
    (h : (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] 0) :
    WkpU.derivtoLp u n hn s = 0 := by
  apply Lp.ext
  filter_upwards [(WkpU.weakDeriv_memLp u n hn s).coeFn_toLp, h,
    Lp.coeFn_zero (E := ℝ) (p := p) (μ := μU d U)] with x h1 h2 h3
  simp only [WkpU.derivtoLp] at h1 ⊢
  rw [h1, h2, h3]

/-- **Poincaré inequality for mean-zero functions on the ball**: there is `C ≥ 0` with
`‖u‖_{L²(B)} ≤ C Σᵢ ‖∂ᵢu‖_{L²(B)}` for all `u ∈ H¹(B)` with `∫_B u = 0`. -/
theorem poincare_mean_zero_ball :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
      ∫ x, (u : (Fin d → ℝ) → ℝ) x ∂(μU d (Metric.ball 0 1)) = 0 →
      ‖WkpU.toLp u‖ ≤ C * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ := by
  set B : Set (Fin d → ℝ) := Metric.ball 0 1 with hBdef
  have hBo : IsOpen B := Metric.isOpen_ball
  haveI : IsFiniteMeasure (μU d B) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  by_contra hcon
  push Not at hcon
  have hsel : ∀ n : ℕ, ∃ u : HkU d 1 B hBo, ∫ x, (u : (Fin d → ℝ) → ℝ) x ∂(μU d B) = 0 ∧
      ((n : ℝ) + 1) * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ < ‖WkpU.toLp u‖ :=
    fun n => hcon ((n : ℝ) + 1) (by positivity)
  choose u hu0 hu using hsel
  set lam : ℕ → ℝ := fun n => ‖WkpU.toLp (u n)‖ with hlam
  have hsum_nn : ∀ n, 0 ≤ ∑ i : Fin d, ‖WkpU.derivtoLp (u n) 1 le_rfl (fun _ => i)‖ := fun n =>
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hlam_pos : ∀ n, 0 < lam n := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (hsum_nn n)) (hu n)
  -- normalization
  set v : ℕ → HkU d 1 B hBo := fun n => (lam n)⁻¹ • u n with hv
  have hv_toLp : ∀ n, WkpU.toLp (v n) = (lam n)⁻¹ • WkpU.toLp (u n) := fun n =>
    WkpU.toLp_smul _ _
  have hv_norm : ∀ n, ‖WkpU.toLp (v n)‖ = 1 := fun n => by
    rw [hv_toLp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hlam_pos n)]
    exact inv_mul_cancel₀ (hlam_pos n).ne'
  have hv_deriv : ∀ n (i : Fin d), WkpU.derivtoLp (v n) 1 le_rfl (fun _ => i)
      = (lam n)⁻¹ • WkpU.derivtoLp (u n) 1 le_rfl (fun _ => i) := fun n i =>
    WkpU.derivtoLp_smul _ _ _ _ _
  have hv_dsum : ∀ n, ∑ i : Fin d, ‖WkpU.derivtoLp (v n) 1 le_rfl (fun _ => i)‖
      ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ∑ i : Fin d, ‖WkpU.derivtoLp (v n) 1 le_rfl (fun _ => i)‖
        = (lam n)⁻¹ * ∑ i : Fin d, ‖WkpU.derivtoLp (u n) 1 le_rfl (fun _ => i)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv_deriv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hlam_pos n)]
    rw [e, inv_mul_eq_div, div_le_div_iff₀ (hlam_pos n) hn, one_mul, mul_comm]
    exact (hu n).le
  have hv_int : ∀ n, ∫ x, (v n : (Fin d → ℝ) → ℝ) x ∂(μU d B) = 0 := fun n => by
    rw [integral_congr_ae (WkpU.coeFn_smul _ _)]
    simp only [smul_eq_mul]
    rw [integral_const_mul, hu0 n, mul_zero]
  have hv_bdd : ∀ n, ‖v n‖ ≤ 2 := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖v n‖ ≤ (eLpNorm (⇑(v n) : (Fin d → ℝ) → ℝ) 2 (μU d B)).toReal
          + ∑ i, (eLpNorm (WkpU.weakDeriv (v n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) 2
            (μU d B)).toReal := WkpU.norm_le_eLpNorm_add_sum (v n)
      _ = ‖WkpU.toLp (v n)‖ + ∑ i, ‖WkpU.derivtoLp (v n) 1 le_rfl (fun _ => i)‖ := by
          rw [WkpU.norm_toLp_eq_toReal]
          congr 1
          exact Finset.sum_congr rfl fun i _ => (WkpU.norm_derivtoLp_eq_toReal _ _ _ _).symm
      _ ≤ 1 + 1 := by
          refine add_le_add (hv_norm n).le ((hv_dsum n).trans ?_)
          rw [div_le_one hn]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      _ = 2 := by norm_num
  -- compactness
  obtain ⟨m, a, hm, ha⟩ := rellich_kondrachov_ball v hv_bdd
  have ha_norm : ‖a‖ = 1 := by
    have h1 : Tendsto (fun j => ‖WkpU.toLp (v (m j))‖) atTop (𝓝 ‖a‖) :=
      (continuous_norm.tendsto a).comp ha
    simp only [hv_norm] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- the derivatives tend to zero
  have hderiv0 : ∀ s : Fin 1 → Fin d,
      Tendsto (fun j => WkpU.derivtoLp (v (m j)) 1 le_rfl s) atTop (𝓝 0) := by
    intro s
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have e : WkpU.derivtoLp (v (m j)) 1 le_rfl s
        = WkpU.derivtoLp (v (m j)) 1 le_rfl (fun _ => s 0) :=
      (congrArg _ (fin_one_fun_eq s)).symm
    rw [e]
    calc ‖WkpU.derivtoLp (v (m j)) 1 le_rfl (fun _ => s 0)‖
        ≤ ∑ i : Fin d, ‖WkpU.derivtoLp (v (m j)) 1 le_rfl (fun _ => i)‖ :=
          Finset.single_le_sum (f := fun i => ‖WkpU.derivtoLp (v (m j)) 1 le_rfl (fun _ => i)‖)
            (fun i _ => norm_nonneg _) (Finset.mem_univ (s 0))
      _ ≤ 1 / ((m j : ℝ) + 1) := hv_dsum (m j)
      _ ≤ 1 / ((j : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hm.le_apply)
  -- the limit has vanishing weak gradient
  have hid : ∀ (n : ℕ+) (hn : n ≤ 1) (s : Fin n → Fin d), ∀ ψ ∈ Cc_inftyU d B,
      ∫ x, (a : (Fin d → ℝ) → ℝ) x • (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂(μU d B)
        = (-1 : ℝ) ^ (n : ℕ) •
          ∫ x, ψ x • ((0 : Lp ℝ 2 (μU d B)) : (Fin d → ℝ) → ℝ) x ∂(μU d B) := by
    intro n hn s ψ hψ
    have hn1 : n = 1 := le_antisymm hn ((PNat.coe_le_coe 1 n).mp n.pos)
    subst hn1
    exact WkpU.ibp_tendsto (fₙ := fun j => v (m j)) a ha 1 hn s 0 (hderiv0 s) ψ hψ
  set aW : HkU d 1 B hBo := ⟨⟨a, Lp.mem_Lp_locU a⟩, WkpU.limit_mem a (fun _ _ _ => 0) hid⟩
    with haW
  have haW_deriv : ∀ i : Fin d,
      (WkpU.weakDeriv aW 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d B] 0 := by
    intro i
    have hIs : IsWeakMultiDerivU B (fun _ : Fin 1 => i) aW.val
        ⟨(0 : Lp ℝ 2 (μU d B)), Lp.mem_Lp_locU 0⟩ := hid 1 le_rfl (fun _ => i)
    exact (WkpU.weakDeriv_ae_eq_of_isWeakMultiDerivU aW i hIs).trans (Lp.coeFn_zero ℝ 2 (μU d B))
  obtain ⟨c, hc⟩ := WkpU.exists_ae_eq_const_of_weakDeriv_zero hBo (Metric.isConnected_ball one_pos) aW
    haW_deriv
  have ha_c : (⇑a : (Fin d → ℝ) → ℝ) =ᵐ[μU d B] fun _ => c := hc
  -- the limit has mean zero
  have hint : ∫ x, (a : (Fin d → ℝ) → ℝ) x ∂(μU d B) = 0 := by
    set one : Lp ℝ 2 (μU d B) :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μU d B) univ) (1 : ℝ) with hone
    have h1 : Tendsto (fun j => ⟪one, WkpU.toLp (v (m j))⟫_ℝ) atTop (𝓝 ⟪one, a⟫_ℝ) :=
      ((continuous_const.inner continuous_id).tendsto a).comp ha
    have h2 : ∀ j, ⟪one, WkpU.toLp (v (m j))⟫_ℝ = 0 := fun j => by
      have hcoe : (⇑(WkpU.toLp (v (m j))) : (Fin d → ℝ) → ℝ) =ᵐ[μU d B] ⇑(v (m j)) :=
        (WkpU.memLp (v (m j))).coeFn_toLp
      rw [hone, L2.inner_indicatorConstLp_one, setIntegral_univ, integral_congr_ae hcoe]
      exact hv_int _
    simp only [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    rwa [hone, L2.inner_indicatorConstLp_one, setIntegral_univ] at h3
  have hvol : 0 < (μU d B).real univ := by
    rw [μU, measureReal_restrict_apply_univ, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
      measure_ball_lt_top.ne
  have hc0 : c = 0 := by
    have h : ∫ x, (a : (Fin d → ℝ) → ℝ) x ∂(μU d B) = (μU d B).real univ * c := by
      rw [integral_congr_ae ha_c, integral_const, smul_eq_mul]
    rw [hint] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact absurd h' hvol.ne'
    · exact h'
  have ha0 : a = 0 := by
    apply Lp.ext
    refine ha_c.trans ?_
    rw [hc0]
    exact (Lp.coeFn_zero ℝ 2 (μU d B)).symm
  rw [ha0, norm_zero] at ha_norm
  exact zero_ne_one ha_norm

/-- **Poincaré–Wirtinger inequality on the ball**: there is `C ≥ 0` with
`‖u − ⨍_B u‖_{L²(B)} ≤ C Σᵢ ‖∂ᵢu‖_{L²(B)}` for all `u ∈ H¹(B)`, `B = (-1,1)ᵈ`. -/
theorem poincare_wirtinger_ball :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
      (eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball 0 1))) 2 (μU d (Metric.ball 0 1))).toReal
        ≤ C * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ := by
  obtain ⟨C, hC0, hC⟩ := poincare_mean_zero_ball (d := d)
  refine ⟨C, hC0, fun u => ?_⟩
  set B : Set (Fin d → ℝ) := Metric.ball 0 1 with hBdef
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBb : Bornology.IsBounded B := Metric.isBounded_ball
  haveI : IsFiniteMeasure (μU d B) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hvol : 0 < (μU d B).real univ := by
    rw [μU, measureReal_restrict_apply_univ, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
      measure_ball_lt_top.ne
  set c : ℝ := ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d B) with hc
  set one : HkU d 1 B hBo := constClassP hBo hBb 2 1 with hone
  set w : HkU d 1 B hBo := u - c • one with hw
  have hw_coe : (⇑w : (Fin d → ℝ) → ℝ) =ᵐ[μU d B] fun x => (u : (Fin d → ℝ) → ℝ) x - c := by
    filter_upwards [WkpU.coeFn_sub' u (c • one), WkpU.coeFn_smul c one,
      constClassP_coe hBo hBb 2 (1 : ℝ)] with x h1 h2 h3
    rw [h1, h2, smul_eq_mul]
    show (u : (Fin d → ℝ) → ℝ) x - c * (one : (Fin d → ℝ) → ℝ) x = _
    rw [h3, mul_one]
  have hw_int : ∫ x, (w : (Fin d → ℝ) → ℝ) x ∂(μU d B) = 0 := by
    rw [integral_congr_ae hw_coe,
      integral_sub ((WkpU.memLp u).integrable one_le_two) (integrable_const c), integral_const,
      smul_eq_mul, hc, average_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul,
      sub_self]
  have hw_deriv : ∀ i : Fin d, WkpU.derivtoLp w 1 le_rfl (fun _ => i)
      = WkpU.derivtoLp u 1 le_rfl (fun _ => i) := by
    intro i
    have h1 : WkpU.derivtoLp w 1 le_rfl (fun _ => i)
        = WkpU.derivtoLp u 1 le_rfl (fun _ => i) - WkpU.derivtoLp (c • one) 1 le_rfl (fun _ => i) :=
      WkpU.derivToLp_sub u (c • one) 1 le_rfl _
    have h2 : WkpU.derivtoLp (c • one) 1 le_rfl (fun _ => i)
        = c • WkpU.derivtoLp one 1 le_rfl (fun _ => i) := WkpU.derivtoLp_smul c one 1 le_rfl _
    have h3 : WkpU.derivtoLp one 1 le_rfl (fun _ => i) = 0 :=
      WkpU.derivtoLp_eq_zero_of_ae one 1 le_rfl (fun _ => i) (constClassP_weakDeriv hBo hBb 2 1 i)
    rw [h1, h2, h3, smul_zero, sub_zero]
  have h := hC w hw_int
  rw [WkpU.norm_toLp_eq_toReal, eLpNorm_congr_ae hw_coe] at h
  simp only [hw_deriv] at h
  exact h

/-! ## Weak convergence in `H¹(B)` implies strong convergence in `L²(B)` -/

/-- A sequence bounded in `H¹(B)` whose `L²`-projections converge weakly in `L²(B)` converges
strongly in `L²(B)` (Rellich–Kondrachov + uniqueness of weak limits). -/
theorem tendsto_toLp_of_weak_ball
    (u : ℕ → HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) (a : Lp ℝ 2 (μU d (Metric.ball (0 : Fin d → ℝ) 1)))
    (hweak : ∀ g : Lp ℝ 2 (μU d (Metric.ball (0 : Fin d → ℝ) 1)),
      Tendsto (fun n => ⟪WkpU.toLp (u n), g⟫_ℝ) atTop (𝓝 ⟪a, g⟫_ℝ)) :
    Tendsto (fun n => WkpU.toLp (u n)) atTop (𝓝 a) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, b, hms, hb⟩ := rellich_kondrachov_ball (fun n => u (ns n)) (fun n => hbdd (ns n))
  have hba : b = a := by
    refine ext_inner_right ℝ fun g => ?_
    have h1 : Tendsto (fun j => ⟪WkpU.toLp (u (ns (ms j))), g⟫_ℝ) atTop (𝓝 ⟪b, g⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto b).comp hb
    have h2 : Tendsto (fun j => ⟪WkpU.toLp (u (ns (ms j))), g⟫_ℝ) atTop (𝓝 ⟪a, g⟫_ℝ) :=
      (hweak g).comp (hns.comp hms.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  exact ⟨ms, hba ▸ hb⟩

/-! ## The Euclidean gradient norm -/

/-- `|∂ᵢu| ≤ |∇u|` pointwise, hence in `L²`. -/
theorem eLpNorm_weakDeriv_le_eLpNorm_grad {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : HkU d 1 U hU) (i : Fin d) :
    eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) 2 (μU d U)
      ≤ eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
          ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2)) 2 (μU d U) := by
  refine eLpNorm_mono_real fun x => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum
    (f := fun j => ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- `|∇u| ≤ Σᵢ |∂ᵢu|` pointwise, so `|∇u| ∈ L²(U)`. -/
theorem eLpNorm_grad_ne_top {U : Set (Fin d → ℝ)} {hU : IsOpen U} (u : HkU d 1 U hU) :
    eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
        ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2)) 2 (μU d U) ≠ ⊤ := by
  have h1 : eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
        ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2)) 2 (μU d U)
      ≤ eLpNorm (∑ j : Fin d, fun x =>
          |(WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x|) 2 (μU d U) := by
    refine eLpNorm_mono_real fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Finset.sum_apply]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
    have := Finset.sum_sq_le_sq_sum_of_nonneg
      (f := fun j => |(WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x|)
      (s := Finset.univ) (fun j _ => abs_nonneg _)
    simpa [sq_abs] using this
  have h2 : eLpNorm (∑ j : Fin d, fun x =>
      |(WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x|) 2 (μU d U)
      ≤ ∑ j : Fin d, eLpNorm (fun x =>
        |(WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x|) 2 (μU d U) :=
    eLpNorm_sum_le (fun j _ =>
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)).aestronglyMeasurable.norm) one_le_two
  refine ne_top_of_le_ne_top ?_ (h1.trans h2)
  refine (ENNReal.sum_lt_top.mpr fun j _ => ?_).ne
  have := (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)).norm.eLpNorm_lt_top
  simpa [Real.norm_eq_abs] using this

/-- **Poincaré–Wirtinger with the Euclidean gradient norm**: there is `C > 0` with
`‖u − ⨍_B u‖_{L²(B)} ≤ C ‖ |∇u| ‖_{L²(B)}`, `|∇u| = (Σᵢ (∂ᵢu)²)^{1/2}`, for all `u ∈ H¹(B)`
(from `poincare_wirtinger_ball` and `|∂ᵢu| ≤ |∇u|`). -/
theorem poincare_wirtinger_ball_grad :
    ∃ C : ℝ, 0 < C ∧ ∀ u : HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
      (eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x
          - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d (Metric.ball 0 1))) 2 (μU d (Metric.ball 0 1))).toReal
        ≤ C * (eLpNorm (fun x => Real.sqrt (∑ i : Fin d,
            ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2))
            2 (μU d (Metric.ball 0 1))).toReal := by
  obtain ⟨C, hC0, hC⟩ := poincare_wirtinger_ball (d := d)
  refine ⟨(C + 1) * d, by positivity, fun u => ?_⟩
  have hGfin := eLpNorm_grad_ne_top u
  have hterm : ∀ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖
      ≤ (eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
          ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2))
          2 (μU d (Metric.ball 0 1))).toReal := fun i => by
    refine (WkpU.norm_derivtoLp_eq_toReal u 1 le_rfl (fun _ => i)).le.trans ?_
    exact ENNReal.toReal_mono hGfin (eLpNorm_weakDeriv_le_eLpNorm_grad u i)
  set G := (eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
      ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2))
      2 (μU d (Metric.ball 0 1))).toReal with hG
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  calc _ ≤ C * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ := hC u
    _ ≤ C * ∑ _i : Fin d, G := by
        gcongr with i
        exact hterm i
    _ = C * d * G := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (C + 1) * d * G := by gcongr; linarith

end Sobolev
