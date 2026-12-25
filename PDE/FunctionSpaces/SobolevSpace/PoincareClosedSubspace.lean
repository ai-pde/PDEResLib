import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp
import PDE.Inequalities.RellichKondrachovBall

/-!
# Generalized Poincaré inequality on a closed subspace of `H¹(Ω)`

Let `Ω ⊆ ℝᵈ` be a connected open set on which the embedding `H¹(Ω) ↪ L²(Ω)` is compact
(every bounded sequence in `H¹(Ω)` has a subsequence whose `L²` projections converge), and let
`V ⊆ H¹(Ω)` be a closed subspace containing no nonzero constant function. Then there is a
constant `C` with `∫_Ω |u|² ≤ C ∫_Ω |∇u|²` for every `u ∈ V`
(`Sobolev.exists_poincare_const_of_closed_subspace`).

The proof is the classical contradiction argument: a sequence `u_j ∈ V` violating the
inequality is normalized to `‖u_j‖_{L²} = 1`, `‖∇u_j‖_{L²}² < 1/(j+1)`; it is bounded in `H¹`, so
by the compact embedding a subsequence converges in `L²`; since the gradients tend to `0` the
subsequence is Cauchy in `H¹`, hence converges in `H¹` to some `v ∈ V` (closedness) with
`‖v‖_{L²} = 1` and `∇v = 0`. On a connected open set, `∇v = 0` forces `v` to be a.e. constant
(`Sobolev.WkpU.exists_ae_eq_const_of_weakDeriv_zero`), and `V` contains no nonzero constant,
so `v = 0`, contradicting `‖v‖_{L²} = 1`.

The file also records elementary facts about the component projections
`WkpU.toLp`, `WkpU.derivtoLp` (their norms as `L^p` norms, `1`-Lipschitz continuity, and the
bound `‖g‖_{W^{1,p}} ≤ ‖g‖_p + ∑ᵢ ‖∂ᵢg‖_p`).
-/

open MeasureTheory ENNReal Filter Topology

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section Components

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- `‖toLp g‖ = ‖g‖_{L^p}`. -/
theorem WkpU.norm_toLp_eq (g : WkpU d k p U hU) :
    ‖WkpU.toLp g‖ = (eLpNorm (g : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def, WkpU.toLp, eLpNorm_congr_ae (WkpU.memLp g).coeFn_toLp]

omit [Fact (1 ≤ p)] in
/-- `‖derivtoLp g n hn s‖ = ‖D^s g‖_{L^p}`. -/
theorem WkpU.norm_derivtoLp_eq (g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖WkpU.derivtoLp g n hn s‖ =
      (eLpNorm (WkpU.weakDeriv g n hn s : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def, WkpU.derivtoLp, eLpNorm_congr_ae (WkpU.weakDeriv_memLp g n hn s).coeFn_toLp]

/-- `‖g‖_{W^{1,p}} ≤ ‖g‖_p + ∑ᵢ ‖∂ᵢg‖_p` in terms of the `Lp` projections. -/
theorem WkpU.norm_le_norm_toLp_add_sum (g : WkpU d 1 p U hU) :
    ‖g‖ ≤ ‖WkpU.toLp g‖ + ∑ i, ‖WkpU.derivtoLp g 1 le_rfl (fun _ => i)‖ := by
  have h := WkpU.norm_le_eLpNorm_add_sum g
  rw [← WkpU.norm_toLp_eq] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun i _ => (WkpU.norm_derivtoLp_eq g 1 le_rfl (fun _ => i)).symm

/-- `toLp : W^{k,p}(U) → L^p(U)` is `1`-Lipschitz. -/
theorem WkpU.lipschitzWith_toLp :
    LipschitzWith 1 (WkpU.toLp : WkpU d k p U hU → Lp ℝ p (μU d U)) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← WkpU.toLp_sub]
    exact WkpU.norm_toLp_le (f - g)

/-- `toLp : W^{k,p}(U) → L^p(U)` is continuous. -/
theorem WkpU.continuous_toLp :
    Continuous (WkpU.toLp : WkpU d k p U hU → Lp ℝ p (μU d U)) :=
  WkpU.lipschitzWith_toLp.continuous

/-- `derivtoLp · n hn s : W^{k,p}(U) → L^p(U)` is `1`-Lipschitz. -/
theorem WkpU.lipschitzWith_derivtoLp (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    LipschitzWith 1 (fun g : WkpU d k p U hU => WkpU.derivtoLp g n hn s) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← WkpU.derivToLp_sub]
    exact WkpU.norm_derivtoLp_le (f - g) n hn s

/-- `derivtoLp · n hn s : W^{k,p}(U) → L^p(U)` is continuous. -/
theorem WkpU.continuous_derivtoLp (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    Continuous (fun g : WkpU d k p U hU => WkpU.derivtoLp g n hn s) :=
  (WkpU.lipschitzWith_derivtoLp n hn s).continuous

omit [Fact (1 ≤ p)] in
/-- If the `Lp` projection of a weak derivative vanishes, the weak derivative is a.e. zero. -/
theorem WkpU.weakDeriv_ae_zero_of_derivtoLp_eq_zero (g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k)
    (s : Fin n → Fin d) (h : WkpU.derivtoLp g n hn s = 0) :
    (WkpU.weakDeriv g n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] 0 := by
  have h1 := (WkpU.weakDeriv_memLp g n hn s).coeFn_toLp
  rw [show (WkpU.weakDeriv_memLp g n hn s).toLp _ = WkpU.derivtoLp g n hn s from rfl, h] at h1
  exact h1.symm.trans (Lp.coeFn_zero _ _ _)

omit [Fact (1 ≤ p)] in
/-- If `g = 0` a.e., then `toLp g = 0`. -/
theorem WkpU.toLp_eq_zero_of_ae_zero (g : WkpU d k p U hU)
    (h : (g : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] 0) : WkpU.toLp g = 0 :=
  Lp.ext (((WkpU.memLp g).coeFn_toLp.trans h).trans (Lp.coeFn_zero _ _ _).symm)

end Components

/-- **Compact embedding `H¹(U) ↪ L²(U)`** (as a hypothesis): every bounded sequence in
`H¹(U)` has a subsequence whose `L²` projections converge in `L²(U)`. -/
def CompactEmbeddingH1L2 (U : Set (Fin d → ℝ)) (hU : IsOpen U) : Prop :=
  ∀ v : ℕ → WkpU d 1 2 U hU, (∃ M : ℝ, ∀ j, ‖v j‖ ≤ M) →
    ∃ (g : Lp ℝ 2 (μU d U)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => WkpU.toLp (v (φ j))) atTop (𝓝 g)

/-- **Generalized Poincaré inequality on a closed subspace.** Let `U ⊆ ℝᵈ` be a connected open
set with compact embedding `H¹(U) ↪ L²(U)`, and let `V ⊆ H¹(U)` be a closed subspace containing
no nonzero constant function. Then there is `C` with `∫_U |u|² ≤ C ∫_U |∇u|²`, i.e.
`‖u‖²_{L²} ≤ C ∑ᵢ ‖∂ᵢu‖²_{L²}`, for every `u ∈ V`. -/
theorem exists_poincare_const_of_closed_subspace (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) (V : Submodule ℝ (WkpU d 1 2 U hU))
    (hVc : IsClosed (V : Set (WkpU d 1 2 U hU)))
    (hV0 : ∀ u ∈ V, ∀ c : ℝ, ((u : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => c) → c = 0) :
    ∃ C : ℝ, ∀ u ∈ V,
      ‖WkpU.toLp u‖ ^ 2 ≤ C * ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
  by_contra hcon
  push_neg at hcon
  choose u hu using fun j : ℕ => hcon ((j : ℝ) + 1)
  set G : WkpU d 1 2 U hU → ℝ :=
    fun w => ∑ i, ‖WkpU.derivtoLp w 1 le_rfl (fun _ => i)‖ ^ 2 with hG
  have hG_nonneg : ∀ w, 0 ≤ G w := fun w => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hG_single : ∀ w i, ‖WkpU.derivtoLp w 1 le_rfl (fun _ => i)‖ ^ 2 ≤ G w := fun w i =>
    Finset.single_le_sum (f := fun i => ‖WkpU.derivtoLp w 1 le_rfl (fun _ => i)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  -- the violating sequence has nonzero `L²` norm
  have hnorm_pos : ∀ j, 0 < ‖WkpU.toLp (u j)‖ := fun j => by
    have h := (hu j).2
    have h0 : 0 ≤ ((j : ℝ) + 1) * G (u j) := mul_nonneg (by positivity) (hG_nonneg _)
    have h2 : 0 < ‖WkpU.toLp (u j)‖ ^ 2 := lt_of_le_of_lt h0 h
    rcases (norm_nonneg (WkpU.toLp (u j))).lt_or_eq with h3 | h3
    · exact h3
    · rw [← h3] at h2; simp at h2
  -- normalize in `L²`
  set v : ℕ → WkpU d 1 2 U hU := fun j => (‖WkpU.toLp (u j)‖)⁻¹ • u j with hv
  have hv_mem : ∀ j, v j ∈ V := fun j => V.smul_mem _ (hu j).1
  have hv_norm : ∀ j, ‖WkpU.toLp (v j)‖ = 1 := fun j => by
    simp only [hv]
    rw [WkpU.toLp_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnorm_pos j).ne']
  have hv_deriv : ∀ j i, WkpU.derivtoLp (v j) 1 le_rfl (fun _ => i) =
      (‖WkpU.toLp (u j)‖)⁻¹ • WkpU.derivtoLp (u j) 1 le_rfl (fun _ => i) := fun j i =>
    WkpU.derivtoLp_smul _ _ _ _ _
  have hv_G : ∀ j, G (v j) < 1 / ((j : ℝ) + 1) := fun j => by
    have hpos := hnorm_pos j
    have hj := (hu j).2
    have hGv : G (v j) = (‖WkpU.toLp (u j)‖ ^ 2)⁻¹ * G (u j) := by
      simp only [hG, hv_deriv, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow, Finset.mul_sum]
    rw [hGv, lt_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div,
      div_lt_one (by positivity)]
    linarith
  -- bounded in `H¹`
  have hv_bdd : ∀ j, ‖v j‖ ≤ 1 + d := fun j => by
    refine (WkpU.norm_le_norm_toLp_add_sum (v j)).trans ?_
    rw [hv_norm j]
    have h1 : ∀ i, ‖WkpU.derivtoLp (v j) 1 le_rfl (fun _ => i)‖ ≤ 1 := fun i => by
      have h2 : G (v j) ≤ 1 := (hv_G j).le.trans (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ((hG_single _ i).trans h2)
    calc 1 + ∑ i, ‖WkpU.derivtoLp (v j) 1 le_rfl (fun _ => i)‖
        ≤ 1 + ∑ _i : Fin d, (1 : ℝ) := by gcongr with i; exact h1 i
      _ = 1 + d := by simp
  -- compact embedding: `L²`-convergent subsequence
  obtain ⟨g, φ, hφ, hg⟩ := hcpt v ⟨1 + d, hv_bdd⟩
  set w : ℕ → WkpU d 1 2 U hU := fun j => v (φ j) with hw
  have hw_mem : ∀ j, w j ∈ V := fun j => hv_mem _
  have hw_norm : ∀ j, ‖WkpU.toLp (w j)‖ = 1 := fun j => hv_norm _
  have hw_G : Tendsto (fun j => G (w j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => hG_nonneg _) (fun j => (hv_G (φ j)).le.trans ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hj : (j : ℝ) + 1 ≤ (φ j : ℝ) + 1 := by
      have := hφ.id_le j
      have : (j : ℝ) ≤ φ j := by exact_mod_cast this
      linarith
    exact one_div_le_one_div_of_le (by positivity) hj
  have hw_deriv : ∀ i, Tendsto (fun j => WkpU.derivtoLp (w j) 1 le_rfl (fun _ => i)) atTop
      (𝓝 0) := fun i => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ j, ‖WkpU.derivtoLp (w j) 1 le_rfl (fun _ => i)‖ ≤ Real.sqrt (G (w j)) :=
      fun j => Real.le_sqrt_of_sq_le (hG_single _ i)
    refine squeeze_zero (fun j => norm_nonneg _) h1 ?_
    have := hw_G.sqrt
    simpa using this
  -- Cauchy in `H¹`
  have hw_cauchy : CauchySeq w := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hbound : ∀ q : ℕ × ℕ, dist (w q.1) (w q.2) ≤
        dist (WkpU.toLp (w q.1)) (WkpU.toLp (w q.2)) +
          ∑ i, (‖WkpU.derivtoLp (w q.1) 1 le_rfl (fun _ => i)‖ +
            ‖WkpU.derivtoLp (w q.2) 1 le_rfl (fun _ => i)‖) := fun q => by
      rw [dist_eq_norm, dist_eq_norm, ← WkpU.toLp_sub]
      refine (WkpU.norm_le_norm_toLp_add_sum (w q.1 - w q.2)).trans ?_
      gcongr with i
      refine le_trans (le_of_eq (congrArg norm (WkpU.derivToLp_sub (w q.1) (w q.2) 1 _ _)))
        (norm_sub_le _ _)
    have hg_c : Tendsto (fun q : ℕ × ℕ => dist (WkpU.toLp (w q.1)) (WkpU.toLp (w q.2))) atTop
        (𝓝 0) :=
      cauchySeq_iff_tendsto_dist_atTop_0.mp hg.cauchySeq
    have hD : Tendsto (fun q : ℕ × ℕ => ∑ i, (‖WkpU.derivtoLp (w q.1) 1 le_rfl (fun _ => i)‖ +
        ‖WkpU.derivtoLp (w q.2) 1 le_rfl (fun _ => i)‖)) atTop (𝓝 0) := by
      have h1 : ∀ i : Fin d, Tendsto (fun q : ℕ × ℕ =>
          ‖WkpU.derivtoLp (w q.1) 1 le_rfl (fun _ => i)‖) atTop (𝓝 0) := fun i => by
        rw [← Filter.prod_atTop_atTop_eq]
        exact (tendsto_zero_iff_norm_tendsto_zero.mp (hw_deriv i)).comp tendsto_fst
      have h2 : ∀ i : Fin d, Tendsto (fun q : ℕ × ℕ =>
          ‖WkpU.derivtoLp (w q.2) 1 le_rfl (fun _ => i)‖) atTop (𝓝 0) := fun i => by
        rw [← Filter.prod_atTop_atTop_eq]
        exact (tendsto_zero_iff_norm_tendsto_zero.mp (hw_deriv i)).comp tendsto_snd
      have : Tendsto (fun q : ℕ × ℕ => ∑ i : Fin d,
          (‖WkpU.derivtoLp (w q.1) 1 le_rfl (fun _ => i)‖ +
           ‖WkpU.derivtoLp (w q.2) 1 le_rfl (fun _ => i)‖)) atTop
          (𝓝 (∑ _i : Fin d, ((0 : ℝ) + 0))) :=
        tendsto_finsetSum _ fun i _ => (h1 i).add (h2 i)
      simpa using this
    refine squeeze_zero (fun q => dist_nonneg) hbound ?_
    simpa using hg_c.add hD
  -- the `H¹` limit
  obtain ⟨wlim, hwlim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hwlim_mem : wlim ∈ V := hVc.mem_of_tendsto hwlim (Eventually.of_forall hw_mem)
  have h_toLp : Tendsto (fun j => WkpU.toLp (w j)) atTop (𝓝 (WkpU.toLp wlim)) :=
    (WkpU.continuous_toLp.tendsto _).comp hwlim
  have h_norm : ‖WkpU.toLp wlim‖ = 1 := by
    have h1 : Tendsto (fun j => ‖WkpU.toLp (w j)‖) atTop (𝓝 ‖WkpU.toLp wlim‖) :=
      (continuous_norm.tendsto _).comp h_toLp
    have h2 : Tendsto (fun j => ‖WkpU.toLp (w j)‖) atTop (𝓝 1) := by
      simp only [hw_norm]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have h_deriv : ∀ i, WkpU.derivtoLp wlim 1 le_rfl (fun _ => i) = 0 := fun i =>
    tendsto_nhds_unique
      (((WkpU.continuous_derivtoLp 1 le_rfl (fun _ => i)).tendsto _).comp hwlim) (hw_deriv i)
  have h_ae : ∀ i : Fin d,
      (WkpU.weakDeriv wlim 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] 0 :=
    fun i => WkpU.weakDeriv_ae_zero_of_derivtoLp_eq_zero wlim 1 le_rfl _ (h_deriv i)
  -- zero gradient on a connected set ⇒ constant ⇒ zero
  obtain ⟨c, hc⟩ := Sobolev.WkpU.exists_ae_eq_const_of_weakDeriv_zero hU hUc wlim h_ae
  have hc0 : c = 0 := hV0 wlim hwlim_mem c hc
  have hzero : WkpU.toLp wlim = 0 :=
    WkpU.toLp_eq_zero_of_ae_zero wlim (by filter_upwards [hc] with x hx; rw [hx, hc0]; rfl)
  rw [hzero, norm_zero] at h_norm
  exact zero_ne_one h_norm

end Sobolev
