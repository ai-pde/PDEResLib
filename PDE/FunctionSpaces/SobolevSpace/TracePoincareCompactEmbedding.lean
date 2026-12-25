import PDE.Background.FunctionalAnalysis.WeakConvergenceHilbert
import PDE.FunctionSpaces.SobolevSpace.PoincareCompactEmbedding
import PDE.Equations.Elliptic.NeumannPoincareCompactEmbedding

/-!
# Consequences of the compact embedding `H¹(U) ↪ L²(U)`: trace-controlled Poincaré inequality,
Poincaré–Wirtinger with the Euclidean gradient, weak-to-strong `L²` convergence

Let `U ⊆ ℝᵈ` be a bounded connected open set on which the embedding `H¹(U) ↪ L²(U)` is compact
(`Sobolev.CompactEmbeddingH1L2 U hU`; Rellich–Kondrachov, unconditional for the library's model
ball `B = (-1,1)ᵈ` by `Sobolev.compactEmbeddingH1L2_ball`).

* `Sobolev.exists_poincare_const_of_trace`: **Poincaré inequality with a trace term.** For a
  bounded linear operator `T : H¹(U) →L E` with `T 1 ≠ 0` (e.g. the trace on a boundary piece of
  positive surface measure), there is `C ≥ 0` with
  `‖u‖²_{L²(U)} ≤ C (‖T u‖² + ‖Du‖²_{L²(U)})` for all `u ∈ H¹(U)`.
  Proof by contradiction: a violating sequence normalized to `‖u_j‖_{L²} = 1` has
  `‖T u_j‖² + ‖Du_j‖² < 1/(j+1)`; by compactness a subsequence converges in `L²`, hence (the
  gradients tending to `0`) in `H¹`, to a limit `v` with `‖v‖_{L²} = 1`, `Dv = 0`, `T v = 0`;
  on the connected `U`, `v` is a constant `c`, so `c T 1 = 0` forces `c = 0`, a contradiction.
* `Sobolev.exists_poincare_const_of_closed_subspace_of_one_notMem`: the generalized Poincaré
  inequality on a closed subspace `X ⊆ H¹(U)` with `1 ∉ X` (the hypothesis "`X` contains no
  nonzero constant" of `exists_poincare_const_of_closed_subspace` follows since `X` is a linear
  subspace).
* `Sobolev.poincare_wirtinger_grad_of_compact`: **Poincaré–Wirtinger**
  `‖u − ⨍_U u‖_{L²(U)} ≤ C ‖ |Du| ‖_{L²(U)}`, `|Du| = (Σᵢ (∂ᵢu)²)^{1/2}`, for all `u ∈ H¹(U)`
  (from `Elliptic.poincare_wirtinger_of_compact`).
* `Sobolev.tendsto_toLp_of_weakL2_of_compact` / `tendsto_toLp_of_weakTendsto_of_compact`:
  a sequence bounded in `H¹(U)` whose `L²`-projections converge **weakly in `L²(U)`** converges
  **strongly in `L²(U)`** (compactness plus uniqueness of weak limits).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ## Weak convergence in `L²` of an `H¹`-bounded sequence implies strong convergence -/

/-- A sequence bounded in `H¹(U)` whose `L²`-projections converge weakly in `L²(U)` (tested
against inner products) converges strongly in `L²(U)`, under the compact embedding
`H¹(U) ↪ L²(U)`. -/
theorem tendsto_toLp_of_weakL2_of_compact (hcpt : CompactEmbeddingH1L2 U hU)
    (u : ℕ → HkU d 1 U hU) {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) (a : Lp ℝ 2 (μU d U))
    (hweak : ∀ g : Lp ℝ 2 (μU d U),
      Tendsto (fun n => ⟪WkpU.toLp (u n), g⟫_ℝ) atTop (𝓝 ⟪a, g⟫_ℝ)) :
    Tendsto (fun n => WkpU.toLp (u n)) atTop (𝓝 a) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨b, ms, hms, hb⟩ := hcpt (fun n => u (ns n)) ⟨C, fun n => hbdd (ns n)⟩
  have hba : b = a := by
    refine ext_inner_right ℝ fun g => ?_
    have h1 : Tendsto (fun j => ⟪WkpU.toLp (u (ns (ms j))), g⟫_ℝ) atTop (𝓝 ⟪b, g⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto b).comp hb
    have h2 : Tendsto (fun j => ⟪WkpU.toLp (u (ns (ms j))), g⟫_ℝ) atTop (𝓝 ⟪a, g⟫_ℝ) :=
      (hweak g).comp (hns.comp hms.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  exact ⟨ms, hba ▸ hb⟩

/-- **Weak convergence in `L²(U)` plus an `H¹(U)` bound gives strong convergence in `L²(U)`**
(compact embedding `H¹(U) ↪ L²(U)`): if `‖u_n‖_{H¹} ≤ C` and `u_n ⇀ a` weakly in `L²(U)`
(`WeakConv.WeakTendsto`), then `u_n → a` in `L²(U)`. -/
theorem tendsto_toLp_of_weakTendsto_of_compact (hcpt : CompactEmbeddingH1L2 U hU)
    (u : ℕ → HkU d 1 U hU) {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) (a : Lp ℝ 2 (μU d U))
    (hweak : WeakConv.WeakTendsto (fun n => WkpU.toLp (u n)) a) :
    Tendsto (fun n => WkpU.toLp (u n)) atTop (𝓝 a) :=
  tendsto_toLp_of_weakL2_of_compact hcpt u hbdd a fun g => hweak.tendsto_inner g

/-! ## Generalized Poincaré inequality on a closed subspace not containing `1` -/

/-- **Generalized Poincaré inequality on a closed subspace `X ⊆ H¹(U)` with `1 ∉ X`.** For `U`
bounded, connected, with compact embedding `H¹(U) ↪ L²(U)`, there is `C` with
`‖u‖²_{L²} ≤ C Σᵢ ‖∂ᵢu‖²_{L²}` for every `u ∈ X`. -/
theorem exists_poincare_const_of_closed_subspace_of_one_notMem (hb : Bornology.IsBounded U)
    (hUc : IsConnected U) (hcpt : CompactEmbeddingH1L2 U hU) (X : Submodule ℝ (HkU d 1 U hU))
    (hXc : IsClosed (X : Set (HkU d 1 U hU))) (h1 : Elliptic.oneH1 (hU := hU) hb ∉ X) :
    ∃ C : ℝ, ∀ u ∈ X,
      ‖WkpU.toLp u‖ ^ 2 ≤ C * ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
  refine exists_poincare_const_of_closed_subspace hUc hcpt X hXc fun u hu c hc => ?_
  by_contra hc0
  have hu' : u = c • Elliptic.oneH1 (hU := hU) hb := Elliptic.eq_smul_oneH1_of_ae_eq_const hb hc
  have hone : Elliptic.oneH1 (hU := hU) hb = c⁻¹ • u := by
    rw [hu', smul_smul, inv_mul_cancel₀ hc0, one_smul]
  exact h1 (hone ▸ X.smul_mem c⁻¹ hu)

/-! ## Poincaré–Wirtinger with the Euclidean gradient norm -/

/-- **Poincaré–Wirtinger inequality with the Euclidean gradient norm** under the compact
embedding `H¹(U) ↪ L²(U)`: there is `C > 0` with `‖u − ⨍_U u‖_{L²(U)} ≤ C ‖ |Du| ‖_{L²(U)}`,
`|Du| = (Σᵢ (∂ᵢu)²)^{1/2}`, for all `u ∈ H¹(U)`. -/
theorem poincare_wirtinger_grad_of_compact (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : HkU d 1 U hU,
      (eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d U))
          2 (μU d U)).toReal
        ≤ C * (eLpNorm (fun x => Real.sqrt (∑ i : Fin d,
            ((WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) ^ 2))
            2 (μU d U)).toReal := by
  obtain ⟨C, hC0, hC⟩ := Elliptic.poincare_wirtinger_of_compact hb hUc hcpt
  refine ⟨Real.sqrt (C * d) + 1, by positivity, fun u => ?_⟩
  have key : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A ^ 2 ≤ C * (d * B ^ 2) →
      A ≤ (Real.sqrt (C * d) + 1) * B := by
    intro A B hA hB h
    have h1 : A ^ 2 ≤ (Real.sqrt (C * d) * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have h2 : A ≤ Real.sqrt (C * d) * B :=
      (pow_le_pow_iff_left₀ hA (by positivity) two_ne_zero).mp h1
    nlinarith
  have hGfin := eLpNorm_grad_ne_top u
  have hterm : ∀ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖
      ≤ (eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
          ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2))
          2 (μU d U)).toReal := fun i => by
    refine (WkpU.norm_derivtoLp_eq_toReal u 1 le_rfl (fun _ => i)).le.trans ?_
    exact ENNReal.toReal_mono hGfin (eLpNorm_weakDeriv_le_eLpNorm_grad u i)
  have hE : Elliptic.dirichletEnergy u ≤ d * (eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
      ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2))
      2 (μU d U)).toReal ^ 2 := by
    calc Elliptic.dirichletEnergy u
        = ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := rfl
      _ ≤ ∑ _i : Fin d, (eLpNorm (fun x => Real.sqrt (∑ j : Fin d,
            ((WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x) ^ 2))
            2 (μU d U)).toReal ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hterm i) 2
      _ = _ := by simp
  exact key _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ((hC u).trans (mul_le_mul_of_nonneg_left hE hC0))

/-! ## Poincaré inequality with a trace term -/

/-- **Poincaré inequality with a trace term.** Let `U` be bounded, connected, with compact
embedding `H¹(U) ↪ L²(U)`, and let `T : H¹(U) →L E` be a bounded linear operator (a trace
operator onto a boundary piece) with `T 1 ≠ 0`. Then there is `C ≥ 0` with
`‖u‖²_{L²(U)} ≤ C (‖T u‖² + Σᵢ ‖∂ᵢu‖²_{L²(U)})` for every `u ∈ H¹(U)`. -/
theorem exists_poincare_const_of_trace (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : HkU d 1 U hU →L[ℝ] E) (hT1 : T (Elliptic.oneH1 (hU := hU) hb) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 U hU,
      ‖WkpU.toLp u‖ ^ 2
        ≤ C * (‖T u‖ ^ 2 + ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2) := by
  by_contra hcon
  push Not at hcon
  choose u hu using fun j : ℕ => hcon ((j : ℝ) + 1) (by positivity)
  set G : HkU d 1 U hU → ℝ :=
    fun w => ∑ i, ‖WkpU.derivtoLp w 1 le_rfl (fun _ => i)‖ ^ 2 with hG
  set F : HkU d 1 U hU → ℝ := fun w => ‖T w‖ ^ 2 + G w with hF
  have hG_nonneg : ∀ w, 0 ≤ G w := fun w => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hF_nonneg : ∀ w, 0 ≤ F w := fun w => add_nonneg (sq_nonneg _) (hG_nonneg w)
  have hG_single : ∀ w i, ‖WkpU.derivtoLp w 1 le_rfl (fun _ => i)‖ ^ 2 ≤ G w := fun w i =>
    Finset.single_le_sum (f := fun i => ‖WkpU.derivtoLp w 1 le_rfl (fun _ => i)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have hG_le_F : ∀ w, G w ≤ F w := fun w => le_add_of_nonneg_left (sq_nonneg _)
  have hT_le_F : ∀ w, ‖T w‖ ^ 2 ≤ F w := fun w => le_add_of_nonneg_right (hG_nonneg w)
  have hF_smul : ∀ (c : ℝ) (w : HkU d 1 U hU), F (c • w) = c ^ 2 * F w := by
    intro c w
    have hd : ∀ i : Fin d, WkpU.derivtoLp (c • w) 1 le_rfl (fun _ => i)
        = c • WkpU.derivtoLp w 1 le_rfl (fun _ => i) := fun i =>
      WkpU.derivtoLp_smul _ _ _ _ _
    simp only [hF, hG, map_smul, hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Finset.mul_sum, mul_add]
  have hu' : ∀ j : ℕ, ((j : ℝ) + 1) * F (u j) < ‖WkpU.toLp (u j)‖ ^ 2 := fun j => hu j
  -- the violating sequence has nonzero `L²` norm
  have hnorm_pos : ∀ j, 0 < ‖WkpU.toLp (u j)‖ := fun j => by
    have h := hu' j
    have h0 : 0 ≤ ((j : ℝ) + 1) * F (u j) := mul_nonneg (by positivity) (hF_nonneg _)
    have h2 : 0 < ‖WkpU.toLp (u j)‖ ^ 2 := lt_of_le_of_lt h0 h
    rcases (norm_nonneg (WkpU.toLp (u j))).lt_or_eq with h3 | h3
    · exact h3
    · rw [← h3] at h2; simp at h2
  -- normalize in `L²`
  set v : ℕ → HkU d 1 U hU := fun j => (‖WkpU.toLp (u j)‖)⁻¹ • u j with hv
  have hv_norm : ∀ j, ‖WkpU.toLp (v j)‖ = 1 := fun j => by
    simp only [hv]
    rw [WkpU.toLp_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnorm_pos j).ne']
  have hv_F : ∀ j, F (v j) < 1 / ((j : ℝ) + 1) := fun j => by
    have hpos := hnorm_pos j
    have hj : F (u j) * ((j : ℝ) + 1) < ‖WkpU.toLp (u j)‖ ^ 2 := by
      rw [mul_comm]; exact hu' j
    have hFv : F (v j) = (‖WkpU.toLp (u j)‖ ^ 2)⁻¹ * F (u j) := by
      simp only [hv]; rw [hF_smul, inv_pow]
    rw [hFv, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hj
  -- bounded in `H¹`
  have hv_bdd : ∀ j, ‖v j‖ ≤ 1 + d := fun j => by
    refine (WkpU.norm_le_norm_toLp_add_sum (v j)).trans ?_
    rw [hv_norm j]
    have h1 : ∀ i, ‖WkpU.derivtoLp (v j) 1 le_rfl (fun _ => i)‖ ≤ 1 := fun i => by
      have h2 : G (v j) ≤ 1 := ((hG_le_F _).trans (hv_F j).le).trans (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ((hG_single _ i).trans h2)
    calc 1 + ∑ i, ‖WkpU.derivtoLp (v j) 1 le_rfl (fun _ => i)‖
        ≤ 1 + ∑ _i : Fin d, (1 : ℝ) := by gcongr with i; exact h1 i
      _ = 1 + d := by simp
  -- compact embedding: `L²`-convergent subsequence
  obtain ⟨g, φ, hφ, hg⟩ := hcpt v ⟨1 + d, hv_bdd⟩
  set w : ℕ → HkU d 1 U hU := fun j => v (φ j) with hw
  have hw_norm : ∀ j, ‖WkpU.toLp (w j)‖ = 1 := fun j => hv_norm _
  have hj_le : ∀ j, 1 / ((φ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := fun j => by
    have hj : (j : ℝ) + 1 ≤ (φ j : ℝ) + 1 := by
      have := hφ.id_le j
      have : (j : ℝ) ≤ φ j := by exact_mod_cast this
      linarith
    exact one_div_le_one_div_of_le (by positivity) hj
  have hw_F : Tendsto (fun j => F (w j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => hF_nonneg _) (fun j => (hv_F (φ j)).le.trans (hj_le j))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_G : Tendsto (fun j => G (w j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => hG_nonneg _) (fun j => hG_le_F _) hw_F
  have hw_T : Tendsto (fun j => T (w j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ j, ‖T (w j)‖ ≤ Real.sqrt (F (w j)) := fun j =>
      Real.le_sqrt_of_sq_le (hT_le_F _)
    refine squeeze_zero (fun j => norm_nonneg _) h1 ?_
    have := hw_F.sqrt
    simpa using this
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
  have h_T : T wlim = 0 :=
    tendsto_nhds_unique ((T.continuous.tendsto _).comp hwlim) hw_T
  have h_ae : ∀ i : Fin d,
      (WkpU.weakDeriv wlim 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] 0 :=
    fun i => WkpU.weakDeriv_ae_zero_of_derivtoLp_eq_zero wlim 1 le_rfl _ (h_deriv i)
  -- zero gradient on a connected set ⇒ constant; `T 1 ≠ 0` ⇒ the constant is zero
  obtain ⟨c, hc⟩ := Sobolev.WkpU.exists_ae_eq_const_of_weakDeriv_zero hU hUc wlim h_ae
  have hc0 : c = 0 := by
    have h1 : wlim = c • Elliptic.oneH1 (hU := hU) hb := Elliptic.eq_smul_oneH1_of_ae_eq_const hb hc
    rw [h1, map_smul, smul_eq_zero] at h_T
    exact h_T.resolve_right hT1
  have hzero : WkpU.toLp wlim = 0 :=
    WkpU.toLp_eq_zero_of_ae_zero wlim (by filter_upwards [hc] with x hx; rw [hx, hc0]; rfl)
  rw [hzero, norm_zero] at h_norm
  exact zero_ne_one h_norm

/-- **Poincaré inequality with a trace term on the model ball** `B = (-1,1)ᵈ` (unconditional):
for every bounded linear `T : H¹(B) →L E` with `T 1 ≠ 0` there is `C ≥ 0` with
`‖u‖²_{L²(B)} ≤ C (‖T u‖² + Σᵢ ‖∂ᵢu‖²_{L²(B)})` for all `u ∈ H¹(B)`. -/
theorem exists_poincare_const_of_trace_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball →L[ℝ] E)
    (hT1 : T (Elliptic.oneH1 (hU := Metric.isOpen_ball) Metric.isBounded_ball) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball,
      ‖WkpU.toLp u‖ ^ 2
        ≤ C * (‖T u‖ ^ 2 + ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2) :=
  exists_poincare_const_of_trace Metric.isBounded_ball (Metric.isConnected_ball one_pos)
    compactEmbeddingH1L2_ball T hT1

/-! ## `1 ∉ X` in primitive form, and the integral form of the generalized Poincaré inequality -/

/-- `1 ∈ X` (the constant function `1 ∈ H¹(U)`, `Elliptic.oneH1`) iff some element of `X` is
a.e. equal to the constant `1` on `U`. -/
theorem oneH1_mem_iff_exists_ae_eq_one (hb : Bornology.IsBounded U)
    (X : Submodule ℝ (HkU d 1 U hU)) :
    Elliptic.oneH1 (hU := hU) hb ∈ X ↔
      ∃ v ∈ X, (v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => (1 : ℝ) := by
  constructor
  · intro h
    exact ⟨_, h, Elliptic.oneH1_coeFn hb⟩
  · rintro ⟨v, hv, hv1⟩
    have h := Elliptic.eq_smul_oneH1_of_ae_eq_const hb hv1
    rw [one_smul] at h
    exact h ▸ hv

/-- **Generalized Poincaré inequality on a closed subspace `X ⊆ H¹(U)` not containing `1`**, with
`1 ∉ X` in the primitive form "no element of `X` is a.e. equal to the constant `1`". -/
theorem exists_poincare_const_of_closed_subspace_of_not_exists_ae_one
    (hb : Bornology.IsBounded U) (hUc : IsConnected U) (hcpt : CompactEmbeddingH1L2 U hU)
    (X : Submodule ℝ (HkU d 1 U hU)) (hXc : IsClosed (X : Set (HkU d 1 U hU)))
    (h1 : ¬ ∃ v ∈ X, (v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => (1 : ℝ)) :
    ∃ C : ℝ, ∀ u ∈ X,
      ‖WkpU.toLp u‖ ^ 2 ≤ C * ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 :=
  exists_poincare_const_of_closed_subspace_of_one_notMem hb hUc hcpt X hXc
    ((oneH1_mem_iff_exists_ae_eq_one hb X).not.mpr h1)

/-- **Generalized Poincaré inequality, integral form**: for `X ⊆ H¹(U)` closed with `1 ∉ X`
(`U` bounded, connected, compact embedding `H¹(U) ↪ L²(U)`) there is `C` with
`∫_U |u|² dx ≤ C ∫_U |Du|² dx`, `|Du|² = Σᵢ (∂ᵢu)²`, for all `u ∈ X`. -/
theorem exists_poincare_const_integral_of_closed_subspace_of_one_notMem
    (hb : Bornology.IsBounded U) (hUc : IsConnected U) (hcpt : CompactEmbeddingH1L2 U hU)
    (X : Submodule ℝ (HkU d 1 U hU)) (hXc : IsClosed (X : Set (HkU d 1 U hU)))
    (h1 : Elliptic.oneH1 (hU := hU) hb ∉ X) :
    ∃ C : ℝ, ∀ u ∈ X,
      ∫ x, |(u : (Fin d → ℝ) → ℝ) x| ^ 2 ∂(μU d U)
        ≤ C * ∫ x, ∑ i, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x ^ 2
            ∂(μU d U) := by
  obtain ⟨C, hC⟩ := exists_poincare_const_of_closed_subspace_of_one_notMem hb hUc hcpt X hXc h1
  refine ⟨C, fun u hu => ?_⟩
  have h := hC u hu
  rw [WkpU.norm_toLp_sq_eq_integral, WkpU.sum_norm_derivtoLp_sq_eq_integral] at h
  simpa only [sq_abs] using h

/-- **Generalized Poincaré inequality, integral form, with `1 ∉ X` in primitive form.** -/
theorem exists_poincare_const_integral_of_closed_subspace_of_not_exists_ae_one
    (hb : Bornology.IsBounded U) (hUc : IsConnected U) (hcpt : CompactEmbeddingH1L2 U hU)
    (X : Submodule ℝ (HkU d 1 U hU)) (hXc : IsClosed (X : Set (HkU d 1 U hU)))
    (h1 : ¬ ∃ v ∈ X, (v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => (1 : ℝ)) :
    ∃ C : ℝ, ∀ u ∈ X,
      ∫ x, |(u : (Fin d → ℝ) → ℝ) x| ^ 2 ∂(μU d U)
        ≤ C * ∫ x, ∑ i, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x ^ 2
            ∂(μU d U) :=
  exists_poincare_const_integral_of_closed_subspace_of_one_notMem hb hUc hcpt X hXc
    ((oneH1_mem_iff_exists_ae_eq_one hb X).not.mpr h1)

end Sobolev
