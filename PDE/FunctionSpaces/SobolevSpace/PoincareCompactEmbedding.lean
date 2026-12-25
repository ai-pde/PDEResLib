import PDE.FunctionSpaces.SobolevSpace.PoincareClosedSubspace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Poincaré inequalities and weak-to-strong convergence from the compact embedding `H¹(U) ↪ L²(U)`

Throughout, `U ⊆ ℝᵈ` is an open set and `Sobolev.CompactEmbeddingH1L2 U hU` is the
Rellich–Kondrachov compactness statement for the *full* Sobolev space `H¹(U)` (every bounded
sequence has an `L²`-convergent subsequence); it is available unconditionally for the library's
model ball (`compactEmbeddingH1L2_ball`, from `rellich_kondrachov_ball`) and is the standing
hypothesis for general bounded `C¹`/Lipschitz domains.

* `Sobolev.exists_poincare_const_of_compact_class`: the **abstract Poincaré inequality by
  compactness** — for a connected `U` with compact embedding and a class `S ⊆ H¹(U)` that is
  invariant under positive rescaling and such that no `H¹`-limit of elements of `S` is a nonzero
  constant, there is `C` with `‖u‖²_{L²} ≤ C Σᵢ ‖∂ᵢu‖²_{L²}` for all `u ∈ S`.
  (The closed-subspace version `exists_poincare_const_of_closed_subspace` is the special case
  `S = V`.)
* `Sobolev.exists_poincare_const_of_zeroSet`: **Poincaré for functions with a large zero set** —
  for `μ₀ > 0`, there is `C = C(d, μ₀, U)` with `∫_U u² ≤ C ∫_U |∇u|²` for every `u ∈ H¹(U)` with
  `|{x ∈ U : u(x) = 0}| ≥ μ₀`. The class `S_{μ₀} = {u : |{u = 0}| ≥ μ₀}` is scale invariant, and
  if `u_j ∈ S_{μ₀}`, `u_j → v` in `H¹` with `v ≡ c` a.e., then
  `|c| √μ₀ ≤ ‖u_j − v‖_{L²(Z_j)} ≤ ‖u_j − v‖_{L²(U)} → 0`, so `c = 0`
  (`eq_zero_of_tendsto_of_zeroSet`).
* `Sobolev.tendsto_toLp_of_weak_of_compact`: a sequence converging **weakly in `H¹(U)`**
  (`ℓ(u_n) → ℓ(u)` for every bounded linear functional `ℓ`) converges **strongly in `L²(U)`**.
  Weakly convergent sequences are bounded (Banach–Steinhaus, `norm_bdd_of_weak_tendsto`), so every
  subsequence has an `L²`-convergent sub-subsequence, whose limit is identified with `u` through the
  functionals `v ↦ ⟪g, v⟫_{L²}`.
-/

open MeasureTheory ENNReal Filter Topology
open scoped InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ## The model ball -/

/-- The compact embedding `H¹(B) ↪ L²(B)` holds for the library's model ball `B = (-1,1)ᵈ`
(Rellich–Kondrachov, `rellich_kondrachov_ball`). -/
theorem compactEmbeddingH1L2_ball :
    CompactEmbeddingH1L2 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball := by
  intro v hv
  obtain ⟨M, hM⟩ := hv
  obtain ⟨m, a, hm, ha⟩ := rellich_kondrachov_ball v hM
  exact ⟨a, m, hm, ha⟩

/-! ## The abstract Poincaré inequality by compactness -/

/-- **Poincaré inequality by compactness on a scale-invariant class.** Let `U` be connected with
compact embedding `H¹(U) ↪ L²(U)`, and let `S ⊆ H¹(U)` be invariant under positive rescaling and
such that whenever `w_j ∈ S`, `w_j → v` in `H¹(U)` and `v` is a.e. equal to a constant `c`, then
`c = 0`. Then there is `C` with `‖u‖²_{L²} ≤ C Σᵢ ‖∂ᵢu‖²_{L²}` for every `u ∈ S`. -/
theorem exists_poincare_const_of_compact_class (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) (S : Set (WkpU d 1 2 U hU))
    (hS_smul : ∀ u ∈ S, ∀ c : ℝ, 0 < c → c • u ∈ S)
    (hS_lim : ∀ w : ℕ → WkpU d 1 2 U hU, (∀ j, w j ∈ S) → ∀ v : WkpU d 1 2 U hU,
      Tendsto w atTop (𝓝 v) → ∀ c : ℝ,
        ((v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => c) → c = 0) :
    ∃ C : ℝ, ∀ u ∈ S,
      ‖WkpU.toLp u‖ ^ 2 ≤ C * ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
  by_contra hcon
  push Not at hcon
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
  have hv_mem : ∀ j, v j ∈ S := fun j =>
    hS_smul _ (hu j).1 _ (inv_pos.mpr (hnorm_pos j))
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
  have hw_mem : ∀ j, w j ∈ S := fun j => hv_mem _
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
  have hc0 : c = 0 := hS_lim w hw_mem wlim hwlim c hc
  have hzero : WkpU.toLp wlim = 0 :=
    WkpU.toLp_eq_zero_of_ae_zero wlim (by filter_upwards [hc] with x hx; rw [hx, hc0]; rfl)
  rw [hzero, norm_zero] at h_norm
  exact zero_ne_one h_norm

/-! ## Poincaré inequality for functions with a large zero set -/

/-- The zero set `{x : u(x) = 0}` of (the measurable representative of) `u ∈ W^{k,p}(U)` is
measurable. -/
theorem measurableSet_zeroSet {k : ℕ} {p : ℝ≥0∞} (u : WkpU d k p U hU) :
    MeasurableSet {x | (u : (Fin d → ℝ) → ℝ) x = 0} := by
  have hm : Measurable (u : (Fin d → ℝ) → ℝ) :=
    (AEEqFun.stronglyMeasurable u.val.val).measurable
  exact hm (measurableSet_singleton 0)

/-- If `w_j → v` in `H¹(U)`, each `w_j` vanishes on a set of measure `≥ μ₀ > 0`, and `v ≡ c`
a.e., then `c = 0`: indeed `|c| √μ₀ ≤ ‖w_j − v‖_{L²(U)} → 0`. -/
theorem eq_zero_of_tendsto_of_zeroSet {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (w : ℕ → WkpU d 1 2 U hU)
    (hw : ∀ j, ENNReal.ofReal μ₀ ≤ μU d U {x | (w j : (Fin d → ℝ) → ℝ) x = 0})
    (v : WkpU d 1 2 U hU) (hv : Tendsto w atTop (𝓝 v)) (c : ℝ)
    (hc : (v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => c) : c = 0 := by
  have hL2 : Tendsto (fun j => ‖WkpU.toLp (w j) - WkpU.toLp v‖) atTop (𝓝 0) := by
    have h := (WkpU.continuous_toLp.tendsto v).comp hv
    exact tendsto_iff_norm_sub_tendsto_zero.mp h
  have hlow : ∀ j, |c| * Real.sqrt μ₀ ≤ ‖WkpU.toLp (w j) - WkpU.toLp v‖ := by
    intro j
    rw [← WkpU.toLp_sub, WkpU.norm_toLp_eq]
    set Z : Set (Fin d → ℝ) := {x | (w j : (Fin d → ℝ) → ℝ) x = 0} with hZ
    have hZm : MeasurableSet Z := measurableSet_zeroSet (w j)
    have hind : eLpNorm (Z.indicator fun _ => c) 2 (μU d U)
        ≤ eLpNorm ((w j - v : WkpU d 1 2 U hU) : (Fin d → ℝ) → ℝ) 2 (μU d U) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [WkpU.coeFn_sub' (w j) v, hc] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxZ : x ∈ Z
      · rw [Set.indicator_of_mem hxZ]
        have h0 : (w j : (Fin d → ℝ) → ℝ) x = 0 := hxZ
        rw [h0, zero_sub, norm_neg]
      · rw [Set.indicator_of_notMem hxZ, norm_zero]
        exact norm_nonneg _
    rw [eLpNorm_indicator_const hZm two_ne_zero ENNReal.ofNat_ne_top] at hind
    have hfin : eLpNorm ((w j - v : WkpU d 1 2 U hU) : (Fin d → ℝ) → ℝ) 2 (μU d U) ≠ ⊤ :=
      (WkpU.memLp (w j - v)).eLpNorm_lt_top.ne
    have h2 : ‖c‖ₑ * ENNReal.ofReal μ₀ ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ ‖c‖ₑ * μU d U Z ^ (1 / (2 : ℝ≥0∞).toReal) := by
      gcongr
      exact hw j
    have h4 := ENNReal.toReal_mono hfin (h2.trans hind)
    refine le_trans (le_of_eq ?_) h4
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hμ₀.le, toReal_enorm,
      Real.norm_eq_abs, Real.sqrt_eq_rpow]
    norm_num
  have hle : |c| * Real.sqrt μ₀ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hL2 hlow
  have hsq : 0 < Real.sqrt μ₀ := Real.sqrt_pos.mpr hμ₀
  have habs : |c| ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < |c| * Real.sqrt μ₀ := mul_pos h hsq
    linarith
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg c))

/-- **Poincaré inequality for functions with a large zero set.** Let `U ⊆ ℝᵈ` be connected with
compact embedding `H¹(U) ↪ L²(U)` and let `μ₀ > 0`. There is a constant `C` (depending only on
`d`, `μ₀`, `U`) such that `∫_U u² ≤ C ∫_U |∇u|²`, i.e. `‖u‖²_{L²} ≤ C Σᵢ ‖∂ᵢu‖²_{L²}`, for every
`u ∈ H¹(U)` with `|{x ∈ U : u(x) = 0}| ≥ μ₀`. -/
theorem exists_poincare_const_of_zeroSet (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ C : ℝ, ∀ u : WkpU d 1 2 U hU,
      ENNReal.ofReal μ₀ ≤ μU d U {x | (u : (Fin d → ℝ) → ℝ) x = 0} →
      ‖WkpU.toLp u‖ ^ 2 ≤ C * ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
  set S : Set (WkpU d 1 2 U hU) :=
    {u | ENNReal.ofReal μ₀ ≤ μU d U {x | (u : (Fin d → ℝ) → ℝ) x = 0}} with hS
  have hS_smul : ∀ u ∈ S, ∀ c : ℝ, 0 < c → c • u ∈ S := by
    intro u hu c hc
    show ENNReal.ofReal μ₀ ≤ μU d U {x | ((c • u : WkpU d 1 2 U hU) : (Fin d → ℝ) → ℝ) x = 0}
    refine le_trans hu (measure_mono_ae ?_)
    filter_upwards [WkpU.coeFn_smul c u] with x hx hxu
    show ((c • u : WkpU d 1 2 U hU) : (Fin d → ℝ) → ℝ) x = 0
    have hxu' : (u : (Fin d → ℝ) → ℝ) x = 0 := hxu
    rw [hx, hxu', smul_zero]
  obtain ⟨C, hC⟩ := exists_poincare_const_of_compact_class hUc hcpt S hS_smul
    (fun w hw v hv c hc => eq_zero_of_tendsto_of_zeroSet hμ₀ w hw v hv c hc)
  exact ⟨C, fun u hu => hC u hu⟩

/-! ## Weak convergence in `H¹(U)` implies strong convergence in `L²(U)` -/

/-- A weakly convergent sequence in a real Hilbert space is bounded (Banach–Steinhaus). -/
theorem norm_bdd_of_weak_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℕ → E) (ulim : E)
    (hweak : ∀ ℓ : E →L[ℝ] ℝ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ ulim))) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  have hpt : ∀ x : E, ∃ C, ∀ n, ‖(innerSL ℝ (u n)) x‖ ≤ C := by
    intro x
    have h := hweak (innerSL ℝ x)
    have hn : Tendsto (fun n => ‖(innerSL ℝ x) (u n)‖) atTop (𝓝 ‖(innerSL ℝ x) ulim‖) := h.norm
    obtain ⟨C, hC⟩ := hn.bddAbove_range
    refine ⟨C, fun n => ?_⟩
    have hcomm : (innerSL ℝ (u n)) x = (innerSL ℝ x) (u n) := by
      simp only [innerSL_apply_apply]
      exact real_inner_comm _ _
    rw [hcomm]
    exact hC ⟨n, rfl⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine ⟨C', fun n => ?_⟩
  rw [← innerSL_apply_norm (𝕜 := ℝ) (u n)]
  exact hC' n

/-- **Weak convergence in `H¹(U)` implies strong convergence in `L²(U)`** under the compact
embedding `H¹(U) ↪ L²(U)`: if `ℓ(u_n) → ℓ(u)` for every bounded linear functional `ℓ` on
`H¹(U)`, then `u_n → u` in `L²(U)`. -/
theorem tendsto_toLp_of_weak_of_compact (hcpt : CompactEmbeddingH1L2 U hU)
    (u : ℕ → HkU d 1 U hU) (ulim : HkU d 1 U hU)
    (hweak : ∀ ℓ : HkU d 1 U hU →L[ℝ] ℝ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ ulim))) :
    Tendsto (fun n => WkpU.toLp (u n)) atTop (𝓝 (WkpU.toLp ulim)) := by
  obtain ⟨M, hM⟩ := norm_bdd_of_weak_tendsto u ulim hweak
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨b, ms, hms, hb⟩ := hcpt (fun n => u (ns n)) ⟨M, fun n => hM (ns n)⟩
  have hba : b = WkpU.toLp ulim := by
    refine ext_inner_right ℝ fun g => ?_
    have h1 : Tendsto (fun j => ⟪WkpU.toLp (u (ns (ms j))), g⟫_ℝ) atTop (𝓝 ⟪b, g⟫_ℝ) :=
      ((continuous_id.inner continuous_const).tendsto b).comp hb
    have h2 : Tendsto (fun j => ⟪WkpU.toLp (u (ns (ms j))), g⟫_ℝ) atTop
        (𝓝 ⟪WkpU.toLp ulim, g⟫_ℝ) := by
      have h := hweak ((innerSL ℝ g).comp WkpU.toLpCLM)
      have h' : ∀ v : HkU d 1 U hU,
          ((innerSL ℝ g).comp WkpU.toLpCLM) v = ⟪WkpU.toLp v, g⟫_ℝ := fun v => by
        simp only [ContinuousLinearMap.comp_apply, WkpU.toLpCLM_apply, innerSL_apply_apply]
        exact real_inner_comm _ _
      simp only [h'] at h
      exact h.comp (hns.comp hms.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  exact ⟨ms, hba ▸ hb⟩

/-! ## Integral forms of the `L²` norms -/

/-- `‖φ‖²_{L²(U)} = ∫_U φ²` for `φ ∈ L²(U)`. -/
theorem eLpNorm_two_toReal_sq (phi : (Fin d → ℝ) → ℝ) (hphi : MemLp phi 2 (μU d U)) :
    (eLpNorm phi 2 (μU d U)).toReal ^ 2 = ∫ x, phi x ^ 2 ∂(μU d U) := by
  have h := eLpNorm_sq_toReal_mul phi hphi
  rw [← Real.rpow_two, ENNReal.toReal_rpow, h]
  simp only [pow_two]

/-- `‖u‖²_{L²(U)} = ∫_U u²` for `u ∈ W^{k,2}(U)`. -/
theorem WkpU.norm_toLp_sq_eq_integral {k : ℕ} (u : WkpU d k 2 U hU) :
    ‖WkpU.toLp u‖ ^ 2 = ∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d U) := by
  rw [WkpU.norm_toLp_eq]
  exact eLpNorm_two_toReal_sq _ (WkpU.memLp u)

/-- `‖∂ᵢu‖²_{L²(U)} = ∫_U (∂ᵢu)²` for `u ∈ W^{1,2}(U)`. -/
theorem WkpU.norm_derivtoLp_sq_eq_integral (u : WkpU d 1 2 U hU) (i : Fin d) :
    ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2
      = ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d U) := by
  have h1 : ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖
      = (eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) 2 (μU d U)).toReal :=
    WkpU.norm_derivtoLp_eq u 1 le_rfl (fun _ => i)
  rw [h1]
  exact eLpNorm_two_toReal_sq _ (WkpU.weakDeriv_memLp u 1 le_rfl _)

/-- `Σᵢ ‖∂ᵢu‖²_{L²(U)} = ∫_U |∇u|²` with `|∇u|² = Σᵢ (∂ᵢu)²`, for `u ∈ W^{1,2}(U)`. -/
theorem WkpU.sum_norm_derivtoLp_sq_eq_integral (u : WkpU d 1 2 U hU) :
    ∑ i, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2
      = ∫ x, ∑ i, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x ^ 2
          ∂(μU d U) := by
  rw [integral_finsetSum _ fun i _ =>
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).integrable_sq]
  exact Finset.sum_congr rfl fun i _ => WkpU.norm_derivtoLp_sq_eq_integral u i

end Sobolev
