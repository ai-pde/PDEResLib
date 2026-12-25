import PDE.FunctionSpaces.SobolevSpace.PositivePart
import PDE.FunctionSpaces.SobolevSpace.CompactSupportInW0
import PDE.FunctionSpaces.SobolevSpace.BoundedDomainElementsLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lattice properties of `W₀^{1,p}(U)` (in particular `H¹₀(U)`)

For `1 ≤ p < ∞` and an open set `U ⊆ ℝᵈ`:

* **`W^{1,p}`-continuity of the positive part** `u ↦ u⁺ = max(u, 0)`
  (`Sobolev.tendsto_posPartElem`, `Sobolev.continuous_posPartElem`). Proof: it suffices to treat
  subsequences along which `uₙ → u` a.e.; then `‖uₙ⁺ − u⁺‖_p ≤ ‖uₙ − u‖_p`, and for the gradients
  `Duₙ⁺ − Du⁺ = 1_{uₙ>0}(Duₙ − Du) + (1_{uₙ>0} − 1_{u>0}) Du`, where the first term is bounded
  by `|Duₙ − Du|` and the second tends to `0` a.e. (on `{u = 0}` one has `Du = 0` a.e.) and is
  dominated by `|Du| ∈ Lᵖ`.
* **Lattice property of `W₀^{1,p}(U)`**: `u ∈ W₀^{1,p} ⇒ u⁺, u⁻, |u| ∈ W₀^{1,p}`, and
  `max(u, v), min(u, v) ∈ W₀^{1,p}` for `u, v ∈ W₀^{1,p}` (`posPartElem_mem_WkpU0`, …). Proof:
  approximate `u` by test functions `φₙ`; `φₙ⁺` is compactly supported in `U`, hence in
  `W₀^{1,p}` (`mem_WkpU0_of_ae_zero_outside_compact`), and `φₙ⁺ → u⁺` by continuity.
* **Squeeze property**: `u ∈ W^{1,p}(U)`, `v ∈ W₀^{1,p}(U)`, `0 ≤ u ≤ v` a.e. ⇒ `u ∈ W₀^{1,p}(U)`
  (`mem_WkpU0_of_ae_le_of_mem`): `u = min(u, v⁺) = lim min(u, φₙ⁺)`, each `min(u, φₙ⁺)` being
  compactly supported in `U`.
* **Boundary values**: if `u − ψ ∈ W₀^{1,p}` and `(ψ − c)⁺ ∈ W₀^{1,p}`, then
  `(u − c)⁺ ∈ W₀^{1,p}` (`posPartElem_sub_mem_WkpU0_of_sub_mem`); if `ψ ≤ c` a.e. the second
  hypothesis is automatic (`posPartElem_sub_mem_WkpU0_of_ae_le`); and for bounded `U`, if `ψ`
  agrees a.e. with a function continuous on `closure U` which is `≤ M` on `∂U`, then
  `(ψ − M)⁺ ∈ W₀^{1,p}(U)` (`posPartElem_sub_const_mem_WkpU0_of_continuousOn`): the truncations
  `(ψ − M − ε)⁺` are compactly supported in `U` and converge to `(ψ − M)⁺` by continuity.
-/

open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## Dominated convergence for `eLpNorm` (general measure) -/

/-- **Dominated convergence in `Lᵖ`, `0 < p < ∞`**: if `f n → 0` a.e., `‖f n‖ ≤ ‖g‖` a.e. and
`g ∈ Lᵖ`, then `‖f n‖_p → 0`. -/
theorem tendsto_eLpNorm_zero_of_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g p μ)
    (hfg : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hlint : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h0 : (∫⁻ (_x : X), ‖(0 : ℝ)‖ₑ ^ p.toReal ∂μ) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hpR]
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ p.toReal) ?_ ?_ ?_ ?_
    · intro n
      exact (hf n).aemeasurable.enorm.pow_const _
    · intro n
      filter_upwards [hfg n] with x hx
      refine ENNReal.rpow_le_rpow ?_ hpR.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    · have := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt] at this
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp this |>.ne
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun n => ‖f n x‖ₑ) atTop (𝓝 ‖(0 : ℝ)‖ₑ) :=
        (continuous_enorm.tendsto _).comp hx
      have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp h1
      have h3 : Tendsto (fun n => ‖f n x‖ₑ ^ p.toReal) atTop (𝓝 (‖(0 : ℝ)‖ₑ ^ p.toReal)) := h2
      exact h3
  have heq : ∀ n, eLpNorm (f n) p μ
      = (∫⁻ x, ‖f n x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    fun n => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
  simp_rw [heq]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint

/-! ## The positive part as an element of `W^{1,p}(U)` -/

variable {hU : IsOpen U} {p : ℝ≥0∞}

/-- Two elements of `W^{k,p}(U)` agreeing a.e. are equal. -/
theorem WkpU.ext_ae {k : ℕ} {f g : WkpU d k p U hU}
    (h : ⇑f =ᵐ[μU d U] ⇑g) : f = g :=
  Subtype.ext (Subtype.ext (AEEqFun.ext h))

/-- The positive part `u⁺ = max(u, 0)` of `u ∈ W^{1,p}(U)`, as an element of `W^{1,p}(U)`. -/
noncomputable def posPartElem [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩

theorem posPartElem_coe [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) :
    ⇑(posPartElem u) =ᵐ[μU d U] fun x => max ((u : (Fin d → ℝ) → ℝ) x) 0 :=
  posPartClass_coe hU u.val

/-- `D u⁺ = 1_{u>0} Du` a.e. -/
theorem weakDeriv_posPartElem_ae [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (posPartElem u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x :=
  weakDeriv_posPartClass_ae u i

theorem posPartElem_coe_nonneg [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) :
    ∀ᵐ x ∂(μU d U), 0 ≤ (posPartElem u : (Fin d → ℝ) → ℝ) x := by
  filter_upwards [posPartElem_coe u] with x hx
  rw [hx]; exact le_max_right _ _

/-- `u⁺ = u` when `u ≥ 0` a.e. -/
theorem posPartElem_eq_self [Fact (1 ≤ p)] {u : WkpU d 1 p U hU}
    (hu : ∀ᵐ x ∂(μU d U), 0 ≤ (u : (Fin d → ℝ) → ℝ) x) : posPartElem u = u := by
  refine WkpU.ext_ae ?_
  filter_upwards [posPartElem_coe u, hu] with x h1 h2
  rw [h1]; exact max_eq_left h2

/-! ## Convergence in `W^{1,p}(U)`: components and a.e. subsequences -/

/-- `uₙ → u` in `W^{1,p}(U)` implies `‖uₙ − u‖_p → 0`. -/
theorem tendsto_eLpNorm_sub_of_tendsto [Fact (1 ≤ p)] {u : ℕ → WkpU d 1 p U hU}
    {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => eLpNorm (fun x => (u n : (Fin d → ℝ) → ℝ) x - (u₀ : (Fin d → ℝ) → ℝ) x)
      p (μU d U)) atTop (𝓝 0) := by
  have h0 := (WkpU.tendsto_iff_all_derivELpNorm.mp h) ⟨0, Nat.succ_pos 1⟩ Fin.elim0
  refine h0.congr fun n => ?_
  simp only [WkpU.derivELpNorm]
  exact eLpNorm_congr_ae (WkpU.coeFn_sub' (u n) u₀)

/-- `uₙ → u` in `W^{1,p}(U)` implies `‖∂ᵢuₙ − ∂ᵢu‖_p → 0`. -/
theorem tendsto_eLpNorm_weakDeriv_sub_of_tendsto [Fact (1 ≤ p)] {u : ℕ → WkpU d 1 p U hU}
    {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x =>
      (WkpU.weakDeriv (u n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
        - (WkpU.weakDeriv u₀ 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) p (μU d U))
      atTop (𝓝 0) := by
  have h1 := (WkpU.tendsto_iff_all_derivELpNorm.mp h) ⟨1, Nat.lt_succ_self 1⟩ (fun _ => i)
  refine h1.congr fun n => ?_
  have h2 := WkpU.eLpNorm_weakDeriv_eq (u n - u₀) 1 le_rfl (fun _ => i)
  have h3 : eLpNorm (WkpU.weakDeriv (u n - u₀) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      p (μU d U) = eLpNorm (fun x =>
        (WkpU.weakDeriv (u n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
          - (WkpU.weakDeriv u₀ 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x) p (μU d U) :=
    eLpNorm_congr_ae (WkpU.weakDeriv_sub (u n) u₀ 1 le_rfl (fun _ => i))
  exact h2.symm.trans h3

/-- A sequence converging in `W^{1,p}(U)` has a subsequence converging a.e. -/
theorem exists_subseq_ae_tendsto [Fact (1 ≤ p)] {u : ℕ → WkpU d 1 p U hU}
    {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂(μU d U),
      Tendsto (fun k => (u (ns k) : (Fin d → ℝ) → ℝ) x) atTop (𝓝 ((u₀ : (Fin d → ℝ) → ℝ) x)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hm : TendstoInMeasure (μU d U) (fun n => ((u n : (Fin d → ℝ) → ℝ))) atTop
      (u₀ : (Fin d → ℝ) → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (fun n => (WkpU.memLp (u n)).1) (WkpU.memLp u₀).1
      (tendsto_eLpNorm_sub_of_tendsto h)
  exact hm.exists_seq_tendsto_ae

/-! ## Continuity of the positive part -/

theorem abs_indicator_pos_sub_le_one (a b : ℝ) :
    |(if 0 < a then (1 : ℝ) else 0) - (if 0 < b then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- **Continuity of `u ↦ u⁺` along a.e.-convergent sequences**: if `uₙ → u` in `W^{1,p}(U)` and
`uₙ → u` a.e., then `uₙ⁺ → u⁺` in `W^{1,p}(U)` (`1 ≤ p < ∞`). -/
theorem tendsto_posPartElem_of_ae_tendsto [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {u : ℕ → WkpU d 1 p U hU} {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀))
    (hae : ∀ᵐ x ∂(μU d U),
      Tendsto (fun n => (u n : (Fin d → ℝ) → ℝ) x) atTop (𝓝 ((u₀ : (Fin d → ℝ) → ℝ) x))) :
    Tendsto (fun n => posPartElem (u n)) atTop (𝓝 (posPartElem u₀)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine WkpU.tendsto_norm_zero_of_components ?_ ?_
  · -- `‖uₙ⁺ − u⁺‖_p ≤ ‖uₙ − u‖_p`
    have h0 := tendsto_eLpNorm_sub_of_tendsto h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun n => ?_
    refine eLpNorm_mono_ae ?_
    filter_upwards [WkpU.coeFn_sub' (posPartElem (u n)) (posPartElem u₀), posPartElem_coe (u n),
      posPartElem_coe u₀] with x h1 h2 h3
    rw [h1, h2, h3, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_sub_max_le_abs _ _ 0
  · intro i
    set Dn : ℕ → (Fin d → ℝ) → ℝ :=
      fun n => (WkpU.weakDeriv (u n) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) with hDn
    set D₀ : (Fin d → ℝ) → ℝ :=
      (WkpU.weakDeriv u₀ 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) with hD₀
    set a : ℕ → (Fin d → ℝ) → ℝ :=
      fun n x => if 0 < (u n : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0 with ha
    set a₀ : (Fin d → ℝ) → ℝ :=
      fun x => if 0 < (u₀ : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0 with ha₀
    have hDn_meas : ∀ n, AEStronglyMeasurable (Dn n) (μU d U) :=
      fun n => (WkpU.weakDeriv_memLp (u n) 1 le_rfl (fun _ => i)).1
    have hD₀_mem : MemLp D₀ p (μU d U) := WkpU.weakDeriv_memLp u₀ 1 le_rfl (fun _ => i)
    have ha_meas : ∀ n, AEStronglyMeasurable (a n) (μU d U) :=
      fun n => aestronglyMeasurable_indicator_pos (WkpU.aestronglyMeasurable (u n))
    have ha₀_meas : AEStronglyMeasurable a₀ (μU d U) :=
      aestronglyMeasurable_indicator_pos (WkpU.aestronglyMeasurable u₀)
    -- the two pieces
    set A : ℕ → (Fin d → ℝ) → ℝ := fun n x => a n x * (Dn n x - D₀ x) with hA
    set B : ℕ → (Fin d → ℝ) → ℝ := fun n x => (a n x - a₀ x) * D₀ x with hB
    have hA_meas : ∀ n, AEStronglyMeasurable (A n) (μU d U) :=
      fun n => (ha_meas n).mul ((hDn_meas n).sub hD₀_mem.1)
    have hB_meas : ∀ n, AEStronglyMeasurable (B n) (μU d U) :=
      fun n => ((ha_meas n).sub ha₀_meas).mul hD₀_mem.1
    -- `A n → 0` in `Lᵖ`
    have hAlim : Tendsto (fun n => eLpNorm (A n) p (μU d U)) atTop (𝓝 0) := by
      have h1 := tendsto_eLpNorm_weakDeriv_sub_of_tendsto h i
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
        fun n => ?_
      refine eLpNorm_mono_ae (ae_of_all _ fun x => ?_)
      simp only [hA, Real.norm_eq_abs, abs_mul]
      calc |a n x| * |Dn n x - D₀ x| ≤ 1 * |Dn n x - D₀ x| :=
            mul_le_mul_of_nonneg_right (abs_indicator_pos_le_one _) (abs_nonneg _)
        _ = |Dn n x - D₀ x| := one_mul _
    -- `B n → 0` in `Lᵖ` by dominated convergence
    have hBlim : Tendsto (fun n => eLpNorm (B n) p (μU d U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_zero_of_dominated hp0 hpt hB_meas hD₀_mem ?_ ?_
      · intro n
        refine ae_of_all _ fun x => ?_
        simp only [hB, Real.norm_eq_abs, abs_mul]
        calc |a n x - a₀ x| * |D₀ x| ≤ 1 * |D₀ x| :=
              mul_le_mul_of_nonneg_right (abs_indicator_pos_sub_le_one _ _) (abs_nonneg _)
          _ = |D₀ x| := one_mul _
      · filter_upwards [hae, weakDeriv_eq_zero_of_eq_zero_ae u₀ i] with x hx hx0
        rcases lt_trichotomy ((u₀ : (Fin d → ℝ) → ℝ) x) 0 with hneg | hzero | hpos
        · have hev : ∀ᶠ n in atTop, (u n : (Fin d → ℝ) → ℝ) x < 0 :=
            hx.eventually (eventually_lt_nhds hneg)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          simp only [hB, ha, ha₀, if_neg (not_lt.mpr hn.le), if_neg (not_lt.mpr hneg.le),
            sub_self, zero_mul]
        · have hD : D₀ x = 0 := hx0 hzero
          refine tendsto_const_nhds.congr fun n => ?_
          simp only [hB, hD, mul_zero]
        · have hev : ∀ᶠ n in atTop, 0 < (u n : (Fin d → ℝ) → ℝ) x :=
            hx.eventually (eventually_gt_nhds hpos)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          simp only [hB, ha, ha₀, if_pos hn, if_pos hpos, sub_self, zero_mul]
    have hsum := hAlim.add hBlim
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => ?_
    have heq : eLpNorm (WkpU.weakDeriv (posPartElem (u n) - posPartElem u₀) 1 le_rfl
        (fun _ => i) : (Fin d → ℝ) → ℝ) p (μU d U) = eLpNorm (A n + B n) p (μU d U) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [WkpU.weakDeriv_sub (posPartElem (u n)) (posPartElem u₀) 1 le_rfl
        (fun _ => i), weakDeriv_posPartElem_ae (u n) i, weakDeriv_posPartElem_ae u₀ i]
        with x h1 h2 h3
      rw [h1, h2, h3]
      simp only [Pi.add_apply, hA, hB, ha, ha₀, hDn, hD₀]
      ring
    rw [heq]
    exact eLpNorm_add_le (hA_meas n) (hB_meas n) hp1

/-- **`W^{1,p}`-continuity of the positive part** (`1 ≤ p < ∞`): `uₙ → u` in `W^{1,p}(U)` implies
`uₙ⁺ → u⁺` in `W^{1,p}(U)`. -/
theorem tendsto_posPartElem [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {u : ℕ → WkpU d 1 p U hU} {u₀ : WkpU d 1 p U hU} (h : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => posPartElem (u n)) atTop (𝓝 (posPartElem u₀)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h' : Tendsto (fun k => u (ns k)) atTop (𝓝 u₀) := h.comp hns
  obtain ⟨ms, hms, hae⟩ := exists_subseq_ae_tendsto h'
  exact ⟨ms, tendsto_posPartElem_of_ae_tendsto hpt (h'.comp hms.tendsto_atTop) hae⟩

/-- The map `u ↦ u⁺` is continuous on `W^{1,p}(U)` (`1 ≤ p < ∞`). -/
theorem continuous_posPartElem [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Continuous (posPartElem : WkpU d 1 p U hU → WkpU d 1 p U hU) :=
  SeqContinuous.continuous fun _u _u₀ h => tendsto_posPartElem hpt h

/-! ## Closure lemmas for `W₀^{1,p}(U)` -/

/-- `W₀^{1,p}(U)` is closed in `W^{1,p}(U)`. -/
theorem WkpU0.isClosed [Fact (1 ≤ p)] :
    IsClosed ((WkpU0 d 1 p U hU : Submodule ℝ (WkpU d 1 p U hU)) : Set (WkpU d 1 p U hU)) :=
  isClosed_closure

/-- The limit of a sequence in `W₀^{1,p}(U)` lies in `W₀^{1,p}(U)`. -/
theorem mem_WkpU0_of_tendsto [Fact (1 ≤ p)] {v : ℕ → WkpU d 1 p U hU} {v₀ : WkpU d 1 p U hU}
    (hv : ∀ n, v n ∈ WkpU0 d 1 p U hU) (hlim : Tendsto v atTop (𝓝 v₀)) :
    v₀ ∈ WkpU0 d 1 p U hU := by
  have hcl : v₀ ∈ closure (closure (WkpU0.baseSet d 1 p U hU)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall hv)
  rwa [closure_closure] at hcl

/-- Every `v ∈ W₀^{1,p}(U)` is the limit of a sequence of (classes of) test functions. -/
theorem exists_baseSet_seq_tendsto [Fact (1 ≤ p)] {v : WkpU d 1 p U hU}
    (hv : v ∈ WkpU0 d 1 p U hU) :
    ∃ w : ℕ → WkpU d 1 p U hU, (∀ n, w n ∈ WkpU0.baseSet d 1 p U hU) ∧
      Tendsto w atTop (𝓝 v) :=
  mem_closure_iff_seq_limit.mp hv

/-! ## Lattice operations on `W₀^{1,p}(U)` -/

/-- The positive part of (the class of) a test function is compactly supported in `U`, hence in
`W₀^{1,p}(U)`. -/
theorem posPartElem_mem_WkpU0_of_mem_baseSet [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {w : WkpU d 1 p U hU} (hw : w ∈ WkpU0.baseSet d 1 p U hU) :
    posPartElem w ∈ WkpU0 d 1 p U hU := by
  obtain ⟨φ, hφ, hwφ⟩ := hw
  refine mem_WkpU0_of_ae_zero_outside_compact hpt (posPartElem w) hφ.1 hφ.2.1 ?_
  filter_upwards [posPartElem_coe w, hwφ] with x h1 h2 hx
  rw [h1, h2, image_eq_zero_of_notMem_tsupport hx, max_self]

/-- **`u ∈ W₀^{1,p}(U) ⇒ u⁺ ∈ W₀^{1,p}(U)`** (`1 ≤ p < ∞`). -/
theorem posPartElem_mem_WkpU0 [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {u : WkpU d 1 p U hU}
    (hu : u ∈ WkpU0 d 1 p U hU) : posPartElem u ∈ WkpU0 d 1 p U hU := by
  obtain ⟨w, hw, hlim⟩ := exists_baseSet_seq_tendsto hu
  exact mem_WkpU0_of_tendsto (fun n => posPartElem_mem_WkpU0_of_mem_baseSet hpt (hw n))
    (tendsto_posPartElem hpt hlim)

/-- The negative part `u⁻ = max(−u, 0)` as an element of `W^{1,p}(U)`. -/
noncomputable def negPartElem [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  posPartElem (-u)

theorem negPartElem_coe [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) :
    ⇑(negPartElem u) =ᵐ[μU d U] fun x => max (-(u : (Fin d → ℝ) → ℝ) x) 0 := by
  filter_upwards [posPartElem_coe (-u), AEEqFun.coeFn_neg (u : (Fin d → ℝ) →ₘ[μU d U] ℝ)]
    with x h1 h2
  rw [negPartElem, h1]
  change max ((-(u : (Fin d → ℝ) →ₘ[μU d U] ℝ)) x) 0 = _
  rw [h2, Pi.neg_apply]

/-- **`u ∈ W₀^{1,p}(U) ⇒ u⁻ ∈ W₀^{1,p}(U)`.** -/
theorem negPartElem_mem_WkpU0 [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {u : WkpU d 1 p U hU}
    (hu : u ∈ WkpU0 d 1 p U hU) : negPartElem u ∈ WkpU0 d 1 p U hU :=
  posPartElem_mem_WkpU0 hpt (Submodule.neg_mem _ hu)

/-- The absolute value `|u| = u⁺ + u⁻` as an element of `W^{1,p}(U)`. -/
noncomputable def absElem [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  posPartElem u + negPartElem u

theorem absElem_coe [Fact (1 ≤ p)] (u : WkpU d 1 p U hU) :
    ⇑(absElem u) =ᵐ[μU d U] fun x => |(u : (Fin d → ℝ) → ℝ) x| := by
  filter_upwards [WkpU.coeFn_add (posPartElem u) (negPartElem u), posPartElem_coe u,
    negPartElem_coe u] with x h1 h2 h3
  rw [absElem, h1, h2, h3]
  exact max_zero_add_max_neg_zero_eq_abs_self _

/-- **`u ∈ W₀^{1,p}(U) ⇒ |u| ∈ W₀^{1,p}(U)`.** -/
theorem absElem_mem_WkpU0 [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {u : WkpU d 1 p U hU}
    (hu : u ∈ WkpU0 d 1 p U hU) : absElem u ∈ WkpU0 d 1 p U hU :=
  Submodule.add_mem _ (posPartElem_mem_WkpU0 hpt hu) (negPartElem_mem_WkpU0 hpt hu)

/-- `max(u, v) = v + (u − v)⁺` as an element of `W^{1,p}(U)`. -/
noncomputable def maxElem [Fact (1 ≤ p)] (u v : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  v + posPartElem (u - v)

theorem maxElem_coe [Fact (1 ≤ p)] (u v : WkpU d 1 p U hU) :
    ⇑(maxElem u v) =ᵐ[μU d U] fun x => max ((u : (Fin d → ℝ) → ℝ) x) ((v : (Fin d → ℝ) → ℝ) x) := by
  filter_upwards [WkpU.coeFn_add v (posPartElem (u - v)), posPartElem_coe (u - v),
    WkpU.coeFn_sub' u v] with x h1 h2 h3
  rw [maxElem, h1, h2, h3]
  rcases le_total ((u : (Fin d → ℝ) → ℝ) x) ((v : (Fin d → ℝ) → ℝ) x) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h, add_zero]
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

/-- `min(u, v) = u − (u − v)⁺` as an element of `W^{1,p}(U)`. -/
noncomputable def minElem [Fact (1 ≤ p)] (u v : WkpU d 1 p U hU) : WkpU d 1 p U hU :=
  u - posPartElem (u - v)

theorem minElem_coe [Fact (1 ≤ p)] (u v : WkpU d 1 p U hU) :
    ⇑(minElem u v) =ᵐ[μU d U] fun x => min ((u : (Fin d → ℝ) → ℝ) x) ((v : (Fin d → ℝ) → ℝ) x) := by
  filter_upwards [WkpU.coeFn_sub' u (posPartElem (u - v)), posPartElem_coe (u - v),
    WkpU.coeFn_sub' u v] with x h1 h2 h3
  rw [minElem, h1, h2, h3]
  rcases le_total ((u : (Fin d → ℝ) → ℝ) x) ((v : (Fin d → ℝ) → ℝ) x) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- **`u, v ∈ W₀^{1,p}(U) ⇒ max(u, v) ∈ W₀^{1,p}(U)`.** -/
theorem maxElem_mem_WkpU0 [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {u v : WkpU d 1 p U hU}
    (hu : u ∈ WkpU0 d 1 p U hU) (hv : v ∈ WkpU0 d 1 p U hU) :
    maxElem u v ∈ WkpU0 d 1 p U hU :=
  Submodule.add_mem _ hv (posPartElem_mem_WkpU0 hpt (Submodule.sub_mem _ hu hv))

/-- **`u, v ∈ W₀^{1,p}(U) ⇒ min(u, v) ∈ W₀^{1,p}(U)`.** -/
theorem minElem_mem_WkpU0 [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {u v : WkpU d 1 p U hU}
    (hu : u ∈ WkpU0 d 1 p U hU) (hv : v ∈ WkpU0 d 1 p U hU) :
    minElem u v ∈ WkpU0 d 1 p U hU :=
  Submodule.sub_mem _ hu (posPartElem_mem_WkpU0 hpt (Submodule.sub_mem _ hu hv))

/-- `z ↦ min(u, z)` is sequentially continuous on `W^{1,p}(U)`. -/
theorem tendsto_minElem [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (u : WkpU d 1 p U hU)
    {v : ℕ → WkpU d 1 p U hU} {v₀ : WkpU d 1 p U hU} (h : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => minElem u (v n)) atTop (𝓝 (minElem u v₀)) :=
  tendsto_const_nhds.sub (tendsto_posPartElem hpt (tendsto_const_nhds.sub h))

/-! ## The squeeze property -/

/-- **Squeeze property of `W₀^{1,p}(U)`** (`1 ≤ p < ∞`): if `u ∈ W^{1,p}(U)`, `v ∈ W₀^{1,p}(U)` and
`0 ≤ u ≤ v` a.e., then `u ∈ W₀^{1,p}(U)`. -/
theorem mem_WkpU0_of_ae_le_of_mem [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {u v : WkpU d 1 p U hU}
    (hv : v ∈ WkpU0 d 1 p U hU)
    (h0 : ∀ᵐ x ∂(μU d U), 0 ≤ (u : (Fin d → ℝ) → ℝ) x)
    (huv : ∀ᵐ x ∂(μU d U), (u : (Fin d → ℝ) → ℝ) x ≤ (v : (Fin d → ℝ) → ℝ) x) :
    u ∈ WkpU0 d 1 p U hU := by
  obtain ⟨w, hw, hlim⟩ := exists_baseSet_seq_tendsto hv
  -- `min(u, wₙ⁺)` is compactly supported in `U`
  have hmem : ∀ n, minElem u (posPartElem (w n)) ∈ WkpU0 d 1 p U hU := by
    intro n
    obtain ⟨φ, hφ, hwφ⟩ := hw n
    refine mem_WkpU0_of_ae_zero_outside_compact hpt _ hφ.1 hφ.2.1 ?_
    filter_upwards [minElem_coe u (posPartElem (w n)), posPartElem_coe (w n), hwφ, h0]
      with x h1 h2 h3 h4 hx
    rw [h1, h2, h3, image_eq_zero_of_notMem_tsupport hx, max_self]
    exact min_eq_right h4
  -- `min(u, wₙ⁺) → min(u, v⁺) = u`
  have hlim2 : Tendsto (fun n => minElem u (posPartElem (w n))) atTop
      (𝓝 (minElem u (posPartElem v))) :=
    tendsto_minElem hpt u (tendsto_posPartElem hpt hlim)
  have heq : minElem u (posPartElem v) = u := by
    refine WkpU.ext_ae ?_
    filter_upwards [minElem_coe u (posPartElem v), posPartElem_coe v, huv] with x h1 h2 h3
    rw [h1, h2]
    exact min_eq_left (h3.trans (le_max_left _ _))
  rw [heq] at hlim2
  exact mem_WkpU0_of_tendsto hmem hlim2

/-! ## Boundary values: `(u − c)⁺ ∈ W₀^{1,p}(U)` -/

/-- If `u − ψ ∈ W₀^{1,p}(U)` and `(ψ − c)⁺ ∈ W₀^{1,p}(U)` (i.e. "`ψ ≤ c` on `∂U`"), then
`(u − c)⁺ ∈ W₀^{1,p}(U)`: indeed `0 ≤ (u − c)⁺ ≤ ((u − ψ) + (ψ − c)⁺)⁺ ∈ W₀^{1,p}(U)`. -/
theorem posPartElem_sub_mem_WkpU0_of_sub_mem [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {u ψ c : WkpU d 1 p U hU} (h1 : u - ψ ∈ WkpU0 d 1 p U hU)
    (h2 : posPartElem (ψ - c) ∈ WkpU0 d 1 p U hU) :
    posPartElem (u - c) ∈ WkpU0 d 1 p U hU := by
  have hw : (u - ψ) + posPartElem (ψ - c) ∈ WkpU0 d 1 p U hU := Submodule.add_mem _ h1 h2
  refine mem_WkpU0_of_ae_le_of_mem hpt (posPartElem_mem_WkpU0 hpt hw)
    (posPartElem_coe_nonneg _) ?_
  filter_upwards [posPartElem_coe (u - c), posPartElem_coe ((u - ψ) + posPartElem (ψ - c)),
    WkpU.coeFn_sub' u c, WkpU.coeFn_add (u - ψ) (posPartElem (ψ - c)), WkpU.coeFn_sub' u ψ,
    posPartElem_coe (ψ - c), WkpU.coeFn_sub' ψ c] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact max_le_max (by linarith [le_max_left ((ψ : (Fin d → ℝ) → ℝ) x - (c : (Fin d → ℝ) → ℝ) x) 0])
    le_rfl

/-- If `u − ψ ∈ W₀^{1,p}(U)` and `ψ ≤ c` a.e. in `U`, then `(u − c)⁺ ∈ W₀^{1,p}(U)`. -/
theorem posPartElem_sub_mem_WkpU0_of_ae_le [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {u ψ c : WkpU d 1 p U hU} (h1 : u - ψ ∈ WkpU0 d 1 p U hU)
    (hle : ∀ᵐ x ∂(μU d U), (ψ : (Fin d → ℝ) → ℝ) x ≤ (c : (Fin d → ℝ) → ℝ) x) :
    posPartElem (u - c) ∈ WkpU0 d 1 p U hU := by
  refine mem_WkpU0_of_ae_le_of_mem hpt (posPartElem_mem_WkpU0 hpt h1)
    (posPartElem_coe_nonneg _) ?_
  filter_upwards [posPartElem_coe (u - c), posPartElem_coe (u - ψ), WkpU.coeFn_sub' u c,
    WkpU.coeFn_sub' u ψ, hle] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4]
  exact max_le_max (by linarith) le_rfl

/-- **Continuous boundary values.** Let `U` be bounded and `ψ ∈ W^{1,p}(U)` agree a.e. with a
function `ψc` continuous on `closure U` with `ψc ≤ M` on `∂U`. Then `(ψ − M)⁺ ∈ W₀^{1,p}(U)`
(here `c ∈ W^{1,p}(U)` is any element a.e. equal to the constant `M`). Proof: the truncations
`(ψ − M − ε)⁺` vanish outside the compact set `{ψc ≥ M + ε} ⊆ U` and converge to `(ψ − M)⁺` in
`W^{1,p}(U)` as `ε → 0`. -/
theorem posPartElem_sub_const_mem_WkpU0_of_continuousOn [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hb : Bornology.IsBounded U) (ψ : WkpU d 1 p U hU) {ψc : (Fin d → ℝ) → ℝ}
    (hψc : ContinuousOn ψc (closure U)) (hψ : ⇑ψ =ᵐ[μU d U] ψc) {M : ℝ}
    (hM : ∀ x ∈ frontier U, ψc x ≤ M) (c : WkpU d 1 p U hU)
    (hc : ⇑c =ᵐ[μU d U] fun _ => M) :
    posPartElem (ψ - c) ∈ WkpU0 d 1 p U hU := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hε]; positivity
  set one : WkpU d 1 p U hU := constClassP hU hb p 1 with hone
  have hmemU : ∀ᵐ x ∂(μU d U), x ∈ U := by unfold μU; exact ae_restrict_mem hU.measurableSet
  -- the truncations `(ψ − (M + εₙ))⁺` lie in `W₀^{1,p}(U)`
  have hvmem : ∀ n, posPartElem (ψ - (c + ε n • one)) ∈ WkpU0 d 1 p U hU := by
    intro n
    set K : Set (Fin d → ℝ) := closure U ∩ ψc ⁻¹' Ici (M + ε n) with hK
    have hKc : IsClosed K := hψc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hKcomp : IsCompact K := hb.isCompact_closure.of_isClosed_subset hKc inter_subset_left
    have hKU : K ⊆ U := by
      intro x hx
      by_contra hxU
      have hfr : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hx.1, hxU⟩
      have h1 := hM x hfr
      have h2 : M + ε n ≤ ψc x := hx.2
      linarith [hεpos n]
    refine mem_WkpU0_of_ae_zero_outside_compact hpt _ hKcomp hKU ?_
    filter_upwards [posPartElem_coe (ψ - (c + ε n • one)), WkpU.coeFn_sub' ψ (c + ε n • one),
      WkpU.coeFn_add c (ε n • one), WkpU.coeFn_smul (ε n) one, constClassP_coe hU hb p 1, hψ, hc,
      hmemU] with x h1 h2 h3 h4 h5 h6 h7 hxU hxK
    have h5' : (one : (Fin d → ℝ) → ℝ) x = 1 := h5
    rw [h1, h2, h3, h4, h5', h6, h7]
    have hlt : ψc x < M + ε n := by
      by_contra hcon
      exact hxK ⟨subset_closure hxU, not_lt.mp hcon⟩
    refine max_eq_right ?_
    simp only [smul_eq_mul, mul_one]
    linarith
  -- `ψ − (c + εₙ·1) → ψ − c` in `W^{1,p}(U)`
  have hlim : Tendsto (fun n => ψ - (c + ε n • one)) atTop (𝓝 (ψ - c)) := by
    have h1 : Tendsto (fun n => ε n • one) atTop (𝓝 ((0 : ℝ) • one)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const one
    rw [zero_smul] at h1
    have h2 := (tendsto_const_nhds (x := c)).add h1
    rw [add_zero] at h2
    exact (tendsto_const_nhds (x := ψ)).sub h2
  exact mem_WkpU0_of_tendsto hvmem (tendsto_posPartElem hpt hlim)

/-- **Boundary comparison via a continuous boundary datum.** `U` bounded, `u, ψ ∈ W^{1,p}(U)` with
`u − ψ ∈ W₀^{1,p}(U)`, `ψ` a.e. equal to a function continuous on `closure U` which is `≤ M` on
`∂U`; then `(u − M)⁺ ∈ W₀^{1,p}(U)`. -/
theorem posPartElem_sub_const_mem_WkpU0_of_sub_mem_of_continuousOn [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hb : Bornology.IsBounded U) {u ψ : WkpU d 1 p U hU} (h1 : u - ψ ∈ WkpU0 d 1 p U hU)
    {ψc : (Fin d → ℝ) → ℝ} (hψc : ContinuousOn ψc (closure U)) (hψ : ⇑ψ =ᵐ[μU d U] ψc) {M : ℝ}
    (hM : ∀ x ∈ frontier U, ψc x ≤ M) (c : WkpU d 1 p U hU)
    (hc : ⇑c =ᵐ[μU d U] fun _ => M) :
    posPartElem (u - c) ∈ WkpU0 d 1 p U hU :=
  posPartElem_sub_mem_WkpU0_of_sub_mem hpt h1
    (posPartElem_sub_const_mem_WkpU0_of_continuousOn hpt hb ψ hψc hψ hM c hc)

end Sobolev
