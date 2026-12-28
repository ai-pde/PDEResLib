import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Order.ToIntervalMod
import PDE.FunctionSpaces.SobolevSpace.SobolevOneDim
import PDE.FunctionSpaces.SobolevSpace.HkSpaces
import PDE.FunctionSpaces.SobolevSpace.WeakDerivative1D

/-!
# Point evaluation of one-dimensional Sobolev functions

Functions in `W^{1,p}` of an interval (or of `ℝ`) are only defined almost everywhere, yet they
have a well-defined value at every point: the value of their (unique) continuous representative.
This module makes this precise for two situations.

* **The interval `(0,1)`** (`SobolevOneDim.PointEval`): for `u ∈ H¹(0,1) = W^{1,2}((0,1))`,
  `IsContRep u ũ` says that `ũ : ℝ¹ → ℝ` is continuous and agrees a.e. with `u` on `(0,1)`. Any
  two such representatives agree on `[0,1]` (`IsContRep.eqOn_closure`), so the *trace at `0`*
  `traceZero u := ũ (emb 0)` is well defined (`traceZero_eq`), satisfies
  `ũ (emb t) = traceZero u + ∫_0^t u'` (`IsContRep.apply_emb_eq`), is linear (`traceZeroₗ`) and
  bounded, `|traceZero u| ≤ 2 ‖u‖_{H¹}` (`abs_traceZero_le`), hence a continuous linear
  functional `traceZeroCLM : H¹(0,1) →L[ℝ] ℝ`. The identity
  `∫_0^1 u v = (traceZero u) ∫_0^1 v + ∫_0^1 u'(s) (∫_s^1 v) ds` (`integral_mul_eq_traceZero`)
  is the tool for computing Riesz representers of `traceZero`.
* **The real line** (`SobolevOneDim.PointEval.Line`): every `u ∈ W^{1,p}(ℝ)` has a continuous
  representative `ũ` with `ũ x − ũ y = ∫_y^x u'` (`exists_isContRepLine_sub`); it is unique
  (`IsContRepLine.eq`), so the *point values* `pointValue u t := ũ (emb t)` are well defined, and
  the values at the integers are square-summable:
  `∑' n : ℤ, (pointValue u n)² ≤ 2 ‖u‖²_{L²} + 2 ‖u'‖²_{L²}` (`tsum_sq_pointValue_le`).

The analytic tools are Fubini on the triangle `{a < s ≤ t < b}`
(`integral_primitive_mul_eq`), the trivial bound `|∫_U f| ≤ ‖f‖_{L²(U)}` on a set of measure at
most one (`abs_integral_le_toReal_eLpNorm_two`), and the primitive of the weak derivative
(`SobolevOneDim.isWeakMultiDerivU_primitive`, localised to bounded intervals for `ℝ`).
-/

open MeasureTheory Set Filter Topology ENNReal

namespace SobolevOneDim

namespace PointEval

/-! ## Two elementary integral identities/inequalities -/

/-- **Fubini on the triangle.** If `g` is integrable on `ℝ` and `h` is
integrable on `(a, b)`, then `∫_a^b (∫_a^t g) h(t) dt = ∫_a^b g(s) (∫_s^b h) ds`. -/
theorem integral_primitive_mul_eq {a b : ℝ} {g : ℝ → ℝ} (hg : Integrable g)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo a b)) :
    ∫ t in Ioo a b, (∫ s in a..t, g s) * h t = ∫ s in Ioo a b, g s * ∫ t in s..b, h t := by
  set S : Set (ℝ × ℝ) := {z | a < z.2 ∧ z.2 ≤ z.1} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set F : ℝ × ℝ → ℝ := S.indicator fun z ↦ h z.1 * g z.2 with hFdef
  have hFint : Integrable F ((volume.restrict (Ioo a b)).prod volume) :=
    (hh.mul_prod hg).indicator hS
  -- Step 1: the left side as an iterated integral
  have h1 : ∫ t in Ioo a b, (∫ s in a..t, g s) * h t = ∫ t in Ioo a b, ∫ s, F (t, s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hFt : (fun s ↦ F (t, s)) = (Ioc a t).indicator fun s ↦ h t * g s := by
      funext s
      simp only [hFdef, hSdef, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
    rw [hFt, integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le ht.1.le, mul_comm]
  -- Step 2: Fubini
  have h2 : ∫ t in Ioo a b, ∫ s, F (t, s) = ∫ s, ∫ t in Ioo a b, F (t, s) :=
    integral_integral_swap (f := fun t s ↦ F (t, s)) hFint
  -- Step 3: the inner integral
  have h3 : ∀ s, ∫ t in Ioo a b, F (t, s) = (Ioo a b).indicator (fun s ↦ g s * ∫ t in s..b, h t) s := by
    intro s
    by_cases has : a < s
    · have hFs : (fun t ↦ F (t, s)) = (Ici s).indicator fun t ↦ h t * g s := by
        funext t
        simp only [hFdef, hSdef, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici, has, true_and]
      rw [hFs, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      by_cases hsb : s < b
      · have hset : Ici s ∩ Ioo a b = Ico s b := by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
        rw [hset, integral_mul_const, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hsb.le, indicator_of_mem (show s ∈ Ioo a b from ⟨has, hsb⟩), mul_comm]
      · have hset : Ici s ∩ Ioo a b = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_empty_iff_false, iff_false, not_and,
            not_lt]
          intro h1 _; linarith
        rw [hset, Measure.restrict_empty, integral_zero_measure,
          indicator_of_notMem (s := Ioo a b) (fun h ↦ hsb h.2)]
    · have hFs : (fun t ↦ F (t, s)) = fun _ ↦ (0 : ℝ) := by
        funext t
        simp only [hFdef, hSdef, Set.indicator, Set.mem_ofPred_eq, has, false_and, ite_false]
      rw [hFs, integral_zero, indicator_of_notMem (s := Ioo a b) (fun h ↦ has h.1)]
  -- Step 4: assemble
  rw [h1, h2]
  simp_rw [h3]
  rw [integral_indicator measurableSet_Ioo]

/-- On a set of measure at most one, `|∫ f| ≤ ‖f‖_{L²}`. -/
theorem abs_integral_le_toReal_eLpNorm_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ univ ≤ 1) {f : α → ℝ} (hf : MemLp f 2 μ) :
    |∫ x, f x ∂μ| ≤ (eLpNorm f 2 μ).toReal := by
  have h1 : ‖∫ x, f x ∂μ‖ ≤ (eLpNorm f 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    have := norm_integral_le_lintegral_norm (μ := μ) f
    simpa only [ofReal_norm] using this
  have h2 : eLpNorm f 1 μ ≤ eLpNorm f 2 μ := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
      (by norm_num) hf.aestronglyMeasurable
    refine h.trans ?_
    calc eLpNorm f 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
        ≤ eLpNorm f 2 μ * 1 := by
          gcongr
          have hexp : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by norm_num
          calc μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
              ≤ (1 : ℝ≥0∞) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
                ENNReal.rpow_le_rpow hμ hexp
            _ = 1 := ENNReal.one_rpow _
      _ = eLpNorm f 2 μ := mul_one _
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (ENNReal.toReal_mono hf.eLpNorm_ne_top h2)

/-- `‖WkpU.toLp u‖ = ‖u‖_{L^p}`. -/
theorem norm_toLp_eq {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d k p U hU) :
    ‖WkpU.toLp u‖ = (eLpNorm (u : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def, WkpU.toLp, eLpNorm_congr_ae (WkpU.memLp u).coeFn_toLp]

/-- `‖WkpU.derivtoLp u n hn s‖ = ‖D^s u‖_{L^p}`. -/
theorem norm_derivtoLp_eq {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖WkpU.derivtoLp u n hn s‖ =
      (eLpNorm (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def, WkpU.derivtoLp, eLpNorm_congr_ae (WkpU.weakDeriv_memLp u n hn s).coeFn_toLp]

/-! ## Geometry of the interval `(0,1) ⊆ ℝ¹` -/

theorem volume_Ioo1 (a b : ℝ) : volume (Ioo1 a b) = ENNReal.ofReal (b - a) := by
  have h := measurableEmbedding_emb.map_apply volume (Ioo1 a b)
  rw [measurePreserving_emb.map_eq, emb_preimage_Ioo1] at h
  rw [h, Real.volume_Ioo]

theorem μU_Ioo1_univ_le_one : μU 1 (Ioo1 0 1) univ ≤ 1 := by
  rw [μU, Measure.restrict_apply_univ, volume_Ioo1, sub_zero, ENNReal.ofReal_one]

theorem emb_mem_closure_Ioo1 {a b : ℝ} (hab : a ≠ b) {t : ℝ} (ht : t ∈ Icc a b) :
    emb t ∈ closure (Ioo1 a b) := by
  rw [Ioo1_eq_image]
  apply image_closure_subset_closure_image continuous_emb
  rw [closure_Ioo hab]
  exact ⟨t, ht, rfl⟩

/-! ## The trace at `0` on `H¹(0,1)` -/

/-- `Fin ((1 : ℕ+) : ℕ)` is a singleton (so sums over multi-indices `Fin n → Fin 1` collapse). -/
instance instUniqueFinPNatOne : Unique (Fin ((1 : ℕ+) : ℕ)) := Fin.instUnique

/-- The Sobolev space `H¹(0,1) = W^{1,2}((0,1))`, realised on `Ioo1 0 1 ⊆ ℝ¹`. -/
abbrev H1I : Type := HkU 1 1 (Ioo1 0 1) (isOpen_Ioo1 0 1)

/-- The weak derivative `u'` of `u ∈ H¹(0,1)`, as a function on `ℝ¹`. -/
noncomputable def wder (u : H1I) : R1 → ℝ :=
  (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ (0 : Fin ((1 : ℕ+) : ℕ))) : R1 → ℝ)

/-- The weak derivative of `u ∈ H¹(0,1)` transported to `ℝ` and extended by `0` off `(0,1)`. -/
noncomputable def G (u : H1I) : ℝ → ℝ := gExt 0 1 (wder u)

/-- The weak derivative `u'` of `u ∈ H¹(0,1)` as an element of `L²(0,1)`. -/
noncomputable def dLp (u : H1I) : Lp ℝ 2 (μU 1 (Ioo1 0 1)) :=
  WkpU.derivtoLp u 1 le_rfl (fun _ ↦ (0 : Fin ((1 : ℕ+) : ℕ)))

theorem memLp_wder (u : H1I) : MemLp (wder u) 2 (μU 1 (Ioo1 0 1)) :=
  WkpU.weakDeriv_memLp u 1 le_rfl _

theorem norm_dLp_eq (u : H1I) : ‖dLp u‖ = (eLpNorm (wder u) 2 (μU 1 (Ioo1 0 1))).toReal :=
  norm_derivtoLp_eq u 1 le_rfl _

theorem norm_dLp_le (u : H1I) : ‖dLp u‖ ≤ ‖u‖ := WkpU.norm_derivtoLp_le u 1 le_rfl _

theorem integrableOn_wder (u : H1I) : IntegrableOn (wder u) (Ioo1 0 1) :=
  (memLp_wder u).integrable one_le_two

theorem integrable_G (u : H1I) : Integrable (G u) := integrable_gExt (integrableOn_wder u)

theorem G_of_mem (u : H1I) {t : ℝ} (ht : t ∈ Ioo 0 1) : G u t = wder u (emb t) := gExt_of_mem ht

theorem G_of_notMem (u : H1I) {t : ℝ} (ht : t ∉ Ioo 0 1) : G u t = 0 := gExt_of_notMem ht

/-- The primitive `P u t = ∫_0^t u'`. -/
noncomputable def P (u : H1I) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, G u s

theorem continuous_P (u : H1I) : Continuous (P u) :=
  intervalIntegral.continuous_primitive (fun _ _ ↦ (integrable_G u).intervalIntegrable) 0

/-- `ũ` is a continuous representative of `u ∈ H¹(0,1)`: continuous on `ℝ¹` and a.e. equal to
`u` on `(0,1)`. -/
def IsContRep (u : H1I) (ũ : R1 → ℝ) : Prop :=
  Continuous ũ ∧ (u : R1 → ℝ) =ᵐ[μU 1 (Ioo1 0 1)] ũ

theorem exists_isContRep_sub (u : H1I) :
    ∃ ũ : R1 → ℝ, IsContRep u ũ ∧ ∀ x ∈ Ioo1 0 1, ∀ y ∈ Ioo1 0 1,
      ũ x - ũ y = ∫ t in (y 0)..(x 0), wder u (emb t) := by
  obtain ⟨ũ, hc, hae, hsub⟩ := SobolevOneDim.WkpU.exists_continuous_rep zero_lt_one one_le_two u
  exact ⟨ũ, ⟨hc, hae⟩, hsub⟩

/-- **Uniqueness of the continuous representative on the open interval.** -/
theorem IsContRep.eqOn {u : H1I} {ũ₁ ũ₂ : R1 → ℝ} (h₁ : IsContRep u ũ₁) (h₂ : IsContRep u ũ₂) :
    EqOn ũ₁ ũ₂ (Ioo1 0 1) :=
  Measure.eqOn_open_of_ae_eq (μ := volume) (h₁.2.symm.trans h₂.2) (isOpen_Ioo1 0 1)
    h₁.1.continuousOn h₂.1.continuousOn

/-- **Uniqueness of the continuous representative up to the boundary.** -/
theorem IsContRep.eqOn_closure {u : H1I} {ũ₁ ũ₂ : R1 → ℝ} (h₁ : IsContRep u ũ₁)
    (h₂ : IsContRep u ũ₂) : EqOn ũ₁ ũ₂ (closure (Ioo1 0 1)) :=
  (h₁.eqOn h₂).of_subset_closure h₁.1.continuousOn h₂.1.continuousOn subset_closure Subset.rfl

theorem IsContRep.add {u₁ u₂ : H1I} {ũ₁ ũ₂ : R1 → ℝ} (h₁ : IsContRep u₁ ũ₁)
    (h₂ : IsContRep u₂ ũ₂) : IsContRep (u₁ + u₂) (ũ₁ + ũ₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  filter_upwards [WkpU.coeFn_add u₁ u₂, h₁.2, h₂.2] with x hx h1 h2
  rw [hx, Pi.add_apply, h1, h2]

theorem IsContRep.smul {u : H1I} {ũ : R1 → ℝ} (c : ℝ) (h : IsContRep u ũ) :
    IsContRep (c • u) (c • ũ) := by
  refine ⟨h.1.const_smul c, ?_⟩
  filter_upwards [WkpU.coeFn_smul c u, h.2] with x hx h1
  rw [hx, Pi.smul_apply, h1]

/-- A chosen continuous representative of `u ∈ H¹(0,1)`. -/
noncomputable def contRep (u : H1I) : R1 → ℝ := Classical.choose (exists_isContRep_sub u)

theorem contRep_isContRep (u : H1I) : IsContRep u (contRep u) :=
  (Classical.choose_spec (exists_isContRep_sub u)).1

theorem contRep_sub (u : H1I) {x y : R1} (hx : x ∈ Ioo1 0 1) (hy : y ∈ Ioo1 0 1) :
    contRep u x - contRep u y = ∫ t in (y 0)..(x 0), wder u (emb t) :=
  (Classical.choose_spec (exists_isContRep_sub u)).2 x hx y hy

/-- **The trace at `0`**: `Tu = u(0)`, the value at `0` of the continuous representative. -/
noncomputable def traceZero (u : H1I) : ℝ := contRep u (emb 0)

/-- **Well-definedness of the trace**: every continuous representative of `u` has the same value
at `0`. -/
theorem traceZero_eq {u : H1I} {ũ : R1 → ℝ} (h : IsContRep u ũ) : ũ (emb 0) = traceZero u :=
  h.eqOn_closure (contRep_isContRep u) (emb_mem_closure_Ioo1 zero_ne_one ⟨le_rfl, zero_le_one⟩)

/-- The continuous representative is the primitive of the weak derivative:
`ũ(t) = Tu + ∫_0^t u'` for `t ∈ [0,1]`. -/
theorem IsContRep.apply_emb_eq {u : H1I} {ũ : R1 → ℝ} (h : IsContRep u ũ) {t : ℝ}
    (ht : t ∈ Icc 0 1) : ũ (emb t) = traceZero u + P u t := by
  -- reduce to the chosen representative
  rw [h.eqOn_closure (contRep_isContRep u) (emb_mem_closure_Ioo1 zero_ne_one ht)]
  set f : ℝ → ℝ := fun s ↦ contRep u (emb s) - P u s with hf
  have hfc : Continuous f :=
    ((contRep_isContRep u).1.comp continuous_emb).sub (continuous_P u)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  -- `f` is constant on `(0,1)`
  have hconst : EqOn f (fun _ ↦ f (1 / 2)) (Ioo 0 1) := by
    intro s hs
    have h1 := contRep_sub u (x := emb s) (y := emb (1 / 2)) hs hhalf
    simp only [emb_apply] at h1
    have h2 : ∫ τ in (1 / 2 : ℝ)..s, wder u (emb τ) = ∫ τ in (1 / 2 : ℝ)..s, G u τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      refine (G_of_mem u ?_).symm
      rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hhalf.1], lt_of_le_of_lt h2 hs.2⟩
      · exact ⟨lt_of_lt_of_le hs.1 h1, by linarith [hhalf.2]⟩
    have h3 : ∫ τ in (1 / 2 : ℝ)..s, G u τ = P u s - P u (1 / 2) := by
      simp only [P]
      rw [intervalIntegral.integral_interval_sub_left (integrable_G u).intervalIntegrable
        (integrable_G u).intervalIntegrable]
    simp only [hf]
    linarith
  -- hence on `[0,1]`
  have hconst' : EqOn f (fun _ ↦ f (1 / 2)) (Icc 0 1) :=
    hconst.of_subset_closure hfc.continuousOn continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  have h0 := hconst' (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have ht' := hconst' ht
  simp only [hf, P, intervalIntegral.integral_same, sub_zero] at h0 ht'
  simp only [P]
  unfold traceZero
  linarith

theorem contRep_apply_emb_eq (u : H1I) {t : ℝ} (ht : t ∈ Icc 0 1) :
    contRep u (emb t) = traceZero u + P u t :=
  (contRep_isContRep u).apply_emb_eq ht

/-! ### Linearity -/

theorem traceZero_add (u₁ u₂ : H1I) : traceZero (u₁ + u₂) = traceZero u₁ + traceZero u₂ := by
  rw [← traceZero_eq ((contRep_isContRep u₁).add (contRep_isContRep u₂))]
  rfl

theorem traceZero_smul (c : ℝ) (u : H1I) : traceZero (c • u) = c * traceZero u := by
  rw [← traceZero_eq ((contRep_isContRep u).smul c)]
  rfl

/-- The trace at `0` as a linear functional on `H¹(0,1)`. -/
noncomputable def traceZeroₗ : H1I →ₗ[ℝ] ℝ where
  toFun := traceZero
  map_add' := traceZero_add
  map_smul' c u := by simp only [RingHom.id_apply, smul_eq_mul]; exact traceZero_smul c u

@[simp] theorem traceZeroₗ_apply (u : H1I) : traceZeroₗ u = traceZero u := rfl

/-! ### Boundedness -/

theorem integral_Ioo1_eq_traceZero_add (u : H1I) :
    ∫ x in Ioo1 0 1, (u : R1 → ℝ) x = traceZero u + ∫ t in Ioo 0 1, P u t := by
  have hP : IntegrableOn (P u) (Ioo 0 1) :=
    ((continuous_P u).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc ∫ x in Ioo1 0 1, (u : R1 → ℝ) x
      = ∫ x in Ioo1 0 1, contRep u x := integral_congr_ae (contRep_isContRep u).2
    _ = ∫ t in Ioo 0 1, contRep u (emb t) := setIntegral_Ioo1 _
    _ = ∫ t in Ioo 0 1, (traceZero u + P u t) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          contRep_apply_emb_eq u (Ioo_subset_Icc_self ht)
    _ = traceZero u + ∫ t in Ioo 0 1, P u t := by
        rw [integral_add (integrable_const _) hP, setIntegral_const, measureReal_def,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]

theorem abs_P_le (u : H1I) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    |P u t| ≤ ∫ x in Ioo1 0 1, |wder u x| := by
  have h1 : |P u t| ≤ ∫ s in (0 : ℝ)..t, |G u s| :=
    intervalIntegral.abs_integral_le_integral_abs ht.1.le
  have h2 : ∫ s in (0 : ℝ)..t, |G u s| ≤ ∫ s in Ioo 0 1, |G u s| := by
    rw [intervalIntegral.integral_of_le ht.1.le]
    refine setIntegral_mono_set (integrable_G u).abs.integrableOn
      (Eventually.of_forall fun s ↦ abs_nonneg _) (Eventually.of_forall ?_)
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have h3 : ∫ s in Ioo 0 1, |G u s| = ∫ x in Ioo1 0 1, |wder u x| := by
    rw [setIntegral_Ioo1 (fun x ↦ |wder u x|)]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [G_of_mem u hs]
  linarith

theorem integral_abs_wder_le (u : H1I) : ∫ x in Ioo1 0 1, |wder u x| ≤ ‖dLp u‖ := by
  rw [norm_dLp_eq]
  have h := abs_integral_le_toReal_eLpNorm_two μU_Ioo1_univ_le_one (memLp_wder u).norm
  simp only [Real.norm_eq_abs] at h
  rw [show (fun x ↦ |wder u x|) = fun x ↦ ‖wder u x‖ from funext fun x ↦ (Real.norm_eq_abs _).symm,
    eLpNorm_norm _ (memLp_wder u).aestronglyMeasurable] at h
  exact (le_abs_self _).trans h

/-- **The trace is bounded**: `|Tu| ≤ ‖u‖_{L²} + ‖u'‖_{L²}`. -/
theorem abs_traceZero_le_add (u : H1I) : |traceZero u| ≤ ‖WkpU.toLp u‖ + ‖dLp u‖ := by
  have h1 : |∫ x in Ioo1 0 1, (u : R1 → ℝ) x| ≤ ‖WkpU.toLp u‖ := by
    rw [norm_toLp_eq]
    exact abs_integral_le_toReal_eLpNorm_two μU_Ioo1_univ_le_one (WkpU.memLp u)
  have h2 : |∫ t in Ioo 0 1, P u t| ≤ ∫ x in Ioo1 0 1, |wder u x| := by
    have hP : IntegrableOn (P u) (Ioo 0 1) :=
      ((continuous_P u).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    calc |∫ t in Ioo 0 1, P u t| ≤ ∫ t in Ioo 0 1, |P u t| := by
          have := norm_integral_le_integral_norm (μ := volume.restrict (Ioo 0 1)) (P u)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∫ t in Ioo 0 1, ∫ x in Ioo1 0 1, |wder u x| :=
          setIntegral_mono_on hP.abs (integrable_const _) measurableSet_Ioo
            fun t ht ↦ abs_P_le u ht
      _ = ∫ x in Ioo1 0 1, |wder u x| := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_smul]
  have h3 := integral_abs_wder_le u
  have h4 := integral_Ioo1_eq_traceZero_add u
  have h5 : traceZero u = (∫ x in Ioo1 0 1, (u : R1 → ℝ) x) - ∫ t in Ioo 0 1, P u t := by
    linarith
  rw [h5]
  calc |(∫ x in Ioo1 0 1, (u : R1 → ℝ) x) - ∫ t in Ioo 0 1, P u t|
      ≤ |∫ x in Ioo1 0 1, (u : R1 → ℝ) x| + |∫ t in Ioo 0 1, P u t| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **The trace is bounded**: `|Tu| ≤ 2 ‖u‖_{H¹(0,1)}`. -/
theorem abs_traceZero_le (u : H1I) : |traceZero u| ≤ 2 * ‖u‖ := by
  have h1 := abs_traceZero_le_add u
  have h2 := WkpU.norm_toLp_le u
  have h3 := norm_dLp_le u
  linarith

/-- **The trace at `0` as a bounded linear functional** `T : H¹(0,1) →L[ℝ] ℝ`, `Tu = u(0)`. -/
noncomputable def traceZeroCLM : H1I →L[ℝ] ℝ :=
  LinearMap.mkContinuous traceZeroₗ 2 fun u ↦ by
    rw [Real.norm_eq_abs, traceZeroₗ_apply]; exact abs_traceZero_le u

@[simp] theorem traceZeroCLM_apply (u : H1I) : traceZeroCLM u = traceZero u := rfl

/-! ### The `H¹` inner product on `(0,1)` and a representation formula -/

/-- The `H¹(0,1)` inner product: `⟪u, v⟫ = ∫_0^1 u v + ∫_0^1 u' v'`. -/
theorem inner_eq (u v : H1I) :
    inner ℝ u v = (∫ x in Ioo1 0 1, (u : R1 → ℝ) x * (v : R1 → ℝ) x) +
      ∫ x in Ioo1 0 1, wder u x * wder v x := by
  show HkU.innerFormula u v = _
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  rw [Fintype.sum_unique]
  congr 1

/-- **Representation formula**: for `u ∈ H¹(0,1)` and `v` integrable on `(0,1)`,
`∫_0^1 u v = Tu ∫_0^1 v + ∫_0^1 u'(s) (∫_s^1 v) ds`. -/
theorem integral_mul_eq_traceZero (u : H1I) {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo 0 1)) :
    ∫ x in Ioo1 0 1, (u : R1 → ℝ) x * v (x 0) =
      traceZero u * (∫ t in Ioo 0 1, v t) + ∫ s in Ioo 0 1, G u s * ∫ t in s..1, v t := by
  have hv' : IntegrableOn v (Icc 0 1) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hv
  have hPv : IntegrableOn (fun t ↦ P u t * v t) (Ioo 0 1) :=
    (hv'.continuousOn_mul (continuous_P u).continuousOn isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc ∫ x in Ioo1 0 1, (u : R1 → ℝ) x * v (x 0)
      = ∫ x in Ioo1 0 1, contRep u x * v (x 0) := by
        refine integral_congr_ae ?_
        filter_upwards [(contRep_isContRep u).2] with x hx
        rw [hx]
    _ = ∫ t in Ioo 0 1, contRep u (emb t) * v t := setIntegral_Ioo1 _
    _ = ∫ t in Ioo 0 1, (traceZero u * v t + P u t * v t) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [contRep_apply_emb_eq u (Ioo_subset_Icc_self ht)]; ring
    _ = traceZero u * (∫ t in Ioo 0 1, v t) + ∫ t in Ioo 0 1, P u t * v t := by
        rw [integral_add (hv.const_mul _) hPv, integral_const_mul]
    _ = traceZero u * (∫ t in Ioo 0 1, v t) + ∫ s in Ioo 0 1, G u s * ∫ t in s..1, v t := by
        rw [show (fun t ↦ P u t * v t) = fun t ↦ (∫ s in (0 : ℝ)..t, G u s) * v t from rfl,
          integral_primitive_mul_eq (integrable_G u) hv]

/-! ## Point values of Sobolev functions on the real line -/

/-- `(‖f‖_{L²})² = ∫ f²`. -/
theorem toReal_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  have hnn : 0 ≤ ∫ a, ‖f a‖ ^ (2 : ℝ≥0∞).toReal ∂μ := integral_nonneg fun a ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, inv_mul_cancel₀ (two_ne_zero' ℝ), Real.rpow_one,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]

namespace Line

variable {p : ℝ≥0∞}

/-- The Sobolev space `W^{1,p}(ℝ)`, realised on `ℝ¹`. -/
abbrev W1pR (p : ℝ≥0∞) : Type := WkpU 1 1 p univ isOpen_univ

/-- The weak derivative `u'` of `u ∈ W^{1,p}(ℝ)`, as a function on `ℝ¹`. -/
noncomputable def wder (u : W1pR p) : R1 → ℝ :=
  (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ (0 : Fin ((1 : ℕ+) : ℕ))) : R1 → ℝ)

/-- The weak derivative `u'` as an element of `L¹_loc(ℝ)`. -/
noncomputable def wderLoc (u : W1pR p) : Lp_locU 1 1 univ :=
  WeakmultiderivU univ u.val (fun _ ↦ (0 : Fin ((1 : ℕ+) : ℕ))) (WkpU.hasWeakDeriv u 1 le_rfl _)

theorem wderLoc_coe (u : W1pR p) : ((wderLoc u : Lp_locU 1 1 univ) : R1 → ℝ) = wder u := rfl

theorem isWeakMultiDerivU_wderLoc (u : W1pR p) :
    IsWeakMultiDerivU univ (fun _ : Fin 1 ↦ (0 : Fin ((1 : ℕ+) : ℕ))) u.val (wderLoc u) :=
  WeakmultiderivU_spec univ u.val _ _

/-- The weak derivative transported to `ℝ`. -/
noncomputable def gLine (u : W1pR p) (t : ℝ) : ℝ := wder u (emb t)

/-- The weak derivative `u'` of `u ∈ W^{1,p}(ℝ)` as an element of `L^p(ℝ)`. -/
noncomputable def dLp (u : W1pR p) : Lp ℝ p (μU 1 univ) :=
  WkpU.derivtoLp u 1 le_rfl (fun _ ↦ (0 : Fin ((1 : ℕ+) : ℕ)))

theorem norm_dLp_eq (u : W1pR p) : ‖dLp u‖ = (eLpNorm (wder u) p (μU 1 univ)).toReal :=
  norm_derivtoLp_eq u 1 le_rfl _

theorem norm_dLp_le [Fact (1 ≤ p)] (u : W1pR p) : ‖dLp u‖ ≤ ‖u‖ :=
  WkpU.norm_derivtoLp_le u 1 le_rfl _

theorem memLp_wder (u : W1pR p) : MemLp (wder u) p volume :=
  (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ ↦ (0 : Fin ((1 : ℕ+) : ℕ)))).mono_measure
    (Sobolev.μU_univ 1).symm.le

theorem memLp_GL (u : W1pR p) : MemLp (gLine u) p volume :=
  (memLp_wder u).comp_measurePreserving measurePreserving_emb

theorem integrableOn_wder_Ioo1 (hp : 1 ≤ p) (u : W1pR p) (a b : ℝ) :
    IntegrableOn (wder u) (Ioo1 a b) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo1 a b)) := isFiniteMeasure_μU_Ioo1 a b
  exact ((memLp_wder u).restrict (Ioo1 a b)).integrable hp

theorem integrableOn_GL_Ioo (hp : 1 ≤ p) (u : W1pR p) (a b : ℝ) :
    IntegrableOn (gLine u) (Ioo a b) :=
  (integrableOn_Ioo1_iff (wder u)).mp (integrableOn_wder_Ioo1 hp u a b)

theorem intervalIntegrable_GL (hp : 1 ≤ p) (u : W1pR p) (a b : ℝ) :
    IntervalIntegrable (gLine u) volume a b := by
  refine ⟨?_, ?_⟩
  · exact (integrableOn_GL_Ioo hp u (a - 1) (b + 1)).mono_set fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact (integrableOn_GL_Ioo hp u (b - 1) (a + 1)).mono_set fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The primitive `x ↦ ∫_0^{x₀} u'` of the weak derivative, as a function on `ℝ¹`. -/
noncomputable def PL (u : W1pR p) (x : R1) : ℝ := ∫ t in (0 : ℝ)..(x 0), gLine u t

theorem continuous_PL (hp : 1 ≤ p) (u : W1pR p) : Continuous (PL u) :=
  (intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_GL hp u a b) 0).comp
    (continuous_apply 0)

theorem exists_tsupport_subset_Ioo1 {φ : R1 → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Ioo1 (-R) R := by
  obtain ⟨M, hM⟩ := hφ.isCompact.exists_bound_of_continuousOn (continuous_apply 0).continuousOn
  refine ⟨|M| + 1, by positivity, fun x hx ↦ ?_⟩
  have h := hM x hx
  rw [Real.norm_eq_abs] at h
  constructor
  · linarith [neg_abs_le (x 0), le_abs_self M]
  · linarith [le_abs_self (x 0), le_abs_self M]

/-- **The primitive of `u'` has weak derivative `u'` on `ℝ`.** -/
theorem isWeakMultiDerivU_PL (hp : 1 ≤ p) (u : W1pR p) :
    IsWeakMultiDerivU univ (fun _ : Fin 1 ↦ (0 : Fin ((1 : ℕ+) : ℕ)))
      (Sobolev.contClass (U := univ) (continuous_PL hp u)) (wderLoc u) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  obtain ⟨R, hR, hsupp⟩ := exists_tsupport_subset_Ioo1 hφ.1
  have hψ1 : ContDiff ℝ 1 fun s ↦ φ (emb s) := hφ1.comp contDiff_emb
  have hψs : tsupport (fun s ↦ φ (emb s)) ⊆ Ioo (-R) R := tsupport_comp_emb_subset hsupp
  have hψc : HasCompactSupport fun s ↦ φ (emb s) := hasCompactSupport_comp_emb hsupp
  have hψ0 : ∀ t, t ∉ Ioo (-R) R → φ (emb t) = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport (f := fun s ↦ φ (emb s)) fun h ↦ ht (hψs h)
  have hψ'0 : ∀ t, t ∉ Ioo (-R) R → deriv (fun s ↦ φ (emb s)) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψs (tsupport_deriv_subset h))
  have hψ'cont : Continuous (deriv fun s ↦ φ (emb s)) := hψ1.continuous_deriv le_rfl
  have hgint : IntegrableOn (wder u) (Ioo1 (-R) R) := integrableOn_wder_Ioo1 hp u (-R) R
  have hg'int : Integrable (gExt (-R) R (wder u)) := integrable_gExt hgint
  -- the primitive on `(-R, R)`, up to a constant
  have hPt : ∀ t ∈ Ioo (-R) R, PL u (emb t) =
      (∫ s in (-R)..t, gExt (-R) R (wder u) s) - ∫ s in (-R)..(0 : ℝ), gLine u s := by
    intro t ht
    simp only [PL, emb_apply]
    rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_GL hp u _ _)
      (intervalIntegrable_GL hp u _ _)]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith [ht.1]),
      intervalIntegral.integral_of_le (by linarith [ht.1])]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [gExt_of_mem ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩]
    rfl
  have hint1 : IntegrableOn
      (fun t ↦ (∫ s in (-R)..t, gExt (-R) R (wder u) s) * deriv (fun s ↦ φ (emb s)) t)
      (Ioo (-R) R) :=
    (((intervalIntegral.continuous_primitive (fun _ _ ↦ hg'int.intervalIntegrable) (-R)).mul
      hψ'cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn
      (fun t ↦ (∫ s in (-R)..(0 : ℝ), gLine u s) * deriv (fun s ↦ φ (emb s)) t) (Ioo (-R) R) :=
    ((hψ'cont.integrable_of_hasCompactSupport hψc.deriv).const_mul _).integrableOn
  have h0 : ∫ t in Ioo (-R) R, deriv (fun s ↦ φ (emb s)) t = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hψ'0]
    exact WeakDeriv1D.integral_deriv_eq_zero_of_hasCompactSupport hψ1 hψc
  calc ∫ x in univ, (Sobolev.contClass (U := univ) (continuous_PL hp u) : R1 → ℝ) x *
          fderiv ℝ φ x (Pi.single 0 1)
      = ∫ x in univ, PL u x * fderiv ℝ φ x (Pi.single 0 1) := by
        refine integral_congr_ae ?_
        filter_upwards [Sobolev.contClass_coe (U := univ) (continuous_PL hp u)] with x hx
        rw [hx]
    _ = ∫ t, PL u (emb t) * deriv (fun s ↦ φ (emb s)) t := by
        rw [Measure.restrict_univ,
          ← measurePreserving_emb.integral_comp measurableEmbedding_emb
            (fun x ↦ PL u x * fderiv ℝ φ x (Pi.single 0 1))]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only
        rw [deriv_comp_emb hφ1]
    _ = ∫ t in Ioo (-R) R, PL u (emb t) * deriv (fun s ↦ φ (emb s)) t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          rw [hψ'0 t ht, mul_zero]).symm
    _ = ∫ t in Ioo (-R) R, ((∫ s in (-R)..t, gExt (-R) R (wder u) s) - ∫ s in (-R)..(0 : ℝ), gLine u s) *
          deriv (fun s ↦ φ (emb s)) t :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hPt t ht]
    _ = (∫ t in Ioo (-R) R, (∫ s in (-R)..t, gExt (-R) R (wder u) s) * deriv (fun s ↦ φ (emb s)) t)
          - (∫ s in (-R)..(0 : ℝ), gLine u s) * ∫ t in Ioo (-R) R, deriv (fun s ↦ φ (emb s)) t := by
        simp_rw [sub_mul]
        rw [integral_sub hint1 hint2, integral_const_mul]
    _ = -∫ t in Ioo (-R) R, gExt (-R) R (wder u) t * φ (emb t) := by
        rw [integral_primitive_mul_deriv hg'int (fun t ht ↦ gExt_of_notMem ht) hψ1 hψs, h0,
          mul_zero, sub_zero]
    _ = -∫ t in Ioo (-R) R, gLine u t * φ (emb t) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [gExt_of_mem ht]
        rfl
    _ = -∫ t, gLine u t * φ (emb t) := by
        congr 1
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          rw [hψ0 t ht, mul_zero]
    _ = -∫ x in univ, (wderLoc u : R1 → ℝ) x * φ x := by
        rw [Measure.restrict_univ,
          ← measurePreserving_emb.integral_comp measurableEmbedding_emb
            (fun x ↦ (wderLoc u : R1 → ℝ) x * φ x)]
        rfl

/-- **Global continuous representative on `ℝ`**: every `u ∈ W^{1,p}(ℝ)`, `1 ≤ p`, agrees a.e.
with a continuous `ũ` satisfying `ũ x − ũ y = ∫_y^x u'` for all `x, y`. -/
theorem exists_isContRepLine_sub (hp : 1 ≤ p) (u : W1pR p) :
    ∃ ũ : R1 → ℝ, Continuous ũ ∧ (u : R1 → ℝ) =ᵐ[μU 1 univ] ũ ∧
      ∀ x y : R1, ũ x - ũ y = ∫ t in (y 0)..(x 0), gLine u t := by
  set V : Lp_locU 1 1 univ := Sobolev.contClass (U := univ) (continuous_PL hp u)
  have hV : IsWeakMultiDerivU univ (fun _ : Fin 1 ↦ (0 : Fin ((1 : ℕ+) : ℕ))) V (wderLoc u) :=
    isWeakMultiDerivU_PL hp u
  have hdiff : IsWeakMultiDerivU univ (fun _ : Fin 1 ↦ (0 : Fin ((1 : ℕ+) : ℕ))) (u.val - V) 0 := by
    have h := isWeakMultiDerivU_sub isOpen_univ (isWeakMultiDerivU_wderLoc u) hV
    rwa [sub_self] at h
  obtain ⟨c, hc⟩ := Mollifier.ae_eq_const_of_weakDeriv_zero isOpen_univ isConnected_univ
    (u.val - V) (fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hdiff)
  refine ⟨fun x ↦ PL u x + c, (continuous_PL hp u).add continuous_const, ?_, ?_⟩
  · filter_upwards [hc, AEEqFun.coeFn_sub (u.val : R1 →ₘ[μU 1 univ] ℝ) V,
      Sobolev.contClass_coe (U := univ) (continuous_PL hp u)] with x hx1 hx2 hx3
    rw [show ((u.val - V : Lp_locU 1 1 univ) : R1 →ₘ[μU 1 univ] ℝ) =
      (u.val : R1 →ₘ[μU 1 univ] ℝ) - V from rfl, hx2, Pi.sub_apply] at hx1
    change (V : R1 → ℝ) x = PL u x at hx3
    linarith
  · intro x y
    simp only [PL]
    rw [add_sub_add_right_eq_sub, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_GL hp u _ _) (intervalIntegrable_GL hp u _ _)]

/-- `ũ` is a continuous representative of `u ∈ W^{1,p}(ℝ)`. -/
def IsContRepLine (u : W1pR p) (ũ : R1 → ℝ) : Prop :=
  Continuous ũ ∧ (u : R1 → ℝ) =ᵐ[μU 1 univ] ũ

/-- **Uniqueness of the continuous representative on `ℝ`.** -/
theorem IsContRepLine.eq {u : W1pR p} {ũ₁ ũ₂ : R1 → ℝ} (h₁ : IsContRepLine u ũ₁)
    (h₂ : IsContRepLine u ũ₂) : ũ₁ = ũ₂ := by
  have h : ũ₁ =ᵐ[μU 1 univ] ũ₂ := h₁.2.symm.trans h₂.2
  rw [Sobolev.μU_univ] at h
  exact (Continuous.ae_eq_iff_eq volume h₁.1 h₂.1).mp h

variable [Fact (1 ≤ p)]

/-- The continuous representative of `u ∈ W^{1,p}(ℝ)`. -/
noncomputable def contRepLine (u : W1pR p) : R1 → ℝ :=
  Classical.choose (exists_isContRepLine_sub Fact.out u)

theorem contRepLine_isContRepLine (u : W1pR p) : IsContRepLine u (contRepLine u) :=
  ⟨(Classical.choose_spec (exists_isContRepLine_sub Fact.out u)).1,
    (Classical.choose_spec (exists_isContRepLine_sub Fact.out u)).2.1⟩

theorem contRepLine_sub (u : W1pR p) (x y : R1) :
    contRepLine u x - contRepLine u y = ∫ t in (y 0)..(x 0), gLine u t :=
  (Classical.choose_spec (exists_isContRepLine_sub Fact.out u)).2.2 x y

/-- **Point values** of `u ∈ W^{1,p}(ℝ)`: `u(t)` is the value at `t` of the continuous
representative. -/
noncomputable def pointValue (u : W1pR p) (t : ℝ) : ℝ := contRepLine u (emb t)

/-- **Well-definedness of point values**: any continuous representative gives the same values. -/
theorem pointValue_eq {u : W1pR p} {ũ : R1 → ℝ} (h : IsContRepLine u ũ) (t : ℝ) :
    ũ (emb t) = pointValue u t := by
  rw [h.eq (contRepLine_isContRepLine u)]; rfl

theorem pointValue_sub (u : W1pR p) (s t : ℝ) :
    pointValue u t - pointValue u s = ∫ τ in s..t, gLine u τ :=
  contRepLine_sub u (emb t) (emb s)

end Line

namespace Line

/-- The Sobolev space `H¹(ℝ) = W^{1,2}(ℝ)`. -/
abbrev H1R : Type := WkpU 1 1 2 univ isOpen_univ

/-- The continuous representative of `u ∈ H¹(ℝ)` transported to `ℝ`. -/
noncomputable def uR (u : H1R) (t : ℝ) : ℝ := contRepLine u (emb t)

theorem continuous_uR (u : H1R) : Continuous (uR u) :=
  (contRepLine_isContRepLine u).1.comp continuous_emb

theorem memLp_uR (u : H1R) : MemLp (uR u) 2 volume := by
  have h1 : MemLp (u : R1 → ℝ) 2 volume :=
    (WkpU.memLp u).mono_measure (Sobolev.μU_univ 1).symm.le
  have h2 : MemLp (contRepLine u) 2 volume := by
    refine (memLp_congr_ae ?_).mp h1
    exact (contRepLine_isContRepLine u).2.filter_mono (ae_mono (Sobolev.μU_univ 1).symm.le)
  exact h2.comp_measurePreserving measurePreserving_emb

/-- **Per-cell estimate**: `|u(a)|² ≤ 2 ∫_a^{a+1} |u|² + 2 ∫_a^{a+1} |u'|²`. -/
theorem sq_pointValue_le (u : H1R) (a : ℝ) :
    pointValue u a ^ 2 ≤
      2 * (∫ t in Ioo a (a + 1), uR u t ^ 2) + 2 * ∫ t in Ioo a (a + 1), gLine u t ^ 2 := by
  set I : Set ℝ := Ioo a (a + 1) with hI
  have hμ : (volume.restrict I) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, hI, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
  have hmeas : MeasurableSet I := measurableSet_Ioo
  have hGint : IntegrableOn (gLine u) I := integrableOn_GL_Ioo one_le_two u a (a + 1)
  -- `u(a) = ∫_I u − ∫_I (∫_a^t u')`
  have hPI : IntegrableOn (fun t ↦ ∫ τ in a..t, gLine u τ) I :=
    ((intervalIntegral.continuous_primitive (fun _ _ ↦ intervalIntegrable_GL one_le_two u _ _)
      a).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have huI : IntegrableOn (uR u) I :=
    ((continuous_uR u).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hval : pointValue u a = (∫ t in I, uR u t) - ∫ t in I, ∫ τ in a..t, gLine u τ := by
    have h1 : ∫ t in I, uR u t = ∫ t in I, (pointValue u a + ∫ τ in a..t, gLine u τ) :=
      setIntegral_congr_fun hmeas fun t _ ↦ by
        have := pointValue_sub u a t
        unfold uR; unfold pointValue at this ⊢; linarith
    rw [h1, integral_add (integrable_const _) hPI, setIntegral_const, measureReal_def, hI,
      Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal zero_le_one, one_smul]
    ring
  -- the two terms
  have hA : |∫ t in I, uR u t| ≤ (eLpNorm (uR u) 2 (volume.restrict I)).toReal :=
    abs_integral_le_toReal_eLpNorm_two hμ ((memLp_uR u).restrict I)
  have hB : |∫ t in I, ∫ τ in a..t, gLine u τ| ≤ (eLpNorm (gLine u) 2 (volume.restrict I)).toReal := by
    have hpt : ∀ t ∈ I, |∫ τ in a..t, gLine u τ| ≤ ∫ τ in I, |gLine u τ| := by
      intro t ht
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1.le).trans ?_
      rw [intervalIntegral.integral_of_le ht.1.le]
      refine setIntegral_mono_set hGint.abs (Eventually.of_forall fun s ↦ abs_nonneg _)
        (Eventually.of_forall fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
    calc |∫ t in I, ∫ τ in a..t, gLine u τ| ≤ ∫ t in I, |∫ τ in a..t, gLine u τ| := by
          have := norm_integral_le_integral_norm (μ := volume.restrict I) fun t ↦ ∫ τ in a..t, gLine u τ
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∫ t in I, ∫ τ in I, |gLine u τ| :=
          setIntegral_mono_on hPI.abs (integrable_const _) hmeas hpt
      _ = ∫ τ in I, |gLine u τ| := by
          rw [setIntegral_const, measureReal_def, hI, Real.volume_Ioo, add_sub_cancel_left,
            ENNReal.toReal_ofReal zero_le_one, one_smul]
      _ ≤ (eLpNorm (gLine u) 2 (volume.restrict I)).toReal := by
          have h := abs_integral_le_toReal_eLpNorm_two hμ (((memLp_GL u).restrict I).norm)
          simp only [Real.norm_eq_abs] at h
          rw [show (fun x ↦ |gLine u x|) = fun x ↦ ‖gLine u x‖ from
            funext fun x ↦ (Real.norm_eq_abs _).symm, eLpNorm_norm _ ((memLp_GL u).restrict I).aestronglyMeasurable] at h
          exact (le_abs_self _).trans h
  have hA2 := toReal_eLpNorm_two_sq ((memLp_uR u).restrict I)
  have hB2 := toReal_eLpNorm_two_sq ((memLp_GL u).restrict I)
  have habs : |pointValue u a| ≤ (eLpNorm (uR u) 2 (volume.restrict I)).toReal +
      (eLpNorm (gLine u) 2 (volume.restrict I)).toReal := by
    rw [hval]
    exact (abs_sub _ _).trans (add_le_add hA hB)
  have hsq : pointValue u a ^ 2 ≤ ((eLpNorm (uR u) 2 (volume.restrict I)).toReal +
      (eLpNorm (gLine u) 2 (volume.restrict I)).toReal) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
    nlinarith [sq_nonneg (x - y)]
  calc pointValue u a ^ 2 ≤ _ := hsq
    _ ≤ 2 * (eLpNorm (uR u) 2 (volume.restrict I)).toReal ^ 2 +
        2 * (eLpNorm (gLine u) 2 (volume.restrict I)).toReal ^ 2 := h2 _ _
    _ = _ := by rw [hA2, hB2]

theorem pairwise_disjoint_cells :
    Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Ioo (n : ℝ) (n + 1)) :=
  (pairwise_disjoint_Ico_intCast (α := ℝ)).mono fun _ _ h ↦
    h.mono Ioo_subset_Ico_self Ioo_subset_Ico_self

theorem hasSum_cells {f : ℝ → ℝ} (hf : Integrable f) :
    HasSum (fun n : ℤ ↦ ∫ t in Ioo (n : ℝ) (n + 1), f t)
      (∫ t in ⋃ n : ℤ, Ioo (n : ℝ) (n + 1), f t) :=
  hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) pairwise_disjoint_cells hf.integrableOn

theorem integral_uR_sq (u : H1R) : ∫ t, uR u t ^ 2 = ‖WkpU.toLp u‖ ^ 2 := by
  rw [norm_toLp_eq, toReal_eLpNorm_two_sq (WkpU.memLp u)]
  have h1 : ∫ x, (u : R1 → ℝ) x ^ 2 ∂(μU 1 univ) = ∫ x, contRepLine u x ^ 2 ∂(μU 1 univ) := by
    refine integral_congr_ae ?_
    filter_upwards [(contRepLine_isContRepLine u).2] with x hx
    rw [hx]
  rw [h1, Sobolev.μU_univ, ← measurePreserving_emb.integral_comp measurableEmbedding_emb
    (fun x ↦ contRepLine u x ^ 2)]
  rfl

theorem integral_gLine_sq (u : H1R) : ∫ t, gLine u t ^ 2 = ‖dLp u‖ ^ 2 := by
  have hm : MemLp (wder u) 2 (μU 1 univ) := WkpU.weakDeriv_memLp u 1 le_rfl _
  rw [norm_dLp_eq, toReal_eLpNorm_two_sq hm, Sobolev.μU_univ,
    ← measurePreserving_emb.integral_comp measurableEmbedding_emb (fun x ↦ wder u x ^ 2)]
  rfl

/-- **Square-summability of the integer point values** of `u ∈ H¹(ℝ)`:
`∑_{n ∈ ℤ} |u(n)|² ≤ 2 ‖u‖²_{L²(ℝ)} + 2 ‖u'‖²_{L²(ℝ)}`, and in particular the series converges. -/
theorem summable_sq_pointValue_and_tsum_le (u : H1R) :
    Summable (fun n : ℤ ↦ pointValue u n ^ 2) ∧
      ∑' n : ℤ, pointValue u n ^ 2 ≤ 2 * ‖WkpU.toLp u‖ ^ 2 + 2 * ‖dLp u‖ ^ 2 := by
  have hF1 : Integrable fun t ↦ uR u t ^ 2 := (memLp_uR u).integrable_sq
  have hF2 : Integrable fun t ↦ gLine u t ^ 2 := (memLp_GL u).integrable_sq
  have hs1 := hasSum_cells hF1
  have hs2 := hasSum_cells hF2
  have hbound : Summable fun n : ℤ ↦
      2 * (∫ t in Ioo (n : ℝ) (n + 1), uR u t ^ 2) + 2 * ∫ t in Ioo (n : ℝ) (n + 1), gLine u t ^ 2 :=
    (hs1.summable.mul_left 2).add (hs2.summable.mul_left 2)
  have hle : ∀ n : ℤ, pointValue u n ^ 2 ≤
      2 * (∫ t in Ioo (n : ℝ) (n + 1), uR u t ^ 2) + 2 * ∫ t in Ioo (n : ℝ) (n + 1), gLine u t ^ 2 :=
    fun n ↦ sq_pointValue_le u n
  have hsum : Summable fun n : ℤ ↦ pointValue u n ^ 2 :=
    Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) hle hbound
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℤ, pointValue u n ^ 2
      ≤ ∑' n : ℤ, (2 * (∫ t in Ioo (n : ℝ) (n + 1), uR u t ^ 2) +
          2 * ∫ t in Ioo (n : ℝ) (n + 1), gLine u t ^ 2) := hsum.tsum_le_tsum hle hbound
    _ = 2 * (∫ t in ⋃ n : ℤ, Ioo (n : ℝ) (n + 1), uR u t ^ 2) +
          2 * ∫ t in ⋃ n : ℤ, Ioo (n : ℝ) (n + 1), gLine u t ^ 2 := by
        rw [(hs1.summable.mul_left 2).tsum_add (hs2.summable.mul_left 2),
          hs1.summable.tsum_mul_left, hs2.summable.tsum_mul_left, hs1.tsum_eq, hs2.tsum_eq]
    _ ≤ 2 * (∫ t, uR u t ^ 2) + 2 * ∫ t, gLine u t ^ 2 := by
        have e1 := setIntegral_le_integral (s := ⋃ n : ℤ, Ioo (n : ℝ) (n + 1)) hF1
          (Eventually.of_forall fun t ↦ sq_nonneg (uR u t))
        have e2 := setIntegral_le_integral (s := ⋃ n : ℤ, Ioo (n : ℝ) (n + 1)) hF2
          (Eventually.of_forall fun t ↦ sq_nonneg (gLine u t))
        linarith
    _ = _ := by rw [integral_uR_sq, integral_gLine_sq]

theorem summable_sq_pointValue (u : H1R) : Summable fun n : ℤ ↦ pointValue u n ^ 2 :=
  (summable_sq_pointValue_and_tsum_le u).1

theorem tsum_sq_pointValue_le (u : H1R) :
    ∑' n : ℤ, pointValue u n ^ 2 ≤ 2 * ‖WkpU.toLp u‖ ^ 2 + 2 * ‖dLp u‖ ^ 2 :=
  (summable_sq_pointValue_and_tsum_le u).2

end Line

end PointEval

end SobolevOneDim
