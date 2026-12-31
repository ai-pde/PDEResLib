import PDEResLib.Toolkit.PDE.WeakLimits.YoungMeasures.Existence

/-!
# Lower semicontinuity along Young measures

If `fₙ` generates the Young measure `ν` and `Ψ(x, y) ≥ 0` is measurable in `x` and continuous in
`y`, then `∫ ∫ Ψ(x, y) dν_x(y) dμ ≤ liminf ∫ Ψ(x, fₙ(x)) dμ`. Unbounded `Ψ` are allowed.

The proof writes `Ψ` as a countable supremum of functions `1_A(x) ψ(y)` with `A` measurable and `ψ`
bounded and continuous. We call functions with this property normal integrands.

## Main definitions

* `PDEResLib.IsNormalIntegrand Ψ`.

## Main results

* `PDEResLib.isNormalIntegrand_of_continuous`, `PDEResLib.isNormalIntegrand_of_lowerSemicontinuous`.
* `PDEResLib.GeneratesYoungMeasure.lintegral_le_liminf`: the lower semicontinuity theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace F]

/-- `Ψ` is a **normal integrand** if it is a countable supremum of functions `1_A(x) ψ(y)`, where
`A` is measurable and `ψ ≥ 0` is bounded and continuous. -/
def IsNormalIntegrand (Ψ : α → F → ℝ≥0∞) : Prop :=
  ∃ (A : ℕ → Set α) (ψ : ℕ → F → ℝ≥0), (∀ i, MeasurableSet (A i)) ∧ (∀ i, Continuous (ψ i)) ∧
    (∀ i, ∃ C, ∀ y, ψ i y ≤ C) ∧
    ∀ x y, Ψ x y = ⨆ i, (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x

/-- In a separable metrizable space there is a countable family of bounded continuous functions
such that every lower semicontinuous function is the supremum of the members below it. -/
theorem exists_seq_forall_lowerSemicontinuous_eq_iSup (F : Type*) [TopologicalSpace F]
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.SeparableSpace F] [Nonempty F] :
    ∃ ψ : ℕ → F → ℝ≥0, (∀ i, Continuous (ψ i)) ∧ (∀ i, ∃ C, ∀ y, ψ i y ≤ C) ∧
      ∀ h : F → ℝ≥0∞, LowerSemicontinuous h →
        ∀ y, h y = ⨆ i, ⨆ (_ : ∀ z, (ψ i z : ℝ≥0∞) ≤ h z), (ψ i y : ℝ≥0∞) := by
  let _ := TopologicalSpace.metrizableSpaceMetric F
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ × ℕ)
  set b : ℚ × ℕ × ℕ → F → ℝ≥0 := fun q y ↦
    Real.toNNReal q.1 * (1 - q.2.1 * nnDist y (TopologicalSpace.denseSeq F q.2.2)) with hb
  have hbc (q) : Continuous (b q) := by
    simp only [hb]
    fun_prop
  refine ⟨fun i ↦ b (e i), fun i ↦ hbc _, fun i ↦ ⟨Real.toNNReal (e i).1, fun y ↦ ?_⟩,
    fun h hh y₀ ↦ le_antisymm ?_ (iSup₂_le fun i hi ↦ hi y₀)⟩
  · exact mul_le_of_le_one_right' tsub_le_self
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨q, -, htq, hqh⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
  set Q : ℝ≥0 := Real.toNNReal q
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hh y₀ Q hqh)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / r)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2 / r).trans hm
  have hO : IsOpen {z : F | t < ((Q * (1 - m * nnDist y₀ z) : ℝ≥0) : ℝ≥0∞)} :=
    isOpen_lt continuous_const (ENNReal.continuous_coe.comp (by fun_prop))
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq F).exists_mem_open hO
    ⟨y₀, by simpa using htq⟩
  obtain ⟨i, hi⟩ := he (q, m, j)
  have hle : ∀ z, ((b (e i) z : ℝ≥0) : ℝ≥0∞) ≤ h z := by
    intro z
    rw [hi]
    by_cases hz : (m : ℝ≥0) * nnDist z (TopologicalSpace.denseSeq F j) < 1
    · have hz' : (m : ℝ) * dist z (TopologicalSpace.denseSeq F j) < 1 := by exact_mod_cast hz
      have hj' : (m : ℝ) * dist y₀ (TopologicalSpace.denseSeq F j) < 1 := by
        by_contra hcon
        have h1 : (1 : ℝ≥0) ≤ m * nnDist y₀ (TopologicalSpace.denseSeq F j) := by
          exact_mod_cast not_lt.1 hcon
        have h2 : t < ((Q * (1 - m * nnDist y₀ (TopologicalSpace.denseSeq F j)) : ℝ≥0) : ℝ≥0∞) := hj
        rw [tsub_eq_zero_of_le h1, mul_zero, ENNReal.coe_zero] at h2
        exact not_lt_bot h2
      have hzb : z ∈ Metric.ball y₀ r := by
        rw [Metric.mem_ball]
        have h3 := dist_triangle_right z y₀ (TopologicalSpace.denseSeq F j)
        have h4 : (m : ℝ) * dist z y₀ < 2 := by nlinarith
        have h5 : 2 < m * r := by rwa [div_lt_iff₀ hr] at hm
        exact lt_of_mul_lt_mul_left (h4.trans h5) hm0.le
      refine le_trans ?_ (hball z hzb).le
      exact ENNReal.coe_le_coe.2 (mul_le_of_le_one_right' tsub_le_self)
    · simp only [hb]
      rw [tsub_eq_zero_of_le (not_lt.1 hz), mul_zero, ENNReal.coe_zero]
      exact zero_le
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le i hle le_rfl)
  change t < ((b (e i) y₀ : ℝ≥0) : ℝ≥0∞)
  rw [hi]
  exact hj

section Examples

variable [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.SeparableSpace F] [Nonempty F]

omit [Nonempty F] in
/-- Functions which are measurable in `x` and continuous in `y` are normal integrands. -/
theorem isNormalIntegrand_of_continuous [Nonempty F] {Ψ : α → F → ℝ≥0∞}
    (hm : ∀ y, Measurable fun x ↦ Ψ x y) (hc : ∀ x, Continuous (Ψ x)) : IsNormalIntegrand Ψ := by
  obtain ⟨ψ, hψc, hψb, hψ⟩ := exists_seq_forall_lowerSemicontinuous_eq_iSup F
  refine ⟨fun i ↦ {x | ∀ z, (ψ i z : ℝ≥0∞) ≤ Ψ x z}, ψ, fun i ↦ ?_, hψc, hψb, fun x y ↦ ?_⟩
  · have e : {x | ∀ z, (ψ i z : ℝ≥0∞) ≤ Ψ x z} =
        ⋂ j : ℕ, {x | (ψ i (TopologicalSpace.denseSeq F j) : ℝ≥0∞) ≤
          Ψ x (TopologicalSpace.denseSeq F j)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h j ↦ h _, fun h z ↦ ?_⟩
      exact (TopologicalSpace.denseRange_denseSeq F).induction_on z
        (isClosed_le (ENNReal.continuous_coe.comp (hψc i)) (hc x)) h
    beta_reduce
    rw [e]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (hm _)
  · rw [hψ (Ψ x) (hc x).lowerSemicontinuous y]
    refine iSup_congr fun i ↦ ?_
    by_cases h : ∀ z, (ψ i z : ℝ≥0∞) ≤ Ψ x z
    · rw [iSup_pos h, indicator_of_mem (show x ∈ {x | ∀ z, (ψ i z : ℝ≥0∞) ≤ Ψ x z} from h)]
    · rw [iSup_neg h, indicator_of_notMem (show x ∉ {x | ∀ z, (ψ i z : ℝ≥0∞) ≤ Ψ x z} from h)]
      rfl

/-- Lower semicontinuous functions of `y` alone are normal integrands. -/
theorem isNormalIntegrand_of_lowerSemicontinuous {h : F → ℝ≥0∞} (hh : LowerSemicontinuous h) :
    IsNormalIntegrand fun (_ : α) y ↦ h y := by
  classical
  obtain ⟨ψ, hψc, hψb, hψ⟩ := exists_seq_forall_lowerSemicontinuous_eq_iSup F
  refine ⟨fun i ↦ {_x | ∀ z, (ψ i z : ℝ≥0∞) ≤ h z}, ψ, fun i ↦ .const _, hψc, hψb, fun x y ↦ ?_⟩
  beta_reduce
  rw [hψ h hh y]
  refine iSup_congr fun i ↦ ?_
  by_cases h' : ∀ z, (ψ i z : ℝ≥0∞) ≤ h z
  · rw [iSup_pos h', indicator_of_mem (show x ∈ {_x | ∀ z, (ψ i z : ℝ≥0∞) ≤ h z} from h')]
  · rw [iSup_neg h', indicator_of_notMem (show x ∉ {_x | ∀ z, (ψ i z : ℝ≥0∞) ≤ h z} from h')]
    rfl

end Examples

variable [MeasurableSpace F] [OpensMeasurableSpace F] {f : ℕ → α → F} {ν : Kernel α F}
  [IsMarkovKernel ν]

/-- Convergence of the integrals over a set of finite measure for one bounded continuous `ψ`. -/
theorem GeneratesYoungMeasure.tendsto_setLIntegral (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) {ψ : F → ℝ≥0} (hψ : Continuous ψ) {C : ℝ≥0}
    (hC : ∀ y, ψ y ≤ C) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    Tendsto (fun n ↦ ∫⁻ x in s, ψ (f n x) ∂μ) atTop
      (𝓝 (∫⁻ x in s, ∫⁻ y, ψ y ∂(ν x) ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict s) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hb (y : F) : ‖(ψ y : ℝ)‖ ≤ C := by
    rw [NNReal.norm_eq]
    exact_mod_cast hC y
  set Ψ : F →ᵇ ℝ := .ofNormedAddCommGroup (fun y ↦ (ψ y : ℝ)) (by fun_prop) C hb
  have h1 := h (s.indicator 1) Ψ ((integrable_indicator_iff hs).2 (integrable_const _))
  have e (χ : α → ℝ) : ∫ x, s.indicator 1 x * χ x ∂μ = ∫ x in s, χ x ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [e] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  have e1 (n : ℕ) : ENNReal.ofReal (∫ x in s, Ψ (f n x) ∂μ) = ∫⁻ x in s, ψ (f n x) ∂μ := by
    have hi : Integrable (fun x ↦ Ψ (f n x)) (μ.restrict s) :=
      .of_bound (Ψ.continuous.measurable.comp (hf n)).aestronglyMeasurable C
        (.of_forall fun x ↦ hb _)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ (ψ _).val_nonneg)]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_coe_nnreal
  have e2 : ENNReal.ofReal (∫ x in s, ∫ y, Ψ y ∂(ν x) ∂μ) =
      ∫⁻ x in s, ∫⁻ y, ψ y ∂(ν x) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (.of_bound (stronglyMeasurable_integral_kernel ν Ψ).aestronglyMeasurable ‖Ψ‖
        (.of_forall fun x ↦ norm_integral_kernel_le ν Ψ x))
      (.of_forall fun x ↦ integral_nonneg fun y ↦ (ψ y).val_nonneg)]
    refine lintegral_congr fun x ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (Ψ.integrable _) (.of_forall fun y ↦ (ψ y).val_nonneg)]
    exact lintegral_congr fun y ↦ ENNReal.ofReal_coe_nnreal
  rw [e2] at h2
  simpa only [e1] using h2

/-- The bound for finitely many members of the supremum. -/
private theorem setLIntegral_partialSups_le (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) {A : ℕ → Set α} {ψ : ℕ → F → ℝ≥0}
    (hA : ∀ i, MeasurableSet (A i)) (hψ : ∀ i, Continuous (ψ i)) (hb : ∀ i, ∃ C, ∀ y, ψ i y ≤ C)
    (K : ℕ) : ∀ (ψ₀ : F → ℝ≥0), Continuous ψ₀ → (∃ C, ∀ y, ψ₀ y ≤ C) → ∀ s, MeasurableSet s →
      μ s ≠ ⊤ → ∫⁻ x in s, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔
          partialSups (fun i ↦ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) K ∂(ν x) ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s, (ψ₀ (f n x) : ℝ≥0∞) ⊔
          partialSups (fun i ↦ (A i).indicator (fun _ ↦ (ψ i (f n x) : ℝ≥0∞)) x) K ∂μ) atTop := by
  -- splitting `s` along the set `A i`
  have split (i : ℕ) (ψ₀ : F → ℝ≥0) (R : α → F → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s)
      (h1 : ∫⁻ x in s ∩ A i, ∫⁻ y, ((ψ₀ ⊔ ψ i) y : ℝ≥0∞) ⊔ R x y ∂(ν x) ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s ∩ A i, ((ψ₀ ⊔ ψ i) (f n x) : ℝ≥0∞) ⊔ R x (f n x) ∂μ) atTop)
      (h2 : ∫⁻ x in s \ A i, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔ R x y ∂(ν x) ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s \ A i, (ψ₀ (f n x) : ℝ≥0∞) ⊔ R x (f n x) ∂μ) atTop) :
      ∫⁻ x in s, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔
          (R x y ⊔ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) ∂(ν x) ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s, (ψ₀ (f n x) : ℝ≥0∞) ⊔
          (R x (f n x) ⊔ (A i).indicator (fun _ ↦ (ψ i (f n x) : ℝ≥0∞)) x) ∂μ) atTop := by
    have e1 {x : α} (hx : x ∈ A i) (y : F) : (ψ₀ y : ℝ≥0∞) ⊔
        (R x y ⊔ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) =
          ((ψ₀ ⊔ ψ i) y : ℝ≥0∞) ⊔ R x y := by
      rw [indicator_of_mem hx, Pi.sup_apply, ENNReal.coe_max, sup_comm (R x y), sup_assoc]
    have e2 {x : α} (hx : x ∉ A i) (y : F) : (ψ₀ y : ℝ≥0∞) ⊔
        (R x y ⊔ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) = (ψ₀ y : ℝ≥0∞) ⊔ R x y := by
      rw [indicator_of_notMem hx, sup_of_le_left (zero_le : (0 : ℝ≥0∞) ≤ R x y)]
    rw [← lintegral_inter_add_sdiff _ s (hA i)]
    have a1 : ∫⁻ x in s ∩ A i, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔
          (R x y ⊔ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) ∂(ν x) ∂μ =
        ∫⁻ x in s ∩ A i, ∫⁻ y, ((ψ₀ ⊔ ψ i) y : ℝ≥0∞) ⊔ R x y ∂(ν x) ∂μ :=
      setLIntegral_congr_fun (hs.inter (hA i)) fun x hx ↦ lintegral_congr fun y ↦ e1 hx.2 y
    have a2 : ∫⁻ x in s \ A i, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔
          (R x y ⊔ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) ∂(ν x) ∂μ =
        ∫⁻ x in s \ A i, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔ R x y ∂(ν x) ∂μ :=
      setLIntegral_congr_fun (hs.diff (hA i)) fun x hx ↦ lintegral_congr fun y ↦ e2 hx.2 y
    rw [a1, a2]
    refine (add_le_add h1 h2).trans ((ENNReal.le_liminf_add _ _).trans (le_of_eq ?_))
    congr 1
    funext n
    rw [Pi.add_apply, ← lintegral_inter_add_sdiff _ s (hA i)]
    congr 1
    · exact setLIntegral_congr_fun (hs.inter (hA i)) fun x hx ↦ (e1 hx.2 _).symm
    · exact setLIntegral_congr_fun (hs.diff (hA i)) fun x hx ↦ (e2 hx.2 _).symm
  have base (ψ₀ : F → ℝ≥0) (h0 : Continuous ψ₀) (h0b : ∃ C, ∀ y, ψ₀ y ≤ C) (s : Set α)
      (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
      ∫⁻ x in s, ∫⁻ y, (ψ₀ y : ℝ≥0∞) ⊔ 0 ∂(ν x) ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in s, (ψ₀ (f n x) : ℝ≥0∞) ⊔ 0 ∂μ) atTop := by
    obtain ⟨C, hC⟩ := h0b
    simp only [sup_of_le_left (zero_le : (0 : ℝ≥0∞) ≤ _)]
    exact (h.tendsto_setLIntegral hf h0 hC hs hμs).liminf_eq.ge
  have sup_bdd {ψ₀ : F → ℝ≥0} (h0b : ∃ C, ∀ y, ψ₀ y ≤ C) (i : ℕ) :
      ∃ C, ∀ y, (ψ₀ ⊔ ψ i) y ≤ C := by
    obtain ⟨C, hC⟩ := h0b
    obtain ⟨D, hD⟩ := hb i
    exact ⟨C ⊔ D, fun y ↦ sup_le_sup (hC y) (hD y)⟩
  have hμm {s t : Set α} (hμs : μ s ≠ ⊤) (hst : t ⊆ s) : μ t ≠ ⊤ :=
    ne_top_of_le_ne_top hμs (measure_mono hst)
  induction K with
  | zero =>
    intro ψ₀ h0 h0b s hs hμs
    have := split 0 ψ₀ (fun _ _ ↦ 0) hs
      (base _ (h0.sup (hψ 0)) (sup_bdd h0b 0) _ (hs.inter (hA 0)) (hμm hμs inter_subset_left))
      (base _ h0 h0b _ (hs.diff (hA 0)) (hμm hμs sdiff_subset))
    simpa only [partialSups_zero, sup_of_le_right (zero_le : (0 : ℝ≥0∞) ≤ _)] using this
  | succ K ih =>
    intro ψ₀ h0 h0b s hs hμs
    simp only [partialSups_add_one]
    exact split (K + 1) ψ₀
      (fun x y ↦ partialSups (fun i ↦ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) K) hs
      (ih _ (h0.sup (hψ _)) (sup_bdd h0b _) _ (hs.inter (hA _)) (hμm hμs inter_subset_left))
      (ih _ h0 h0b _ (hs.diff (hA _)) (hμm hμs sdiff_subset))

/-- **Lower semicontinuity along Young measures**: if `fₙ` generates the Young measure `ν`, then
`∫ ∫ Ψ(x, y) dν_x(y) dμ ≤ liminf ∫ Ψ(x, fₙ(x)) dμ` for every normal integrand `Ψ ≥ 0`. -/
theorem GeneratesYoungMeasure.lintegral_le_liminf [SigmaFinite μ]
    (h : GeneratesYoungMeasure f ν μ) (hf : ∀ n, Measurable (f n)) {Ψ : α → F → ℝ≥0∞}
    (hΨ : IsNormalIntegrand Ψ) :
    ∫⁻ x, ∫⁻ y, Ψ x y ∂(ν x) ∂μ ≤ liminf (fun n ↦ ∫⁻ x, Ψ x (f n x) ∂μ) atTop := by
  obtain ⟨A, ψ, hA, hψ, hb, e⟩ := hΨ
  set R : ℕ → α → F → ℝ≥0∞ := fun K x y ↦
    partialSups (fun i ↦ (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x) K with hR
  have hRm (K : ℕ) : Measurable fun q : α × F ↦ R K q.1 q.2 := by
    have h1 (i : ℕ) : Measurable fun q : α × F ↦
        (A i).indicator (fun _ ↦ (ψ i q.2 : ℝ≥0∞)) q.1 := by
      have : (fun q : α × F ↦ (A i).indicator (fun _ ↦ (ψ i q.2 : ℝ≥0∞)) q.1) =
          (Prod.fst ⁻¹' A i).indicator fun q ↦ (ψ i q.2 : ℝ≥0∞) := by
        ext q
        by_cases hq : q.1 ∈ A i <;> simp [hq]
      rw [this]
      exact ((hψ i).measurable.comp measurable_snd).coe_nnreal_ennreal.indicator
        (measurable_fst (hA i))
    induction K with
    | zero => simpa only [hR, partialSups_zero] using h1 0
    | succ K ih =>
      simp only [hR, partialSups_add_one]
      exact ih.sup (h1 _)
  have hmono (x : α) (y : F) : Monotone fun K ↦ R K x y := (partialSups _).mono
  have eR (x : α) (y : F) : Ψ x y = ⨆ K, R K x y := by rw [e, hR, iSup_partialSups_eq]
  have key (j : ℕ) : ∫⁻ x in spanningSets μ j, ∫⁻ y, Ψ x y ∂(ν x) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, Ψ x (f n x) ∂μ) atTop := by
    have e1 : ∫⁻ x in spanningSets μ j, ∫⁻ y, Ψ x y ∂(ν x) ∂μ =
        ⨆ K, ∫⁻ x in spanningSets μ j, ∫⁻ y, R K x y ∂(ν x) ∂μ := by
      rw [← lintegral_iSup (fun K ↦ (hRm K).lintegral_kernel_prod_right')
        fun K L hKL x ↦ lintegral_mono fun y ↦ hmono x y hKL]
      refine lintegral_congr fun x ↦ ?_
      have h1 (K : ℕ) : Measurable (R K x) := (hRm K).comp measurable_prodMk_left
      refine (lintegral_congr fun y ↦ eR x y).trans ?_
      exact lintegral_iSup h1 fun K L hKL y ↦ hmono x y hKL
    rw [e1]
    refine iSup_le fun K ↦ ?_
    have h2 := setLIntegral_partialSups_le h hf hA hψ hb K (fun _ ↦ 0) continuous_const
      ⟨0, fun _ ↦ le_rfl⟩ _ (measurableSet_spanningSets μ j) (measure_spanningSets_lt_top μ j).ne
    simp only [ENNReal.coe_zero, sup_of_le_right (zero_le : (0 : ℝ≥0∞) ≤ _)] at h2
    refine h2.trans (liminf_le_liminf (.of_forall fun n ↦ ?_))
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
    rw [eR]
    exact le_iSup (fun K ↦ R K x (f n x)) K
  rw [← setLIntegral_univ, ← iUnion_spanningSets μ,
    setLIntegral_iUnion_of_directed _ (monotone_spanningSets μ).directed_le]
  exact iSup_le key

end PDEResLib
