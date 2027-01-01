import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.IntegralLimits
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
  have hbc (q) : Continuous (b q) := by fun_prop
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
  have h1 := ENNReal.tendsto_ofReal (h.restrict hs (fun _ ↦ 1) Ψ (integrable_const 1))
  have e1 (n : ℕ) : ENNReal.ofReal (∫ x in s, Ψ (f n x) ∂μ) = ∫⁻ x in s, ψ (f n x) ∂μ :=
    (lintegral_coe_eq_integral (fun x ↦ ψ (f n x)) (.of_bound
      (Ψ.continuous.measurable.comp (hf n)).aestronglyMeasurable C
        (.of_forall fun x ↦ hb _))).symm
  have e2 : ENNReal.ofReal (∫ x in s, ∫ y, Ψ y ∂(ν x) ∂μ) =
      ∫⁻ x in s, ∫⁻ y, ψ y ∂(ν x) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (.of_bound (stronglyMeasurable_integral_kernel ν Ψ).aestronglyMeasurable ‖Ψ‖
        (.of_forall fun x ↦ Ψ.norm_integral_le_norm (ν x)))
      (.of_forall fun x ↦ integral_nonneg fun y ↦ (ψ y).val_nonneg)]
    exact lintegral_congr fun x ↦ (lintegral_coe_eq_integral ψ (Ψ.integrable (ν x))).symm
  simpa only [one_mul, e1, e2] using h1

/-- **Lower semicontinuity along Young measures**: if `fₙ` generates the Young measure `ν`, then
`∫ ∫ Ψ(x, y) dν_x(y) dμ ≤ liminf ∫ Ψ(x, fₙ(x)) dμ` for every normal integrand `Ψ ≥ 0`. -/
theorem GeneratesYoungMeasure.lintegral_le_liminf [SigmaFinite μ]
    (h : GeneratesYoungMeasure f ν μ) (hf : ∀ n, Measurable (f n)) {Ψ : α → F → ℝ≥0∞}
    (hΨ : IsNormalIntegrand Ψ) :
    ∫⁻ x, ∫⁻ y, Ψ x y ∂(ν x) ∂μ ≤ liminf (fun n ↦ ∫⁻ x, Ψ x (f n x) ∂μ) atTop := by
  classical
  obtain ⟨A, ψ, hA, hψ, hb, e⟩ := hΨ
  choose C hC using hb
  -- the functions `1_B(x) ∫ sup_J ψᵢ dν_x`, where `B` is the intersection of the `Aᵢ`, `i ∈ J`
  set B : Finset ℕ → Set α := fun J ↦ ⋂ i ∈ J, A i
  have hB (J : Finset ℕ) : MeasurableSet (B J) := J.measurableSet_biInter fun i _ ↦ hA i
  have hc (J : Finset ℕ) : Continuous fun y ↦ J.sup fun i ↦ ψ i y :=
    .finset_sup_apply fun i _ ↦ hψ i
  have hle {J : Finset ℕ} {x : α} (hx : x ∈ B J) (y : F) :
      ((J.sup fun i ↦ ψ i y : ℝ≥0) : ℝ≥0∞) ≤ Ψ x y := by
    rw [ENNReal.coe_finset_sup, e]
    exact Finset.sup_le fun i hi ↦ le_iSup_of_le i
      (indicator_of_mem (mem_iInter₂.1 hx i hi) fun _ ↦ (ψ i y : ℝ≥0∞)).ge
  have key (x : α) : ∫⁻ y, Ψ x y ∂(ν x) ≤
      ⨆ J, (B J).indicator (fun x ↦ ∫⁻ y, (J.sup fun i ↦ ψ i y : ℝ≥0) ∂(ν x)) x := by
    have hm (J : Finset ℕ) :
        Measurable fun y ↦ ⨆ i ∈ J, (A i).indicator (fun _ ↦ (ψ i y : ℝ≥0∞)) x := by
      refine .biSup _ J.countable_toSet fun i _ ↦ ?_
      by_cases hx : x ∈ A i <;> simp [hx, (hψ i).measurable]
    simp only [fun y ↦ (e x y).trans (iSup_eq_iSup_finset _)]
    rw [lintegral_iSup_directed_of_measurable hm (directed_of_isDirected_le
      fun J K hJK y ↦ biSup_mono fun i hi ↦ Finset.mem_of_subset hJK hi)]
    refine iSup_le fun J ↦ le_iSup_of_le (J.filter (x ∈ A ·)) ?_
    rw [indicator_of_mem (show x ∈ B _ from mem_iInter₂.2 fun i hi ↦ (Finset.mem_filter.1 hi).2)]
    refine lintegral_mono fun y ↦ iSup₂_le fun i hi ↦ ?_
    by_cases hx : x ∈ A i
    · rw [indicator_of_mem hx]
      exact ENNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦ ψ i y)
        (Finset.mem_filter.2 ⟨hi, hx⟩))
    · simp [hx]
  refine (lintegral_mono key).trans (lintegral_iSup_le_liminf_of_forall_setLIntegral_le
    (fun J ↦ (hc J).measurable.coe_nnreal_ennreal.lintegral_kernel.indicator (hB J))
    fun J s hs hμs ↦ ?_)
  rw [setLIntegral_indicator (hB J), ← (h.tendsto_setLIntegral hf (hc J) (C := J.sup C)
    (fun y ↦ Finset.sup_mono_fun fun i _ ↦ hC i y) ((hB J).inter hs)
    (measure_inter_lt_top_of_right_ne_top hμs.ne).ne).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ (setLIntegral_mono' ((hB J).inter hs)
    fun x hx ↦ hle hx.1 _).trans (lintegral_mono_set inter_subset_right))

end PDEResLib
