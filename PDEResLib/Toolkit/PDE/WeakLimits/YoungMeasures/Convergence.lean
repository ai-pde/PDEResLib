import Mathlib.MeasureTheory.Function.UniformIntegrable
import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.LowerSemicontinuity
import PDEResLib.Toolkit.PDE.WeakLimits.YoungMeasures.NormalIntegrand

/-!
# Weak limits of nonlinear functions

If `fₙ` generates the Young measure `ν` on a finite measure space and the functions
`x ↦ Ψ(x, fₙ(x))` are uniformly integrable, then `∫ Ψ(x, fₙ(x)) dμ → ∫ ∫ Ψ(x, y) dν_x(y) dμ`.
In particular the weak limit of a uniformly integrable sequence is the barycenter `∫ y dν_x(y)`.

## Main results

* `PDEResLib.GeneratesYoungMeasure.tendsto_integral_of_bound`: bounded integrands.
* `PDEResLib.GeneratesYoungMeasure.tendsto_integral`: uniformly integrable integrands.
* `PDEResLib.GeneratesYoungMeasure.tendstoSetIntegral`: the weak limit is the barycenter.
* `PDEResLib.isTightSequence_of_lintegral_le`: sequences bounded in `L¹` on sets of finite measure
  are tight, for values in a finite dimensional space.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A sequence which generates a Young measure generates the same one on every measurable set. -/
theorem GeneratesYoungMeasure.restrict [TopologicalSpace F] [MeasurableSpace F] {f : ℕ → α → F}
    {ν : Kernel α F} (h : GeneratesYoungMeasure f ν μ) {s : Set α} (hs : MeasurableSet s) :
    GeneratesYoungMeasure f ν (μ.restrict s) := by
  intro φ ψ hφ
  have h1 := h (s.indicator φ) ψ ((integrable_indicator_iff hs).2 hφ)
  have e (χ : α → ℝ) : ∫ x, s.indicator φ x * χ x ∂μ = ∫ x in s, φ x * χ x ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [e] using h1

section Convergence

variable [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F] {f : ℕ → α → F}
  {ν : Kernel α F} [IsMarkovKernel ν] {Ψ : α → F → ℝ}

/-- Functions which are measurable in `x` and continuous in `y` are jointly measurable. -/
theorem stronglyMeasurable_uncurry_of_continuous_right (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) : StronglyMeasurable fun q : α × F ↦ Ψ q.1 q.2 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun y x ↦ Ψ x y) hc
    fun y ↦ (hm y).stronglyMeasurable).comp_measurable measurable_swap

variable [IsFiniteMeasure μ]

/-- One half of the convergence for bounded integrands. -/
private theorem integral_le_liminf_of_bound (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) {M : ℝ} (hM : ∀ x y, |Ψ x y| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ - ε < ∫ x, Ψ x (f n x) ∂μ := by
  have hj := stronglyMeasurable_uncurry_of_continuous_right hm hc
  have hM' (x : α) (y : F) : 0 ≤ Ψ x y + M := by linarith [(abs_le.1 (hM x y)).1]
  have hB (x : α) (y : F) : ‖Ψ x y + M‖ ≤ 2 * M := by
    rw [Real.norm_of_nonneg (hM' x y)]
    linarith [(abs_le.1 (hM x y)).2]
  have hn : IsNormalIntegrand fun x y ↦ ENNReal.ofReal (Ψ x y + M) := by
    rcases isEmpty_or_nonempty F with hF | hF
    · exact ⟨fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ .empty, fun _ ↦ continuous_const,
        fun _ ↦ ⟨0, fun _ ↦ le_rfl⟩, fun x y ↦ (hF.false y).elim⟩
    · exact isNormalIntegrand_of_continuous (fun y ↦ ((hm y).add_const M).ennreal_ofReal)
        fun x ↦ ENNReal.continuous_ofReal.comp ((hc x).add continuous_const)
  have h1 := h.lintegral_le_liminf hf hn
  have hi (n : ℕ) : Integrable (fun x ↦ Ψ x (f n x) + M) μ :=
    .of_bound ((hj.comp_measurable (measurable_id.prodMk (hf n))).add_const M).aestronglyMeasurable
      (2 * M) (.of_forall fun x ↦ hB _ _)
  have hiy (x : α) : Integrable (fun y ↦ Ψ x y + M) (ν x) :=
    .of_bound ((hc x).add continuous_const).aestronglyMeasurable (2 * M) (.of_forall fun y ↦ hB _ _)
  have hix : Integrable (fun x ↦ ∫ y, (Ψ x y + M) ∂(ν x)) μ := by
    refine .of_bound (StronglyMeasurable.integral_kernel_prod_right'
      (f := fun q : α × F ↦ Ψ q.1 q.2 + M) (hj.add_const M)).aestronglyMeasurable (2 * M)
      (.of_forall fun x ↦ ?_)
    refine (norm_integral_le_of_norm_le_const (.of_forall fun y ↦ hB x y)).trans ?_
    simp
  have e1 (n : ℕ) : ∫⁻ x, ENNReal.ofReal (Ψ x (f n x) + M) ∂μ =
      ENNReal.ofReal (∫ x, (Ψ x (f n x) + M) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun x ↦ hM' _ _)).symm
  have e2 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Ψ x y + M) ∂(ν x) ∂μ =
      ENNReal.ofReal (∫ x, ∫ y, (Ψ x y + M) ∂(ν x) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hix
      (.of_forall fun x ↦ integral_nonneg fun y ↦ hM' x y)]
    exact lintegral_congr fun x ↦
      (ofReal_integral_eq_lintegral_ofReal (hiy x) (.of_forall fun y ↦ hM' x y)).symm
  simp only [e1, e2] at h1
  have hlt : ∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ - ε + M * μ.real univ <
      ∫ x, ∫ y, (Ψ x y + M) ∂(ν x) ∂μ := by
    have e3 (x : α) : ∫ y, (Ψ x y + M) ∂(ν x) = ∫ y, Ψ x y ∂(ν x) + M := by
      rw [integral_add (.of_bound (hc x).aestronglyMeasurable M (.of_forall fun y ↦ hM x y))
        (integrable_const M)]
      simp
    have hix' : Integrable (fun x ↦ ∫ y, Ψ x y ∂(ν x)) μ := by
      have := hix.sub (integrable_const M)
      refine this.congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, e3, add_sub_cancel_right]
    simp only [e3]
    rw [integral_add hix' (integrable_const M), integral_const, smul_eq_mul, mul_comm]
    linarith
  have hev : ∀ᶠ n in atTop, ∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ - ε + M * μ.real univ <
      ∫ x, (Ψ x (f n x) + M) ∂μ := by
    rcases lt_or_ge (∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ - ε + M * μ.real univ) 0 with h0 | h0
    · exact .of_forall fun n ↦ h0.trans_le (integral_nonneg fun x ↦ hM' _ _)
    · have h2 := eventually_lt_of_lt_liminf
        (((ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hlt)).2 hlt).trans_le h1)
      filter_upwards [h2] with n hn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).1 hn
  filter_upwards [hev] with n hn
  have hi' : Integrable (fun x ↦ Ψ x (f n x)) μ :=
    .of_bound (hj.comp_measurable (measurable_id.prodMk (hf n))).aestronglyMeasurable M
      (.of_forall fun x ↦ hM _ _)
  rw [integral_add hi' (integrable_const M), integral_const, smul_eq_mul, mul_comm] at hn
  linarith

/-- **Convergence for bounded integrands** `Ψ(x, y)`, measurable in `x` and continuous in `y`. -/
theorem GeneratesYoungMeasure.tendsto_integral_of_bound (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) {M : ℝ} (hM : ∀ x y, |Ψ x y| ≤ M) :
    Tendsto (fun n ↦ ∫ x, Ψ x (f n x) ∂μ) atTop (𝓝 (∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [integral_le_liminf_of_bound h hf hm hc hM hε,
    integral_le_liminf_of_bound (Ψ := fun x y ↦ -Ψ x y) h hf (fun y ↦ (hm y).neg)
      (fun x ↦ (hc x).neg) (fun x y ↦ by simpa using hM x y) hε] with n h1 h2
  simp only [integral_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Integrability with respect to the Young measure, from a bound in `L¹`. -/
theorem GeneratesYoungMeasure.integrable_compProd (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, ∫⁻ x, ‖Ψ x (f n x)‖ₑ ∂μ ≤ C) :
    Integrable (fun q : α × F ↦ Ψ q.1 q.2) (μ ⊗ₘ ν) := by
  have hj := stronglyMeasurable_uncurry_of_continuous_right hm hc
  refine ⟨hj.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, Measure.lintegral_compProd hj.eNorm]
  rcases isEmpty_or_nonempty F with hF | hF
  · have : IsEmpty α := ⟨fun x ↦ hF.false (f 0 x)⟩
    simp [Measure.eq_zero_of_isEmpty μ]
  have h1 := h.lintegral_le_liminf hf (Ψ := fun x y ↦ ‖Ψ x y‖ₑ)
    (isNormalIntegrand_of_continuous (fun y ↦ (hm y).eNorm) fun x ↦ (hc x).eNorm)
  refine (h1.trans ?_).trans_lt hC.lt_top
  exact (liminf_le_liminf (.of_forall hb)).trans (by simp)

/-- **Convergence for uniformly integrable integrands**: if `fₙ` generates `ν` and the functions
`x ↦ Ψ(x, fₙ(x))` are uniformly integrable, then their integrals converge to
`∫ ∫ Ψ(x, y) dν_x(y) dμ`. -/
theorem GeneratesYoungMeasure.tendsto_integral (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) (hu : UniformIntegrable (fun n x ↦ Ψ x (f n x)) 1 μ) :
    Tendsto (fun n ↦ ∫ x, Ψ x (f n x) ∂μ) atTop (𝓝 (∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ)) := by
  have hj := stronglyMeasurable_uncurry_of_continuous_right hm hc
  have hgm (n : ℕ) : AEStronglyMeasurable (fun x ↦ Ψ x (f n x)) μ :=
    (hj.comp_measurable (measurable_id.prodMk (hf n))).aestronglyMeasurable
  have hgi (n : ℕ) : Integrable (fun x ↦ Ψ x (f n x)) μ :=
    memLp_one_iff_integrable.1 (hu.memLp one_ne_zero n)
  have hI : Integrable (fun q : α × F ↦ Ψ q.1 q.2) (μ ⊗ₘ ν) :=
    h.integrable_compProd hf hm hc hu.iSup_eLpNorm_lt.ne fun n ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hgm n)]
      exact le_iSup (fun n ↦ eLpNorm (fun x ↦ Ψ x (f n x)) 1 μ) n
  -- truncation of the integrand
  set T : ℕ → α → F → ℝ := fun k x y ↦ max (-k) (min (Ψ x y) k)
  have hTm (k : ℕ) (y : F) : Measurable fun x ↦ T k x y :=
    measurable_const.max ((hm y).min measurable_const)
  have hTc (k : ℕ) (x : α) : Continuous (T k x) :=
    continuous_const.max ((hc x).min continuous_const)
  have hTb (k : ℕ) (x : α) (y : F) : |T k x y| ≤ k :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (min_le_right _ _)⟩
  have hTle (k : ℕ) (x : α) (y : F) : |T k x y| ≤ |Ψ x y| := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [T]
    grind
  have hTeq (k : ℕ) (x : α) (y : F) (hk : |Ψ x y| ≤ k) : T k x y = Ψ x y := by
    simp only [T]
    rw [min_eq_left (abs_le.1 hk).2, max_eq_right (abs_le.1 hk).1]
  -- the limit of the truncated integrals
  have hlim : Tendsto (fun k ↦ ∫ x, ∫ y, T k x y ∂(ν x) ∂μ) atTop
      (𝓝 (∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ)) := by
    have hTj (k : ℕ) := stronglyMeasurable_uncurry_of_continuous_right (hTm k) (hTc k)
    have h1 : Tendsto (fun k ↦ ∫ q, T k q.1 q.2 ∂(μ ⊗ₘ ν)) atTop
        (𝓝 (∫ q, Ψ q.1 q.2 ∂(μ ⊗ₘ ν))) := by
      refine tendsto_integral_of_dominated_convergence (fun q ↦ |Ψ q.1 q.2|)
        (fun k ↦ (hTj k).aestronglyMeasurable) hI.abs
        (fun k ↦ .of_forall fun q ↦ hTle k _ _) (.of_forall fun q ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨K, hK⟩ := exists_nat_ge |Ψ q.1 q.2|
      filter_upwards [eventually_ge_atTop K] with k hk
      exact (hTeq k _ _ (hK.trans (by exact_mod_cast hk))).symm
    rw [Measure.integral_compProd hI] at h1
    refine h1.congr fun k ↦ Measure.integral_compProd (hI.mono (hTj k).aestronglyMeasurable
      (.of_forall fun q ↦ hTle k _ _))
  -- the error of the truncation is uniformly small
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := hu.spec one_ne_zero ENNReal.one_ne_top
    (ε := ENNReal.ofReal (ε / 3)) (by simpa using hε)
  obtain ⟨k, hk1, hk2⟩ := (((Metric.tendsto_nhds.1 hlim) (ε / 3) (by positivity)).and
    (eventually_ge_atTop ⌈C⌉₊)).exists
  have hCk : (C : ℝ) ≤ k := by exact_mod_cast (Nat.le_ceil C).trans (by exact_mod_cast hk2)
  have hTi (n : ℕ) : Integrable (fun x ↦ T k x (f n x)) μ :=
    (hgi n).mono ((stronglyMeasurable_uncurry_of_continuous_right (hTm k) (hTc k)).comp_measurable
      (measurable_id.prodMk (hf n))).aestronglyMeasurable (.of_forall fun x ↦ hTle k _ _)
  have herr (n : ℕ) : |∫ x, Ψ x (f n x) ∂μ - ∫ x, T k x (f n x) ∂μ| ≤ ε / 3 := by
    rw [← integral_sub (hgi n) (hTi n), ← Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ (hC n))
    rw [ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hs : NullMeasurableSet {x | C ≤ ‖Ψ x (f n x)‖₊} μ :=
      nullMeasurableSet_le aemeasurable_const (hgm n).nnNorm.aemeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm ((hgm n).indicator₀ hs)]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : C ≤ ‖Ψ x (f n x)‖₊
    · rw [indicator_of_mem (show x ∈ {x | C ≤ ‖Ψ x (f n x)‖₊} from hx)]
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp only [T, Real.norm_eq_abs]
      grind
    · have hx' : |Ψ x (f n x)| ≤ k := by
        have : ‖Ψ x (f n x)‖ ≤ C := by exact_mod_cast (not_le.1 hx).le
        exact this.trans hCk
      rw [hTeq k _ _ hx', sub_self, eNorm_zero]
      exact zero_le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h.tendsto_integral_of_bound hf (hTm k) (hTc k) (hTb k))
    (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2 := hN n hn
  have h3 := herr n
  rw [Real.dist_eq, abs_lt] at *
  rw [abs_le] at h3
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, hk1.1, hk1.2]

end Convergence

section Domination

variable {G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- A sequence which is dominated by a uniformly integrable sequence is uniformly integrable. -/
theorem uniformIntegrable_of_norm_le [IsFiniteMeasure μ] {f : ℕ → α → F} {g : ℕ → α → G}
    (hu : UniformIntegrable f 1 μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ) {C : ℝ≥0}
    (h : ∀ n x, ‖g n x‖₊ ≤ C * ‖f n x‖₊) : UniformIntegrable g 1 μ := by
  refine (uniformIntegrable_iff le_rfl ENNReal.one_ne_top).2 ⟨hg, fun ε hε ↦ ?_⟩
  set D : ℝ≥0 := C + 1
  have hD : 0 < D := by positivity
  have hD' : (D : ℝ≥0∞) ≠ 0 := by simpa using hD.ne'
  obtain ⟨K, hK⟩ := hu.spec one_ne_zero ENNReal.one_ne_top (ε := ε / D)
    (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
  have hD1 (n : ℕ) (x : α) : ‖g n x‖₊ ≤ D * ‖f n x‖₊ :=
    (h n x).trans (by gcongr; exact le_self_add)
  refine ⟨D * K, fun n ↦ ?_⟩
  have hs : NullMeasurableSet {x | D * K ≤ ‖g n x‖₊} μ :=
    nullMeasurableSet_le aemeasurable_const (hg n).nnNorm.aemeasurable
  have hfn := hu.aestronglyMeasurable n
  have hs' : NullMeasurableSet {x | K ≤ ‖f n x‖₊} μ :=
    nullMeasurableSet_le aemeasurable_const hfn.nnNorm.aemeasurable
  have h1 := hK n
  rw [eLpNorm_one_eq_lintegral_eNorm (hfn.indicator₀ hs')] at h1
  rw [eLpNorm_one_eq_lintegral_eNorm ((hg n).indicator₀ hs)]
  calc ∫⁻ x, ‖{x | D * K ≤ ‖g n x‖₊}.indicator (g n) x‖ₑ ∂μ
      ≤ ∫⁻ x, D * ‖{x | K ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : D * K ≤ ‖g n x‖₊
        · have hx' : K ≤ ‖f n x‖₊ := le_of_mul_le_mul_left (hx.trans (hD1 n x)) hD
          rw [indicator_of_mem (show x ∈ {x | D * K ≤ ‖g n x‖₊} from hx),
            indicator_of_mem (show x ∈ {x | K ≤ ‖f n x‖₊} from hx')]
          rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul]
          exact ENNReal.coe_le_coe.2 (hD1 n x)
        · rw [indicator_of_notMem (show x ∉ {x | D * K ≤ ‖g n x‖₊} from hx), eNorm_zero]
          exact zero_le
    _ = D * ∫⁻ x, ‖{x | K ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ D * (ε / D) := by gcongr
    _ = ε := ENNReal.mul_div_cancel hD' ENNReal.coe_ne_top

end Domination

section Barycenter

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {f : ℕ → α → F} {ν : Kernel α F}
  [IsMarkovKernel ν]

omit [NormedSpace ℝ F] in
/-- First moments of the Young measure of a uniformly integrable sequence are finite. -/
theorem GeneratesYoungMeasure.integrable_id [IsFiniteMeasure μ] (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hu : UniformIntegrable f 1 μ) :
    Integrable (fun q : α × F ↦ q.2) (μ ⊗ₘ ν) := by
  have h1 := h.integrable_compProd hf (Ψ := fun _ y ↦ ‖y‖) (fun _ ↦ measurable_const)
    (fun _ ↦ continuous_norm) hu.iSup_eLpNorm_lt.ne fun n ↦ by
      simp only [eNorm_norm]
      rw [← eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable]
      exact le_iSup (fun n ↦ eLpNorm (f n) 1 μ) n
  exact (integrable_norm_iff measurable_snd.aestronglyMeasurable).1 h1

/-- **The weak limit is the barycenter of the Young measure**: if `fₙ` generates `ν` and is
uniformly integrable on sets of finite measure, then the integrals of `fₙ` over such sets converge
to those of `x ↦ ∫ y dν_x(y)`. -/
theorem GeneratesYoungMeasure.tendstoSetIntegral (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n))
    (hu : ∀ s, MeasurableSet s → μ s < ⊤ → UniformIntegrable f 1 (μ.restrict s)) :
    TendstoSetIntegral f (fun x ↦ ∫ y, y ∂(ν x)) μ where
  integrableOn n s hs hμs := memLp_one_iff_integrable.1 ((hu s hs hμs).memLp one_ne_zero n)
  integrableOn_limit s hs hμs := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact Integrable.integral_compProd (κ := Kernel.const Unit (μ.restrict s))
      (η := Kernel.prodMkLeft Unit ν) (a := ())
      ((h.restrict hs).integrable_id hf (hu s hs hμs))
  tendsto s hs hμs ℓ := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hu' := hu s hs hμs
    have hI := (h.restrict hs).integrable_id hf hu'
    have hℓu : UniformIntegrable (fun n x ↦ ℓ (f n x)) 1 (μ.restrict s) :=
      uniformIntegrable_of_norm_le hu'
        (fun n ↦ (ℓ.continuous.measurable.comp (hf n)).aestronglyMeasurable) (C := ‖ℓ‖₊)
        fun n x ↦ ℓ.le_opNNNorm _
    have h1 := (h.restrict hs).tendsto_integral hf (Ψ := fun _ y ↦ ℓ y) (fun _ ↦ measurable_const)
      (fun _ ↦ ℓ.continuous) hℓu
    have e : ∫ x in s, ∫ y, ℓ y ∂(ν x) ∂μ = ∫ x in s, ℓ (∫ y, y ∂(ν x)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [((Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI).1] with x hx
      exact ℓ.integral_comp_comm hx
    rwa [e] at h1

end Barycenter

section Tight

variable [NormedAddCommGroup F] [ProperSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- A sequence with values in a finite dimensional space is tight if it is bounded in `L¹` on sets
of finite measure. -/
theorem isTightSequence_of_lintegral_le {f : ℕ → α → F} (hf : ∀ n, Measurable (f n))
    (hb : ∀ s, MeasurableSet s → μ s < ⊤ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n, ∫⁻ x in s, ‖f n x‖ₑ ∂μ ≤ C) : IsTightSequence f μ := by
  intro s hs hμs ε hε
  obtain ⟨C, hC, h⟩ := hb s hs hμs
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ≥0, 0 < R ∧ C / R ≤ ε := by
    have h1 : Tendsto (fun R : ℕ ↦ C / ((R : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hC)
    obtain ⟨R, h2, h3⟩ := (((tendsto_order.1 h1).2 ε hε).and (eventually_gt_atTop 0)).exists
    exact ⟨R, by exact_mod_cast h3, h2.le⟩
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, fun n ↦ ?_⟩
  have h2 : s ∩ f n ⁻¹' (Metric.closedBall 0 R)ᶜ ⊆ s ∩ {x | (R : ℝ≥0∞) ≤ ‖f n x‖ₑ} := by
    rintro x ⟨hxs, hx⟩
    refine ⟨hxs, ?_⟩
    rw [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    exact ENNReal.coe_le_coe.2 (by exact_mod_cast hx.le)
  refine (measure_mono h2).trans (le_trans ?_ hR)
  rw [inter_comm, ← Measure.restrict_apply (measurableSet_le measurable_const (hf n).eNorm)]
  refine (meas_ge_le_lintegral_div (hf n).eNorm.aemeasurable
    (by simpa using hR0.ne') ENNReal.coe_ne_top).trans ?_
  gcongr
  exact h n

/-- Uniformly integrable sequences with values in a finite dimensional space are tight. -/
theorem isTightSequence_of_uniformIntegrable {f : ℕ → α → F} (hf : ∀ n, Measurable (f n))
    [SecondCountableTopology F]
    (hu : ∀ s, MeasurableSet s → μ s < ⊤ → UniformIntegrable f 1 (μ.restrict s)) :
    IsTightSequence f μ :=
  isTightSequence_of_lintegral_le hf fun s hs hμs ↦ ⟨_, (hu s hs hμs).iSup_eLpNorm_lt.ne,
    fun n ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable]
      exact le_iSup (fun n ↦ eLpNorm (f n) 1 (μ.restrict s)) n⟩

end Tight

end PDEResLib
