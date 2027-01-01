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

section Convergence

variable [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F] {f : ℕ → α → F}
  {ν : Kernel α F} [IsMarkovKernel ν] {Ψ : α → F → ℝ}

/-- Functions which are measurable in `x` and continuous in `y` are jointly measurable. -/
theorem stronglyMeasurable_uncurry_of_continuous_right (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) : StronglyMeasurable fun q : α × F ↦ Ψ q.1 q.2 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun y x ↦ Ψ x y) hc
    fun y ↦ (hm y).stronglyMeasurable).comp_measurable measurable_swap

variable [IsFiniteMeasure μ]

/-- **Convergence for bounded integrands** `Ψ(x, y)`, measurable in `x` and continuous in `y`. -/
theorem GeneratesYoungMeasure.tendsto_integral_of_bound (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) {M : ℝ} (hM : ∀ x y, |Ψ x y| ≤ M) :
    Tendsto (fun n ↦ ∫ x, Ψ x (f n x) ∂μ) atTop (𝓝 (∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ)) := by
  rcases isEmpty_or_nonempty F with hF | hF
  · have : IsEmpty α := Function.isEmpty (f 0)
    simp only [integral_of_isEmpty, tendsto_const_nhds]
  -- weak convergence of the images of `μ` under `x ↦ (x, fₙ(x))` to `μ ⊗ ν`
  have hj := (stronglyMeasurable_uncurry_of_continuous_right hm hc).measurable
  have hp (n : ℕ) : Measurable fun x ↦ (x, f n x) := measurable_id.prodMk (hf n)
  have hi : Integrable (fun q : α × F ↦ Ψ q.1 q.2) (μ ⊗ₘ ν) :=
    .of_bound hj.aestronglyMeasurable M (.of_forall fun q ↦ hM _ _)
  have low {g : ℝ → ℝ} (hg : Continuous g) :
      ∫⁻ q, ENNReal.ofReal (g (Ψ q.1 q.2)) ∂(μ ⊗ₘ ν) ≤ liminf (fun n ↦
        ∫⁻ q, ENNReal.ofReal (g (Ψ q.1 q.2)) ∂(μ.map fun x ↦ (x, f n x))) atTop := by
    have hgj : Measurable fun q : α × F ↦ ENNReal.ofReal (g (Ψ q.1 q.2)) :=
      (hg.measurable.comp hj).ennreal_ofReal
    rw [Measure.lintegral_compProd hgj, funext fun n ↦ lintegral_map hgj (hp n)]
    exact h.lintegral_le_liminf hf (isNormalIntegrand_of_continuous
      (fun y ↦ (hg.measurable.comp (hm y)).ennreal_ofReal)
      fun x ↦ ENNReal.continuous_ofReal.comp (hg.comp (hc x)))
  have h1 := tendsto_integral_of_lintegral_le_liminf hj (fun q ↦ hM q.1 q.2)
    (νs := fun n ↦ μ.map fun x ↦ (x, f n x)) (ν := μ ⊗ₘ ν)
    (by simp [Measure.map_apply (hp _) .univ]) (low (continuous_const.add continuous_id))
    (low (continuous_const.sub continuous_id))
  rw [Measure.integral_compProd hi] at h1
  simpa only [integral_map (hp _).aemeasurable hj.aestronglyMeasurable] using h1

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
  · simp
  have h1 := h.lintegral_le_liminf hf (Ψ := fun x y ↦ ‖Ψ x y‖ₑ)
    (isNormalIntegrand_of_continuous (fun y ↦ (hm y).eNorm) fun x ↦ (hc x).eNorm)
  refine (h1.trans ?_).trans_lt hC.lt_top
  exact (liminf_le_liminf (.of_forall hb)).trans (by simp)

/-- The truncation at height `k` of a uniformly integrable sequence changes the integrals by an
error which tends to zero as `k → ∞`, uniformly in the sequence. -/
theorem tendstoUniformly_integral_truncation {g : ℕ → α → ℝ} (hu : UniformIntegrable g 1 μ) :
    TendstoUniformly (fun (k : ℕ) n ↦ ∫ x, max (-k : ℝ) (min (g n x) k) ∂μ)
      (fun n ↦ ∫ x, g n x ∂μ) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := hu.spec one_ne_zero ENNReal.one_ne_top
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  filter_upwards [eventually_ge_atTop ⌈C⌉₊] with k hk n
  have hCk : (C : ℝ) ≤ k := (Nat.le_ceil C).trans (Nat.cast_le.2 hk)
  have hgm := hu.aestronglyMeasurable n
  have hgi : Integrable (g n) μ := memLp_one_iff_integrable.1 (hu.memLp one_ne_zero n)
  have hT : Integrable (fun x ↦ max (-k : ℝ) (min (g n x) k)) μ :=
    .of_bound (aestronglyMeasurable_const.sup (hgm.inf aestronglyMeasurable_const)) k
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; grind)
  rw [dist_eq_norm, ← integral_sub hgi hT]
  refine lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (le_trans ?_ (hC n))) (half_lt_self hε)
  rw [ofReal_norm, eLpNorm_one_eq_lintegral_eNorm (hgm.indicator₀
    (nullMeasurableSet_le aemeasurable_const hgm.nnNorm.aemeasurable))]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [eNorm_indicator_eq_indicator_eNorm, ← ofReal_norm]
  by_cases hx : C ≤ ‖g n x‖₊
  · rw [indicator_of_mem (by exact hx), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs]
    grind
  · have hx' : |g n x| ≤ k := le_trans (by exact_mod_cast (not_le.1 hx).le) hCk
    rw [min_eq_left (abs_le.1 hx').2, max_eq_right (abs_le.1 hx').1]
    simp

/-- **Convergence for uniformly integrable integrands**: if `fₙ` generates `ν` and the functions
`x ↦ Ψ(x, fₙ(x))` are uniformly integrable, then their integrals converge to
`∫ ∫ Ψ(x, y) dν_x(y) dμ`. -/
theorem GeneratesYoungMeasure.tendsto_integral (h : GeneratesYoungMeasure f ν μ)
    (hf : ∀ n, Measurable (f n)) (hm : ∀ y, Measurable fun x ↦ Ψ x y)
    (hc : ∀ x, Continuous (Ψ x)) (hu : UniformIntegrable (fun n x ↦ Ψ x (f n x)) 1 μ) :
    Tendsto (fun n ↦ ∫ x, Ψ x (f n x) ∂μ) atTop (𝓝 (∫ x, ∫ y, Ψ x y ∂(ν x) ∂μ)) := by
  have hj := stronglyMeasurable_uncurry_of_continuous_right hm hc
  have hI : Integrable (fun q : α × F ↦ Ψ q.1 q.2) (μ ⊗ₘ ν) :=
    h.integrable_compProd hf hm hc hu.iSup_eLpNorm_lt.ne fun n ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hu.aestronglyMeasurable n)]
      exact le_iSup (fun n ↦ eLpNorm (fun x ↦ Ψ x (f n x)) 1 μ) n
  -- truncation of the integrand
  set T : ℕ → ℝ → ℝ := fun k t ↦ max (-k) (min t k)
  have hT (k : ℕ) : Continuous (T k) := by fun_prop
  have hTb (k : ℕ) (t : ℝ) : |T k t| ≤ k := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    grind
  have hTle (k : ℕ) (t : ℝ) : ‖T k t‖ ≤ ‖t‖ := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [Real.norm_eq_abs]
    grind
  have hTm (k : ℕ) := ((hT k).comp_stronglyMeasurable hj).aestronglyMeasurable (μ := μ ⊗ₘ ν)
  have h1 : Tendsto (fun k ↦ ∫ q, T k (Ψ q.1 q.2) ∂(μ ⊗ₘ ν)) atTop
      (𝓝 (∫ q, Ψ q.1 q.2 ∂(μ ⊗ₘ ν))) := by
    refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖Ψ q.1 q.2‖) hTm hI.norm
      (fun k ↦ .of_forall fun q ↦ hTle k _) (.of_forall fun q ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈|Ψ q.1 q.2|⌉₊] with k hk
    obtain ⟨h1, h2⟩ := abs_le.1 (Nat.ceil_le.1 hk)
    simp only [T, min_eq_left h2, max_eq_right h1]
  rw [Measure.integral_compProd hI] at h1
  refine (tendstoUniformly_integral_truncation hu).tendsto_of_eventually_tendsto
    (.of_forall fun k ↦ h.tendsto_integral_of_bound hf (fun y ↦ (hT k).measurable.comp (hm y))
      (fun x ↦ (hT k).comp (hc x)) fun x y ↦ hTb k _) (h1.congr fun k ↦ ?_)
  exact Measure.integral_compProd (hI.mono (hTm k) (.of_forall fun q ↦ hTle k _))

end Convergence

section Domination

variable {G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- A sequence which is dominated by a uniformly integrable sequence is uniformly integrable. -/
theorem uniformIntegrable_of_norm_le [IsFiniteMeasure μ] {f : ℕ → α → F} {g : ℕ → α → G}
    (hu : UniformIntegrable f 1 μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ) {C : ℝ≥0}
    (h : ∀ n x, ‖g n x‖₊ ≤ C * ‖f n x‖₊) : UniformIntegrable g 1 μ := by
  have key (n : ℕ) {ν : Measure α} (hν : ν ≤ μ) : eLpNorm (g n) 1 ν ≤ C * eLpNorm (f n) 1 ν :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((hg n).mono_measure hν) (ae_of_all _ (h n)) 1
  refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, (iSup_le fun n ↦ (key n le_rfl).trans
    (mul_le_mul_right (le_iSup (fun n ↦ eLpNorm (f n) 1 μ) n) _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.iSup_eLpNorm_lt)⟩
  obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff'.1 hu.unifIntegrable (ε / (C + 1))
    (ENNReal.div_pos hε.ne' (by finiteness))
  exact ⟨δ, hδ, fun n A hA hAδ ↦ (key n Measure.restrict_le_self).trans
    ((mul_le_mul' le_self_add (h1 n A hA hAδ)).trans ENNReal.mul_div_le)⟩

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
