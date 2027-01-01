import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.Integral
import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.IntegralLimits

/-!
# Young measures: existence

Let `fₙ : α → F` be measurable functions with values in a Polish space `F`. The sequence
**generates the Young measure** `ν = (ν_x)` if
`∫ φ(x) ψ(fₙ(x)) dμ → ∫ φ(x) ∫ ψ dν_x dμ` for all `φ ∈ L¹(μ)` and all bounded continuous `ψ`.
Every sequence which does not lose mass at infinity in `F` has a subsequence which generates a
Young measure consisting of probability measures.

The space `(α, μ)` is an arbitrary `σ`-finite measure space. The proof considers the joint law of
the whole sequence and its `n`-th member on `(ℕ → F) × F`; these laws are tight, and the Young
measure is obtained by disintegration of a limit given by Prokhorov's theorem.

## Main definitions

* `PDEResLib.GeneratesYoungMeasure f ν μ`.
* `PDEResLib.IsTightSequence f μ`: no loss of mass at infinity on sets of finite measure.

## Main results

* `PDEResLib.exists_subseq_generatesYoungMeasure`: **existence of Young measures**.
* `PDEResLib.GeneratesYoungMeasure.ae_eq`: the Young measure is unique almost everywhere.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace F]
  [MeasurableSpace F]

/-- The sequence `f` **generates the Young measure** `ν`: for all `φ ∈ L¹(μ)` and all bounded
continuous `ψ`, `∫ φ ψ(fₙ) dμ → ∫ φ(x) (∫ ψ dν_x) dμ`. -/
def GeneratesYoungMeasure (f : ℕ → α → F) (ν : Kernel α F) (μ : Measure α) : Prop :=
  ∀ (φ : α → ℝ) (ψ : F →ᵇ ℝ), Integrable φ μ →
    Tendsto (fun n ↦ ∫ x, φ x * ψ (f n x) ∂μ) atTop (𝓝 (∫ x, φ x * ∫ y, ψ y ∂(ν x) ∂μ))

/-- The sequence `f` is **tight** on sets of finite measure: up to a small portion of the set, the
values lie in one compact set. -/
def IsTightSequence (f : ℕ → α → F) (μ : Measure α) : Prop :=
  ∀ s, MeasurableSet s → μ s < ⊤ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set F, IsCompact K ∧ ∀ n, μ (s ∩ f n ⁻¹' Kᶜ) ≤ ε

/-- Subsequences generate the same Young measure. -/
theorem GeneratesYoungMeasure.comp_tendsto {f : ℕ → α → F} {ν : Kernel α F}
    (h : GeneratesYoungMeasure f ν μ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    GeneratesYoungMeasure (fun n ↦ f (k n)) ν μ :=
  fun φ ψ hφ ↦ (h φ ψ hφ).comp hk

/-- A sequence which generates a Young measure generates the same one on every measurable set. -/
theorem GeneratesYoungMeasure.restrict {f : ℕ → α → F} {ν : Kernel α F}
    (h : GeneratesYoungMeasure f ν μ) {s : Set α} (hs : MeasurableSet s) :
    GeneratesYoungMeasure f ν (μ.restrict s) := by
  intro φ ψ hφ
  have h1 := h (s.indicator φ) ψ ((integrable_indicator_iff hs).2 hφ)
  have e (χ : α → ℝ) : ∫ x, s.indicator φ x * χ x ∂μ = ∫ x in s, φ x * χ x ∂μ := by
    simpa only [indicator_mul_left] using integral_indicator (f := fun x ↦ φ x * χ x) hs
  simpa only [e] using h1

/-- A sequence which generates a Young measure with respect to `μ` generates the same one with
respect to every absolutely continuous measure. -/
theorem GeneratesYoungMeasure.of_absolutelyContinuous [SigmaFinite μ] {P : Measure α}
    [SigmaFinite P] {f : ℕ → α → F} {ν : Kernel α F} (h : GeneratesYoungMeasure f ν μ)
    (hP : P ≪ μ) : GeneratesYoungMeasure f ν P := by
  intro φ ψ hφ
  have h1 := h (fun x ↦ (P.rnDeriv μ x).toReal * φ x) ψ ((integrable_rnDeriv_smul_iff hP).2 hφ)
  have e (χ : α → ℝ) : ∫ x, (P.rnDeriv μ x).toReal * φ x * χ x ∂μ = ∫ x, φ x * χ x ∂P := by
    simpa only [smul_eq_mul, mul_assoc] using integral_rnDeriv_smul hP (f := fun x ↦ φ x * χ x)
  simpa only [e] using h1

omit [MeasurableSpace F] in
/-- Subsequences of tight sequences are tight. -/
theorem IsTightSequence.comp {f : ℕ → α → F} (h : IsTightSequence f μ) (k : ℕ → ℕ) :
    IsTightSequence (fun n ↦ f (k n)) μ := fun s hs hμs ε hε ↦
  let ⟨K, hK, h'⟩ := h s hs hμs ε hε
  ⟨K, hK, fun n ↦ h' (k n)⟩

/-- Integrals of a bounded continuous function with respect to a kernel are measurable. -/
theorem stronglyMeasurable_integral_kernel [OpensMeasurableSpace F] (ν : Kernel α F)
    (ψ : F →ᵇ ℝ) :
    StronglyMeasurable fun x ↦ ∫ y, ψ y ∂(ν x) :=
  ψ.continuous.measurable.stronglyMeasurable.integral_kernel

section Existence

variable [PolishSpace F] [BorelSpace F]

/-- Convergence for test functions in a class which approximates `h` in `L¹`. -/
private theorem tendsto_of_approx {P : Measure α} {ψ : ℕ → α → ℝ} {ψ₀ h : α → ℝ} {C : ℝ}
    (hψ : ∀ n, AEStronglyMeasurable (ψ n) P) (hψ₀ : AEStronglyMeasurable ψ₀ P)
    (hC : ∀ n x, ‖ψ n x‖ ≤ C) (hC₀ : ∀ x, ‖ψ₀ x‖ ≤ C) (hh : Integrable h P)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g : α → ℝ, Integrable g P ∧ ∫ x, ‖h x - g x‖ ∂P ≤ ε ∧
      Tendsto (fun n ↦ ∫ x, g x * ψ n x ∂P) atTop (𝓝 (∫ x, g x * ψ₀ x ∂P))) :
    Tendsto (fun n ↦ ∫ x, h x * ψ n x ∂P) atTop (𝓝 (∫ x, h x * ψ₀ x ∂P)) := by
  have key {g χ : α → ℝ} (hg : Integrable g P) (hχ : AEStronglyMeasurable χ P)
      (hχC : ∀ x, ‖χ x‖ ≤ C) :
      dist (∫ x, h x * χ x ∂P) (∫ x, g x * χ x ∂P) ≤ |C| * ∫ x, ‖h x - g x‖ ∂P := by
    rw [dist_eq_norm, ← integral_sub (hh.mul_bdd hχ (.of_forall hχC))
      (hg.mul_bdd hχ (.of_forall hχC)), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hh.sub hg).norm.const_mul |C|) (.of_forall fun x ↦ ?_)
    rw [← sub_mul, norm_mul, mul_comm]
    gcongr
    exact (hχC x).trans (le_abs_self C)
  refine tendsto_of_forall_exists_dist_le fun ε hε ↦ ?_
  obtain ⟨g, hg, hhg, hlim⟩ := ha (ε / (|C| + 1)) (by positivity)
  have hb : |C| * ∫ x, ‖h x - g x‖ ∂P ≤ ε :=
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hhg (by positivity) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity))
  exact ⟨_, _, .of_forall fun n ↦ (key hg (hψ n) (hC n)).trans hb, (key hg hψ₀ hC₀).trans hb, hlim⟩

omit [TopologicalSpace F] [MeasurableSpace F] [PolishSpace F] [BorelSpace F] in
/-- Against functions of `T`, an integrable function can be replaced by a function of `T`. -/
private theorem exists_integrable_comp_eq {Z : Type*} [MeasurableSpace Z] {P : Measure α}
    [IsFiniteMeasure P] {T : α → Z} (hT : Measurable T) {φ : α → ℝ} (hφ : Integrable φ P) :
    ∃ h : Z → ℝ, Integrable h (P.map T) ∧ ∀ (χ : Z → ℝ) (C : ℝ), StronglyMeasurable χ →
      (∀ z, ‖χ z‖ ≤ C) → ∫ x, φ x * χ (T x) ∂P = ∫ x, h (T x) * χ (T x) ∂P := by
  obtain ⟨h, hhm, hh⟩ := (stronglyMeasurable_condExp (m := MeasurableSpace.comap T inferInstance)
    (μ := P) (f := φ)).exists_eq_measurable_comp
  refine ⟨h, ?_, fun χ C hχ hC ↦ ?_⟩
  · rw [integrable_map_measure hhm.aestronglyMeasurable hT.aemeasurable, ← hh]
    exact integrable_condExp
  · have hχT : StronglyMeasurable[MeasurableSpace.comap T inferInstance] (χ ∘ T) :=
      hχ.comp_measurable (comap_measurable T)
    have hi : Integrable (φ • (χ ∘ T)) P :=
      hφ.mul_bdd (hχ.comp_measurable hT).aestronglyMeasurable (.of_forall fun x ↦ hC (T x))
    have h1 := condExp_smul_of_aestronglyMeasurable_right hφ hi hχT.aestronglyMeasurable
    calc ∫ x, φ x * χ (T x) ∂P
        = ∫ x, (P[φ • (χ ∘ T) | MeasurableSpace.comap T inferInstance]) x ∂P :=
          (integral_condExp hT.comap_le).symm
      _ = _ := integral_congr_ae (h1.trans (.of_forall fun x ↦ by
          simp only [hh, Pi.smul_apply', Function.comp_apply, smul_eq_mul]))

/-- **Compactness of joint laws**: let `T : α → Z` be measurable and let the laws of `fₙ : α → F` be
tight, with `Z` and `F` Polish. Along a subsequence, `∫ g(T) ψ(fₙ) dP → ∫ g(T) ∫ ψ dκ_T dP` for
bounded continuous `g` and `ψ`, where `κ` is a Markov kernel from `Z` to `F`. -/
private theorem exists_subseq_tendsto_integral_mul_kernel {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {P : Measure α} [IsProbabilityMeasure P]
    {T : α → Z} (hT : Measurable T) {f : ℕ → α → F} (hf : ∀ n, Measurable (f n))
    (ht : IsTightMeasureSet (range fun n ↦ P.map (f n))) :
    ∃ (k : ℕ → ℕ) (κ : Kernel Z F), StrictMono k ∧ IsMarkovKernel κ ∧
      ∀ (g : Z →ᵇ ℝ) (ψ : F →ᵇ ℝ), Tendsto (fun n ↦ ∫ x, g (T x) * ψ (f (k n) x) ∂P) atTop
        (𝓝 (∫ x, g (T x) * ∫ y, ψ y ∂(κ (T x)) ∂P)) := by
  have : Nonempty F := ⟨f 0 (Classical.choice P.nonempty_of_neZero)⟩
  have hTf (n : ℕ) : Measurable fun x ↦ (T x, f n x) := hT.prodMk (hf n)
  have hlam : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  set ρ : ℕ → ProbabilityMeasure (Z × F) := fun n ↦
    ⟨P.map fun x ↦ (T x, f n x),
      (Measure.isProbabilityMeasure_map_iff (hTf n).aemeasurable).2 inferInstance⟩
  have htight : IsTightMeasureSet {((m : ProbabilityMeasure (Z × F)) : Measure (Z × F)) |
      m ∈ range ρ} := by
    refine IsTightMeasureSet.prodMk ((isTightMeasureSet_singleton (μ := P.map T)).subset ?_)
      (ht.subset ?_)
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact Measure.map_map measurable_fst (hTf n)
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.map_map measurable_snd (hTf n)).symm⟩
  obtain ⟨ρ₀, -, k, hk, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact
    fun n ↦ subset_closure (mem_range_self n)
  -- the first marginal of the limit
  have hfst : (ρ₀ : Measure (Z × F)).fst = P.map T := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
    have h2 (n : ℕ) : (ρ (k n)).map Prod.fst = ⟨P.map T, hlam⟩ :=
      Subtype.ext (Measure.map_map measurable_fst (hTf _))
    simp only [Function.comp_apply, h2] at h1
    exact congrArg Subtype.val (tendsto_nhds_unique h1 tendsto_const_nhds :
      ρ₀.map Prod.fst = ⟨P.map T, hlam⟩)
  obtain ⟨κ, hκ, hdis⟩ : ∃ κ : Kernel Z F, IsMarkovKernel κ ∧ P.map T ⊗ₘ κ = ρ₀ :=
    ⟨(ρ₀ : Measure (Z × F)).condKernel, inferInstance, hfst ▸ Measure.disintegrate _ _⟩
  refine ⟨k, κ, hk, hκ, fun g ψ ↦ ?_⟩
  set Φ : Z × F →ᵇ ℝ := g.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    ψ.compContinuous ⟨Prod.snd, continuous_snd⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim Φ
  have h2 (n : ℕ) : ∫ q, Φ q ∂(ρ n : Measure (Z × F)) = ∫ x, g (T x) * ψ (f n x) ∂P :=
    integral_map (hTf n).aemeasurable Φ.continuous.aestronglyMeasurable
  have h3 : ∫ q, Φ q ∂(ρ₀ : Measure (Z × F)) =
      ∫ x, g (T x) * ∫ y, ψ y ∂(κ (T x)) ∂P := by
    rw [← hdis, Measure.integral_compProd (Φ.integrable _), integral_map hT.aemeasurable
      Φ.continuous.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ integral_const_mul (g (T x)) fun y ↦ ψ y)
  rw [h3] at h1
  simpa only [Function.comp_apply, h2] using h1

/-- Existence of Young measures on a probability space, for sequences with tight laws. -/
private theorem exists_subseq_of_isProbabilityMeasure {P : Measure α} [IsProbabilityMeasure P]
    {f : ℕ → α → F} (hf : ∀ n, Measurable (f n))
    (ht : IsTightMeasureSet (range fun n ↦ P.map (f n))) :
    ∃ (k : ℕ → ℕ) (ν : Kernel α F), StrictMono k ∧ IsMarkovKernel ν ∧
      GeneratesYoungMeasure (fun n ↦ f (k n)) ν P := by
  set T : α → ℕ → F := fun x n ↦ f n x
  have hT : Measurable T := measurable_pi_iff.2 hf
  obtain ⟨k, κ, hk, hκ, step1⟩ := exists_subseq_tendsto_integral_mul_kernel hT hf ht
  refine ⟨k, κ.comap T hT, hk, inferInstance, fun φ ψ hφ ↦ ?_⟩
  set Ψ : (ℕ → F) → ℝ := fun z ↦ ∫ y, ψ y ∂(κ z)
  have hΨ : StronglyMeasurable Ψ := stronglyMeasurable_integral_kernel κ ψ
  have hΨC (z : ℕ → F) : ‖Ψ z‖ ≤ ‖ψ‖ := ψ.norm_integral_le_norm (κ z)
  -- test functions `h ∘ T` with `h` integrable, by approximation
  have step2 (h : (ℕ → F) → ℝ) (hh : Integrable h (P.map T)) :
      Tendsto (fun n ↦ ∫ x, h (T x) * ψ (f (k n) x) ∂P) atTop
        (𝓝 (∫ x, h (T x) * Ψ (T x) ∂P)) := by
    refine tendsto_of_approx (C := ‖ψ‖) (fun n ↦
      (ψ.continuous.stronglyMeasurable.comp_measurable (hf _)).aestronglyMeasurable)
      (hΨ.comp_measurable hT).aestronglyMeasurable (fun n x ↦ ψ.norm_coe_le_norm _)
      (fun x ↦ hΨC _) (hh.comp_measurable hT) fun ε hε ↦ ?_
    obtain ⟨g, hg, hgi⟩ := hh.exists_boundedContinuous_lintegral_sub_le
      (ε := ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨fun x ↦ g (T x), hgi.comp_measurable hT, ?_, step1 g ψ⟩
    have hd : Integrable (fun z ↦ h z - g z) (P.map T) := hh.sub hgi
    rw [← integral_map (φ := T) (f := fun z ↦ ‖h z - g z‖) hT.aemeasurable
      hd.norm.aestronglyMeasurable, integral_norm_eq_lintegral_eNorm hd.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hg
  -- general test functions, by conditional expectation
  obtain ⟨h, hhi, pull⟩ := exists_integrable_comp_eq hT hφ
  have e1 (n : ℕ) : ∫ x, φ x * ψ (f (k n) x) ∂P = ∫ x, h (T x) * ψ (f (k n) x) ∂P :=
    pull (fun z ↦ ψ (z (k n))) ‖ψ‖ (ψ.continuous.stronglyMeasurable.comp_measurable
      (measurable_pi_apply (k n))) fun z ↦ ψ.norm_coe_le_norm _
  have e2 : ∫ x, φ x * ∫ y, ψ y ∂(κ.comap T hT x) ∂P = ∫ x, h (T x) * Ψ (T x) ∂P :=
    pull Ψ _ hΨ hΨC
  rw [e2]
  simpa only [e1] using step2 h hhi

/-- The laws of a tight sequence with respect to a finite measure `P ≪ μ` are tight. -/
theorem IsTightSequence.isTightMeasureSet_range_map [SigmaFinite μ] {f : ℕ → α → F}
    (ht : IsTightSequence f μ) (hf : ∀ n, Measurable (f n)) {P : Measure α} [IsFiniteMeasure P]
    (hP : P ≪ μ) : IsTightMeasureSet (range fun n ↦ P.map (f n)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- up to `ε / 2` the measure `P` lives on a set of finite `μ`-measure
  have h1 : Tendsto (fun j ↦ P (spanningSets μ j)ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P) (s := fun j ↦ (spanningSets μ j)ᶜ)
      (fun j ↦ (measurableSet_spanningSets μ j).compl.nullMeasurableSet)
      (fun i j hij ↦ compl_subset_compl.2 (monotone_spanningSets μ hij)) ⟨0, measure_ne_top _ _⟩
    rwa [← compl_iUnion, iUnion_spanningSets, compl_univ, measure_empty] at this
  obtain ⟨j, hj⟩ := ((tendsto_order.1 h1).2 _ hε2).exists
  obtain ⟨δ, hδ, h2⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (Measure.lintegral_rnDeriv_lt_top P μ).ne hε2.ne'
  obtain ⟨δ', hδ', hlt⟩ := exists_between hδ
  obtain ⟨K, hK, hKn⟩ := ht _ (measurableSet_spanningSets μ j) (measure_spanningSets_lt_top μ j)
    δ' hδ'
  refine ⟨K, hK, forall_mem_range.2 fun n ↦ ?_⟩
  have h3 := h2 _ ((hKn n).trans_lt hlt)
  rw [Measure.setLIntegral_rnDeriv hP] at h3
  rw [Measure.map_apply (hf n) hK.measurableSet.compl, ← ENNReal.add_halves ε]
  refine (measure_mono fun x hx ↦ ?_).trans ((measure_union_le _ _).trans (add_le_add h3.le hj.le))
  exact (em (x ∈ spanningSets μ j)).imp (⟨·, hx⟩) id

/-- **Existence of Young measures**: a tight sequence of measurable functions on a `σ`-finite
measure space, with values in a Polish space, has a subsequence which generates a Young measure
consisting of probability measures. -/
theorem exists_subseq_generatesYoungMeasure [SigmaFinite μ] [Nonempty F] {f : ℕ → α → F}
    (hf : ∀ n, Measurable (f n)) (ht : IsTightSequence f μ) :
    ∃ (k : ℕ → ℕ) (ν : Kernel α F), StrictMono k ∧ IsMarkovKernel ν ∧
      GeneratesYoungMeasure (fun n ↦ f (k n)) ν μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · refine ⟨id, Kernel.const α (Measure.dirac (Classical.arbitrary F)), strictMono_id,
      inferInstance, fun φ ψ _ ↦ ?_⟩
    simp
  set P := μ.toFinite
  obtain ⟨k, ν, hk, hν, h⟩ := exists_subseq_of_isProbabilityMeasure hf
    (ht.isTightMeasureSet_range_map hf (toFinite_absolutelyContinuous μ))
  exact ⟨k, ν, hk, hν, h.of_absolutelyContinuous (absolutelyContinuous_toFinite μ)⟩

/-- **Uniqueness of the Young measure**: a sequence generates at most one Young measure, up to
sets of measure zero. -/
theorem GeneratesYoungMeasure.ae_eq [SigmaFinite μ] {f : ℕ → α → F} {ν ν' : Kernel α F}
    [IsMarkovKernel ν] [IsMarkovKernel ν'] (h : GeneratesYoungMeasure f ν μ)
    (h' : GeneratesYoungMeasure f ν' μ) : ν =ᵐ[μ] ν' := by
  have hP : μ.toFinite ≪ μ := toFinite_absolutelyContinuous μ
  suffices h3 : μ.toFinite ⊗ₘ ν = μ.toFinite ⊗ₘ ν' from
    absolutelyContinuous_toFinite μ (Kernel.ae_eq_of_compProd_eq h3)
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  set P := μ.toFinite.restrict s
  have e (κ : Kernel α F) [IsMarkovKernel κ] (ψ : F →ᵇ ℝ) :
      ∫ y, ψ y ∂(P ⊗ₘ κ).snd = ∫ x, 1 * ∫ y, ψ y ∂(κ x) ∂P := by
    simp only [one_mul]
    rw [Measure.snd, integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable]
    exact Measure.integral_compProd
      (.of_bound (ψ.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖ψ‖
        (.of_forall fun q ↦ ψ.norm_coe_le_norm _))
  have h4 : (P ⊗ₘ ν).snd = (P ⊗ₘ ν').snd := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
    rw [e, e]
    exact tendsto_nhds_unique
      ((h.of_absolutelyContinuous hP).restrict hs (fun _ ↦ 1) ψ (integrable_const 1))
      ((h'.of_absolutelyContinuous hP).restrict hs (fun _ ↦ 1) ψ (integrable_const 1))
  have e3 (κ : Kernel α F) [IsMarkovKernel κ] :
      ∫⁻ x in s, κ x t ∂μ.toFinite = (P ⊗ₘ κ).snd t := by
    rw [Measure.snd_apply ht, ← univ_prod, Measure.compProd_apply_prod .univ ht,
      Measure.restrict_univ]
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht, e3, e3, h4]

end Existence

end PDEResLib
