import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.Integral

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

omit [MeasurableSpace F] in
/-- Subsequences of tight sequences are tight. -/
theorem IsTightSequence.comp {f : ℕ → α → F} (h : IsTightSequence f μ) (k : ℕ → ℕ) :
    IsTightSequence (fun n ↦ f (k n)) μ := fun s hs hμs ε hε ↦
  let ⟨K, hK, h'⟩ := h s hs hμs ε hε
  ⟨K, hK, fun n ↦ h' (k n)⟩

/-- Integrals of a bounded continuous function with respect to a Markov kernel are measurable. -/
theorem stronglyMeasurable_integral_kernel [OpensMeasurableSpace F] (ν : Kernel α F)
    [IsMarkovKernel ν] (ψ : F →ᵇ ℝ) :
    StronglyMeasurable fun x ↦ ∫ y, ψ y ∂(ν x) :=
  ψ.continuous.measurable.stronglyMeasurable.integral_kernel

/-- Integrals of a bounded function with respect to a probability measure are bounded. -/
theorem norm_integral_kernel_le [OpensMeasurableSpace F] (ν : Kernel α F) [IsMarkovKernel ν]
    (ψ : F →ᵇ ℝ) (x : α) : ‖∫ y, ψ y ∂(ν x)‖ ≤ ‖ψ‖ :=
  ψ.norm_integral_le_norm _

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
      ‖∫ x, h x * χ x ∂P - ∫ x, g x * χ x ∂P‖ ≤ C * ∫ x, ‖h x - g x‖ ∂P := by
    rw [← integral_sub (hh.mul_bdd hχ (.of_forall hχC)) (hg.mul_bdd hχ (.of_forall hχC)),
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hh.sub hg).norm.const_mul C) (.of_forall fun x ↦ ?_)
    rw [← sub_mul, norm_mul, mul_comm]
    gcongr
    exact hχC x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC' : 0 < |C| + 1 := by positivity
  obtain ⟨g, hg, hhg, hlim⟩ := ha (ε / (3 * (|C| + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  have hb : C * ∫ x, ‖h x - g x‖ ∂P ≤ ε / 3 := by
    calc C * ∫ x, ‖h x - g x‖ ∂P ≤ (|C| + 1) * (ε / (3 * (|C| + 1))) :=
          mul_le_mul ((le_abs_self C).trans (by linarith)) hhg (by positivity) hC'.le
      _ = ε / 3 := by field_simp
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := (key hg (hψ n) (hC n)).trans hb
  have h2 := (key hg hψ₀ hC₀).trans hb
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [Real.norm_eq_abs, abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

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

/-- Existence of Young measures on a probability space, for sequences with tight laws. -/
private theorem exists_subseq_of_isProbabilityMeasure {P : Measure α} [IsProbabilityMeasure P]
    {f : ℕ → α → F} (hf : ∀ n, Measurable (f n))
    (ht : IsTightMeasureSet (range fun n ↦ P.map (f n))) :
    ∃ (k : ℕ → ℕ) (ν : Kernel α F), StrictMono k ∧ IsMarkovKernel ν ∧
      GeneratesYoungMeasure (fun n ↦ f (k n)) ν P := by
  have : Nonempty F := ⟨f 0 (Classical.choice P.nonempty_of_neZero)⟩
  set Z := ℕ → F
  set T : α → Z := fun x n ↦ f n x with hTdef
  have hT : Measurable T := measurable_pi_iff.2 hf
  have hTf (n : ℕ) : Measurable fun x ↦ (T x, f n x) := hT.prodMk (hf n)
  set lam : Measure Z := P.map T with hlam
  have : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  set ρ : ℕ → ProbabilityMeasure (Z × F) := fun n ↦
    ⟨P.map fun x ↦ (T x, f n x),
      (Measure.isProbabilityMeasure_map_iff (hTf n).aemeasurable).2 inferInstance⟩ with hρ
  -- the laws are tight
  have htight : IsTightMeasureSet {((m : ProbabilityMeasure (Z × F)) : Measure (Z × F)) |
      m ∈ range ρ} := by
    refine IsTightMeasureSet.prodMk ?_ ?_
    · refine (isTightMeasureSet_singleton (μ := lam)).subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact Measure.map_map measurable_fst (hTf n)
    · refine ht.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.map_map measurable_snd (hTf n)).symm⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ρ₀, -, k, hk, hlim⟩ := hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  have hint (n : ℕ) (Φ : Z × F →ᵇ ℝ) :
      ∫ q, Φ q ∂(ρ n : Measure (Z × F)) = ∫ x, Φ (T x, f n x) ∂P :=
    integral_map (hTf n).aemeasurable Φ.continuous.aestronglyMeasurable
  -- the first marginal of the limit
  have hfst : (ρ₀ : Measure (Z × F)).fst = lam := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    have h1 := hlim (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
    have h2 (n : ℕ) : ∫ q, (g.compContinuous ⟨Prod.fst, continuous_fst⟩) q
        ∂(ρ (k n) : Measure (Z × F)) = ∫ z, g z ∂lam := by
      rw [hint, hlam, integral_map hT.aemeasurable g.continuous.aestronglyMeasurable]
      rfl
    simp only [Function.comp_apply, h2] at h1
    rw [Measure.fst, integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  set κ := (ρ₀ : Measure (Z × F)).condKernel
  have hdis : lam ⊗ₘ κ = ρ₀ := by rw [← hfst]; exact Measure.disintegrate _ _
  set ν : Kernel α F := κ.comap T hT
  have hν : IsMarkovKernel ν := inferInstance
  refine ⟨k, ν, hk, hν, fun φ ψ hφ ↦ ?_⟩
  set Ψ : Z → ℝ := fun z ↦ ∫ y, ψ y ∂(κ z)
  have hΨ : StronglyMeasurable Ψ := stronglyMeasurable_integral_kernel κ ψ
  have hΨC (z : Z) : ‖Ψ z‖ ≤ ‖ψ‖ := norm_integral_kernel_le κ ψ z
  have hψm (n : ℕ) : StronglyMeasurable fun x ↦ ψ (f n x) :=
    ψ.continuous.stronglyMeasurable.comp_measurable (hf n)
  -- test functions `g ∘ T` with `g` bounded continuous
  have step1 (g : Z →ᵇ ℝ) : Tendsto (fun n ↦ ∫ x, g (T x) * ψ (f (k n) x) ∂P) atTop
      (𝓝 (∫ x, g (T x) * Ψ (T x) ∂P)) := by
    set Φ : Z × F →ᵇ ℝ := g.compContinuous ⟨Prod.fst, continuous_fst⟩ *
      ψ.compContinuous ⟨Prod.snd, continuous_snd⟩
    have h1 := hlim Φ
    simp only [Function.comp_apply, hint] at h1
    have h2 : ∫ q, Φ q ∂(ρ₀ : Measure (Z × F)) = ∫ x, g (T x) * Ψ (T x) ∂P := by
      rw [← hdis, Measure.integral_compProd (Φ.integrable _), hlam, integral_map hT.aemeasurable]
      · refine integral_congr_ae (.of_forall fun x ↦ ?_)
        exact (integral_const_mul (g (T x)) fun y ↦ ψ y : ∫ y, g (T x) * ψ y ∂(κ (T x)) = _)
      · exact (Φ.continuous.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
    rw [h2] at h1
    exact h1
  -- test functions `h ∘ T` with `h` integrable
  have step2 (h : Z → ℝ) (hh : Integrable h lam) :
      Tendsto (fun n ↦ ∫ x, h (T x) * ψ (f (k n) x) ∂P) atTop
        (𝓝 (∫ x, h (T x) * Ψ (T x) ∂P)) := by
    refine tendsto_of_approx (C := ‖ψ‖) (fun n ↦ (hψm _).aestronglyMeasurable)
      (hΨ.comp_measurable hT).aestronglyMeasurable (fun n x ↦ ψ.norm_coe_le_norm _)
      (fun x ↦ hΨC _) (hh.comp_measurable hT) fun ε hε ↦ ?_
    obtain ⟨g, hg, hgi⟩ := hh.exists_boundedContinuous_lintegral_sub_le
      (ε := ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨fun x ↦ g (T x), hgi.comp_measurable hT, ?_, step1 g⟩
    have hd : Integrable (fun z ↦ h z - g z) lam := hh.sub hgi
    rw [← integral_map (φ := T) (f := fun z ↦ ‖h z - g z‖) hT.aemeasurable
      hd.norm.aestronglyMeasurable, integral_norm_eq_lintegral_eNorm hd.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hg
  -- general test functions, by conditional expectation
  obtain ⟨h, hhi, pull⟩ := exists_integrable_comp_eq hT hφ
  have h3 := step2 h hhi
  have e1 (n : ℕ) : ∫ x, φ x * ψ (f (k n) x) ∂P = ∫ x, h (T x) * ψ (f (k n) x) ∂P :=
    pull (fun z ↦ ψ (z (k n))) ‖ψ‖ (ψ.continuous.stronglyMeasurable.comp_measurable
      (measurable_pi_apply (k n))) fun z ↦ ψ.norm_coe_le_norm _
  have e2 : ∫ x, φ x * ∫ y, ψ y ∂(ν x) ∂P = ∫ x, h (T x) * Ψ (T x) ∂P := pull Ψ _ hΨ hΨC
  rw [e2]
  simpa only [e1] using h3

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
  have hμP : μ ≪ P := absolutelyContinuous_toFinite μ
  have hPμ : P ≪ μ := toFinite_absolutelyContinuous μ
  have htP : IsTightMeasureSet (range fun n ↦ P.map (f n)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    -- up to `ε / 2` the measure `P` lives on a set of finite `μ`-measure
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have h1 : Tendsto (fun j ↦ P (spanningSets μ j)ᶜ) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := P) (s := fun j ↦ (spanningSets μ j)ᶜ)
        (fun j ↦ (measurableSet_spanningSets μ j).compl.nullMeasurableSet)
        (fun i j hij ↦ compl_subset_compl.2 (monotone_spanningSets μ hij))
        ⟨0, measure_ne_top _ _⟩
      rwa [← compl_iUnion, iUnion_spanningSets, compl_univ, measure_empty] at this
    obtain ⟨j, hj⟩ := ((tendsto_order.1 h1).2 _ hε2).exists
    set s := spanningSets μ j
    have hs : MeasurableSet s := measurableSet_spanningSets μ j
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ t, MeasurableSet t → μ (s ∩ t) ≤ δ →
        P (s ∩ t) ≤ ε / 2 := by
      have hi : ∫⁻ x, P.rnDeriv μ x ∂μ ≠ ⊤ := (Measure.lintegral_rnDeriv_lt_top P μ).ne
      obtain ⟨δ, hδ, h2⟩ := exists_pos_setLIntegral_lt_of_measure_lt hi hε2.ne'
      obtain ⟨δ', hδ', hlt⟩ := exists_between hδ
      refine ⟨δ', hδ', fun t _ h3 ↦ ?_⟩
      rw [← Measure.setLIntegral_rnDeriv hPμ]
      exact (h2 _ (h3.trans_lt hlt)).le
    obtain ⟨K, hK, hKn⟩ := ht s hs (measure_spanningSets_lt_top μ j) δ hδ
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Measure.map_apply (hf n) hK.measurableSet.compl]
    calc P (f n ⁻¹' Kᶜ) ≤ P (s ∩ f n ⁻¹' Kᶜ) + P sᶜ := by
          refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
          by_cases hxs : x ∈ s
          · exact .inl ⟨hxs, hx⟩
          · exact .inr hxs
      _ ≤ ε / 2 + ε / 2 := add_le_add (hδ' _ ((hf n) hK.measurableSet.compl) (hKn n)) hj.le
      _ = ε := ENNReal.add_halves ε
  obtain ⟨k, ν, hk, hν, h⟩ := exists_subseq_of_isProbabilityMeasure hf htP
  refine ⟨k, ν, hk, hν, fun φ ψ hφ ↦ ?_⟩
  have h1 := h (fun x ↦ (μ.rnDeriv P x).toReal * φ x) ψ
    ((integrable_rnDeriv_smul_iff hμP).2 hφ)
  have e (χ : α → ℝ) : ∫ x, (μ.rnDeriv P x).toReal * φ x * χ x ∂P = ∫ x, φ x * χ x ∂μ := by
    rw [← integral_rnDeriv_smul hμP]
    exact integral_congr_ae (.of_forall fun x ↦ mul_assoc _ _ _)
  simpa only [e] using h1

/-- **Uniqueness of the Young measure**: a sequence generates at most one Young measure, up to
sets of measure zero. -/
theorem GeneratesYoungMeasure.ae_eq [SigmaFinite μ] {f : ℕ → α → F} {ν ν' : Kernel α F}
    [IsMarkovKernel ν] [IsMarkovKernel ν'] (h : GeneratesYoungMeasure f ν μ)
    (h' : GeneratesYoungMeasure f ν' μ) : ν =ᵐ[μ] ν' := by
  set P := μ.toFinite
  have hPμ : P ≪ μ := toFinite_absolutelyContinuous μ
  have key (φ : α → ℝ) (ψ : F →ᵇ ℝ) (hφ : Integrable φ P) :
      ∫ x, φ x * ∫ y, ψ y ∂(ν x) ∂P = ∫ x, φ x * ∫ y, ψ y ∂(ν' x) ∂P := by
    have h1 : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * φ x) μ :=
      (integrable_rnDeriv_smul_iff hPμ).2 hφ
    have h2 := tendsto_nhds_unique (h _ ψ h1) (h' _ ψ h1)
    have e (χ : α → ℝ) : ∫ x, (P.rnDeriv μ x).toReal * φ x * χ x ∂μ = ∫ x, φ x * χ x ∂P := by
      rw [← integral_rnDeriv_smul hPμ]
      exact integral_congr_ae (.of_forall fun x ↦ mul_assoc _ _ _)
    rwa [e, e] at h2
  suffices h3 : P ⊗ₘ ν = P ⊗ₘ ν' from
    absolutelyContinuous_toFinite μ (Kernel.ae_eq_of_compProd_eq h3)
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have e2 (κ : Kernel α F) [IsMarkovKernel κ] (ψ : F →ᵇ ℝ) :
      ∫ y, ψ y ∂(P.restrict s ⊗ₘ κ).snd = ∫ x in s, ∫ y, ψ y ∂(κ x) ∂P := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable]
    exact Measure.integral_compProd
      (.of_bound (ψ.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖ψ‖
        (.of_forall fun q ↦ ψ.norm_coe_le_norm _))
  have h4 : (P.restrict s ⊗ₘ ν).snd = (P.restrict s ⊗ₘ ν').snd := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
    rw [e2, e2]
    have h5 := key (s.indicator 1) ψ ((integrable_indicator_iff hs).2 (integrable_const _))
    have e (χ : α → ℝ) : ∫ x, s.indicator 1 x * χ x ∂P = ∫ x in s, χ x ∂P := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s <;> simp [hx]
    rwa [e, e] at h5
  have e3 (κ : Kernel α F) [IsMarkovKernel κ] :
      ∫⁻ x in s, κ x t ∂P = (P.restrict s ⊗ₘ κ).snd t := by
    rw [Measure.snd_apply ht, ← univ_prod, Measure.compProd_apply_prod .univ ht,
      Measure.restrict_univ]
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht, e3, e3, h4]

end Existence

end PDEResLib
