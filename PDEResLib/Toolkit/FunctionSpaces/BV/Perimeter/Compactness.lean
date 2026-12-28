import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Exhaustion
import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Local
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Basic

/-!
# Compactness of sets of finite perimeter

A sequence of measurable sets with bounded perimeters has a subsequence converging in measure to a
measurable set, whose perimeter satisfies the same bound:

* `PDEResLib.exists_subseq_tendsto_measure_symmDiff_of_hasLipschitzBoundary` on bounded Lipschitz
  domains, with `μ((A n ∆ A) ∩ Ω) → 0`;
* `PDEResLib.exists_subseq_tendsto_measure_symmDiff` on arbitrary open sets, for locally bounded
  perimeters, with `μ((A n ∆ A) ∩ K) → 0` for all compact `K ⊆ Ω`.

(Evans–Gariepy §5.2; Giusti, Theorem 1.19). The `BV` compactness theorems apply to the indicator
functions; a limit in `L¹` of indicator functions is an indicator function.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal symmDiff

noncomputable section

namespace PDEResLib

/-- A function with values in `{0, 1}` a.e. is a.e. the indicator function of a measurable set. -/
private theorem exists_measurableSet_ae_eq_indicator {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {u : X → ℝ} (hu : AEStronglyMeasurable u ν) (h : ∀ᵐ x ∂ν, u x = 0 ∨ u x = 1) :
    ∃ A : Set X, MeasurableSet A ∧ u =ᵐ[ν] A.indicator fun _ ↦ (1 : ℝ) := by
  refine ⟨{x | hu.mk u x = 1}, hu.stronglyMeasurable_mk.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [h, hu.ae_eq_mk] with x hx he
  rcases hx with hx | hx
  · have : x ∉ {x | hu.mk u x = 1} := by simp [← he, hx]
    rw [indicator_of_notMem this, hx]
  · have : x ∈ {x | hu.mk u x = 1} := by simp [← he, hx]
    rw [indicator_of_mem this, hx]

/-- A limit in `L¹` of indicator functions has values in `{0, 1}` a.e. -/
private theorem ae_eq_zero_or_one_of_tendsto {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {S : ℕ → Set X} {u : X → ℝ}
    (h : Tendsto (fun n ↦ eLpNorm (((S n).indicator fun _ ↦ (1 : ℝ)) - u) 1 ν) atTop (𝓝 0)) :
    ∀ᵐ x ∂ν, u x = 0 ∨ u x = 1 := by
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h).exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  have hc : IsClosed ({0, 1} : Set ℝ) := (Set.toFinite _).isClosed
  refine hc.mem_of_tendsto hx (.of_forall fun n ↦ ?_)
  by_cases hn : x ∈ S (φ n) <;> simp [hn]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Compactness of sets of finite perimeter on bounded Lipschitz domains**: if `P(S n; Ω) ≤ M`
for all `n`, a subsequence converges in measure on `Ω` to a measurable set `A` with
`P(A; Ω) ≤ M`. -/
theorem exists_subseq_tendsto_measure_symmDiff_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    {S : ℕ → Set E} (hS : ∀ n, NullMeasurableSet (S n) (μ.restrict Ω)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hP : ∀ n, perimeter μ Ω (S n) ≤ M) :
    ∃ (A : Set E) (φ : ℕ → ℕ), StrictMono φ ∧ MeasurableSet A ∧ perimeter μ Ω A ≤ M ∧
      Tendsto (fun n ↦ μ.restrict Ω (S (φ n) ∆ A)) atTop (𝓝 0) := by
  have hΩt : μ Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hSle : ∀ n, μ.restrict Ω (S n) ≤ μ Ω := fun n ↦
    (measure_mono (subset_univ _)).trans (by simp)
  have hBV : ∀ n, MemBV μ Ω ((S n).indicator fun _ ↦ (1 : ℝ)) := fun n ↦
    (memBV_indicator_iff (hS n)).2 ⟨(hSle n).trans_lt hΩt.lt_top, (hP n).trans_lt hM.lt_top⟩
  have hR : ENNReal.ofReal (max (μ Ω).toReal M.toReal) = max (μ Ω) M := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal hΩt, ENNReal.ofReal_toReal hM]
  obtain ⟨u, φ, hφ, hu, -, hlim⟩ := MemBV.exists_subseq_tendsto_of_hasLipschitzBoundary hL hΩb hBV
    (M := max (μ Ω).toReal M.toReal) (fun n ↦ by
      rw [hR, eLpNorm_one_eq_lintegral_eNorm (hBV n).memLp.aestronglyMeasurable,
        lintegral_eNorm_indicator_one (hS n)]
      exact (hSle n).trans (le_max_left _ _))
    fun n ↦ by rw [hR]; exact (hP n).trans (le_max_right _ _)
  obtain ⟨A, hA, huA⟩ := exists_measurableSet_ae_eq_indicator hu.memLp.aestronglyMeasurable
    (ae_eq_zero_or_one_of_tendsto (S := fun n ↦ S (φ n)) hlim)
  have hlim' : Tendsto (fun n ↦ μ.restrict Ω (S (φ n) ∆ A)) atTop (𝓝 0) := hlim.congr fun n ↦ by
    rw [← eLpNorm_indicator_one_sub (hS (φ n)) hA.nullMeasurableSet]
    exact eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub huA)
  refine ⟨A, φ, hφ, hA, ?_, hlim'⟩
  refine (perimeter_le_liminf (l := atTop) (fun n ↦ hS (φ n)) hA.nullMeasurableSet
    fun K hK _ ↦ ?_).trans (liminf_le_of_frequently_le' (.of_forall fun n ↦ hP (φ n)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ ↦ zero_le)
    fun n ↦ Measure.restrict_mono hK le_rfl _

/-- **Compactness of sets of locally finite perimeter**, on an arbitrary open set `Ω`: if the
perimeters `P(S n; V)` are bounded for each open `V` relatively compact in `Ω`, a subsequence
converges in measure on all compact subsets of `Ω` to a measurable set `A`, and
`P(A; V) ≤ liminf P(S n; V)` along the subsequence, for all open `V ⊆ Ω`. -/
theorem exists_subseq_tendsto_measure_symmDiff {S : ℕ → Set E}
    (hS : ∀ n, NullMeasurableSet (S n) (μ.restrict Ω))
    (hP : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ n, perimeter μ V (S n) ≤ M) :
    ∃ (A : Set E) (φ : ℕ → ℕ), StrictMono φ ∧ MeasurableSet A ∧
      (∀ K ⊆ (Ω : Set E), IsCompact K →
        Tendsto (fun n ↦ μ.restrict K (S (φ n) ∆ A)) atTop (𝓝 0)) ∧
      ∀ V ≤ Ω, perimeter μ V A ≤ liminf (fun n ↦ perimeter μ V (S (φ n))) atTop := by
  have hac : ∀ {T : Set E}, T ⊆ Ω → μ.restrict T ≪ μ.restrict Ω := fun hT ↦
    (Measure.restrict_mono hT le_rfl).absolutelyContinuous
  obtain ⟨u, φ, hφ, hu, hlim, hV⟩ := exists_subseq_tendsto_of_forall_variation_le (μ := μ) (Ω := Ω)
    (w := fun n ↦ (S n).indicator fun _ ↦ (1 : ℝ)) fun V hVc hVΩ ↦ by
      obtain ⟨M, hM, hMP⟩ := hP V hVc hVΩ
      have hSV : ∀ n, NullMeasurableSet (S n) (μ.restrict V) := fun n ↦
        (hS n).mono_ac (hac (subset_closure.trans hVΩ))
      have hVt : μ V ≠ ⊤ := ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
      have hSle : ∀ n, μ.restrict V (S n) ≤ μ V := fun n ↦
        (measure_mono (subset_univ _)).trans (by simp)
      have hR : ENNReal.ofReal (max (μ V).toReal M.toReal) = max (μ V) M := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal hVt, ENNReal.ofReal_toReal hM]
      have hBV : ∀ n, MemBV μ V ((S n).indicator fun _ ↦ (1 : ℝ)) := fun n ↦
        (memBV_indicator_iff (hSV n)).2
          ⟨(hSle n).trans_lt hVt.lt_top, (hMP n).trans_lt hM.lt_top⟩
      refine ⟨max (μ V).toReal M.toReal, fun n ↦ ⟨hBV n, ?_, ?_⟩⟩
      · rw [hR, eLpNorm_one_eq_lintegral_eNorm (hBV n).memLp.aestronglyMeasurable,
          lintegral_eNorm_indicator_one (hSV n)]
        exact (hSle n).trans (le_max_left _ _)
      · rw [hR]
        exact (hMP n).trans (le_max_right _ _)
  obtain ⟨U, -, hUc, hUΩ, hUK⟩ := exists_opens_exhaustion Ω
  have hUu : (Ω : Set E) ⊆ ⋃ k, closure (U k : Set E) := fun x hx ↦ by
    obtain ⟨k, hk⟩ := hUK {x} (singleton_subset_iff.2 hx) isCompact_singleton
    exact mem_iUnion.2 ⟨k, subset_closure (hk rfl)⟩
  have h01 : ∀ᵐ x ∂μ.restrict Ω, u x = 0 ∨ u x = 1 := by
    refine ae_restrict_of_ae_restrict_of_subset hUu ((ae_restrict_iUnion_iff _ _).2 fun k ↦ ?_)
    exact ae_eq_zero_or_one_of_tendsto (S := fun n ↦ S (φ n)) (hlim _ (hUΩ k) (hUc k))
  obtain ⟨A, hA, huA⟩ := exists_measurableSet_ae_eq_indicator hu.aestronglyMeasurable h01
  refine ⟨A, φ, hφ, hA, fun K hK hKc ↦ (hlim K hK hKc).congr fun n ↦ ?_, fun V hVΩ ↦ ?_⟩
  · rw [← eLpNorm_indicator_one_sub ((hS (φ n)).mono_ac (hac hK)) hA.nullMeasurableSet]
    exact eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub ((hac hK).ae_eq huA))
  · rw [perimeter, ← variation_congr_ae ((hac hVΩ).ae_eq huA)]
    exact hV V hVΩ

end PDEResLib
