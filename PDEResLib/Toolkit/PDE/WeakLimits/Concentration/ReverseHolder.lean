import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# Measures which satisfy a reverse Hölder inequality are atomic

Let `μ` and `ν` be locally finite measures on a finite dimensional space with
`(∫ φ^q dν)^{1/q} ≤ C (∫ φ^p dμ)^{1/p}` for all test functions `φ`, where `p < q`. Then `ν` is a
countable sum of point masses, at points which are atoms of `μ`. This is the measure theoretic part
of the concentration–compactness principle of P.-L. Lions.

## Main results

* `PDEResLib.eq_sum_dirac_of_measure_le_rpow`: the version for `ν(K) ≤ c μ(K)^s`, `s > 1`.
* `PDEResLib.rpow_measure_le_of_testFunction`: the inequality for test functions implies the
  inequality for compact sets.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsLocallyFiniteMeasure μ]
  [IsLocallyFiniteMeasure ν]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] in
/-- The atoms of a `σ`-finite measure are countable. -/
private theorem countable_atoms [SigmaFinite μ] : {x | μ {x} ≠ 0}.Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : E ↦ {x})
    (fun x ↦ measurableSet_singleton x) fun x y hxy ↦ by simpa using hxy
  exact h.mono fun x hx ↦ pos_iff_ne_zero.2 hx

/-- If `ν(K) ≤ c μ(K)^s` for all compact `K` with some `s > 1`, then `ν` does not charge the
complement of the atoms of `μ`. -/
theorem measure_compl_atoms_eq_zero {c : ℝ≥0∞} (hc : c ≠ ⊤) {s : ℝ} (hs : 1 < s)
    (h : ∀ K, IsCompact K → ν K ≤ c * μ K ^ s) : ν {x | μ {x} = 0} = 0 := by
  have hs0 : 0 < s := one_pos.trans hs
  -- absolute continuity
  have hac : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    simp only [hA.measure_eq_iSup_isCompact, ENNReal.iSup_eq_zero]
    intro K hKA hK
    simpa [measure_mono_null hKA hA0, hs0] using h K hK
  have hD : MeasurableSet {x | μ {x} = 0} := by
    simpa only [compl_ofPred, not_not] using ((countable_atoms (μ := μ)).measurableSet.compl)
  -- the density vanishes outside the atoms
  have hd : ∀ᵐ x ∂μ, x ∈ {x | μ {x} = 0} → ν.rnDeriv μ x = 0 := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ] with x hx hx0
    have h1 : Tendsto (fun r ↦ μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (tendsto_measure_cthickening_of_isCompact (μ := μ)
        (isCompact_singleton (x := x))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [show μ {x} = 0 from hx0] at h2
      exact h2.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
        rw [cthickening_singleton _ hr.le])
    have h4 : Tendsto (fun r ↦ c * μ (closedBall x r) ^ (s - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h5 := (ENNReal.continuous_rpow_const (y := s - 1)).tendsto 0 |>.comp h1
      rw [ENNReal.zero_rpow_of_pos (by linarith)] at h5
      simpa using ENNReal.Tendsto.const_mul h5 (.inr hc)
    refine tendsto_nhds_unique hx (tendsto_nhds_bot_mono' h4 fun r ↦
      ENNReal.div_le_of_le_mul ((h _ (isCompact_closedBall x r)).trans_eq ?_))
    nth_rewrite 3 [← ENNReal.rpow_one (μ (closedBall x r))]
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
  rw [← Measure.setLIntegral_rnDeriv hac, lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)]
  exact (ae_restrict_iff' hD).2 hd

/-- The sum of the point masses of a measure at the points of a countable set is its restriction to
this set. -/
theorem sum_smul_dirac_eq_restrict {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m : Measure X) {D : Set X} (hD : D.Countable) :
    Measure.sum (fun x : D ↦ m {(x : X)} • Measure.dirac (x : X)) = m.restrict D := by
  have := hD.to_subtype
  simp only [← Measure.restrict_singleton]
  rw [← Measure.restrict_iUnion (fun x y h ↦ by simpa [Subtype.ext_iff] using h)
    fun _ ↦ measurableSet_singleton _, iUnion_of_singleton_coe]

/-- **Atomic structure**: if `ν(K) ≤ c μ(K)^s` for all compact `K` with some `s > 1`, then `ν` is
the sum of its point masses at the countably many atoms of `μ`. -/
theorem eq_sum_dirac_of_measure_le_rpow {c : ℝ≥0∞} (hc : c ≠ ⊤) {s : ℝ} (hs : 1 < s)
    (h : ∀ K, IsCompact K → ν K ≤ c * μ K ^ s) :
    {x | μ {x} ≠ 0}.Countable ∧
      ν = Measure.sum fun x : {x | μ {x} ≠ 0} ↦ ν {(x : E)} • Measure.dirac (x : E) := by
  refine ⟨countable_atoms, ?_⟩
  rw [sum_smul_dirac_eq_restrict ν countable_atoms]
  exact (Measure.restrict_eq_self_of_ae_mem
    (by simpa [ae_iff] using measure_compl_atoms_eq_zero hc hs h)).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integrals of powers of a cutoff function of `K` are bounded by the measure of a neighbourhood.
-/
private theorem lintegral_rpow_le_measure {m : Measure E} {φ : E → ℝ} {p δ : ℝ} (hp : 0 < p)
    {K : Set E} (hφs : tsupport φ ⊆ thickening δ K) (hφr : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂m ≤ m (cthickening δ K) := by
  refine (lintegral_mono fun x ↦ ?_).trans_eq
    (lintegral_indicator_one isClosed_cthickening.measurableSet)
  by_cases hx : φ x = 0
  · simp [hx, hp]
  · rw [indicator_of_mem (thickening_subset_cthickening _ _ (hφs (subset_tsupport φ hx)))]
    exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (hφr x).2) hp.le

omit [IsLocallyFiniteMeasure ν] in
/-- A reverse Hölder inequality for test functions `0 ≤ φ ≤ 1`, with two measures on the right,
implies the corresponding inequality for the measures of compact sets. -/
theorem rpow_measure_le_of_testFunction {m : Measure E} [IsLocallyFiniteMeasure m] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
      (∫⁻ x, ENNReal.ofReal (φ x) ^ q ∂ν) ^ (1 / q) ≤
        c * ((∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂μ) ^ (1 / p) +
          (∫⁻ x, ENNReal.ofReal (φ x) ^ p ∂m) ^ (1 / p))) {K : Set E} (hK : IsCompact K) :
    ν K ^ (1 / q) ≤ c * (μ K ^ (1 / p) + m K ^ (1 / p)) := by
  -- neighbourhoods of `K`
  have h1 (m : Measure E) [IsLocallyFiniteMeasure m] :
      Tendsto (fun δ ↦ m (cthickening δ K) ^ (1 / p)) (𝓝[>] 0) (𝓝 (m K ^ (1 / p))) :=
    ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto _).comp
      ((tendsto_measure_cthickening_of_isCompact hK).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul ((h1 μ).add (h1 m)) (.inr hc)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨φ, hφd, hφc, hφs, hφ1, hφr⟩ := exists_smooth_cutoff hK
    (isOpen_thickening (δ := δ) (E := K)) (self_subset_thickening hδ K)
  refine le_trans ?_ ((h φ hφd hφc (fun x ↦ (hφr x).1) fun x ↦ (hφr x).2).trans ?_)
  · refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← lintegral_indicator_one hK.measurableSet]
    exact lintegral_mono (indicator_le fun x hx ↦ by simp [hφ1 hx])
  · gcongr
    · exact lintegral_rpow_le_measure hp hφs hφr
    · exact lintegral_rpow_le_measure hp hφs hφr

end PDEResLib
