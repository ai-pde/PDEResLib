import Mathlib.MeasureTheory.Function.UnifTight

/-!
# Uniform integrability and tightness of sequences from their tails

A sequence of `L^p` functions is uniformly integrable, or uniformly tight, as soon as the defining
estimates hold for all large indices, since finitely many functions have both properties. The index
from which on the estimates hold may depend on `ε`.

## Main results

* `ENNReal.iSup_lt_top_of_eventually_le`: a sequence of finite extended numbers which is eventually
  bounded has a finite supremum.
* `PDEResLib.unifIntegrable_of_eventually`, `PDEResLib.unifTight_of_eventually`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-- A sequence of finite extended nonnegative numbers with an eventual finite bound has a finite
supremum. -/
theorem ENNReal.iSup_lt_top_of_eventually_le {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ⊤) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (h : ∀ᶠ n in atTop, a n ≤ C) : ⨆ n, a n < ⊤ := by
  lift a to ℕ → ℝ≥0 using ha
  lift C to ℝ≥0 using hC
  exact ENNReal.iSup_coe_lt_top.2
    (IsBoundedUnder.bddAbove_range ⟨C, h.mono fun n hn ↦ ENNReal.coe_le_coe.1 hn⟩)

namespace PDEResLib

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] {p : ℝ≥0∞}
  {f : ℕ → α → F}

/-- A sequence in `L^p` is uniformly integrable if its tails are. -/
theorem unifIntegrable_of_eventually (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hf : ∀ n, MemLp (f n) p μ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∀ A, MeasurableSet A → μ A ≤ δ →
      eLpNorm (f n) p (μ.restrict A) ≤ ε) : UnifIntegrable f p μ := by
  refine unifIntegrable_iff'.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hev⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨δ', hδ', h1⟩ := unifIntegrable_iff'.1
    (unifIntegrable_finite (ι := Fin N) hp1 hp fun i ↦ hf i) ε hε
  refine ⟨min δ' δ, lt_min hδ' hδ, fun n A hA hAδ ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact h1 ⟨n, hn⟩ A hA (hAδ.trans (min_le_left _ _))
  · exact hN n hn A hA (hAδ.trans (min_le_right _ _))

/-- A sequence in `L^p` is uniformly tight if its tails are. -/
theorem unifTight_of_eventually (hp : p ≠ ⊤) (hf : ∀ n, MemLp (f n) p μ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s, MeasurableSet s ∧ μ s ≠ ⊤ ∧
      ∀ᶠ n in atTop, eLpNorm (f n) p (μ.restrict sᶜ) ≤ ε) : UnifTight f p μ := by
  intro ε hε
  obtain ⟨t, ht, hμt, hev⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨s, hs, hμs, h1⟩ := (unifTight_finite (ι := Fin N) hp fun i ↦
    hf i).exists_measurableSet_indicator hε.ne'
  have hmono {u : Set α} (hu : u ⊆ s ∪ t) (n : ℕ) :
      eLpNorm (f n) p (μ.restrict (s ∪ t)ᶜ) ≤ eLpNorm (f n) p (μ.restrict uᶜ) :=
    eLpNorm_mono_measure _ (μ.restrict_mono_set (compl_subset_compl.2 hu))
  refine ⟨s ∪ t, (measure_union_lt_top hμs hμt.lt_top).ne, fun n ↦ ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hs.union ht).compl.nullMeasurableSet]
  rcases lt_or_ge n N with hn | hn
  · refine (hmono subset_union_left n).trans ?_
    simpa [eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet] using h1 ⟨n, hn⟩
  · exact (hmono subset_union_right n).trans (hN n hn)

end PDEResLib
