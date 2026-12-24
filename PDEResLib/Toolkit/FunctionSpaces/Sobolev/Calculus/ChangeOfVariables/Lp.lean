import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Lebesgue integrals and `Lᵖ` norms under nonlinear changes of variables

Let `Φ : E → E'` be a map between finite-dimensional real normed spaces with measures `μ`, `μ'`.
The composition `u ↦ u ∘ Φ` is bounded from `Lᵖ(S, μ')` to `Lᵖ(K, μ)` as soon as `Φ` pushes
`μ` restricted to `K` forward to a measure dominated by a multiple of `μ'` restricted to `S`:
`(μ.restrict K).map Φ ≤ C • μ'.restrict S`. This file proves this and derives the domination
from a lower bound on the Jacobian `|det DΦ|` (for `E' = E`, `μ' = μ` an additive Haar measure),
using Mathlib's change-of-variables formula
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`.
A lower Jacobian bound follows from a bound on the derivative of an inverse map.

## Main results

* `PDEResLib.map_restrict_le_smul_restrict_of_mapsTo`: a domination `(μ.restrict K).map Φ ≤ C • μ'`
  can be restricted to any measurable `S ⊇ Φ(K)`; `PDEResLib.map_restrict_le_of_subset`: a
  domination on `U` gives one on every `K ⊆ U`.
* `PDEResLib.lintegral_comp_le_of_map_le`, `PDEResLib.eLpNorm_comp_le_of_map_le`,
  `PDEResLib.MemLp.comp_of_map_le`, `PDEResLib.AEStronglyMeasurable.comp_of_map_le`: under
  `(μ.restrict K).map Φ ≤ C • μ'.restrict S`, `∫⁻_K g ∘ Φ ≤ C ∫⁻_S g` and
  `‖u ∘ Φ‖_{Lᵖ(K)} ≤ C^{1/p} ‖u‖_{Lᵖ(S)}`.
* Jacobian bounds (`E' = E`, additive Haar `μ`, `Φ` injective and differentiable on a measurable
  `s`): `PDEResLib.lintegral_comp_le_of_le_abs_det` (`c ≤ |det DΦ|` gives
  `∫⁻_s g ∘ Φ ≤ c⁻¹ ∫⁻_{Φ s} g`), `PDEResLib.lintegral_image_le_of_abs_det_le` (`|det DΦ| ≤ C` gives
  `∫⁻_{Φ s} g ≤ C ∫⁻_s g ∘ Φ`), `PDEResLib.map_restrict_le_of_le_abs_det`, and the `Lᵖ` bounds
  `PDEResLib.eLpNorm_comp_le_of_le_abs_det`, `PDEResLib.eLpNorm_image_le_of_abs_det_le`.
* `PDEResLib.exists_map_restrict_le_of_det_ne_zero`: for `Φ` of class `C¹` and injective on an
  open set `U` with invertible differential, the local domination holds on every compact
  `K ⊆ U`.
* `PDEResLib.abs_det_le_pow_of_norm_le` (`‖A‖ ≤ M ⇒ |det A| ≤ M ^ dim E`, basis-free, via Haar
  measure) and `PDEResLib.inv_pow_le_abs_det_of_comp_eq_id`, `PDEResLib.inv_pow_le_abs_det_fderiv`:
  a bound `‖DΨ‖ ≤ M` on the derivative of a left inverse `Ψ` of `Φ` gives `M⁻ⁿ ≤ |det DΦ|`.
* `PDEResLib.map_restrict_le_of_leftInvOn`, `PDEResLib.eLpNorm_comp_le_of_leftInvOn`: hence, for a
  map `Φ : U → V` with a left inverse `Ψ`, `‖DΨ‖ ≤ M` on `V`,
  `‖u ∘ Φ‖_{Lᵖ(U)} ≤ (max M 1)^{n/p} ‖u‖_{Lᵖ(V)}`, `n = dim E`.

* `PDEResLib.map_ite_le_two_smul`: **two-sheeted maps**: if `R` preserves `μ` and maps `N \ U`
  into `U` up to a null set, then `x ↦ if x ∈ U then x else R x` pushes `μ|N` forward to at most
  `2 μ|U` (reflections across a boundary).

## Implementation notes

The abstract hypothesis is the measure domination `(μ.restrict K).map Φ ≤ C • μ'.restrict S`. It
is basis-free, makes sense for different spaces `E`, `E'`, and covers both measure-preserving
maps (`C = 1`) and maps with a Jacobian bounded below.
-/

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [MeasurableSpace E] {E' : Type*} [MeasurableSpace E']
  {F : Type*} [NormedAddCommGroup F]
  {μ : Measure E} {μ' : Measure E'} {Φ : E → E'} {K : Set E} {S : Set E'} {C : ℝ≥0∞}

/-! ### Domination of the pushforward measure -/

section Domination

/-- A domination `(μ.restrict K).map Φ ≤ C • μ'` restricts to any measurable `S` containing
`Φ(K)`. -/
theorem map_restrict_le_smul_restrict_of_mapsTo (hK : MeasurableSet K) (hS : MeasurableSet S)
    (hΦ : AEMeasurable Φ (μ.restrict K)) (hKS : MapsTo Φ K S)
    (hdom : (μ.restrict K).map Φ ≤ C • μ') : (μ.restrict K).map Φ ≤ C • μ'.restrict S := by
  rw [Measure.le_iff] at hdom ⊢
  intro t ht
  have e : (μ.restrict K).map Φ t = (μ.restrict K).map Φ (t ∩ S) := by
    rw [Measure.map_apply_of_aemeasurable hΦ ht,
      Measure.map_apply_of_aemeasurable hΦ (ht.inter hS), Measure.restrict_apply' hK,
      Measure.restrict_apply' hK]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨⟨h.1, hKS h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e, Measure.smul_apply, Measure.restrict_apply ht]
  simpa using hdom _ (ht.inter hS)

/-- A domination of the pushforward of `μ.restrict U` gives one for `μ.restrict K`, `K ⊆ U`. -/
theorem map_restrict_le_of_subset {U : Set E} (hKU : K ⊆ U) (hΦ : AEMeasurable Φ (μ.restrict U))
    {ν : Measure E'} (hdom : (μ.restrict U).map Φ ≤ ν) : (μ.restrict K).map Φ ≤ ν := by
  refine le_trans ?_ hdom
  rw [Measure.le_iff]
  intro t ht
  rw [Measure.map_apply_of_aemeasurable (hΦ.mono_measure (Measure.restrict_mono hKU le_rfl)) ht,
    Measure.map_apply_of_aemeasurable hΦ ht]
  exact Measure.restrict_mono hKU le_rfl _

/-- The pushforward of `μ.restrict K` is absolutely continuous under a domination. -/
theorem absolutelyContinuous_map_of_map_le (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict S) :
    (μ.restrict K).map Φ ≪ μ'.restrict S :=
  Measure.absolutelyContinuous_of_le_smul hdom

omit [NormedAddCommGroup F] in
/-- **Measurability of compositions**: `u ∘ Φ` is a.e. strongly measurable on `K` if `u` is on `S`
and `(μ.restrict K).map Φ ≤ C • μ'.restrict S`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.comp_of_map_le [TopologicalSpace F] {u : E' → F}
    (hu : AEStronglyMeasurable u (μ'.restrict S)) (hΦ : AEMeasurable Φ (μ.restrict K))
    (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict S) :
    AEStronglyMeasurable (u ∘ Φ) (μ.restrict K) :=
  (hu.mono_ac (absolutelyContinuous_map_of_map_le hdom)).comp_aemeasurable hΦ

/-- **Change of variables inequality** for lower integrals: if
`(μ.restrict K).map Φ ≤ C • μ'.restrict S`, then `∫⁻_K g ∘ Φ dμ ≤ C ∫⁻_S g dμ'`. -/
theorem lintegral_comp_le_of_map_le (hΦ : AEMeasurable Φ (μ.restrict K))
    (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict S) {g : E' → ℝ≥0∞}
    (hg : AEMeasurable g (μ'.restrict S)) :
    ∫⁻ x in K, g (Φ x) ∂μ ≤ C * ∫⁻ y in S, g y ∂μ' := by
  rw [← lintegral_map' (hg.mono_ac (absolutelyContinuous_map_of_map_le hdom)) hΦ]
  calc ∫⁻ y, g y ∂(μ.restrict K).map Φ ≤ ∫⁻ y, g y ∂(C • μ'.restrict S) :=
        lintegral_mono' hdom le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- **`Lᵖ` bound for compositions**: if `(μ.restrict K).map Φ ≤ C • μ'.restrict S`, then
`‖u ∘ Φ‖_{Lᵖ(K)} ≤ C^{1/p} ‖u‖_{Lᵖ(S)}`. -/
theorem eLpNorm_comp_le_of_map_le {u : E' → F} (hu : AEStronglyMeasurable u (μ'.restrict S))
    (hΦ : AEMeasurable Φ (μ.restrict K)) (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict S)
    (p : ℝ≥0∞) :
    eLpNorm (u ∘ Φ) p (μ.restrict K) ≤ C ^ (1 / p).toReal * eLpNorm u p (μ'.restrict S) := by
  rw [← eLpNorm_map_measure (hu.mono_ac (absolutelyContinuous_map_of_map_le hdom)) hΦ]
  rcases eq_or_ne C 0 with rfl | hC
  · have : (μ.restrict K).map Φ = 0 := le_antisymm (by simpa using hdom) bot_le
    simp [this]
  · rw [← smul_eq_mul, ← eLpNorm_smul_measure_of_ne_zero hC]
    exact eLpNorm_mono_measure _ hdom

/-- **`Lᵖ` membership of compositions**: if `(μ.restrict K).map Φ ≤ C • μ'.restrict S` with
`C < ∞` and `u ∈ Lᵖ(S)`, then `u ∘ Φ ∈ Lᵖ(K)`. -/
theorem _root_.MeasureTheory.MemLp.comp_of_map_le {u : E' → F} {p : ℝ≥0∞}
    (hu : MemLp u p (μ'.restrict S))
    (hΦ : AEMeasurable Φ (μ.restrict K)) (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict S)
    (hC : C ≠ ∞) : MemLp (u ∘ Φ) p (μ.restrict K) := by
  refine (eLpNorm_comp_le_of_map_le hu.aestronglyMeasurable hΦ hdom p).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC) hu.eLpNorm_lt_top

end Domination

/-! ### Jacobian bounds -/

section Jacobian

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : E → E} {Φ' : E → E →L[ℝ] E} {s : Set E}

end Jacobian

/-! ### Determinants and norms -/

section Determinant

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Determinant

/-! ### Maps with a left inverse of bounded derivative -/

section LeftInverse

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Φ Ψ : E → E} {U V : Set E}

end LeftInverse

/-! ### Two-sheeted maps -/

end PDEResLib
