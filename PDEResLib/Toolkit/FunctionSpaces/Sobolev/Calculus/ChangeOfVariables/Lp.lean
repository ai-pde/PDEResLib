import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Basic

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
  `MeasureTheory.MemLp.comp_of_map_le`, `MeasureTheory.AEStronglyMeasurable.comp_of_map_le`: under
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
    exact ⟨fun h ↦ ⟨⟨h.1, hKS h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [e, smul_apply, Measure.restrict_apply ht]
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
  exact (hu.of_measure_le_smul hC hdom).comp_of_map hΦ

end Domination

/-! ### Jacobian bounds -/

section Jacobian

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : E → E} {Φ' : E → E →L[ℝ] E} {s : Set E}

/-- **Change of variables with a lower Jacobian bound**: if `Φ` is injective and differentiable
on a measurable set `s` with `c ≤ |det DΦ|` there (`c > 0`), then `∫⁻_s g ∘ Φ ≤ c⁻¹ ∫⁻_{Φ s} g`
for every `g ≥ 0`. -/
theorem lintegral_comp_le_of_le_abs_det (hs : MeasurableSet s)
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) (hinj : InjOn Φ s) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(Φ' x).det|) (g : E → ℝ≥0∞) :
    ∫⁻ x in s, g (Φ x) ∂μ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ y in Φ '' s, g y ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hΦ' hinj]
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
  calc ∫⁻ x in s, g (Φ x) ∂μ
      = ENNReal.ofReal c⁻¹ * ∫⁻ x in s, ENNReal.ofReal c * g (Φ x) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := by
        gcongr ENNReal.ofReal c⁻¹ * ?_
        refine setLIntegral_mono' hs fun x hx ↦ ?_
        gcongr
        exact hdet x hx

/-- **Change of variables with an upper Jacobian bound**: if `Φ` is injective and differentiable
on a measurable set `s` with `|det DΦ| ≤ C` there, then `∫⁻_{Φ s} g ≤ C ∫⁻_s g ∘ Φ` for every
`g ≥ 0`. -/
theorem lintegral_image_le_of_abs_det_le (hs : MeasurableSet s)
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) (hinj : InjOn Φ s) {C : ℝ}
    (hdet : ∀ x ∈ s, |(Φ' x).det| ≤ C) (g : E → ℝ≥0∞) :
    ∫⁻ y in Φ '' s, g y ∂μ ≤ ENNReal.ofReal C * ∫⁻ x in s, g (Φ x) ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hΦ' hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hs fun x hx ↦ ?_
  gcongr
  exact hdet x hx

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A map with a derivative at every point of a measurable set is almost everywhere measurable
there. -/
private theorem aemeasurable_of_hasFDerivWithinAt (hs : MeasurableSet s)
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) : AEMeasurable Φ (μ.restrict s) :=
  ContinuousOn.aemeasurable (fun x hx ↦ (hΦ' x hx).continuousWithinAt) hs

/-- **Domination from a lower Jacobian bound**: if `Φ` is injective and differentiable on a
measurable set `s` with `c ≤ |det DΦ|` there (`c > 0`), then
`(μ.restrict s).map Φ ≤ c⁻¹ • μ.restrict (Φ '' s)`. -/
theorem map_restrict_le_of_le_abs_det (hs : MeasurableSet s)
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) (hinj : InjOn Φ s) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(Φ' x).det|) :
    (μ.restrict s).map Φ ≤ ENNReal.ofReal c⁻¹ • μ.restrict (Φ '' s) := by
  rw [Measure.le_iff]
  intro t ht
  have h := lintegral_comp_le_of_le_abs_det (μ := μ) hs hΦ' hinj hc hdet (t.indicator 1)
  rw [lintegral_indicator_one ht] at h
  rw [← lintegral_indicator_one ht, lintegral_map' (f := t.indicator 1)
    ((measurable_one.indicator ht).aemeasurable)
    (aemeasurable_of_hasFDerivWithinAt hs hΦ'), smul_apply, smul_eq_mul]
  exact h

/-- **`Lᵖ` change of variables with a lower Jacobian bound**: if `Φ` is injective and
differentiable on a measurable set `s` with `c ≤ |det DΦ|` there (`c > 0`), then
`‖u ∘ Φ‖_{Lᵖ(s)} ≤ c^{-1/p} ‖u‖_{Lᵖ(Φ s)}`. -/
theorem eLpNorm_comp_le_of_le_abs_det (hs : MeasurableSet s)
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) (hinj : InjOn Φ s) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(Φ' x).det|) {u : E → F}
    (hu : AEStronglyMeasurable u (μ.restrict (Φ '' s))) (p : ℝ≥0∞) :
    eLpNorm (u ∘ Φ) p (μ.restrict s) ≤
      ENNReal.ofReal c⁻¹ ^ (1 / p).toReal * eLpNorm u p (μ.restrict (Φ '' s)) :=
  eLpNorm_comp_le_of_map_le hu (aemeasurable_of_hasFDerivWithinAt hs hΦ')
    (map_restrict_le_of_le_abs_det hs hΦ' hinj hc hdet) p

/-- **`Lᵖ` change of variables with an upper Jacobian bound**: if `Φ` is injective and
differentiable on a measurable set `s` with `|det DΦ| ≤ C` there, then
`‖u‖_{Lᵖ(Φ s)} ≤ C^{1/p} ‖u ∘ Φ‖_{Lᵖ(s)}` for `p < ∞`. -/
theorem eLpNorm_image_le_of_abs_det_le (hs : MeasurableSet s)
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) (hinj : InjOn Φ s) {C : ℝ}
    (hdet : ∀ x ∈ s, |(Φ' x).det| ≤ C) {u : E → F}
    (hu : AEStronglyMeasurable u (μ.restrict (Φ '' s))) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm u p (μ.restrict (Φ '' s)) ≤
      ENNReal.ofReal C ^ (1 / p).toReal * eLpNorm (u ∘ Φ) p (μ.restrict s) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hu]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  by_cases huΦ : AEStronglyMeasurable (u ∘ Φ) (μ.restrict s)
  swap
  · -- the right-hand side is `∞`, unless `C ≤ 0` and the image is a null set
    rw [eLpNorm_of_not_aestronglyMeasurable huΦ]
    rcases le_or_gt C 0 with hC | hC
    · have h0 : μ (Φ '' s) = 0 := by
        have h := lintegral_image_le_of_abs_det_le (μ := μ) hs hΦ' hinj hdet fun _ ↦ 1
        simpa [ENNReal.ofReal_of_nonpos hC] using h
      simp [Measure.restrict_eq_zero.2 h0]
    · rw [ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hC) ENNReal.ofReal_ne_top).ne']
      exact le_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp huΦ,
    show (1 / p).toReal = p.toReal⁻¹ by rw [one_div, ENNReal.toReal_inv], one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hpos.le)]
  gcongr
  exact lintegral_image_le_of_abs_det_le hs hΦ' hinj hdet fun y ↦ ‖u y‖ₑ ^ p.toReal

/-- **Local domination for local diffeomorphisms**: if `Φ` is of class `C¹` and injective on an
open set `U` with `det DΦ ≠ 0` there, then for every compact `K ⊆ U` there is `C < ∞` with
`(μ.restrict K).map Φ ≤ C • μ.restrict (Φ '' K)`. -/
theorem exists_map_restrict_le_of_det_ne_zero {U K : Set E} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hinj : InjOn Φ U) (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (μ.restrict K).map Φ ≤ C • μ.restrict (Φ '' K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  have hcont : ContinuousOn (fun x ↦ |(fderiv ℝ Φ x).det|) K :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
      ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hcont
  have hΦ' : ∀ x ∈ K, HasFDerivWithinAt Φ (fderiv ℝ Φ x) K x := fun x hx ↦
    ((hΦ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU hx))).hasFDerivAt.hasFDerivWithinAt
  exact ⟨_, ENNReal.ofReal_ne_top, map_restrict_le_of_le_abs_det hK.isClosed.measurableSet hΦ'
    (hinj.mono hKU) (abs_pos.2 (hdet x₀ (hKU hx₀))) fun x hx ↦ hmin hx⟩

end Jacobian

/-! ### Determinants and norms -/

section Determinant

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] in
/-- **Hadamard-type bound** (basis-free): `|det A| ≤ ‖A‖ ^ dim E`; more precisely `‖A‖ ≤ M`
implies `|det A| ≤ M ^ dim E`. The proof compares the Haar measures of `A (ball 0 1)` and of
`closedBall 0 M`. -/
theorem abs_det_le_pow_of_norm_le (A : E →L[ℝ] E) {M : ℝ} (hM : ‖A‖ ≤ M) :
    |A.det| ≤ M ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hM0 : 0 ≤ M := (norm_nonneg A).trans hM
  have hsub : A '' Metric.ball 0 1 ⊆ Metric.closedBall 0 M := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    calc ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
      _ ≤ ‖A‖ * 1 := by gcongr
      _ ≤ M := by simpa using hM
  have h := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_image_continuousLinearMap, Measure.addHaar_closedBall μ 0 hM0] at h
  have h0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have h1 : μ (Metric.ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [ENNReal.mul_le_mul_iff_left h0 h1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

omit [MeasurableSpace E] in
/-- **Lower Jacobian bound from a bounded inverse**: if `B ∘ A = id` and `‖B‖ ≤ M`, then
`(M ^ dim E)⁻¹ ≤ |det A|`. -/
theorem inv_pow_le_abs_det_of_comp_eq_id (A B : E →L[ℝ] E)
    (h : B.comp A = ContinuousLinearMap.id ℝ E) {M : ℝ} (hB : ‖B‖ ≤ M) :
    (M ^ finrank ℝ E)⁻¹ ≤ |A.det| := by
  have hdet : B.det * A.det = 1 := by
    have := congrArg (fun T : E →L[ℝ] E ↦ LinearMap.det (T : E →ₗ[ℝ] E)) h
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
  have hB0 : 0 < |B.det| := abs_pos.2 (left_ne_zero_of_mul_eq_one hdet)
  have hA : |A.det| = |B.det|⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← abs_mul, mul_comm, hdet, abs_one])
  rw [hA]
  exact inv_anti₀ hB0 (abs_det_le_pow_of_norm_le B hB)

omit [MeasurableSpace E] in
/-- **Lower Jacobian bound from a left inverse with bounded derivative**: if `Ψ ∘ Φ = id` on an
open set `U ∋ x`, `Φ` is differentiable at `x`, `Ψ` at `Φ x`, and `‖DΨ(Φ x)‖ ≤ M`, then
`(M ^ dim E)⁻¹ ≤ |det DΦ(x)|`. -/
theorem inv_pow_le_abs_det_fderiv {Φ Ψ : E → E} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ (Φ x))
    (hleft : ∀ y ∈ U, Ψ (Φ y) = y) {M : ℝ} (hM : ‖fderiv ℝ Ψ (Φ x)‖ ≤ M) :
    (M ^ finrank ℝ E)⁻¹ ≤ |(fderiv ℝ Φ x).det| := by
  refine inv_pow_le_abs_det_of_comp_eq_id _ _ ?_ hM
  have heq : Ψ ∘ Φ =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hleft
  rw [← fderiv_comp x hΨ hΦ, heq.fderiv_eq, fderiv_id]

end Determinant

/-! ### Maps with a left inverse of bounded derivative -/

section LeftInverse

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Φ Ψ : E → E} {U V : Set E}

/-- **Domination for a map with a left inverse of bounded derivative**: if `Φ` is differentiable
on an open set `U`, `Φ(U) ⊆ V`, and `Ψ ∘ Φ = id` on `U` for some `Ψ` differentiable on `V` with
`‖DΨ‖ ≤ M` there, then `(μ.restrict U).map Φ ≤ (max M 1) ^ dim E • μ.restrict (Φ '' U)`. -/
theorem map_restrict_le_of_leftInvOn (hU : IsOpen U) (hΦ : ∀ x ∈ U, DifferentiableAt ℝ Φ x)
    (hmaps : MapsTo Φ U V) (hΨ : ∀ y ∈ V, DifferentiableAt ℝ Ψ y)
    (hleft : ∀ x ∈ U, Ψ (Φ x) = x) {M : ℝ} (hM : ∀ y ∈ V, ‖fderiv ℝ Ψ y‖ ≤ M) :
    (μ.restrict U).map Φ ≤ ENNReal.ofReal (max M 1 ^ finrank ℝ E) • μ.restrict (Φ '' U) := by
  have hpos : 0 < max M 1 ^ finrank ℝ E := pow_pos (lt_max_of_lt_right one_pos) _
  have h := map_restrict_le_of_le_abs_det (μ := μ) hU.measurableSet
    (fun x hx ↦ (hΦ x hx).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx y hy hxy ↦ by rw [← hleft x hx, hxy, hleft y hy]) (inv_pos.2 hpos)
    fun x hx ↦ inv_pow_le_abs_det_fderiv hU hx (hΦ x hx) (hΨ _ (hmaps hx)) hleft
      ((hM _ (hmaps hx)).trans (le_max_left _ _))
  rwa [inv_inv] at h

/-- **`Lᵖ` change of variables for a map with a left inverse of bounded derivative**: under the
hypotheses of `map_restrict_le_of_leftInvOn`,
`‖u ∘ Φ‖_{Lᵖ(U)} ≤ (max M 1)^{dim E / p} ‖u‖_{Lᵖ(V)}`. -/
theorem eLpNorm_comp_le_of_leftInvOn (hU : IsOpen U) (hV : MeasurableSet V)
    (hΦ : ∀ x ∈ U, DifferentiableAt ℝ Φ x) (hmaps : MapsTo Φ U V)
    (hΨ : ∀ y ∈ V, DifferentiableAt ℝ Ψ y) (hleft : ∀ x ∈ U, Ψ (Φ x) = x) {M : ℝ}
    (hM : ∀ y ∈ V, ‖fderiv ℝ Ψ y‖ ≤ M) {u : E → F} (hu : AEStronglyMeasurable u (μ.restrict V))
    (p : ℝ≥0∞) :
    eLpNorm (u ∘ Φ) p (μ.restrict U) ≤
      ENNReal.ofReal (max M 1 ^ finrank ℝ E) ^ (1 / p).toReal * eLpNorm u p (μ.restrict V) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) :=
    ContinuousOn.aemeasurable (fun x hx ↦ (hΦ x hx).continuousAt.continuousWithinAt)
      hU.measurableSet
  refine eLpNorm_comp_le_of_map_le hu hΦm (map_restrict_le_smul_restrict_of_mapsTo
    hU.measurableSet hV hΦm hmaps ?_) p
  exact (map_restrict_le_of_leftInvOn hU hΦ hmaps hΨ hleft hM).trans
    (by gcongr; exact Measure.restrict_le_self)

end LeftInverse

/-! ### Two-sheeted maps -/

/-- **Two-sheeted maps**: if `R` preserves `μ` and maps `N \ U` into `U` up to a null set, then
`x ↦ if x ∈ U then x else R x` pushes `μ` restricted to `N` forward to at most `2 μ`
restricted to `U`. This is the domination hypothesis of `eLpNorm_comp_le_of_map_le` (and of
`fracDiffENorm_comp_le_of_map_le`) for reflections across a boundary. -/
theorem map_ite_le_two_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {U N : Set X}
    [DecidablePred (· ∈ U)] (hU : MeasurableSet U) {R : X → X} (hR : MeasurePreserving R μ μ)
    (hnull : μ {x | x ∈ N ∧ x ∉ U ∧ R x ∉ U} = 0) :
    (μ.restrict N).map (fun x ↦ if x ∈ U then x else R x) ≤ (2 : ℝ≥0∞) • μ.restrict U := by
  have hσ : Measurable fun x ↦ if x ∈ U then x else R x :=
    Measurable.ite hU measurable_id hR.measurable
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [Measure.map_apply hσ hS, Measure.restrict_apply (hσ hS), smul_apply,
    Measure.restrict_apply hS, smul_eq_mul, two_mul]
  calc μ ((fun x ↦ if x ∈ U then x else R x) ⁻¹' S ∩ N)
      ≤ μ ((S ∩ U) ∪ R ⁻¹' (S ∩ U) ∪ {x | x ∈ N ∧ x ∉ U ∧ R x ∉ U}) := by
        refine measure_mono fun x ⟨hxS, hxN⟩ ↦ ?_
        by_cases hxU : x ∈ U
        · simp only [mem_preimage, hxU, ite_true] at hxS
          exact Or.inl (Or.inl ⟨hxS, hxU⟩)
        · simp only [mem_preimage, hxU, ite_false] at hxS
          by_cases hRx : R x ∈ U
          · exact Or.inl (Or.inr ⟨hxS, hRx⟩)
          · exact Or.inr ⟨hxN, hxU, hRx⟩
    _ ≤ μ (S ∩ U) + μ (R ⁻¹' (S ∩ U)) + 0 := by
        rw [← hnull]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = μ (S ∩ U) + μ (S ∩ U) := by
        rw [add_zero, hR.measure_preimage (hS.inter hU).nullMeasurableSet]

end PDEResLib
