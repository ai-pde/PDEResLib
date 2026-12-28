import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional
import Mathlib.Analysis.Convex.Integral

/-!
# The embedding of `BV` into `L^∞` in dimension one

Let `Ω ⊆ ℝ` be an open interval, bounded or not (an open connected set), and `u ∈ BV(Ω; F)`.

## Main results

* `PDEResLib.MemBV.ae_ae_enorm_sub_le_variation`: the oscillation of `u` is at most its variation,
  `‖u x - u y‖ ≤ |Du|(Ω)` for a.e. `x, y ∈ Ω`.
* `PDEResLib.MemBV.eLpNorm_top_sub_setAverage_le_variation`: `‖u - ⨍_S u‖_{L^∞(Ω)} ≤ |Du|(Ω)` for
  `S ⊆ Ω` of positive finite measure.
* `PDEResLib.MemBV.eLpNorm_top_le_variation`: **the embedding `BV(Ω; F) ⊆ L^∞(Ω; F)`**, with
  `‖u‖_{L^∞(Ω)} ≤ |Ω|⁻¹ ‖u‖_{L¹(Ω)} + |Du|(Ω)`. If `Ω` is unbounded the first term is `0`; in
  particular `‖u‖_{L^∞(ℝ)} ≤ |Du|(ℝ)` (`PDEResLib.MemBV.eLpNorm_top_le_variation_real`).

This is the case `n = 1` of the embedding into `L^{n/(n-1)}` of `BV/Embeddings/Sobolev.lean`. A
function of `W^{1,1}(Ω; F)` has a continuous representative which is a primitive of its weak
derivative, so its oscillation is at most `∫_Ω |u'|`. The bound passes to `BV` by smooth
approximation.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens ℝ} {u : ℝ → F}

/-- The oscillation bound for functions of `W^{1,1}(Ω; F)`. -/
private theorem ae_ae_enorm_sub_le_of_memWkp (hΩ : IsPreconnected (Ω : Set ℝ)) {g : ℝ → F}
    (hg : MemWkp volume Ω 1 1 g) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ y ∂volume.restrict Ω, ‖g x - g y‖ₑ ≤ variation volume Ω g := by
  obtain ⟨w, -, hwg, hw⟩ := hg.exists_continuousOn_ae_eq_integral hΩ le_rfl
  have hV : ∫⁻ t in Ω, ‖weakFDeriv volume Ω g t‖ₑ ≤ variation volume Ω g := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (hg.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
      eLpNorm_weakFDeriv]
    exact hg.eLpNorm_weakIteratedFDeriv_one_le_variation
  have hmem : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ), x ∈ (Ω : Set ℝ) :=
    ae_restrict_mem Ω.isOpen.measurableSet
  filter_upwards [hwg, hmem] with x hx hxΩ
  filter_upwards [hwg, hmem] with y hy hyΩ
  rw [← hx, ← hy, hw x hxΩ y hyΩ]
  refine le_trans ?_ hV
  have hsub : uIoc y x ⊆ Ω := uIoc_subset_uIcc.trans (hΩ.ordConnected.uIcc_subset hyΩ hxΩ)
  rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun t ↦ ?_).trans
    (lintegral_mono_set hsub))
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using (weakFDeriv volume Ω g t).le_opNorm 1

/-- **The oscillation is at most the variation**: for `u ∈ BV(Ω; F)` on an open interval `Ω`,
`‖u x - u y‖ ≤ |Du|(Ω)` for a.e. `x, y ∈ Ω`. -/
theorem MemBV.ae_ae_enorm_sub_le_variation (hΩ : IsPreconnected (Ω : Set ℝ))
    (hu : MemBV volume Ω u) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ y ∂volume.restrict Ω, ‖u x - u y‖ₑ ≤ variation volume Ω u := by
  obtain ⟨g, -, hgW, hg1, hgV⟩ := hu.exists_memWkp_tendsto_variation
  obtain ⟨φ, hφ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg1).exists_seq_tendsto_ae
  have h := ae_all_iff.2 fun n ↦ ae_ae_enorm_sub_le_of_memWkp hΩ (hgW (φ n))
  filter_upwards [hae, h] with x hx hxy
  filter_upwards [hae, ae_all_iff.2 hxy] with y hy hn
  exact le_of_tendsto_of_tendsto' (hx.sub hy).eNorm (hgV.comp hφ.tendsto_atTop) hn

/-- **Poincaré inequality in `L^∞` in dimension one**: for `u ∈ BV(Ω; F)` on an open interval `Ω`
and `S ⊆ Ω` of positive finite measure, `‖u - ⨍_S u‖_{L^∞(Ω)} ≤ |Du|(Ω)`. -/
theorem MemBV.eLpNorm_top_sub_setAverage_le_variation (hΩ : IsPreconnected (Ω : Set ℝ))
    (hu : MemBV volume Ω u) {S : Set ℝ} (hSΩ : S ⊆ Ω) (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ⊤) :
    eLpNorm (fun x ↦ u x - ⨍ y in S, u y) ∞ (volume.restrict Ω) ≤ variation volume Ω u := by
  have hle : (volume : Measure ℝ).restrict S ≤ volume.restrict Ω := Measure.restrict_mono hSΩ le_rfl
  have hm : AEStronglyMeasurable (fun x ↦ u x - ⨍ y in S, u y) (volume.restrict Ω) :=
    hu.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [eLpNorm_exponent_top hm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hu.ae_ae_enorm_sub_le_variation hΩ] with x hx
  have hmem : (⨍ y in S, u y) ∈ Metric.closedBall (u x) (variation volume Ω u).toReal := by
    refine Convex.set_average_mem (convex_closedBall _ _) Metric.isClosed_closedBall hS0 hSt ?_
      (hu.integrableOn.mono_set hSΩ)
    filter_upwards [ae_mono hle hx] with y hy
    rw [Metric.mem_closedBall', dist_eq_norm, ← toReal_eNorm]
    exact ENNReal.toReal_mono hu.2.ne hy
  rw [Metric.mem_closedBall', dist_eq_norm] at hmem
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_of_le_toReal hmem

/-- **The embedding `BV(Ω; F) ⊆ L^∞(Ω; F)` in dimension one**: for `u ∈ BV(Ω; F)` on an open
interval `Ω`, `‖u‖_{L^∞(Ω)} ≤ |Ω|⁻¹ ‖u‖_{L¹(Ω)} + |Du|(Ω)`, with `|Ω|⁻¹ = 0` if `Ω` is unbounded. -/
theorem MemBV.eLpNorm_top_le_variation (hΩ : IsPreconnected (Ω : Set ℝ))
    (hu : MemBV volume Ω u) :
    eLpNorm u ∞ (volume.restrict Ω) ≤
      (volume (Ω : Set ℝ))⁻¹ * eLpNorm u 1 (volume.restrict Ω) + variation volume Ω u := by
  have hum := hu.memLp.aestronglyMeasurable
  rw [eLpNorm_exponent_top hum]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hu.ae_ae_enorm_sub_le_variation hΩ,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  have h0 : volume (Ω : Set ℝ) ≠ 0 := Ω.isOpen.measure_ne_zero volume ⟨x, hxΩ⟩
  rw [← tsub_le_iff_right, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl h0) (.inr hu.memLp.eLpNorm_ne_top),
    eLpNorm_one_eq_lintegral_eNorm hum, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  rw [tsub_le_iff_right]
  calc ‖u x‖ₑ = ‖u y + (u x - u y)‖ₑ := by rw [add_sub_cancel]
    _ ≤ ‖u y‖ₑ + ‖u x - u y‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by gcongr

/-- `BV(Ω; F) ⊆ L^∞(Ω; F)` on an open interval `Ω ⊆ ℝ`. -/
theorem MemBV.memLp_top (hΩ : IsPreconnected (Ω : Set ℝ)) (hu : MemBV volume Ω u) :
    MemLp u ∞ (volume.restrict Ω) := by
  refine (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ?_
  rcases (Ω : Set ℝ).eq_empty_or_nonempty with he | hne
  · simp [he]
  · exact (hu.eLpNorm_top_le_variation hΩ).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.2 (Ω.isOpen.measure_pos volume hne)) hu.memLp.eLpNorm_lt_top, hu.2⟩)

/-- **The embedding `BV(ℝ; F) ⊆ L^∞(ℝ; F)`**: `‖u‖_{L^∞(ℝ)} ≤ |Du|(ℝ)`. -/
theorem MemBV.eLpNorm_top_le_variation_real (hu : MemBV volume ⊤ u) :
    eLpNorm u ∞ volume ≤ variation volume ⊤ u := by
  simpa using hu.eLpNorm_top_le_variation (by simpa using isPreconnected_univ)

end PDEResLib
