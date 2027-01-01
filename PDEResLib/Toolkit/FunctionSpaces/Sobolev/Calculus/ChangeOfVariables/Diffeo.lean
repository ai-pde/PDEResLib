import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lp

/-!
# Weak differentials under `C¹` changes of variables

Let `E`, `E'` be finite-dimensional real normed spaces with additive Haar measures `μ`, `μ'`, let
`U ⊆ E`, `V ⊆ E'` be open, and let `Φ : E → E'` be of class `C¹` on `U` with `Φ(U) ⊆ V`. If `Φ`
does not concentrate mass (for every compact `K ⊆ U`, `(μ.restrict K).map Φ ≤ C_K • μ'`), then the
**chain rule** holds for weak differentials:
`D (u ∘ Φ)(x) = Du(Φ x) ∘ DΦ(x)` on `U` for every `u` with a weak differential `Du` on `V`. For
`E' = E` the hypothesis holds as soon as `Φ` is injective on `U` with `det DΦ ≠ 0`, in particular
for every `C¹` diffeomorphism `U → Φ(U)`.

## Main results

* `PDEResLib.tendsto_lintegral_normed_convolution_comp_sub`: mollifications `ρₙ ⋆ g` of
  `g ∈ L¹_loc(V)` converge to `g` in `L¹(Φ(K))`, hence `(ρₙ ⋆ g) ∘ Φ → g ∘ Φ` in `L¹(K)`.
* `MeasureTheory.LocallyIntegrableOn.comp_of_map_le`: `g ∘ Φ ∈ L¹_loc(U)` for `g ∈ L¹_loc(V)`.
* **Chain rule**: `PDEResLib.HasWeakFDeriv.comp_contDiffOn`; for `E' = E` with an injective `Φ`
  with invertible differential, `PDEResLib.HasWeakFDeriv.comp_of_det_ne_zero`.
* `PDEResLib.HasWeakFDeriv.weakFDeriv_comp_ae_eq`: `D (u ∘ Φ) = Du(Φ ·) ∘ DΦ` a.e. on `U` for the
  chosen weak differential, and the bound `PDEResLib.eLpNorm_comp_fderiv_le`:
  `‖Du(Φ ·) ∘ DΦ‖_{Lᵖ(U)} ≤ M C^{1/p} ‖Du‖_{Lᵖ(V)}` under a global domination
  `(μ.restrict U).map Φ ≤ C • μ'` and `‖DΦ‖ ≤ M` on `U` (with
  `PDEResLib.eLpNorm_comp_le_of_map_le` for `u ∘ Φ` itself).
* `PDEResLib.exists_map_restrict_le_smul_of_det_ne_zero`: for `E' = E`, an injective `C¹` map with
  invertible differential does not concentrate mass on compact subsets of `U`.

## Implementation notes

The chain rule is passed to the limit with the closure criterion
`PDEResLib.hasWeakFDeriv_of_tendsto_lintegral` (`Sobolev/Basic/WeakDeriv.lean`). The proof is by
**interior mollification** (`Sobolev/Calculus/Mollification/Basic.lean`): for a test
function `ψ` with support `K ⊆ U`, the mollifications `uₙ = ρₙ ⋆ u` are smooth near `Φ(K)` with
`Duₙ = ρₙ ⋆ Du` there, the classical chain rule holds for `uₙ ∘ Φ`, and both sides of the
integration-by-parts identity pass to the limit because `uₙ → u`, `Duₙ → Du` in `L¹(Φ(K))` and the
domination transfers `L¹(Φ(K))` convergence to `L¹(K)` convergence of the compositions. Only one
derivative of `Φ` is used and no Piola identity is needed. Higher orders are in
`Calculus/ChangeOfVariables/DiffeoHigher.lean`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Topology
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-! ### Compositions with a map that does not concentrate mass -/

section Transfer

variable {μ : Measure E} {μ' : Measure E'} {Φ : E → E'} {U : Opens E} {V : Opens E'}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- Restricting a local domination to the image of a compact set. -/
theorem map_restrict_le_smul_restrict_image {K : Set E} (hK : IsCompact K)
    (hΦ : ContinuousOn Φ K) {C : ℝ≥0∞} (hdom : (μ.restrict K).map Φ ≤ C • μ') :
    (μ.restrict K).map Φ ≤ C • μ'.restrict (Φ '' K) :=
  map_restrict_le_smul_restrict_of_mapsTo hK.measurableSet
    (hK.image_of_continuousOn hΦ).measurableSet (hΦ.aemeasurable hK.measurableSet)
    (mapsTo_image Φ K) hdom

omit [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedSpace ℝ G] [CompleteSpace G] in
/-- **Local integrability of compositions**: if `Φ` is continuous on `U` with `Φ(U) ⊆ V` and does
not concentrate mass on compact subsets of `U`, then `g ∘ Φ ∈ L¹_loc(U)` for `g ∈ L¹_loc(V)`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.comp_of_map_le {g : E' → G}
    (hg : LocallyIntegrableOn g V μ') (hΦ : ContinuousOn Φ U) (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ') :
    LocallyIntegrableOn (g ∘ Φ) U μ := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hKU hK
  obtain ⟨C, hC, hdK⟩ := hdom K hK hKU
  have hΦK := hΦ.mono hKU
  have hK' : IsCompact (Φ '' K) := hK.image_of_continuousOn hΦK
  have hgK : IntegrableOn g (Φ '' K) μ' :=
    hg.integrableOn_compact_subset (image_subset_iff.2 fun x hx ↦ hmaps (hKU hx)) hK'
  exact memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hgK).comp_of_map_le
    (hΦK.aemeasurable hK.measurableSet) (map_restrict_le_smul_restrict_image hK hΦK hdK) hC)

variable [μ'.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E]
  [MeasurableSpace E'] [BorelSpace E'] in
/-- **Neighbourhoods for interior mollification**: let `Φ` be continuous on the open set `U` with
`Φ(U) ⊆ V`, and `K ⊆ U` compact. Then `Φ(K) ⊆ V_δ` for some `δ`, and `W = U ∩ Φ⁻¹(V_δ)` is an open
neighbourhood of `K` which `Φ` maps into the domain `V_{rₙ}` of the mollification of radius
`rₙ = 1/(n+1)`, for all large `n`. -/
theorem exists_opens_mapsTo_shrinkOpens (hc : ContinuousOn Φ U) (hmaps : MapsTo Φ U V) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (W : Opens E), K ⊆ W ∧ W ≤ U ∧ MapsTo Φ W (shrinkOpens V δ) ∧
      ∀ᶠ n : ℕ in atTop,
        shrinkOpens V δ ≤ shrinkOpens V (bumpOfRadius E' (1 / ((n : ℝ) + 1))).rOut := by
  obtain ⟨δ, hδ, h⟩ := (hK.image_of_continuousOn (hc.mono hKU)).exists_subset_shrinkOpens
    (image_subset_iff.2 fun x hx ↦ hmaps (hKU hx))
  exact ⟨δ, ⟨U ∩ Φ ⁻¹' shrinkOpens V δ, hc.isOpen_inter_preimage U.isOpen (shrinkOpens V δ).isOpen⟩,
    fun x hx ↦ ⟨hKU hx, h (mem_image_of_mem Φ hx)⟩, fun x hx ↦ hx.1, fun x hx ↦ hx.2,
    ((tendsto_bumpOfRadius_one_div_rOut E').eventually (Iio_mem_nhds hδ)).mono
      fun n hn ↦ shrinkOpens_anti hn.le⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Mollification under composition**: let `ρₙ` be the standard mollifiers on `E'` and
`g ∈ L¹_loc(V)`. If `Φ` is continuous on a compact `K` with `Φ(K) ⊆ V` and
`(μ.restrict K).map Φ ≤ C • μ'.restrict Φ(K)`, `C < ∞`, then `(ρₙ ⋆ g) ∘ Φ → g ∘ Φ` in `L¹(K)`. -/
theorem tendsto_lintegral_normed_convolution_comp_sub {g : E' → G}
    (hg : LocallyIntegrableOn g V μ') {K : Set E} (hK : IsCompact K) (hΦ : ContinuousOn Φ K)
    (hKV : MapsTo Φ K V) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict (Φ '' K)) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in K, ‖((bumpOfRadius E' (1 / ((n : ℝ) + 1))).normed μ'
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] g) (Φ x) - g (Φ x)‖ₑ ∂μ) atTop (𝓝 0) := by
  set φ : ℕ → ContDiffBump (0 : E') := fun n ↦ bumpOfRadius E' (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_bumpOfRadius_one_div_rOut E'
  set K' := Φ '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn hΦ
  have hK'V : K' ⊆ V := image_subset_iff.2 hKV
  obtain ⟨δ, hδ, hsub⟩ := hK'.exists_cthickening_subset_open V.isOpen hK'V
  let V₁ : Opens E' := ⟨Metric.thickening δ K', Metric.isOpen_thickening⟩
  have hgV₁ : MemLp g 1 (μ'.restrict V₁) := memLp_one_iff_integrable.2
    ((hg.integrableOn_compact_subset hsub (hK'.cthickening)).mono_set
      (Metric.thickening_subset_cthickening δ K'))
  have hconv := tendsto_eLpNorm_restrict_normed_convolution_sub (μ := μ') hK'
    (Metric.self_subset_thickening hδ K') hφ le_rfl
    ENNReal.one_ne_top hgV₁
  have hlim := ENNReal.Tendsto.const_mul hconv (Or.inr hC)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hφ.eventually
    (hK'.eventually_subset_shrinkOpens hK'V)] with n hn
  have hmeas : AEStronglyMeasurable (fun y ↦ ((φ n).normed μ'
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] g) y - g y) (μ'.restrict K') :=
    (((contDiffOn_normed_convolution (φ n) hg).continuousOn.mono
      hn).aestronglyMeasurable hK'.measurableSet).sub
      (hg.integrableOn_compact_subset hK'V hK').aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (show AEStronglyMeasurable
    ((φ n).normed μ' ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ'] g - g) (μ'.restrict K') from hmeas)]
  exact lintegral_comp_le_of_map_le (hΦ.aemeasurable hK.measurableSet) hdom
    hmeas.eNorm

end Transfer

/-! ### The chain rule -/

section ChainRule

variable {μ : Measure E} [μ.IsAddHaarMeasure] {μ' : Measure E'} [μ'.IsAddHaarMeasure]
  {Φ : E → E'} {U : Opens E} {V : Opens E'}

omit [μ.IsAddHaarMeasure] [CompleteSpace F] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] in
/-- If `A` is locally integrable on `U` and `DΦ` is measurable and locally bounded, then
`x ↦ A x ∘ DΦ x` is locally integrable on `U`. -/
private theorem locallyIntegrableOn_comp_of_norm_le {A : E → E' →L[ℝ] F}
    (hA : LocallyIntegrableOn A U μ) {DΦ : E → E →L[ℝ] E'}
    (hDΦ : AEStronglyMeasurable DΦ (μ.restrict U))
    (hb : ∀ K, IsCompact K → K ⊆ U → ∃ B : ℝ≥0, ∀ x ∈ K, ‖DΦ x‖ ≤ B) :
    LocallyIntegrableOn (fun x ↦ (A x).comp (DΦ x)) U μ := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hKU hK
  obtain ⟨B, hB⟩ := hb K hK hKU
  have hAK : IntegrableOn A K μ := hA.integrableOn_compact_subset hKU hK
  refine (hAK.norm.const_mul B).mono'
    ((ContinuousLinearMap.compL ℝ E E' F).aestronglyMeasurable_comp₂ hAK.aestronglyMeasurable
      (hDΦ.mono_set hKU)) (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)))

omit [μ.IsAddHaarMeasure] in
/-- **From the chain rule for smooth functions to the chain rule for weak differentials**: let `Φ`
be continuous on `U` with `Φ(U) ⊆ V`, not concentrating mass on compact subsets of `U`, and let `DΦ`
be measurable and locally bounded. If `D(v ∘ Φ)(x) = Dv(Φ x) ∘ DΦ(x)` weakly for smooth `v`, locally
in `U`, then the same holds for every `u` with a weak differential `Du` on `V`. This is the common
step for `C¹` and for Lipschitz `Φ`. -/
theorem HasWeakFDeriv.comp_of_forall_contDiffOn {u : E' → F} {Du : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv μ' V u Du) (hc : ContinuousOn Φ U) (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ')
    {DΦ : E → E →L[ℝ] E'} (hDΦ : AEStronglyMeasurable DΦ (μ.restrict U))
    (hb : ∀ K, IsCompact K → K ⊆ U → ∃ B : ℝ≥0, ∀ x ∈ K, ‖DΦ x‖ ≤ B)
    (hsmooth : ∀ (W : Opens E) (V' : Opens E') (v : E' → F), W ≤ U → MapsTo Φ W V' →
      ContDiffOn ℝ ∞ v V' → HasWeakFDeriv μ W (v ∘ Φ) fun x ↦ (fderiv ℝ v (Φ x)).comp (DΦ x)) :
    HasWeakFDeriv μ U (u ∘ Φ) (fun x ↦ (Du (Φ x)).comp (DΦ x)) := by
  have hu := h.locallyIntegrableOn
  have hDu := h.locallyIntegrableOn_deriv
  refine hasWeakFDeriv_of_tendsto_lintegral (hu.comp_of_map_le hc hmaps hdom)
    (locallyIntegrableOn_comp_of_norm_le (hDu.comp_of_map_le hc hmaps hdom) hDΦ hb)
      fun K hK hKU ↦ ?_
  obtain ⟨C, hC, hdK⟩ := hdom K hK hKU
  have hdK' := map_restrict_le_smul_restrict_image hK (hc.mono hKU) hdK
  have hKV : MapsTo Φ K V := fun x hx ↦ hmaps (hKU hx)
  obtain ⟨δ, W, hKW, hWU, hWV, hev⟩ := exists_opens_mapsTo_shrinkOpens hc hmaps hK hKU
  obtain ⟨B, hB⟩ := hb K hK hKU
  refine ⟨W, fun n ↦ _ ∘ Φ, _, hKW, hev.mono fun n hn ↦ hsmooth W _ _ hWU hWV
    ((contDiffOn_normed_convolution (bumpOfRadius E' (1 / ((n : ℝ) + 1))) hu).mono hn),
    tendsto_lintegral_normed_convolution_comp_sub hu hK (hc.mono hKU) hKV hC hdK', ?_⟩
  have hlim := ENNReal.Tendsto.const_mul (tendsto_lintegral_normed_convolution_comp_sub hDu hK
    (hc.mono hKU) hKV hC hdK') (Or.inr (ENNReal.coe_ne_top (r := B)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev] with n hn
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_
  rw [h.fderiv_normed_convolution _ (hn (hWV (hKW hx))), ← ContinuousLinearMap.sub_comp, mul_comm]
  refine (ContinuousLinearMap.opENorm_comp_le _ _).trans (mul_le_mul_right ?_ _)
  exact eNorm_le_coe.2 (hB x hx)

/-- **Chain rule for weak differentials** under a `C¹` change of variables: let `Φ` be of class
`C¹` on `U` with `Φ(U) ⊆ V`, such that for every compact `K ⊆ U` the pushforward of `μ.restrict K`
is dominated by `C_K • μ'` (`C_K < ∞`). If `Du` is a weak differential of `u` on `V`, then
`x ↦ Du(Φ x) ∘ DΦ(x)` is a weak differential of `u ∘ Φ` on `U`. -/
theorem HasWeakFDeriv.comp_contDiffOn {u : E' → F} {Du : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv μ' V u Du) (hΦ : ContDiffOn ℝ 1 Φ U) (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ') :
    HasWeakFDeriv μ U (u ∘ Φ) (fun x ↦ (Du (Φ x)).comp (fderiv ℝ Φ x)) := by
  have hDΦ : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen U.isOpen le_rfl
  refine h.comp_of_forall_contDiffOn hΦ.continuousOn hmaps hdom
    (hDΦ.aestronglyMeasurable U.isOpen.measurableSet) (fun K hK hKU ↦ ?_)
    fun W V' v hWU hWV hv ↦ ?_
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hDΦ.mono hKU)
    exact ⟨B.toNNReal, fun x hx ↦ (hB x hx).trans (Real.le_coe_toNNReal B)⟩
  · refine (hasWeakFDeriv_of_contDiffOn (μ := μ)
      ((hv.of_le (by simp)).comp (hΦ.mono hWU) hWV)).congr_ae .rfl
      (ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx ↦ ?_)
    exact fderiv_comp x ((hv.differentiableOn (by simp)).differentiableAt
      (V'.isOpen.mem_nhds (hWV hx))) ((hΦ.differentiableOn one_ne_zero).differentiableAt
        (U.isOpen.mem_nhds (hWU hx)))

/-- **Chain rule for the chosen weak differential**: under the hypotheses of
`HasWeakFDeriv.comp_contDiffOn`, `D (u ∘ Φ)(x) = Du(Φ x) ∘ DΦ(x)` for a.e. `x ∈ U`. -/
theorem HasWeakFDeriv.weakFDeriv_comp_ae_eq {u : E' → F} {Du : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv μ' V u Du) (hΦ : ContDiffOn ℝ 1 Φ U) (hmaps : MapsTo Φ U V)
    (hdom : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ') :
    weakFDeriv μ U (u ∘ Φ) =ᵐ[μ.restrict U] fun x ↦ (Du (Φ x)).comp (fderiv ℝ Φ x) :=
  (h.comp_contDiffOn hΦ hmaps hdom).weakFDeriv_ae_eq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompleteSpace F] [μ.IsAddHaarMeasure]
  [μ'.IsAddHaarMeasure] in
/-- **`Lᵖ` bound for the chain rule**: if `(μ.restrict U).map Φ ≤ C • μ'` and `‖DΦ‖ ≤ M` on `U`,
then `‖Du(Φ ·) ∘ DΦ‖_{Lᵖ(U)} ≤ M C^{1/p} ‖Du‖_{Lᵖ(V)}`. -/
theorem eLpNorm_comp_fderiv_le {Du : E' → E' →L[ℝ] F}
    (hDu : AEStronglyMeasurable Du (μ'.restrict V)) (hΦ : ContinuousOn Φ U)
    (hDΦ : AEStronglyMeasurable (fderiv ℝ Φ) (μ.restrict U))
    (hmaps : MapsTo Φ U V) {C : ℝ≥0∞} (hdom : (μ.restrict U).map Φ ≤ C • μ') {M : ℝ}
    (hM : ∀ x ∈ U, ‖fderiv ℝ Φ x‖ ≤ M) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ (Du (Φ x)).comp (fderiv ℝ Φ x)) p (μ.restrict U) ≤
      ENNReal.ofReal M * (C ^ (1 / p).toReal * eLpNorm Du p (μ'.restrict V)) := by
  have hΦm := hΦ.aemeasurable (μ := μ) U.isOpen.measurableSet
  have hDuΦ : AEStronglyMeasurable (fun x ↦ Du (Φ x)) (μ.restrict U) :=
    hDu.comp_of_map_le hΦm (map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
      V.isOpen.measurableSet hΦm hmaps hdom)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((ContinuousLinearMap.compL ℝ E E' F).aestronglyMeasurable_comp₂ hDuΦ hDΦ)
    (g := Du ∘ Φ) (c := M)
    (ae_restrict_of_forall_mem U.isOpen.measurableSet fun x hx ↦ ?_) p).trans ?_
  · calc ‖(Du (Φ x)).comp (fderiv ℝ Φ x)‖ ≤ ‖Du (Φ x)‖ * ‖fderiv ℝ Φ x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * ‖(Du ∘ Φ) x‖ := by
          rw [mul_comm, Function.comp_apply]
          gcongr
          exact hM x hx
  · gcongr
    exact eLpNorm_comp_le_of_map_le hDu hΦm (map_restrict_le_smul_restrict_of_mapsTo
      U.isOpen.measurableSet V.isOpen.measurableSet hΦm hmaps hdom) p

end ChainRule

/-! ### Diffeomorphisms of open subsets of `E` -/

section Jacobian

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : E → E} {U V : Opens E}

/-- An injective `C¹` map with invertible differential does not concentrate mass on compact
sets. -/
theorem exists_map_restrict_le_smul_of_det_ne_zero (hΦ : ContDiffOn ℝ 1 Φ U) (hinj : InjOn Φ U)
    (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0) :
    ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map Φ ≤ C • μ := by
  intro K hK hKU
  obtain ⟨C, hC, h⟩ := exists_map_restrict_le_of_det_ne_zero (μ := μ) U.isOpen hΦ hinj hdet hK hKU
  exact ⟨C, hC, h.trans (by gcongr; exact Measure.restrict_le_self)⟩

/-- **Chain rule under a `C¹` diffeomorphism**: if `Φ` is of class `C¹` and injective on `U`
with `det DΦ ≠ 0` there and `Φ(U) ⊆ V`, then `D (u ∘ Φ)(x) = Du(Φ x) ∘ DΦ(x)` weakly on `U` for
every `u` with weak differential `Du` on `V`. -/
theorem HasWeakFDeriv.comp_of_det_ne_zero {u : E → F} {Du : E → E →L[ℝ] F}
    (h : HasWeakFDeriv μ V u Du) (hΦ : ContDiffOn ℝ 1 Φ U) (hmaps : MapsTo Φ U V)
    (hinj : InjOn Φ U) (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0) :
    HasWeakFDeriv μ U (u ∘ Φ) (fun x ↦ (Du (Φ x)).comp (fderiv ℝ Φ x)) :=
  h.comp_contDiffOn hΦ hmaps (exists_map_restrict_le_smul_of_det_ne_zero hΦ hinj hdet)

end Jacobian

end PDEResLib
