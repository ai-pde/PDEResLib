import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lp

/-!
# Change of variables for Lipschitz and bi-Lipschitz maps

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`.
A map `T : E → E` that is `L`-Lipschitz on an open set `U` is differentiable at `μ`-a.e. point of
`U` (Rademacher's theorem, Mathlib's `LipschitzOnWith.ae_differentiableWithinAt_of_mem`) and maps
`μ`-null subsets of `U` to `μ`-null sets (Lusin's property (N), from the Hausdorff measure bound
`LipschitzOnWith.hausdorffMeasure_image_le` and the fact that `μH[n]` is an additive Haar
measure). Together with Mathlib's change-of-variables formula for maps that are differentiable at
every point of a set (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, applied on the full-measure
set of differentiability points), this gives the **area formula for injective Lipschitz maps**:

  `∫_{T s} g dμ = ∫_s |det DT(x)| g (T x) dμ(x)`,  `s ⊆ U` measurable, `T` injective on `s`,

with `DT = fderiv ℝ T` the a.e. derivative. For a bi-Lipschitz map (`T` is `L`-Lipschitz on `U`,
`T(U) ⊆ V`, and a left inverse `S` is `L'`-Lipschitz on the open set `V`) the Jacobian satisfies
`(L' ^ n)⁻¹ ≤ |det DT| ≤ L ^ n` a.e. on `U`, `T` pushes `μ|U` forward to at most `L' ^ n • μ|V`, and
null sets are preserved in both directions.

## Main results

* `PDEResLib.addHaar_image_eq_zero_of_lipschitzOnWith`: **Lusin (N)**: `μ s = 0 → μ (T '' s) = 0`.
* `LipschitzOnWith.ae_differentiableAt_of_isOpen`: Rademacher's theorem on open sets, with
  `DifferentiableAt` (not only within the set).
* `PDEResLib.lintegral_image_eq_lintegral_abs_det_fderiv_mul_of_lipschitzOnWith`,
  `PDEResLib.integral_image_eq_integral_abs_det_fderiv_smul_of_lipschitzOnWith`,
  `PDEResLib.addHaar_image_eq_lintegral_abs_det_fderiv_of_lipschitzOnWith`: the area formula.
* `PDEResLib.addHaar_image_le_of_lipschitzOnWith`: **a Lipschitz map expands Haar measure by at
  most `L ^ n`**: `μ (T '' A) ≤ L ^ n μ A` for every `A ⊆ U` (any norm on `E`).
* `PDEResLib.abs_det_fderiv_le_of_lipschitzOnWith` (`|det DT| ≤ L ^ n` on `U`) and
  `PDEResLib.ae_inv_pow_le_abs_det_fderiv_of_leftInvOn` (`(L' ^ n)⁻¹ ≤ |det DT|` a.e. on `U`).
* `PDEResLib.map_restrict_le_of_leftInvOn_of_lipschitzOnWith`:
  `(μ.restrict U).map T ≤ L' ^ n • μ.restrict V`;
  `PDEResLib.restrict_image_le_map_restrict_of_lipschitzOnWith`:
  `μ.restrict (T '' U) ≤ L ^ n • (μ.restrict U).map T`;
  `PDEResLib.addHaar_inter_preimage_eq_zero_of_leftInvOn`: preimages of null sets are null;
  `PDEResLib.map_restrict_absolutelyContinuous_of_leftInvOn`.

## Implementation notes

* The bounds `|det A| ≤ ‖A‖ ^ n` and the domination are basis-free (`abs_det_le_pow_of_norm_le`,
  `Sobolev/Calculus/ChangeOfVariables/Lp.lean`); the constants do not depend on the norm of `E`.
* Lipschitz maps are only assumed Lipschitz **on** `U`; nothing is assumed off `U`.
-/

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Lusin's property (N) and Rademacher's theorem on open sets -/

/-- **Lusin's property (N) for Lipschitz maps**: a map that is Lipschitz on a `μ`-null set maps
it to a `μ`-null set. The proof compares `μ` with the Hausdorff measure `μH[dim E]`, an additive
Haar measure, and uses `μH[d] (T '' s) ≤ L ^ d μH[d] s`. -/
theorem addHaar_image_eq_zero_of_lipschitzOnWith {T : E → E} {s : Set E} {L : ℝ≥0}
    (hT : LipschitzOnWith L T s) (hs : μ s = 0) : μ (T '' s) = 0 := by
  have h1 : μH[finrank ℝ E] s = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure μH[finrank ℝ E] μ hs
  have h2 : μH[finrank ℝ E] (T '' s) = 0 := by
    refine le_antisymm ?_ zero_le
    calc μH[finrank ℝ E] (T '' s) ≤ (L : ℝ≥0∞) ^ (finrank ℝ E : ℝ) * μH[finrank ℝ E] s :=
          hT.hausdorffMeasure_image_le (Nat.cast_nonneg _)
      _ = 0 := by rw [h1, mul_zero]
  exact Measure.absolutelyContinuous_isAddHaarMeasure μ μH[finrank ℝ E] h2

/-- **Rademacher's theorem on an open set**: a map into a finite-dimensional space that is
Lipschitz on an open set `U` is differentiable at almost every point of `U`. -/
theorem _root_.LipschitzOnWith.ae_differentiableAt_of_isOpen {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {T : E → E'} {U : Set E}
    {L : ℝ≥0} (hT : LipschitzOnWith L T U) (hU : IsOpen U) :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ T x := by
  filter_upwards [hT.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxU
  exact (hx hxU).differentiableAt (hU.mem_nhds hxU)

/-- The points of `s ⊆ U` at which a map Lipschitz on the open set `U` is not differentiable form
a `μ`-null set. -/
theorem addHaar_diff_setOf_differentiableAt_eq_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {T : E → E'} {U s : Set E} (hU : IsOpen U)
    {L : ℝ≥0} (hT : LipschitzOnWith L T U) (hsU : s ⊆ U) :
    μ (s \ {x | DifferentiableAt ℝ T x}) = 0 := by
  have h := hT.ae_differentiableAt_of_isOpen (μ := μ) hU
  rw [ae_iff] at h
  refine measure_mono_null (fun x hx => ?_) h
  exact fun hx' => hx.2 (hx' (hsU hx.1))

/-- The differentiability points of a map Lipschitz on an open set `U` have full measure in every
`s ⊆ U`. -/
private theorem inter_differentiableAt_ae_eq {T : E → E} {U s : Set E} (hU : IsOpen U)
    {L : ℝ≥0} (hT : LipschitzOnWith L T U) (hsU : s ⊆ U) :
    (s ∩ {x | DifferentiableAt ℝ T x} : Set E) =ᵐ[μ] s := by
  refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty], ?_⟩
  refine measure_mono_null (fun x hx => ?_)
    (addHaar_diff_setOf_differentiableAt_eq_zero (μ := μ) hU hT hsU)
  exact ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩

/-- Images of the full-measure set of differentiability points: `T '' (s ∩ D) = T '' s` up to a
null set, by Lusin (N). -/
private theorem image_inter_differentiableAt_ae_eq {T : E → E} {U s : Set E} (hU : IsOpen U)
    {L : ℝ≥0} (hT : LipschitzOnWith L T U) (hsU : s ⊆ U) :
    T '' (s ∩ {x | DifferentiableAt ℝ T x}) =ᵐ[μ] T '' s := by
  refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (image_mono inter_subset_left), measure_empty], ?_⟩
  refine measure_mono_null (fun y hy => ?_) (addHaar_image_eq_zero_of_lipschitzOnWith
    (hT.mono (sdiff_subset.trans hsU)) (addHaar_diff_setOf_differentiableAt_eq_zero hU hT hsU))
  obtain ⟨⟨x, hxs, rfl⟩, hy⟩ := hy
  exact ⟨x, ⟨hxs, fun hx => hy ⟨x, ⟨hxs, hx⟩, rfl⟩⟩, rfl⟩

/-! ### The area formula for injective Lipschitz maps -/

section Area

variable {T : E → E} {U s : Set E} {L : ℝ≥0}

/-- **Change of variables for injective Lipschitz maps** (area formula): if `T` is `L`-Lipschitz
on an open set `U`, `s ⊆ U` is measurable and `T` is injective on `s`, then for every `g ≥ 0`,
`∫⁻_{T s} g dμ = ∫⁻_s |det DT(x)| g (T x) dμ(x)`, with `DT = fderiv ℝ T` the derivative, which
exists a.e. (Rademacher). -/
theorem lintegral_image_eq_lintegral_abs_det_fderiv_mul_of_lipschitzOnWith (hU : IsOpen U)
    (hT : LipschitzOnWith L T U) (hs : MeasurableSet s) (hsU : s ⊆ U) (hinj : InjOn T s)
    (g : E → ℝ≥0∞) :
    ∫⁻ y in T '' s, g y ∂μ = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ T x).det| * g (T x) ∂μ := by
  have hD : MeasurableSet (s ∩ {x | DifferentiableAt ℝ T x}) :=
    hs.inter (measurableSet_of_differentiableAt ℝ T)
  rw [← setLIntegral_congr (image_inter_differentiableAt_ae_eq hU hT hsU),
    ← setLIntegral_congr (inter_differentiableAt_ae_eq hU hT hsU),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hD
      (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (hinj.mono inter_subset_left)]

/-- **Change of variables for injective Lipschitz maps**, Bochner integrals: under the hypotheses
of `lintegral_image_eq_lintegral_abs_det_fderiv_mul_of_lipschitzOnWith`, for every `g : E → F`,
`∫_{T s} g dμ = ∫_s |det DT(x)| • g (T x) dμ(x)`. -/
theorem integral_image_eq_integral_abs_det_fderiv_smul_of_lipschitzOnWith {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U) (hT : LipschitzOnWith L T U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hinj : InjOn T s) (g : E → F) :
    ∫ y in T '' s, g y ∂μ = ∫ x in s, |(fderiv ℝ T x).det| • g (T x) ∂μ := by
  have hD : MeasurableSet (s ∩ {x | DifferentiableAt ℝ T x}) :=
    hs.inter (measurableSet_of_differentiableAt ℝ T)
  rw [← setIntegral_congr_set (image_inter_differentiableAt_ae_eq hU hT hsU),
    ← setIntegral_congr_set (inter_differentiableAt_ae_eq hU hT hsU),
    integral_image_eq_integral_abs_det_fderiv_smul μ hD
      (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (hinj.mono inter_subset_left)]

/-- **Measure of the image of an injective Lipschitz map**:
`μ (T '' s) = ∫⁻_s |det DT| dμ` for measurable `s ⊆ U`, `T` Lipschitz on the open `U` and
injective on `s`. -/
theorem addHaar_image_eq_lintegral_abs_det_fderiv_of_lipschitzOnWith (hU : IsOpen U)
    (hT : LipschitzOnWith L T U) (hs : MeasurableSet s) (hsU : s ⊆ U) (hinj : InjOn T s) :
    μ (T '' s) = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ T x).det| ∂μ := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul_of_lipschitzOnWith (μ := μ) hU hT hs
    hsU hinj 1
  simpa using h

omit [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Upper Jacobian bound**: if `T` is `L`-Lipschitz on the open set `U`, then
`|det DT(x)| ≤ L ^ dim E` at every `x ∈ U` (at non-differentiability points `DT(x) = 0`). -/
theorem abs_det_fderiv_le_of_lipschitzOnWith (hU : IsOpen U) (hT : LipschitzOnWith L T U)
    {x : E} (hx : x ∈ U) : |(fderiv ℝ T x).det| ≤ (L : ℝ) ^ finrank ℝ E :=
  abs_det_le_pow_of_norm_le _ (norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hT)

/-- **A Lipschitz map expands Haar measure by at most `L ^ dim E`**: if `T` is `L`-Lipschitz on the
open set `U`, then `μ (T '' A) ≤ L ^ dim E μ A` for every `A ⊆ U`. -/
theorem addHaar_image_le_of_lipschitzOnWith (hU : IsOpen U) (hT : LipschitzOnWith L T U)
    {A : Set E} (hA : A ⊆ U) :
    μ (T '' A) ≤ ENNReal.ofReal ((L : ℝ) ^ finrank ℝ E) * μ A := by
  set A' := toMeasurable μ A ∩ U
  have hA' : MeasurableSet A' := (measurableSet_toMeasurable μ A).inter hU.measurableSet
  have hAA' : A ⊆ A' := subset_inter (subset_toMeasurable μ A) hA
  have hμA' : μ A' = μ A :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable A))
      (measure_mono hAA')
  set D := A' ∩ {x | DifferentiableAt ℝ T x}
  have hD : MeasurableSet D := hA'.inter (measurableSet_of_differentiableAt ℝ T)
  have hsub : T '' A ⊆ T '' D ∪ T '' (A' \ {x | DifferentiableAt ℝ T x}) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hd : DifferentiableAt ℝ T x
    · exact Or.inl ⟨x, ⟨hAA' hx, hd⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hAA' hx, hd⟩, rfl⟩
  have hnull : μ (T '' (A' \ {x | DifferentiableAt ℝ T x})) = 0 :=
    addHaar_image_eq_zero_of_lipschitzOnWith (hT.mono (sdiff_subset.trans inter_subset_right))
      (addHaar_diff_setOf_differentiableAt_eq_zero hU hT inter_subset_right)
  calc μ (T '' A) ≤ μ (T '' D) + μ (T '' (A' \ {x | DifferentiableAt ℝ T x})) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ (T '' D) := by rw [hnull, add_zero]
    _ ≤ ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ T x).det| ∂μ :=
        addHaar_image_le_lintegral_abs_det_fderiv μ hD
          fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ _ in D, ENNReal.ofReal ((L : ℝ) ^ finrank ℝ E) ∂μ :=
        setLIntegral_mono' hD fun x hx => ENNReal.ofReal_le_ofReal
          (abs_det_fderiv_le_of_lipschitzOnWith hU hT (hx.1.2))
    _ ≤ ENNReal.ofReal ((L : ℝ) ^ finrank ℝ E) * μ A := by
        rw [setLIntegral_const, ← hμA']
        gcongr
        exact inter_subset_left

end Area

/-! ### Bi-Lipschitz maps -/

section BiLipschitz

variable {T S : E → E} {U V : Set E} {L L' : ℝ≥0}

/-- **Lower Jacobian bound for bi-Lipschitz maps**: let `T` be Lipschitz on the open set `U` with
`T(U) ⊆ V`, and let `S` be an `L'`-Lipschitz left inverse of `T` on the open set `V`. Then
`(L' ^ dim E)⁻¹ ≤ |det DT(x)|` for a.e. `x ∈ U`. -/
theorem ae_inv_pow_le_abs_det_fderiv_of_leftInvOn (hU : IsOpen U) (hV : IsOpen V)
    (hT : LipschitzOnWith L T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
    (hleft : LeftInvOn S T U) :
    ∀ᵐ x ∂μ, x ∈ U → ((L' : ℝ) ^ finrank ℝ E)⁻¹ ≤ |(fderiv ℝ T x).det| := by
  have h0 := addHaar_image_eq_zero_of_lipschitzOnWith (μ := μ) (hS.mono sdiff_subset)
    (addHaar_diff_setOf_differentiableAt_eq_zero (μ := μ) hV hS subset_rfl)
  have hS' : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ S (T x) := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_setOf_eq, Classical.not_imp] at hx
    exact ⟨T x, ⟨hmaps hx.1, hx.2⟩, hleft hx.1⟩
  filter_upwards [hT.ae_differentiableAt_of_isOpen (μ := μ) hU, hS'] with x hTx hSx hx
  exact inv_pow_le_abs_det_fderiv hU hx (hTx hx) (hSx hx) hleft
    (norm_fderiv_le_of_lipschitzOn ℝ (hV.mem_nhds (hmaps hx)) hS)

/-- **Preimages of null sets under bi-Lipschitz maps are null**: if `T` maps `U` into `V` and has
a left inverse `S` that is Lipschitz on `V`, then `μ N = 0` implies `μ (U ∩ T ⁻¹' N) = 0`. -/
theorem addHaar_inter_preimage_eq_zero_of_leftInvOn (hS : LipschitzOnWith L' S V)
    (hmaps : MapsTo T U V) (hleft : LeftInvOn S T U) {N : Set E} (hN : μ N = 0) :
    μ (U ∩ T ⁻¹' N) = 0 := by
  have h0 := addHaar_image_eq_zero_of_lipschitzOnWith (μ := μ) (hS.mono inter_subset_right)
    (measure_mono_null (inter_subset_left (t := V)) hN)
  refine measure_mono_null (fun x hx => ?_) h0
  exact ⟨T x, ⟨hx.2, hmaps hx.1⟩, hleft hx.1⟩

/-- **Domination for bi-Lipschitz maps**: if `T` is continuous on the open set `U` with
`T(U) ⊆ V` and has a left inverse `S` that is `L'`-Lipschitz on the open set `V`, then `T` pushes
`μ` restricted to `U` forward to at most `L' ^ dim E • μ` restricted to `V`. -/
theorem map_restrict_le_of_leftInvOn_of_lipschitzOnWith (hU : IsOpen U) (hV : IsOpen V)
    (hTc : ContinuousOn T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
    (hleft : LeftInvOn S T U) :
    (μ.restrict U).map T ≤ ENNReal.ofReal ((L' : ℝ) ^ finrank ℝ E) • μ.restrict V := by
  rw [Measure.le_iff]
  intro t ht
  rw [Measure.map_apply_of_aemeasurable (hTc.aemeasurable hU.measurableSet) ht,
    Measure.restrict_apply' hU.measurableSet, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply ht]
  calc μ (T ⁻¹' t ∩ U) ≤ μ (S '' (t ∩ V)) :=
        measure_mono fun x hx => ⟨T x, ⟨hx.1, hmaps hx.2⟩, hleft hx.2⟩
    _ ≤ _ := addHaar_image_le_of_lipschitzOnWith hV hS inter_subset_right

/-- **Reverse domination for Lipschitz maps**: if `T` is `L`-Lipschitz on the open set `U`, then
`μ` restricted to `T(U)` is at most `L ^ dim E` times the pushforward of `μ` restricted to `U`.
With `map_restrict_le_of_leftInvOn_of_lipschitzOnWith`, bi-Lipschitz maps preserve null sets in
both directions. -/
theorem restrict_image_le_map_restrict_of_lipschitzOnWith (hU : IsOpen U)
    (hT : LipschitzOnWith L T U) :
    μ.restrict (T '' U) ≤ ENNReal.ofReal ((L : ℝ) ^ finrank ℝ E) • (μ.restrict U).map T := by
  rw [Measure.le_iff]
  intro t ht
  rw [Measure.restrict_apply ht, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable (hT.continuousOn.aemeasurable hU.measurableSet) ht,
    Measure.restrict_apply' hU.measurableSet]
  calc μ (t ∩ T '' U) ≤ μ (T '' (T ⁻¹' t ∩ U)) := by
        refine measure_mono ?_
        rintro _ ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    _ ≤ _ := addHaar_image_le_of_lipschitzOnWith hU hT inter_subset_right

/-- **Bi-Lipschitz maps do not create null sets**: under the hypotheses of
`map_restrict_le_of_leftInvOn_of_lipschitzOnWith`, `(μ.restrict U).map T ≪ μ.restrict V`. -/
theorem map_restrict_absolutelyContinuous_of_leftInvOn (hU : IsOpen U) (hV : IsOpen V)
    (hTc : ContinuousOn T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
    (hleft : LeftInvOn S T U) : (μ.restrict U).map T ≪ μ.restrict V :=
  absolutelyContinuous_map_of_map_le
    (map_restrict_le_of_leftInvOn_of_lipschitzOnWith hU hV hTc hS hmaps hleft)

end BiLipschitz

end PDEResLib
