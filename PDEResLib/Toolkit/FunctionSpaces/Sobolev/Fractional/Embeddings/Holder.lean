import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.HolderNorm
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm

/-!
# The `p = ∞` Gagliardo seminorm: a.e. Hölder functions and Hölder representatives

For `p = ∞`, the Gagliardo seminorm `PDEResLib.fracDiffENorm μ Ω ⊤ r g` is the a.e. Hölder
seminorm `ess sup_{(x, y) ∈ Ω × Ω} ‖g x - g y‖ / ‖x - y‖ʳ` (`PDEResLib.fracDiffENorm_top`). This
file relates it to Mathlib's Hölder conditions `HolderOnWith`, `HolderWith`, `MemHolder` and
`eHolderNorm` (`Mathlib/Topology/MetricSpace/Holder.lean`, `HolderNorm.lean`); there is no second
Hölder space. The chain is: a finite seminorm is an a.e. Hölder bound on `Ω × Ω`; the bound then
holds everywhere on a full-measure subset of `Ω`; and the function there extends to a Hölder
function on the support of `μ|_Ω` (values in a complete space), or on all of `E` (real values,
`r ≤ 1`).

## Main results

* `PDEResLib.fracDiffENorm_top_le_iff`: `[g]_{W^{s,∞}(Ω)} ≤ C` iff
  `‖g x - g y‖ ≤ C ‖x - y‖ˢ` for a.e. `(x, y) ∈ Ω × Ω`; the real form
  `PDEResLib.ae_norm_sub_le_of_fracDiffENorm_top_le`. Conversely
  `PDEResLib.fracDiffENorm_top_le_of_holderOnWith`, `PDEResLib.fracDiffENorm_top_le_of_holderWith`
  and `PDEResLib.fracDiffENorm_top_le_eHolderNorm`.
* Metric steps (any measure on a hereditarily Lindelöf pseudometric space):
  `PDEResLib.exists_holderOnWith_of_ae_prod` (an a.e. Hölder bound on `X × X` holds everywhere on
  a set of full measure), `PDEResLib.exists_holderOnWith_closure_eqOn` (a Hölder function on `S`
  with values in a complete space extends to `closure S`) and the **Hölder extension**
  `PDEResLib.exists_holderWith_eqOn_of_holderOnWith` (real values, `0 < r ≤ 1`).
* **Hölder representatives** of `g` with `[g]_{W^{r,∞}(Ω)} ≤ C`, `0 < r`:
  * `PDEResLib.exists_subset_holderOnWith_of_fracDiffENorm_top_le`: `g` is `HolderOnWith C r` on
    a full-measure subset of `Ω`;
  * `PDEResLib.exists_holderOnWith_support_ae_eq` (complete values, any `Ω`): a representative
    which is `HolderOnWith C r` on the support of `μ|_Ω`;
  * `PDEResLib.exists_holderOnWith_closure_ae_eq` (`Ω` open, `μ` positive on open sets): on
    `closure Ω`, and the characterizations `PDEResLib.fracDiffENorm_top_le_iff_exists_holderOnWith`,
    `PDEResLib.fracDiffENorm_top_lt_top_iff`;
  * on the whole space, `PDEResLib.exists_ae_eq_eHolderNorm_eq_fracDiffENorm`
    (`[g]_{W^{r,∞}(E)}` is the smallest `eHolderNorm` of a representative) and
    `PDEResLib.fracDiffENorm_univ_top_lt_top_iff` (`MemHolder` representative);
  * real values, `r ≤ 1`, any `Ω`: a representative which is `HolderWith C r` on all of `E`
    (`PDEResLib.exists_holderWith_ae_eq_of_fracDiffENorm_top_le`), in particular a continuous one
    (`PDEResLib.exists_continuous_ae_eq_of_fracDiffENorm_top_lt_top`).

## Implementation notes

Hölder exponents are `r : ℝ≥0` as in Mathlib, and the seminorm is evaluated at the real order
`(r : ℝ)`. No measurability of `g` is needed anywhere. Only the a.e. bound on `Ω × Ω` is used, so
`Ω` is arbitrary except where the conclusion mentions `Ω` itself.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### The seminorm as an a.e. Hölder bound -/

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} {Ω : Set E} {s : ℝ} {g : E → G}

omit [MeasurableSpace E] in
/-- `‖z.1 - z.2‖^{-s} ‖g z.1 - g z.2‖ ≤ C` iff `‖g z.1 - g z.2‖ ≤ C ‖z.1 - z.2‖ˢ`. -/
private theorem enorm_fracDiffQuot_top_le_iff {C : ℝ≥0∞} (z : E × E) :
    ‖fracDiffQuot ⊤ s g z‖ₑ ≤ C ↔ ‖g z.1 - g z.2‖ₑ ≤ C * ‖z.1 - z.2‖ₑ ^ s := by
  rw [enorm_fracDiffQuot]
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero]
  rcases eq_or_ne z.1 z.2 with h | h
  · simp [h]
  have h0 : ‖z.1 - z.2‖ₑ ^ s ≠ 0 :=
    (ENNReal.rpow_pos (eNorm_pos.2 (sub_ne_zero.2 h)) eNorm_ne_top).ne'
  have ht : ‖z.1 - z.2‖ₑ ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (eNorm_ne_zero.2 (sub_ne_zero.2 h)) eNorm_ne_top
  exact ENNReal.div_le_iff h0 ht

/-- `[g]_{W^{s,∞}(Ω)} ≤ C` iff `‖g x - g y‖ ≤ C ‖x - y‖ˢ` for a.e. `(x, y) ∈ Ω × Ω`, for every
set `Ω`, every order `s` and every `g` whose difference quotient is a.e. strongly measurable. -/
theorem fracDiffENorm_top_le_iff {C : ℝ≥0∞}
    (hg : AEStronglyMeasurable (fracDiffQuot ⊤ s g) ((μ.restrict Ω).prod (μ.restrict Ω))) :
    fracDiffENorm μ Ω ⊤ s g ≤ C ↔
      ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), ‖g z.1 - g z.2‖ₑ ≤ C * ‖z.1 - z.2‖ₑ ^ s := by
  rw [fracDiffENorm, eLpNorm_exponent_top hg, eLpNormEssSup]
  refine ⟨fun h ↦ ?_, fun h ↦ essSup_le_of_ae_le _
    (h.mono fun z hz ↦ (enorm_fracDiffQuot_top_le_iff z).2 hz)⟩
  filter_upwards [ENNReal.ae_le_essSup fun z ↦ ‖fracDiffQuot ⊤ s g z‖ₑ] with z hz
  exact (enorm_fracDiffQuot_top_le_iff z).1 (hz.trans h)

/-- A Hölder bound `‖g x - g y‖ ≤ C ‖x - y‖ˢ` for `x, y ∈ Ω` off a null set gives
`[g]_{W^{s,∞}(Ω)} ≤ C`. The set `Ω` need not be measurable. -/
theorem fracDiffENorm_top_le_of_forall_mem_diff [OpensMeasurableSpace E]
    [SecondCountableTopology E] [SFinite μ] {C : ℝ≥0∞} (hg : AEStronglyMeasurable g (μ.restrict Ω))
    {N : Set E} (hN : μ N = 0)
    (h : ∀ x ∈ Ω \ N, ∀ y ∈ Ω \ N, ‖g x - g y‖ₑ ≤ C * ‖x - y‖ₑ ^ s) :
    fracDiffENorm μ Ω ⊤ s g ≤ C := by
  have hN' := measure_eq_zero_iff_ae_notMem.1 hN
  have hm : NullMeasurableSet {z : E × E | ‖g z.1 - g z.2‖ₑ ≤ C * ‖z.1 - z.2‖ₑ ^ s}
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    nullMeasurableSet_le (hg.comp_fst.sub hg.comp_snd).eNorm
      (((continuous_fst.sub continuous_snd).eNorm.measurable.pow_const s).const_mul C).aemeasurable
  rw [fracDiffENorm_top_le_iff (hg.fracDiffQuot _ _)]
  rw [Measure.prod_restrict] at hm ⊢
  refine (ae_restrict_iff₀ hm).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN',
    Measure.quasiMeasurePreserving_snd.ae hN'] with z h₁ h₂ hz
  exact h z.1 ⟨hz.1, h₁⟩ z.2 ⟨hz.2, h₂⟩

/-- `[g]_{W^{s,∞}(Ω)} ≤ C` gives `‖g x - g y‖ ≤ C ‖x - y‖ˢ` for a.e. `(x, y) ∈ Ω × Ω`, for every
`g`, every set `Ω` and every order `s`. -/
theorem ae_enorm_sub_le_of_fracDiffENorm_top_le {C : ℝ≥0∞} (h : fracDiffENorm μ Ω ⊤ s g ≤ C) :
    ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), ‖g z.1 - g z.2‖ₑ ≤ C * ‖z.1 - z.2‖ₑ ^ s := by
  by_cases hg : AEStronglyMeasurable (fracDiffQuot ⊤ s g) ((μ.restrict Ω).prod (μ.restrict Ω))
  · exact (fracDiffENorm_top_le_iff hg).1 h
  · rw [fracDiffENorm, eLpNorm_of_not_aestronglyMeasurable hg, top_le_iff] at h
    exact Eventually.of_forall fun z ↦ (enorm_fracDiffQuot_top_le_iff z).1 (by rw [h]; exact le_top)

/-- A finite bound `[g]_{W^{s,∞}(Ω)} ≤ C` is the a.e. pointwise Hölder bound
`‖g x - g y‖ ≤ C ‖x - y‖ˢ` on `Ω × Ω`. -/
theorem ae_norm_sub_le_of_fracDiffENorm_top_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : fracDiffENorm μ Ω ⊤ s g ≤ C) :
    ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), ‖g z.1 - g z.2‖ ≤ C.toReal * ‖z.1 - z.2‖ ^ s := by
  filter_upwards [ae_enorm_sub_le_of_fracDiffENorm_top_le h] with z hz
  rcases eq_or_ne z.1 z.2 with h' | h'
  · rw [h', sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  have hr : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h')
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
  exact hz

/-- A Hölder function on all of `E`, `0 < r`, has `[g]_{W^{r,∞}(Ω)} ≤ C` on every set. -/
theorem fracDiffENorm_top_le_of_holderWith [OpensMeasurableSpace E] [SecondCountableTopology E]
    {C r : ℝ≥0} (h : HolderWith C r g) (hr : 0 < r) :
    fracDiffENorm μ Ω ⊤ r g ≤ C :=
  (fracDiffENorm_top_le_iff ((h.continuous hr).aestronglyMeasurable.fracDiffQuot _ _)).2
      (Eventually.of_forall fun z ↦ by
    simpa only [eDist_eq_eNorm_sub] using h.edist_le z.1 z.2)

/-- `[g]_{W^{r,∞}(Ω)} ≤ eHolderNorm r g` for `0 < r`. -/
theorem fracDiffENorm_top_le_eHolderNorm [OpensMeasurableSpace E] [SecondCountableTopology E]
    {r : ℝ≥0} (hr : 0 < r) (g : E → G) :
    fracDiffENorm μ Ω ⊤ r g ≤ eHolderNorm r g :=
  le_iInf₂ fun _ hC ↦ fracDiffENorm_top_le_of_holderWith hC hr

/-- A function which is `HolderOnWith C r` on a null-measurable set `Ω` has
`[g]_{W^{r,∞}(Ω)} ≤ C`. -/
theorem fracDiffENorm_top_le_of_holderOnWith [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hΩ : NullMeasurableSet Ω μ)
    {C r : ℝ≥0} (h : HolderOnWith C r g Ω) (hr : 0 < r) :
    fracDiffENorm μ Ω ⊤ r g ≤ C := by
  have hm : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem₀ hΩ
  refine (fracDiffENorm_top_le_iff
    (((h.continuousOn hr).aestronglyMeasurable_of_ae_mem hm).fracDiffQuot _ _)).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
    Measure.quasiMeasurePreserving_snd.ae hm] with z h₁ h₂
  simpa only [eDist_eq_eNorm_sub] using h.edist_le h₁ h₂

end Seminorm

/-! ### Metric steps: from an a.e. bound to a Hölder function -/

section Metric

variable {X : Type*} [PseudoMetricSpace X] {Y : Type*} [PseudoMetricSpace Y] {C r : ℝ≥0}

/-- The Hölder bound in `edist` form is the bound in `dist` form. -/
private theorem edist_le_mul_edist_rpow_iff {x y : X} {x' y' : Y} :
    edist x' y' ≤ C * edist x y ^ (r : ℝ) ↔ dist x' y' ≤ C * dist x y ^ (r : ℝ) := by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- `HolderOnWith` in terms of `dist`. -/
private theorem holderOnWith_iff_dist_le {f : X → Y} {S : Set X} :
    HolderOnWith C r f S ↔ ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ) :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ edist_le_mul_edist_rpow_iff

variable [MeasurableSpace X] [HereditarilyLindelofSpace X]

/-- **An a.e. Hölder bound holds everywhere on a set of full measure.** If
`edist (f x) (f y) ≤ C edist(x, y)ʳ` for `ν ⊗ ν`-a.e. `(x, y)`, `0 < r`, then `f` is
`HolderOnWith C r` on a set `S` of full `ν`-measure contained in the support of `ν`. (Fubini gives,
for a.e. `x`, the bound against a.e. `y`; two such points `x, y` are compared with a common `w`
arbitrarily close to `x`, which exists since `x` is in the support of `ν`.) -/
theorem exists_holderOnWith_of_ae_prod {ν : Measure X} [SFinite ν] {f : X → Y} (hr : 0 < r)
    (h : ∀ᵐ z ∂ν.prod ν, edist (f z.1) (f z.2) ≤ C * edist z.1 z.2 ^ (r : ℝ)) :
    ∃ S ⊆ ν.support, (∀ᵐ x ∂ν, x ∈ S) ∧ HolderOnWith C r f S := by
  have h' := Measure.ae_ae_of_ae_prod h
  refine ⟨{x | x ∈ ν.support ∧ ∀ᵐ y ∂ν, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)},
    fun x hx ↦ hx.1, ?_, ?_⟩
  · filter_upwards [Measure.support_mem_ae (μ := ν), h'] with x hx₁ hx₂
    exact ⟨hx₁, hx₂.mono fun y hy ↦ edist_le_mul_edist_rpow_iff.1 hy⟩
  rw [holderOnWith_iff_dist_le]
  rintro x ⟨hxs, hx⟩ y ⟨-, hy⟩
  have hr' : (0 : ℝ) < r := hr
  have key : ∀ ε : ℝ, 0 < ε → dist (f x) (f y) ≤ C * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ)) := by
    intro ε hε
    have hpos : 0 < ν (Metric.ball x ε) :=
      (Measure.mem_support_iff_forall x).1 hxs _ (Metric.ball_mem_nhds x hε)
    obtain ⟨w, hwB, hw⟩ : ∃ w ∈ Metric.ball x ε, dist (f x) (f w) ≤ C * dist x w ^ (r : ℝ) ∧
        dist (f y) (f w) ≤ C * dist y w ^ (r : ℝ) := by
      by_contra hcon
      push Not at hcon
      refine hpos.ne' (measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 (hx.and hy)))
      exact fun hP ↦ (hcon w hw hP.1).not_ge hP.2
    have hxw : dist x w < ε := by rw [dist_comm]; exact hwB
    have hyw : dist y w ≤ dist x y + ε := by
      calc dist y w ≤ dist y x + dist x w := dist_triangle _ _ _
        _ ≤ dist x y + ε := by rw [dist_comm y x]; exact add_le_add le_rfl hxw.le
    calc dist (f x) (f y) ≤ dist (f x) (f w) + dist (f y) (f w) := dist_triangle_right _ _ _
      _ ≤ C * dist x w ^ (r : ℝ) + C * dist y w ^ (r : ℝ) := add_le_add hw.1 hw.2
      _ ≤ C * ε ^ (r : ℝ) + C * (dist x y + ε) ^ (r : ℝ) := by
          gcongr
      _ = C * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ)) := by ring
  have hlim : Tendsto (fun ε : ℝ ↦ (C : ℝ) * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ)))
      (𝓝[>] 0) (𝓝 (C * dist x y ^ (r : ℝ))) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (C : ℝ) * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ))) (𝓝 0)
        (𝓝 (C * ((0 : ℝ) ^ (r : ℝ) + (dist x y + 0) ^ (r : ℝ)))) := by
      refine Tendsto.const_mul _ (Tendsto.add ?_ ?_)
      · exact (Real.continuousAt_rpow_const 0 _ (Or.inr r.val_nonneg)).tendsto
      · exact (Real.continuousAt_rpow_const _ _ (Or.inr r.val_nonneg)).tendsto.comp
          (tendsto_const_nhds.add tendsto_id)
    rw [Real.zero_rpow hr'.ne', zero_add, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ key ε hε)

omit [MeasurableSpace X] [HereditarilyLindelofSpace X] in
/-- **Extension to the closure**: a function which is `HolderOnWith C r` on `S`, `0 < r`, with
values in a complete space, agrees on `S` with a function which is `HolderOnWith C r` on
`closure S`. -/
theorem exists_holderOnWith_closure_eqOn [CompleteSpace Y] {f : X → Y} {S : Set X} (hr : 0 < r)
    (hf : HolderOnWith C r f S) :
    ∃ f' : X → Y, EqOn f' f S ∧ HolderOnWith C r f' (closure S) := by
  classical
  have hT : ∀ x ∈ closure S, ∃ y, Tendsto f (𝓝[S] x) (𝓝 y) := by
    intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hc : Cauchy (map f (𝓝[S] x)) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 (hf.uniformContinuousOn hr) ε hε
      refine ⟨f '' (S ∩ Metric.ball x (δ / 2)),
        image_mem_map (inter_mem_nhdsWithin S (Metric.ball_mem_nhds x (half_pos hδ))), ?_⟩
      rintro _ ⟨a, ⟨haS, ha⟩, rfl⟩ _ ⟨b, ⟨hbS, hb⟩, rfl⟩
      refine hδf a haS b hbS ?_
      calc dist a b ≤ dist a x + dist b x := dist_triangle_right _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add ha hb
        _ = δ := add_halves δ
    exact CompleteSpace.complete hc
  set f' : X → Y := fun x ↦
    if x ∈ S then f x else if h : ∃ y, Tendsto f (𝓝[S] x) (𝓝 y) then h.choose else f x
  have hf'S : EqOn f' f S := fun x hx ↦ ite_eq_left hx
  have hlim : ∀ x ∈ closure S, Tendsto f (𝓝[S] x) (𝓝 (f' x)) := by
    intro x hx
    by_cases hxS : x ∈ S
    · rw [hf'S hxS]
      exact hf.continuousOn hr x hxS
    · simp only [f', ite_eq_right hxS, dite_eq_left (hT x hx)]
      exact (hT x hx).choose_spec
  refine ⟨f', hf'S, holderOnWith_iff_dist_le.2 fun x hx y hy ↦ ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  have := mem_closure_iff_nhdsWithin_neBot.1 hy
  have h₁ : Tendsto (fun q : X × X ↦ dist (f q.1) (f q.2)) (𝓝[S] x ×ˢ 𝓝[S] y)
      (𝓝 (dist (f' x) (f' y))) :=
    ((hlim x hx).comp tendsto_fst).dist ((hlim y hy).comp tendsto_snd)
  have h₂ : Tendsto (fun q : X × X ↦ (C : ℝ) * dist q.1 q.2 ^ (r : ℝ)) (𝓝[S] x ×ˢ 𝓝[S] y)
      (𝓝 (C * dist x y ^ (r : ℝ))) := by
    refine Tendsto.const_mul _ (Tendsto.rpow_const ?_ (Or.inr r.val_nonneg))
    exact (tendsto_fst.mono_right nhdsWithin_le_nhds).dist
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
  exact le_of_tendsto_of_tendsto h₁ h₂ (Filter.mem_of_superset
    (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)
    fun q hq ↦ (holderOnWith_iff_dist_le.1 hf) q.1 hq.1 q.2 hq.2)

omit [MeasurableSpace X] [HereditarilyLindelofSpace X] in
/-- **Hölder extension** (real values, `0 < r ≤ 1`): a function which is `HolderOnWith C r` on a
set `S` agrees on `S` with a function which is `HolderWith C r` on all of `X`, namely
`x ↦ inf_{y ∈ S} (f y + C dist(x, y)ʳ)` (`r = 1` is `LipschitzOnWith.extend_real`). -/
theorem exists_holderWith_eqOn_of_holderOnWith {f : X → ℝ} {S : Set X} (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) (hf : HolderOnWith C r f S) : ∃ F : X → ℝ, HolderWith C r F ∧ EqOn F f S := by
  rw [holderOnWith_iff_dist_le] at hf
  rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
  · exact ⟨fun _ ↦ 0, HolderWith.const, by simp [hS]⟩
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hr' : (0 : ℝ) < r := hr₀
  have hsub : ∀ x y z : X, dist x z ^ (r : ℝ) ≤ dist x y ^ (r : ℝ) + dist y z ^ (r : ℝ) :=
    fun x y z ↦ (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) r.val_nonneg).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg r.val_nonneg (by exact_mod_cast hr₁))
  have hbdd : ∀ x : X, BddBelow (range fun y : S ↦ f y + C * dist x y ^ (r : ℝ)) := by
    intro x
    refine ⟨f s₀ - C * dist x s₀ ^ (r : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    have h₂ : f s₀ - f y ≤ C * dist s₀ y ^ (r : ℝ) := (le_abs_self _).trans (hf s₀ hs₀ y y.property)
    have h₄ := mul_le_mul_of_nonneg_left (hsub s₀ x y) C.coe_nonneg
    rw [dist_comm s₀ x, mul_add] at h₄
    linarith
  refine ⟨fun x ↦ ⨅ y : S, (f y + C * dist x y ^ (r : ℝ)), ?_, ?_⟩
  · have hle : ∀ a b : X, (⨅ y : S, (f y + C * dist a y ^ (r : ℝ))) ≤
        (⨅ y : S, (f y + C * dist b y ^ (r : ℝ))) + C * dist a b ^ (r : ℝ) := by
      intro a b
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun y ↦ ?_
      rw [sub_le_iff_le_add]
      refine (ciInf_le (hbdd a) y).trans ?_
      have := mul_le_mul_of_nonneg_left (hsub a b y) C.coe_nonneg
      linarith
    rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
    intro x _ x' _
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · linarith [hle x x']
    · have := hle x' x
      rw [dist_comm x' x] at this
      linarith
  · intro x hx
    apply le_antisymm
    · refine (ciInf_le (hbdd x) ⟨x, hx⟩).trans ?_
      change f x + C * dist x x ^ (r : ℝ) ≤ f x
      rw [dist_self, Real.zero_rpow hr'.ne', mul_zero, add_zero]
    · refine le_ciInf fun y ↦ ?_
      have := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le (hf x hx y y.property))
      linarith

end Metric

/-! ### Hölder representatives -/

section Representatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [SFinite μ] {Ω : Set E} {C r : ℝ≥0} {g : E → G}

omit [SecondCountableTopology E] [SFinite μ] in
/-- The a.e. bound of `[g]_{W^{r,∞}(Ω)} ≤ C` in `edist` form. -/
private theorem ae_edist_le_of_fracDiffENorm_top_le (h : fracDiffENorm μ Ω ⊤ r g ≤ C) :
    ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω),
      edist (g z.1) (g z.2) ≤ C * edist z.1 z.2 ^ (r : ℝ) := by
  simpa only [eDist_eq_eNorm_sub] using ae_enorm_sub_le_of_fracDiffENorm_top_le h

/-- **A finite `p = ∞` seminorm gives a Hölder bound on a full-measure subset**: if
`[g]_{W^{r,∞}(Ω)} ≤ C`, `0 < r`, and `Ω` is null-measurable, then `g` is `HolderOnWith C r` on a
subset of `Ω` of full measure. -/
theorem exists_subset_holderOnWith_of_fracDiffENorm_top_le (hΩ : NullMeasurableSet Ω μ)
    (hr : 0 < r) (h : fracDiffENorm μ Ω ⊤ r g ≤ C) :
    ∃ S ⊆ Ω, (∀ᵐ x ∂μ.restrict Ω, x ∈ S) ∧ HolderOnWith C r g S := by
  obtain ⟨S, -, hS, hg⟩ := exists_holderOnWith_of_ae_prod hr (ae_edist_le_of_fracDiffENorm_top_le h)
  refine ⟨S ∩ Ω, inter_subset_right, ?_, hg.mono inter_subset_left⟩
  filter_upwards [hS, ae_restrict_mem₀ hΩ] with x h₁ h₂ using ⟨h₁, h₂⟩

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
/-- The support of a measure is contained in the closure of every set of full measure. -/
private theorem support_subset_closure {ν : Measure E} {S : Set E} (hS : ∀ᵐ x ∂ν, x ∈ S) :
    ν.support ⊆ closure S := by
  intro x hx
  rw [mem_closure_iff_nhds]
  intro t ht
  by_contra hts
  rw [not_nonempty_iff_eq_empty] at hts
  have hpos := (Measure.mem_support_iff_forall x).1 hx t ht
  refine hpos.ne' (measure_mono_null (fun y hy ↦ show y ∉ S from fun hyS ↦ ?_) (ae_iff.1 hS))
  exact (eq_empty_iff_forall_notMem.1 hts) y ⟨hy, hyS⟩

/-- **Hölder representative on the support** (values in a complete space, any set `Ω`): if
`[g]_{W^{r,∞}(Ω)} ≤ C` and `0 < r`, then `g` agrees a.e. on `Ω` with a function which is
`HolderOnWith C r` on the support of `μ|_Ω` (a closed set of full measure). -/
theorem exists_holderOnWith_support_ae_eq [CompleteSpace G] (hr : 0 < r)
    (h : fracDiffENorm μ Ω ⊤ r g ≤ C) :
    ∃ g' : E → G, g' =ᵐ[μ.restrict Ω] g ∧ HolderOnWith C r g' (μ.restrict Ω).support := by
  obtain ⟨S, -, hS, hg⟩ := exists_holderOnWith_of_ae_prod hr (ae_edist_le_of_fracDiffENorm_top_le h)
  obtain ⟨g', hg'S, hg'⟩ := exists_holderOnWith_closure_eqOn hr hg
  exact ⟨g', hS.mono fun x hx ↦ hg'S hx, hg'.mono (support_subset_closure hS)⟩

omit [NormedSpace ℝ E] [SecondCountableTopology E] [SFinite μ] in
/-- For an open set `Ω` and a measure positive on nonempty open sets, the support of `μ|_Ω`
contains `closure Ω`. -/
private theorem closure_subset_support_restrict [OpensMeasurableSpace E] [μ.IsOpenPosMeasure]
    (hΩ : IsOpen Ω) : closure Ω ⊆ (μ.restrict Ω).support := by
  refine closure_minimal (fun x hx ↦ ?_) Measure.isClosed_support
  refine Measure.interior_inter_support ⟨hΩ.interior_eq.symm ▸ hx, ?_⟩
  rw [Measure.support_eq_univ]
  exact mem_univ x

variable [OpensMeasurableSpace E] [μ.IsOpenPosMeasure]

/-- **Hölder representative on `closure Ω`** (values in a complete space, `Ω` open, `μ` positive
on nonempty open sets): if `[g]_{W^{r,∞}(Ω)} ≤ C` and `0 < r`, then `g` agrees a.e. on `Ω` with a
function which is `HolderOnWith C r` on `closure Ω`, in particular continuous on `closure Ω`. -/
theorem exists_holderOnWith_closure_ae_eq [CompleteSpace G] (hΩ : IsOpen Ω) (hr : 0 < r)
    (h : fracDiffENorm μ Ω ⊤ r g ≤ C) :
    ∃ g' : E → G, g' =ᵐ[μ.restrict Ω] g ∧ HolderOnWith C r g' (closure Ω) := by
  obtain ⟨g', hg', hH⟩ := exists_holderOnWith_support_ae_eq hr h
  exact ⟨g', hg', hH.mono (closure_subset_support_restrict hΩ)⟩

/-- **The `p = ∞` seminorm is the Hölder constant of the best representative** (`Ω` open, `μ`
positive on nonempty open sets, complete values, `0 < r`): `[g]_{W^{r,∞}(Ω)} ≤ C` iff `g` agrees
a.e. on `Ω` with a function which is `HolderOnWith C r` on `Ω`. -/
theorem fracDiffENorm_top_le_iff_exists_holderOnWith [CompleteSpace G] (hΩ : IsOpen Ω)
    (hr : 0 < r) :
    fracDiffENorm μ Ω ⊤ r g ≤ C ↔ ∃ g' : E → G, g' =ᵐ[μ.restrict Ω] g ∧ HolderOnWith C r g' Ω := by
  refine ⟨fun h ↦ ?_, fun ⟨g', hg', hH⟩ ↦ ?_⟩
  · obtain ⟨g', hg', hH⟩ := exists_holderOnWith_closure_ae_eq hΩ hr h
    exact ⟨g', hg', hH.mono subset_closure⟩
  · rw [← fracDiffENorm_congr_ae hg']
    exact fracDiffENorm_top_le_of_holderOnWith hΩ.measurableSet.nullMeasurableSet hH hr

/-- **Finiteness of the `p = ∞` seminorm** (`Ω` open, `μ` positive on nonempty open sets,
complete values, `0 < r`): `[g]_{W^{r,∞}(Ω)} < ∞` iff `g` agrees a.e. on `Ω` with a function
which is Hölder of exponent `r` on `Ω`. -/
theorem fracDiffENorm_top_lt_top_iff [CompleteSpace G] (hΩ : IsOpen Ω) (hr : 0 < r) :
    fracDiffENorm μ Ω ⊤ r g < ⊤ ↔
      ∃ (C : ℝ≥0) (g' : E → G), g' =ᵐ[μ.restrict Ω] g ∧ HolderOnWith C r g' Ω := by
  refine ⟨fun h ↦ ?_, fun ⟨C, g', hg', hH⟩ ↦ ?_⟩
  · obtain ⟨g', hg', hH⟩ := (fracDiffENorm_top_le_iff_exists_holderOnWith hΩ hr).1
      (ENNReal.coe_toNNReal h.ne).ge
    exact ⟨_, g', hg', hH⟩
  · exact (((fracDiffENorm_top_le_iff_exists_holderOnWith hΩ hr).2 ⟨g', hg', hH⟩).trans_lt
      ENNReal.coe_lt_top)

/-- **Whole space**: `[g]_{W^{r,∞}(E)}` is the smallest Hölder constant `eHolderNorm r g'` of a
representative `g'` of `g`, and it is attained (`μ` positive on nonempty open sets, complete
values, `0 < r`). -/
theorem exists_ae_eq_eHolderNorm_eq_fracDiffENorm [CompleteSpace G] (hr : 0 < r) (g : E → G) :
    ∃ g' : E → G, g' =ᵐ[μ] g ∧ eHolderNorm r g' = fracDiffENorm μ univ ⊤ r g := by
  by_cases h : fracDiffENorm μ univ ⊤ r g = ⊤
  · refine ⟨g, ae_eq_refl g, le_antisymm ?_ (fracDiffENorm_top_le_eHolderNorm hr g)⟩
    rw [h]
    exact le_top
  obtain ⟨g', hg', hH⟩ := exists_holderOnWith_closure_ae_eq isOpen_univ hr
    (ENNReal.coe_toNNReal h).ge
  rw [closure_univ, holderOnWith_univ] at hH
  refine ⟨g', by rwa [Measure.restrict_univ] at hg',
    le_antisymm (hH.eHolderNorm_le.trans_eq (ENNReal.coe_toNNReal h)) ?_⟩
  rw [← fracDiffENorm_congr_ae hg']
  exact fracDiffENorm_top_le_eHolderNorm hr g'

/-- **Whole space**: `[g]_{W^{r,∞}(E)} < ∞` iff `g` has a representative in Mathlib's `MemHolder r`
(`μ` positive on nonempty open sets, complete values, `0 < r`). -/
theorem fracDiffENorm_univ_top_lt_top_iff [CompleteSpace G] (hr : 0 < r) :
    fracDiffENorm μ univ ⊤ r g < ⊤ ↔ ∃ g' : E → G, g' =ᵐ[μ] g ∧ MemHolder r g' := by
  refine ⟨fun h ↦ ?_, fun ⟨g', hg', hH⟩ ↦ ?_⟩
  · obtain ⟨g', hg', he⟩ := exists_ae_eq_eHolderNorm_eq_fracDiffENorm (μ := μ) hr g
    exact ⟨g', hg', eHolderNorm_lt_top.1 (he ▸ h)⟩
  · have hg'' : g' =ᵐ[μ.restrict univ] g := by rwa [Measure.restrict_univ]
    rw [← fracDiffENorm_congr_ae hg'']
    exact (fracDiffENorm_top_le_eHolderNorm hr g').trans_lt hH.eHolderNorm_lt_top

end Representatives

/-! ### Real-valued functions: global Hölder and continuous representatives -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ] {Ω : Set E} {g : E → ℝ}

/-- **Global Hölder representative** (real values, `0 < r ≤ 1`, any set `Ω`): if
`[g]_{W^{r,∞}(Ω)} ≤ C`, then `g` agrees a.e. on `Ω` with a function which is `HolderWith C r` on
all of `E`. -/
theorem exists_holderWith_ae_eq_of_fracDiffENorm_top_le {C r : ℝ≥0} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (h : fracDiffENorm μ Ω ⊤ r g ≤ C) :
    ∃ G : E → ℝ, HolderWith C r G ∧ G =ᵐ[μ.restrict Ω] g := by
  obtain ⟨S, -, hS, hg⟩ := exists_holderOnWith_of_ae_prod hr₀
    (ae_edist_le_of_fracDiffENorm_top_le h)
  obtain ⟨G, hG, hGg⟩ := exists_holderWith_eqOn_of_holderOnWith hr₀ hr₁ hg
  exact ⟨G, hG, hS.mono fun x hx ↦ hGg hx⟩

/-- **A finite Hölder seminorm gives a continuous representative** (real values, `0 < s ≤ 1`, any
set `Ω`): if `[g]_{W^{s,∞}(Ω)} < ∞`, then `g` agrees a.e. on `Ω` with a continuous function on
`E`. -/
theorem exists_continuous_ae_eq_of_fracDiffENorm_top_lt_top {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (h : fracDiffENorm μ Ω ⊤ s g < ⊤) : ∃ G : E → ℝ, Continuous G ∧ G =ᵐ[μ.restrict Ω] g := by
  lift s to ℝ≥0 using hs₀.le
  obtain ⟨G, hG, hGg⟩ := exists_holderWith_ae_eq_of_fracDiffENorm_top_le
    (C := (fracDiffENorm μ Ω ⊤ s g).toNNReal) (by exact_mod_cast hs₀) (by exact_mod_cast hs₁)
    (ENNReal.coe_toNNReal h.ne).ge
  exact ⟨G, hG.continuous (by exact_mod_cast hs₀), hGg⟩

end Real

end PDEResLib
