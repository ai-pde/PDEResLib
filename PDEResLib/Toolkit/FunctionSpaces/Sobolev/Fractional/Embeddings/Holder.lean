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

/-- `[g]_{W^{s,∞}(Ω)} ≤ C` iff `‖g x - g y‖ ≤ C ‖x - y‖ˢ` for a.e. `(x, y) ∈ Ω × Ω`, for every
`g`, every set `Ω` and every order `s`. -/
theorem fracDiffENorm_top_le_iff {C : ℝ≥0∞} :
    fracDiffENorm μ Ω ⊤ s g ≤ C ↔
      ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), ‖g z.1 - g z.2‖ₑ ≤ C * ‖z.1 - z.2‖ₑ ^ s := by
  have hpt : ∀ z : E × E, ‖fracDiffQuot ⊤ s g z‖ₑ ≤ C ↔
      ‖g z.1 - g z.2‖ₑ ≤ C * ‖z.1 - z.2‖ₑ ^ s := fun z => by
    rw [enorm_fracDiffQuot]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero]
    rcases eq_or_ne z.1 z.2 with h | h
    · simp [h]
    have h0 : ‖z.1 - z.2‖ₑ ^ s ≠ 0 :=
      (ENNReal.rpow_pos (enorm_pos.2 (sub_ne_zero.2 h)) enorm_ne_top).ne'
    have ht : ‖z.1 - z.2‖ₑ ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero (enorm_ne_zero.2 (sub_ne_zero.2 h)) enorm_ne_top
    exact ENNReal.div_le_iff h0 ht
  rw [fracDiffENorm, eLpNormWithoutMeasurability_top, eLpNormEssSup]
  refine ⟨fun h => ?_, fun h => essSup_le_of_ae_le _ (h.mono fun z hz => (hpt z).2 hz)⟩
  filter_upwards [ENNReal.ae_le_essSup fun z => ‖fracDiffQuot ⊤ s g z‖ₑ] with z hz
  exact (hpt z).1 (hz.trans h)

/-- A finite bound `[g]_{W^{s,∞}(Ω)} ≤ C` is the a.e. pointwise Hölder bound
`‖g x - g y‖ ≤ C ‖x - y‖ˢ` on `Ω × Ω`. -/
theorem ae_norm_sub_le_of_fracDiffENorm_top_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : fracDiffENorm μ Ω ⊤ s g ≤ C) :
    ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), ‖g z.1 - g z.2‖ ≤ C.toReal * ‖z.1 - z.2‖ ^ s := by
  filter_upwards [fracDiffENorm_top_le_iff.1 h] with z hz
  rcases eq_or_ne z.1 z.2 with h' | h'
  · rw [h', sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  have hr : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h')
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
  exact hz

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
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => edist_le_mul_edist_rpow_iff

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
    fun x hx => hx.1, ?_, ?_⟩
  · filter_upwards [Measure.support_mem_ae (μ := ν), h'] with x hx₁ hx₂
    exact ⟨hx₁, hx₂.mono fun y hy => edist_le_mul_edist_rpow_iff.1 hy⟩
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
      refine hpos.ne' (measure_mono_null (fun w hw => ?_) (ae_iff.1 (hx.and hy)))
      exact fun hP => (hcon w hw hP.1).not_ge hP.2
    have hxw : dist x w < ε := by rw [dist_comm]; exact hwB
    have hyw : dist y w ≤ dist x y + ε := by
      calc dist y w ≤ dist y x + dist x w := dist_triangle _ _ _
        _ ≤ dist x y + ε := by rw [dist_comm y x]; exact add_le_add le_rfl hxw.le
    calc dist (f x) (f y) ≤ dist (f x) (f w) + dist (f y) (f w) := dist_triangle_right _ _ _
      _ ≤ C * dist x w ^ (r : ℝ) + C * dist y w ^ (r : ℝ) := add_le_add hw.1 hw.2
      _ ≤ C * ε ^ (r : ℝ) + C * (dist x y + ε) ^ (r : ℝ) := by
          gcongr
      _ = C * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ)) := by ring
  have hlim : Tendsto (fun ε : ℝ => (C : ℝ) * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ)))
      (𝓝[>] 0) (𝓝 (C * dist x y ^ (r : ℝ))) := by
    have h1 : Tendsto (fun ε : ℝ => (C : ℝ) * (ε ^ (r : ℝ) + (dist x y + ε) ^ (r : ℝ))) (𝓝 0)
        (𝓝 (C * ((0 : ℝ) ^ (r : ℝ) + (dist x y + 0) ^ (r : ℝ)))) := by
      refine Tendsto.const_mul _ (Tendsto.add ?_ ?_)
      · exact (Real.continuousAt_rpow_const 0 _ (Or.inr r.2)).tendsto
      · exact (Real.continuousAt_rpow_const _ _ (Or.inr r.2)).tendsto.comp
          (tendsto_const_nhds.add tendsto_id)
    rw [Real.zero_rpow hr'.ne', zero_add, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

omit [MeasurableSpace X] [HereditarilyLindelofSpace X] in
/-- **Hölder extension** (real values, `0 < r ≤ 1`): a function which is `HolderOnWith C r` on a
set `S` agrees on `S` with a function which is `HolderWith C r` on all of `X`, namely
`x ↦ inf_{y ∈ S} (f y + C dist(x, y)ʳ)` (`r = 1` is `LipschitzOnWith.extend_real`). -/
theorem exists_holderWith_eqOn_of_holderOnWith {f : X → ℝ} {S : Set X} (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) (hf : HolderOnWith C r f S) : ∃ F : X → ℝ, HolderWith C r F ∧ EqOn F f S := by
  rw [holderOnWith_iff_dist_le] at hf
  rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
  · exact ⟨fun _ => 0, HolderWith.const, by simp [hS]⟩
  haveI : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hr' : (0 : ℝ) < r := hr₀
  have hsub : ∀ x y z : X, dist x z ^ (r : ℝ) ≤ dist x y ^ (r : ℝ) + dist y z ^ (r : ℝ) :=
    fun x y z => (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) r.2).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg r.2 (by exact_mod_cast hr₁))
  have hbdd : ∀ x : X, BddBelow (range fun y : S => f y + C * dist x y ^ (r : ℝ)) := by
    intro x
    refine ⟨f s₀ - C * dist x s₀ ^ (r : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    have h₂ : f s₀ - f y ≤ C * dist s₀ y ^ (r : ℝ) := (le_abs_self _).trans (hf s₀ hs₀ y y.2)
    have h₄ := mul_le_mul_of_nonneg_left (hsub s₀ x y) C.coe_nonneg
    rw [dist_comm s₀ x, mul_add] at h₄
    show f s₀ - C * dist x s₀ ^ (r : ℝ) ≤ f y + C * dist x y ^ (r : ℝ)
    linarith
  refine ⟨fun x => ⨅ y : S, (f y + C * dist x y ^ (r : ℝ)), ?_, ?_⟩
  · have hle : ∀ a b : X, (⨅ y : S, (f y + C * dist a y ^ (r : ℝ))) ≤
        (⨅ y : S, (f y + C * dist b y ^ (r : ℝ))) + C * dist a b ^ (r : ℝ) := by
      intro a b
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun y => ?_
      rw [sub_le_iff_le_add]
      refine (ciInf_le (hbdd a) y).trans ?_
      have := mul_le_mul_of_nonneg_left (hsub a b y) C.coe_nonneg
      rw [mul_add] at this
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
      show f x + C * dist x x ^ (r : ℝ) ≤ f x
      rw [dist_self, Real.zero_rpow hr'.ne', mul_zero, add_zero]
    · refine le_ciInf fun y => ?_
      have := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le (hf x hx y y.2))
      show f x ≤ f y + C * dist x y ^ (r : ℝ)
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
  simpa only [edist_eq_enorm_sub] using fracDiffENorm_top_le_iff.1 h

variable [OpensMeasurableSpace E] [μ.IsOpenPosMeasure]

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
  exact ⟨G, hG, hS.mono fun x hx => hGg hx⟩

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
