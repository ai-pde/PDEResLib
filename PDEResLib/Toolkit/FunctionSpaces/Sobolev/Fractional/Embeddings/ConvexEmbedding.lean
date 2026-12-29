import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.NearPart
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`,
and `1 ≤ p < ∞`. On a measurable set `Ω`, the Gagliardo seminorm is an average of the
translation differences `g(· + h) - g` over the part `Ω ∩ (Ω - h)` of `Ω` that stays in `Ω` after
translation. On a convex open set `Ω` the segment `[x, x + h]` lies in `Ω` for every such `x`, so
the `W^{1,p}` translation estimate `MemWkp.eLpNorm_sub_comp_add_le` applies, and the
interpolation through translations gives `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)`, with an explicit constant
and without boundedness or extension operators.

## Main results

* **Translation form on sets** `PDEResLib.fracDiffENorm_rpow_eq_lintegral_translation_restrict`:
  `[g]_{W^{s,p}(Ω)}ᵖ = ∫ (∫_{Ω ∩ (Ω - h)} ‖g(x + h) - g(x)‖ᵖ dx) / ‖h‖^{n+sp} dh`.
* **Interpolation through translations on sets**
  `PDEResLib.fracDiffENorm_le_of_translation_restrict`: if
  `‖g(· + h) - g‖_{Lᵖ(Ω ∩ (Ω - h))} ≤ A ‖h‖` for all `h`, then for `0 < s < 1`
  `[g]_{W^{s,p}(Ω)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖g‖_{Lᵖ(Ω)})^{1-s} A^s`.
* **Convex sets** `PDEResLib.MemWkp.fracDiffENorm_le_of_convex`: for `f ∈ W^{1,p}(Ω; F)` on a
  convex open `Ω` and `0 < s < 1`,
  `[f]_{W^{s,p}(Ω)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖f‖_{Lᵖ(Ω)})^{1-s} ‖Df‖_{Lᵖ(Ω)}^s`;
  `PDEResLib.MemWkp.memWsp_of_convex`: `W^{m,p}(Ω) ⊆ W^{s,p}(Ω)` for real `0 ≤ s ≤ m`.
* **Uniform form including `s = 0`** `PDEResLib.exists_fracDiffENorm_le_of_convex`: on a convex
  open set of finite measure and for `0 ≤ σ < 1`, there is `C < ∞` with
  `[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for all `f ∈ W^{1,p}(Ω; F)` (the trivial
  shift cover `v = 0` in `PDEResLib.exists_fracDiffENorm_le_of_shift_cover`, the common step of
  the convex and Lipschitz versions; the Lipschitz one is in
  `Fractional/Embeddings/LipschitzEmbedding.lean`).

## Implementation notes

The whole-space statements of `Sobolev/Fractional/Interpolation/Translation.lean` are the
case `Ω = univ` of the set versions here. Convexity is only used through `[x, x + h] ⊆ Ω` for
`x, x + h ∈ Ω`; unbounded convex sets (half-spaces, slabs) are allowed in the explicit bound.
-/

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-! ### The translation form on a measurable set -/

omit [μ.IsAddHaarMeasure] in
/-- **The translation form on a measurable set** `Ω`, `0 < p < ∞`, `g` a.e. strongly measurable
on `Ω`: `[g]_{W^{s,p}(Ω)}ᵖ = ∫ (∫_{Ω ∩ (Ω - h)} ‖g(x + h) - g(x)‖ᵖ dμ(x)) / ‖h‖^{n+sp} dμ(h)`. -/
theorem fracDiffENorm_rpow_eq_lintegral_translation_restrict [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p s g ^ p.toReal = ∫⁻ h,
      (∫⁻ x in Ω ∩ (· + h) ⁻¹' Ω, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ) /
        ‖h‖ₑ ^ (n + s * p.toReal) ∂μ := by
  set q := p.toReal
  set e := n + s * q
  have hm := hg.stronglyMeasurable_mk
  set g₀ := hg.mk g
  have hcongr : ∀ h : E, ∫⁻ x in Ω ∩ (· + h) ⁻¹' Ω, ‖g (x + h) - g x‖ₑ ^ q ∂μ =
      ∫⁻ x in Ω ∩ (· + h) ⁻¹' Ω, ‖g₀ (x + h) - g₀ x‖ₑ ^ q ∂μ := fun h ↦
    setLIntegral_enorm_sub_comp_add_congr hg.ae_eq_mk inter_subset_left (fun x hx ↦ hx.2) q
  simp only [hcongr]
  rw [fracDiffENorm_congr_ae hg.ae_eq_mk, fracDiffENorm_rpow_eq_lintegral hp0 hp
    hm.aestronglyMeasurable]
  set S : Set (E × E) := {z | z.1 ∈ Ω ∧ z.1 + z.2 ∈ Ω}
  have hSm : MeasurableSet S :=
    (measurable_fst hΩ).inter ((measurable_fst.add measurable_snd) hΩ)
  set Φ : E × E → ℝ≥0∞ :=
    S.indicator fun z ↦ ‖g₀ (z.1 + z.2) - g₀ z.1‖ₑ ^ q / ‖z.2‖ₑ ^ e with hΦ_def
  have hΦm : Measurable Φ :=
    ((((hm.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hm.comp_measurable measurable_fst)).eNorm.pow_const _).div
      (measurable_snd.eNorm.pow_const _)).indicator hSm
  calc ∫⁻ x in Ω, ∫⁻ y in Ω, ‖g₀ x - g₀ y‖ₑ ^ q / ‖x - y‖ₑ ^ e ∂μ ∂μ
      = ∫⁻ x, ∫⁻ h, Φ (x, h) ∂μ ∂μ := by
        rw [← lintegral_indicator hΩ]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx, ← lintegral_indicator hΩ, ← lintegral_add_left_eq_self _ x]
          refine lintegral_congr fun h ↦ ?_
          rw [hΦ_def]
          by_cases hxh : x + h ∈ Ω
          · rw [indicator_of_mem hxh, indicator_of_mem (show (x, h) ∈ S from ⟨hx, hxh⟩),
              eNorm_sub_rev (g₀ x), show x - (x + h) = -h by abel, eNorm_neg]
          · rw [indicator_of_notMem hxh,
              indicator_of_notMem (show (x, h) ∉ S from fun hS ↦ hxh hS.2)]
        · rw [indicator_of_notMem hx]
          refine ((lintegral_congr fun h ↦ ?_).trans lintegral_zero).symm
          rw [hΦ_def]
          exact indicator_of_notMem (show (x, h) ∉ S from fun hS ↦ hx hS.1) _
    _ = ∫⁻ h, ∫⁻ x, Φ (x, h) ∂μ ∂μ := lintegral_lintegral_swap hΦm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun h ↦ ?_
        have hP : MeasurableSet (Ω ∩ (· + h) ⁻¹' Ω) :=
          hΩ.inter (hΩ.preimage (measurable_add_const h))
        have e₁ : (fun x ↦ Φ (x, h)) = (Ω ∩ (· + h) ⁻¹' Ω).indicator
            fun x ↦ ‖g₀ (x + h) - g₀ x‖ₑ ^ q * (‖h‖ₑ ^ e)⁻¹ := by
          ext x
          rw [hΦ_def]
          by_cases hx : x ∈ Ω ∩ (· + h) ⁻¹' Ω
          · rw [indicator_of_mem hx, indicator_of_mem (show (x, h) ∈ S from hx), div_eq_mul_inv]
          · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, h) ∉ S from hx)]
        rw [e₁, lintegral_indicator hP, lintegral_mul_const _
          (show Measurable fun x ↦ ‖g₀ (x + h) - g₀ x‖ₑ ^ q from
            ((hm.comp_measurable (measurable_add_const h)).sub hm).eNorm.pow_const _),
          div_eq_mul_inv]

omit [μ.IsAddHaarMeasure] in
/-- **Seminorm from translation differences on a set**: if
`‖g(· + h) - g‖_{Lᵖ(Ω ∩ (Ω - h))} ≤ φ(h)` for every `h`, then
`[g]_{W^{s,p}(Ω)}ᵖ ≤ ∫ φ(h)ᵖ / ‖h‖^{n+sp} dμ(h)` (`Ω` measurable, `0 < p < ∞`). -/
theorem fracDiffENorm_rpow_le_of_translation_restrict [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω))
    {φ : E → ℝ≥0∞}
    (hφ : ∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) ≤ φ h) :
    fracDiffENorm μ Ω p s g ^ p.toReal ≤ ∫⁻ h, φ h ^ p.toReal / ‖h‖ₑ ^ (n + s * p.toReal) ∂μ := by
  rw [fracDiffENorm_rpow_eq_lintegral_translation_restrict hΩ hp0 hp hg]
  refine lintegral_mono fun h ↦ ?_
  have hm : AEStronglyMeasurable (fun x ↦ g (x + h) - g x)
      (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) :=
    (AEStronglyMeasurable.comp_add_right_restrict hΩ hg
      fun x (hx : x ∈ Ω ∩ (· + h) ⁻¹' Ω) ↦ hx.2).sub
      (hg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  rw [← eLpNorm_rpow_toReal_eq_lintegral hp0 hp hm]
  gcongr
  exact hφ h

omit [NormedSpace ℝ G] in
/-- `‖g(· + h) - g‖_{Lᵖ(Ω ∩ (Ω - h))} ≤ 2 ‖g‖_{Lᵖ(Ω)}` (`1 ≤ p`). -/
theorem eLpNorm_sub_comp_add_restrict_le (hp1 : 1 ≤ p) {Ω : Set E} {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (h : E) :
    eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) ≤
      2 * eLpNorm g p (μ.restrict Ω) := by
  have hS : ∀ x ∈ Ω ∩ (· + h) ⁻¹' Ω, x + h ∈ Ω := fun x hx ↦ hx.2
  have h₁ : AEStronglyMeasurable (fun x ↦ g (x + h)) (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) :=
    ⟨fun x ↦ hg.mk g (x + h), hg.stronglyMeasurable_mk.comp_measurable (measurable_add_const h),
      ae_eq_comp_add_right_restrict hg.ae_eq_mk hS⟩
  have h₂ : AEStronglyMeasurable g (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) :=
    hg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  calc eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω))
      ≤ eLpNorm (fun x ↦ g (x + h)) p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) +
          eLpNorm g p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) := eLpNorm_sub_le hp1
    _ ≤ eLpNorm g p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω) :=
        add_le_add (eLpNorm_comp_add_right_restrict_le g hS p)
          (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
    _ = _ := (two_mul _).symm

/-- **Interpolation through translations on a set**: let `Ω` be measurable, `1 ≤ p < ∞`,
`0 < s < 1`, `g` a.e. strongly measurable on `Ω`, and
`‖g(· + h) - g‖_{Lᵖ(Ω ∩ (Ω - h))} ≤ A ‖h‖` for every `h`. Then
`[g]_{W^{s,p}(Ω)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖g‖_{Lᵖ(Ω)})^{1-s} A^s`. For
`Ω = univ` this is `PDEResLib.fracDiffENorm_le_of_translation`. -/
theorem fracDiffENorm_le_of_translation_restrict {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 < s) (hs1 : s < 1) {g : E → G}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) {A : ℝ≥0∞}
    (hA : ∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) ≤
      A * ‖h‖ₑ) :
    fracDiffENorm μ Ω p s g ≤
      (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ *
        (2 * eLpNorm g p (μ.restrict Ω)) ^ (1 - s) * A ^ s := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [fracDiffENorm_of_subsingleton]
    exact zero_le
  set N := eLpNorm g p (μ.restrict Ω)
  set C := (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹
  have hC0 : C ≠ 0 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
    refine (ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (measure_ball_pos μ 0 one_pos).ne') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne)).ne'
  -- the estimate for a kernel bound `min (a ‖h‖, b)`
  have hkey : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p
      (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) ≤ ENNReal.ofReal (min (a * ‖h‖) b)) →
      fracDiffENorm μ Ω p s g ≤ ENNReal.ofReal (a ^ s * b ^ (1 - s)) * C := fun a b ha hb hab ↦ by
    have h₁ := (fracDiffENorm_rpow_le_of_translation_restrict (s := s) hΩ hp0 hp hg
      hab).trans_eq
      (show _ = eLpNorm (fracLipKernel p s a b) p μ ^ p.toReal by
        rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hp
          (measurable_fracLipKernel _ _ _ _).aestronglyMeasurable]
        simp only [enorm_fracLipKernel_rpow hp0 hp ha hb])
    rw [ENNReal.rpow_le_rpow_iff hq0, eLpNorm_fracLipKernel μ hp0 hp hs0 hs1 ha hb] at h₁
    exact h₁
  -- degenerate cases
  have hdeg : (∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p (μ.restrict (Ω ∩ (· + h) ⁻¹' Ω)) = 0) →
      fracDiffENorm μ Ω p s g = 0 := fun h0 ↦ by
    refine le_antisymm ((hkey 0 0 le_rfl le_rfl fun h ↦ by simp [h0 h]).trans_eq ?_) zero_le
    simp [Real.zero_rpow hs0.ne']
  rcases eq_or_ne A ⊤ with rfl | hAt
  · rcases eq_or_ne N 0 with hN0 | hN0
    · rw [hdeg fun h ↦ le_antisymm ((eLpNorm_sub_comp_add_restrict_le hp1 hg h).trans
        (by rw [show eLpNorm g p (μ.restrict Ω) = 0 from hN0, mul_zero])) zero_le]
      exact zero_le
    rw [ENNReal.top_rpow_of_pos hs0, ENNReal.mul_top (mul_ne_zero hC0
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 (mul_ne_zero two_ne_zero hN0))
        h1s.le).ne')]
    exact le_top
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rcases eq_or_ne A 0 with rfl | hA0
    · rw [hdeg fun h ↦ le_antisymm ((hA h).trans (by rw [zero_mul])) zero_le]
      exact zero_le
    rw [hNt, ENNReal.mul_top two_ne_zero, ENNReal.top_rpow_of_pos h1s, ENNReal.mul_top hC0,
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hA0) hs0.le).ne']
    exact le_top
  -- main case: `A, ‖g‖_{Lᵖ(Ω)} < ∞`
  have h2Nt : 2 * N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNt
  refine (hkey A.toReal (2 * N).toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    fun h ↦ ?_).trans_eq ?_
  · rw [ENNReal.ofReal_min, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal h2Nt]
    exact le_min (hA h) (eLpNorm_sub_comp_add_restrict_le hp1 hg h)
  · rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1s.le, ENNReal.ofReal_toReal hAt,
      ENNReal.ofReal_toReal h2Nt]
    ring

/-! ### Convex sets -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f : E → F}

/-- **`W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets, quantitatively**: for a convex open `Ω` (not
necessarily bounded), `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞` and `0 < s < 1`,
`[f]_{W^{s,p}(Ω)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖f‖_{Lᵖ(Ω)})^{1-s} ‖Df‖_{Lᵖ(Ω)}^s`
(`Df` in the operator norm). -/
theorem MemWkp.fracDiffENorm_le_of_convex (hf : MemWkp μ Ω p 1 f)
    (hΩc : Convex ℝ (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 < s) (hs1 : s < 1) :
    fracDiffENorm μ Ω p s f ≤
      (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ *
        (2 * eLpNorm f p (μ.restrict Ω)) ^ (1 - s) *
          eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω) ^ s :=
  fracDiffENorm_le_of_translation_restrict Ω.isOpen.measurableSet hp1 hp hs0 hs1
    hf.aestronglyMeasurable fun h ↦ by
      rw [mul_comm]
      exact hf.eLpNorm_sub_comp_add_le hp1 hp fun x hx t ht ↦ hΩc.add_smul_mem hx.1 hx.2 ht

/-- `W^{1,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets: `[f]_{W^{s,p}(Ω)} < ∞` for `f ∈ W^{1,p}(Ω; F)`,
`Ω` convex open, `1 ≤ p < ∞`, `0 < s < 1`. -/
theorem MemWkp.fracDiffENorm_lt_top_of_convex (hf : MemWkp μ Ω p 1 f)
    (hΩc : Convex ℝ (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 < s) (hs1 : s < 1) :
    fracDiffENorm μ Ω p s f < ⊤ := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine (hf.fracDiffENorm_le_of_convex hΩc hp1 hp hs0 hs1).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hq0.le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top hf.memLp.eLpNorm_ne_top)))
    (ENNReal.rpow_lt_top_of_nonneg hs0.le (hf.memLp_weakFDeriv le_rfl).eLpNorm_ne_top))

/-- **`W^{m,p}(Ω) ⊆ W^{s,p}(Ω)` on convex sets** for real `0 ≤ s ≤ m` (`Ω` convex open,
`1 ≤ p < ∞`): for noninteger `s`, `k = ⌊s⌋₊ < m`, so `D^k f ∈ W^{1,p}(Ω)` and
`[D^k f]_{W^{fract s, p}(Ω)} < ∞`. -/
theorem MemWkp.memWsp_of_convex {m : ℕ} (hf : MemWkp μ Ω p m f) (hΩc : Convex ℝ (Ω : Set E))
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 ≤ s) (hsm : s ≤ m) : MemWsp μ Ω p s f := by
  refine ⟨hf.of_le (Nat.floor_le_of_le hsm), fun hfr ↦ ?_⟩
  have hlt : (⌊s⌋₊ : ℝ) < s := (Nat.floor_le hs0).lt_of_ne fun h ↦ hfr (by
    rw [← h, Int.fract_natCast])
  have hk : ⌊s⌋₊ + 1 ≤ m := by exact_mod_cast hlt.trans_le hsm
  have hσ0 : 0 < Int.fract s := (Int.fract_nonneg s).lt_of_ne (Ne.symm hfr)
  exact (hf.weakIteratedFDeriv_memWkp hk).fracDiffENorm_lt_top_of_convex hΩc hp1 hp hσ0
    (Int.fract_lt_one s)

/-- **`W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` from a shift cover, uniformly, `0 ≤ σ < 1`**: let `Ω` be open of
finite measure, covered by finitely many measurable pieces `R i` such that for every small `ρ` there
are shifts `v i` with `‖v i‖ ≤ Λ i ρ` for which the path `x → x + v i → y + v i → y` stays in `Ω`
whenever `x ∈ Ω ∩ R i`, `y ∈ Ω` and `‖x - y‖ ≤ ρ`. Then there is `C < ∞` with
`[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every `f ∈ W^{1,p}(Ω; F)`
(`1 ≤ p < ∞`). Proof: `PDEResLib.exists_fracDiffENorm_rpow_le_of_shift_cover` with the `W^{1,p}`
translation estimate. This is the common step of the convex and Lipschitz versions. -/
theorem exists_fracDiffENorm_le_of_shift_cover (hΩ : μ Ω ≠ ⊤) {ι : Type*} [Finite ι]
    {R : ι → Set E} (hR : ∀ i, MeasurableSet (R i)) (hcov : (Ω : Set E) ⊆ ⋃ i, R i) (Λ : ι → ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hshift : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ∃ v : ι → E, (∀ i, ‖v i‖ ≤ Λ i * ρ) ∧
      ∀ i, ∀ x ∈ (Ω : Set E) ∩ R i, ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ ρ →
        segment ℝ x (x + v i) ⊆ Ω ∧ segment ℝ (x + v i) (y + v i) ⊆ Ω ∧
          segment ℝ y (y + v i) ⊆ Ω)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      fracDiffENorm μ Ω p σ f ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) := by
  have := Fintype.ofFinite ι
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq1
  obtain ⟨K₁, K₂, h₁, h₂, hK⟩ := exists_fracDiffENorm_rpow_le_of_shift_cover (μ := μ) (G := F)
    Ω.isOpen hΩ hR hcov Λ hr₀ hshift hσ0 hσ1 hp1 hp
  set r := p.toReal⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.2 hq0.le
  refine ⟨K₁ ^ r + K₂ ^ r, ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hr0 h₁,
    ENNReal.rpow_ne_top_of_nonneg hr0 h₂⟩, fun f hf ↦ ?_⟩
  set N := eLpNorm f p (μ.restrict Ω)
  set D := eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)
  have hmain := hK f hf.aestronglyMeasurable (D ^ p.toReal) fun A _ h hA ↦ by
    rw [one_mul, eLpNorm_rpow_toReal_eq_lintegral hp0 hp
      (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable]
    exact hf.lintegral_sub_comp_add_rpow_le hp1 hp hA
  have hpow : ∀ x : ℝ≥0∞, (x ^ p.toReal) ^ r = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one]
  calc fracDiffENorm μ Ω p σ f = (fracDiffENorm μ Ω p σ f ^ p.toReal) ^ r := (hpow _).symm
    _ ≤ (K₁ * N ^ p.toReal + K₂ * D ^ p.toReal) ^ r := ENNReal.rpow_le_rpow hmain hr0
    _ ≤ (K₁ * N ^ p.toReal) ^ r + (K₂ * D ^ p.toReal) ^ r :=
        ENNReal.rpow_add_le_add_rpow _ _ hr0 (inv_le_one_of_one_le₀ hq1)
    _ = K₁ ^ r * N + K₂ ^ r * D := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0, ENNReal.mul_rpow_of_nonneg _ _ hr0, hpow, hpow]
    _ ≤ (K₁ ^ r + K₂ ^ r) * (N + D) := by
        rw [add_mul, mul_add, mul_add]
        exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)

/-- **`W^{1,p}(Ω) ⊆ W^{σ,p}(Ω)` on convex sets of finite measure, uniformly, `0 ≤ σ < 1`**:
there is `C < ∞` with `[f]_{W^{σ,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖Df‖_{Lᵖ(Ω)})` for every
`f ∈ W^{1,p}(Ω; F)` (`1 ≤ p < ∞`; the case `σ = 0` is included). Proof: the trivial shift cover
`v = 0` in `PDEResLib.exists_fracDiffENorm_le_of_shift_cover`. -/
theorem exists_fracDiffENorm_le_of_convex (hΩc : Convex ℝ (Ω : Set E)) (hΩ : μ Ω ≠ ⊤)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      fracDiffENorm μ Ω p σ f ≤
        C * (eLpNorm f p (μ.restrict Ω) + eLpNorm (weakFDeriv μ Ω f) p (μ.restrict Ω)) :=
  exists_fracDiffENorm_le_of_shift_cover hΩ (R := fun _ : Unit ↦ univ)
    (fun _ ↦ MeasurableSet.univ) (fun x _ ↦ mem_iUnion.2 ⟨(), trivial⟩) (fun _ ↦ 0) one_pos
    (fun ρ _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ x hx y hy _ ↦ by
      simp only [add_zero, segment_same, singleton_subset_iff]
      exact ⟨hx.1, hΩc.segment_subset hx.1 hy, hy⟩⟩) hp1 hp hσ0 hσ1

end PDEResLib
