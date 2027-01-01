import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate

/-!
# Interpolation through translations

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`.
By the translation form of the Gagliardo seminorm
(`PDEResLib.fracDiffENorm_rpow_eq_lintegral_translation`),
`[g]_{W^{s,p}(E)}ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n+sp} dμ(h)`, so bounds on the translation
differences `‖g(· + h) - g‖_{Lᵖ}` give bounds on the seminorm.

## Main results

* **Measurable sets** `PDEResLib.fracDiffENorm_rpow_le_of_translation_restrict`,
  `PDEResLib.eLpNorm_sub_comp_add_restrict_le`,
  `PDEResLib.fracDiffENorm_le_of_translation_restrict`: the estimates below on a measurable
  set `Ω`, with the differences taken over `Ω ∩ (Ω - h)`. The
  whole-space statements are the case `Ω = univ`.
* `PDEResLib.fracDiffENorm_rpow_le_of_translation`: `‖g(· + h) - g‖_{Lᵖ} ≤ φ(h)` for all `h`
  gives `[g]_{W^{s,p}(E)}ᵖ ≤ ∫ φ(h)ᵖ / ‖h‖^{n+sp} dμ(h)`.
* **Translation interpolation** `PDEResLib.fracDiffENorm_le_of_translation`: if
  `‖g(· + h) - g‖_{Lᵖ} ≤ A ‖h‖` for all `h`, then for `0 < s < 1` and `1 ≤ p < ∞`
  `[g]_{W^{s,p}(E)} ≤ C (2 ‖g‖_{Lᵖ})^{1-s} A^s` with the explicit constant
  `C = (n / (p s (1-s)) · μ(B(0,1)))^{1/p}`.
* **`W^{1,p}(E) ⊆ W^{s,p}(E)`**: `MemWkp.fracDiffENorm_le`
  (`[f]_{W^{s,p}(E)} ≤ C (2 ‖f‖_{Lᵖ})^{1-s} ‖Df‖_{Lᵖ}^s`), `MemWkp.fracDiffENorm_lt_top`, and
  `MemWkp.memWsp_of_le`: `W^{m,p}(E) ⊆ W^{s,p}(E)` for all real `0 ≤ s ≤ m`.

## Implementation notes

The translation estimate `‖f(· + h) - f‖_{Lᵖ} ≤ ‖h‖ ‖Df‖_{Lᵖ}` for `f ∈ W^{1,p}` is
`MemWkp.eLpNorm_sub_comp_add_le` (`Sobolev/Calculus/TranslationEstimate.lean`). The radial integral
`∫ min(a‖h‖, b)ᵖ / ‖h‖^{n+sp} dμ` is evaluated through the `Lᵖ` norm of the kernel
`PDEResLib.fracLipKernel` (`Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean`).
-/

open MeasureTheory Filter Set Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-! ### Translation differences -/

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
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
  set N := 2 * eLpNorm g p (μ.restrict Ω) with hN
  set C := (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ with hC
  have hC0 : C ≠ 0 := by
    simp [hC, hq0.not_gt, (measure_ball_pos μ (0 : E) one_pos).ne',
      show 0 < n / (p.toReal * s * (1 - s)) by positivity]
  have hmin := fun h ↦ le_min (hA h) (eLpNorm_sub_comp_add_restrict_le hp1 hg h)
  have hkey : ∀ a b : ℝ≥0∞, a ≠ ⊤ → b ≠ ⊤ → (∀ h : E, min (A * ‖h‖ₑ) N ≤ min (a * ‖h‖ₑ) b) →
      fracDiffENorm μ Ω p s g ≤ C * b ^ (1 - s) * a ^ s := fun a b ha hb hab ↦ by
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    rw [← ENNReal.rpow_le_rpow_iff hq0]
    refine (fracDiffENorm_rpow_le_of_translation_restrict (s := s) hΩ hp0 hp hg
      fun h ↦ (hmin h).trans (hab h)).trans_eq ?_
    have h₁ := eLpNorm_fracLipKernel μ hp0 hp hs0 hs1 a.coe_nonneg b.coe_nonneg
    have h₂ := eLpNorm_rpow_toReal_eq_lintegral hp0 hp
      (measurable_fracLipKernel (E := E) p s a b).aestronglyMeasurable (ν := μ)
    simp only [enorm_fracLipKernel_rpow hp0 hp a.coe_nonneg b.coe_nonneg, ENNReal.ofReal_min,
      ENNReal.ofReal_mul a.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal] at h₂
    rw [← h₂, h₁, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg a.coe_nonneg hs0.le,
      ← ENNReal.ofReal_rpow_of_nonneg b.coe_nonneg h1s.le]
    simp only [ENNReal.ofReal_coe_nnreal, ← hC]
    congr 1
    ring
  rcases eq_or_ne A ⊤ with rfl | hAt
  · rcases eq_or_ne N 0 with hN0 | hN0
    · exact (hkey 0 0 (by simp) (by simp) fun h ↦ by simp [hN0]).trans (by simp [hs0])
    · simp [ENNReal.top_rpow_of_pos hs0, ENNReal.mul_top, hC0, hN0, h1s.not_gt]
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rcases eq_or_ne A 0 with rfl | hA0
    · exact (hkey 0 0 (by simp) (by simp) fun h ↦ by simp).trans (by simp [hs0])
    · simp [hNt, ENNReal.top_rpow_of_pos h1s, ENNReal.mul_top, hC0, ENNReal.top_mul, hA0,
        hs0.not_gt]
  exact hkey A N hAt hNt fun h ↦ le_rfl

omit [μ.IsAddHaarMeasure] in
/-- **Seminorm from translation differences**: if `‖g(· + h) - g‖_{Lᵖ} ≤ φ(h)` for every `h`,
then `[g]_{W^{s,p}(E)}ᵖ ≤ ∫ φ(h)ᵖ / ‖h‖^{n+sp} dμ(h)` (`0 < p < ∞`). -/
theorem fracDiffENorm_rpow_le_of_translation [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable g μ) {φ : E → ℝ≥0∞}
    (hφ : ∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤ φ h) :
    fracDiffENorm μ univ p s g ^ p.toReal ≤
      ∫⁻ h, φ h ^ p.toReal / ‖h‖ₑ ^ (n + s * p.toReal) ∂μ := by
  rw [fracDiffENorm_rpow_eq_lintegral_translation hp0 hp hg]
  exact lintegral_mono fun h ↦ by gcongr; exact hφ h

omit [μ.IsAddHaarMeasure] in
/-- If all translation differences vanish in `Lᵖ`, the seminorm vanishes (`0 < p < ∞`). -/
theorem fracDiffENorm_eq_zero_of_translation [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hg : AEStronglyMeasurable g μ) (h0 : ∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p μ = 0) :
    fracDiffENorm μ univ p s g = 0 := by
  have h := fracDiffENorm_rpow_eq_lintegral_translation (s := s) hp0 hp hg
  have hq0 := ENNReal.toReal_pos hp0 hp
  simpa [h0, hq0, hq0.not_gt] using h

/-- **Interpolation through translations**: if `‖g(· + h) - g‖_{Lᵖ} ≤ A ‖h‖` for every `h`, then
for `0 < s < 1` and `1 ≤ p < ∞`,
`[g]_{W^{s,p}(E)} ≤ (n / (p s (1-s)) · μ(B(0,1)))^{1/p} (2 ‖g‖_{Lᵖ})^{1-s} A^s`
(bound `‖g(· + h) - g‖_{Lᵖ}` by `min(A ‖h‖, 2 ‖g‖_{Lᵖ})` and integrate). -/
theorem fracDiffENorm_le_of_translation (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs0 : 0 < s) (hs1 : s < 1)
    (hg : AEStronglyMeasurable g μ) {A : ℝ≥0∞}
    (hA : ∀ h, eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤ A * ‖h‖ₑ) :
    fracDiffENorm μ univ p s g ≤
      (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ *
        (2 * eLpNorm g p μ) ^ (1 - s) * A ^ s := by
  simpa using fracDiffENorm_le_of_translation_restrict .univ hp1 hp hs0 hs1
    (by rwa [Measure.restrict_univ]) (by simpa using hA)

/-! ### `W^{1,p}(E) ⊆ W^{s,p}(E)` -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **`W^{1,p}(E) ⊆ W^{s,p}(E)`, quantitatively**: for `f ∈ W^{1,p}(E; F)`, `1 ≤ p < ∞` and
`0 < s < 1`, `[f]_{W^{s,p}(E)} ≤ C (2 ‖f‖_{Lᵖ})^{1-s} ‖Df‖_{Lᵖ}^s` with
`C = (n / (p s (1-s)) · μ(B(0,1)))^{1/p}` (`Df` in the operator norm). -/
theorem MemWkp.fracDiffENorm_le (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hs0 : 0 < s) (hs1 : s < 1) :
    fracDiffENorm μ univ p s f ≤
      (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹ *
        (2 * eLpNorm f p μ) ^ (1 - s) * eLpNorm (weakFDeriv μ ⊤ f) p μ ^ s := by
  refine fracDiffENorm_le_of_translation hp1 hp hs0 hs1 hf.memLp_top.aestronglyMeasurable fun h ↦ ?_
  have := hf.eLpNorm_sub_comp_add_le hp1 hp (A := univ) (h := h) fun _ _ _ _ ↦ by simp
  simpa only [Measure.restrict_univ, restrict_top_eq, mul_comm] using this

/-- `W^{1,p}(E) ⊆ W^{s,p}(E)`: `[f]_{W^{s,p}(E)} < ∞` for `f ∈ W^{1,p}(E; F)`, `1 ≤ p < ∞`,
`0 < s < 1`. -/
theorem MemWkp.fracDiffENorm_lt_top (hf : MemWkp μ ⊤ p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hs0 : 0 < s) (hs1 : s < 1) : fracDiffENorm μ univ p s f < ⊤ := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hD := (hf.memLp_weakFDeriv le_rfl).eLpNorm_lt_top
  rw [restrict_top_eq] at hD
  refine (hf.fracDiffENorm_le hp1 hp hs0 hs1).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hq0.le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hs1).le (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top hf.memLp_top.eLpNorm_ne_top)))
    (ENNReal.rpow_lt_top_of_nonneg hs0.le hD.ne))

/-- **`W^{m,p}(E) ⊆ W^{s,p}(E)` for real `0 ≤ s ≤ m`** (`1 ≤ p < ∞`): for noninteger `s`,
`k = ⌊s⌋₊ < m`, so `D^k f ∈ W^{1,p}(E)` and `[D^k f]_{W^{fract s, p}(E)} < ∞`. -/
theorem MemWkp.memWsp_of_le {m : ℕ} (hf : MemWkp μ ⊤ p m f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hs0 : 0 ≤ s) (hsm : s ≤ m) : MemWsp μ ⊤ p s f := by
  refine ⟨hf.of_le (Nat.floor_le_of_le hsm), fun hfr ↦ ?_⟩
  have hlt : (⌊s⌋₊ : ℝ) < s := (Nat.floor_le hs0).lt_of_ne fun h ↦ hfr (by
    rw [← h, Int.fract_natCast])
  have hk : ⌊s⌋₊ + 1 ≤ m := by exact_mod_cast hlt.trans_le hsm
  have hσ0 : 0 < Int.fract s := (Int.fract_nonneg s).lt_of_ne (Ne.symm hfr)
  have h := (hf.weakIteratedFDeriv_memWkp hk).fracDiffENorm_lt_top hp1 hp hσ0
    (Int.fract_lt_one s)
  simpa only [Opens.coe_top] using h

end PDEResLib
