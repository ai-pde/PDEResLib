import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate

/-!
# Interpolation through translations on the whole space

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`.
By the translation form of the Gagliardo seminorm
(`PDEResLib.fracDiffENorm_rpow_eq_lintegral_translation`),
`[g]_{W^{s,p}(E)}ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n+sp} dμ(h)`, so bounds on the translation
differences `‖g(· + h) - g‖_{Lᵖ}` give bounds on the seminorm.

## Main results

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
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-! ### Translation differences -/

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
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h := fracDiffENorm_rpow_le_of_translation (s := s) hp0 hp hg (φ := 0) fun h ↦ (h0 h).le
  simp only [Pi.zero_apply, ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_div, lintegral_zero,
    nonpos_iff_eq_zero] at h
  exact (ENNReal.rpow_eq_zero_iff_of_pos hq0).1 h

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
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [fracDiffENorm_of_subsingleton]
    exact zero_le
  set N := eLpNorm g p μ
  set C := (ENNReal.ofReal (n / (p.toReal * s * (1 - s))) * μ (ball 0 1)) ^ p.toReal⁻¹
  -- degenerate cases
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [fracDiffENorm_eq_zero_of_translation hp0 hp hg fun h ↦
      le_antisymm ((hA h).trans (by rw [zero_mul])) zero_le]
    exact zero_le
  rcases eq_or_ne N 0 with hN0 | hN0
  · have hN0' : eLpNorm g p μ = 0 := hN0
    rw [fracDiffENorm_eq_zero_of_translation hp0 hp hg fun h ↦
      le_antisymm ((eLpNorm_comp_add_sub_le hp1 hg h).trans (by rw [hN0', mul_zero])) zero_le]
    exact zero_le
  have hC0 : C ≠ 0 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
    refine (ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (measure_ball_pos μ 0 one_pos).ne') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne)).ne'
  have h2N0 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN0
  rcases eq_or_ne A ⊤ with rfl | hAt
  · rw [ENNReal.top_rpow_of_pos hs0, ENNReal.mul_top (mul_ne_zero hC0
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 h2N0) h1s.le).ne')]
    exact le_top
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rw [hNt, ENNReal.mul_top two_ne_zero, ENNReal.top_rpow_of_pos h1s, ENNReal.mul_top hC0,
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hA0) hs0.le).ne']
    exact le_top
  -- main case: `0 < A < ∞`, `0 < ‖g‖_{Lᵖ} < ∞`
  have h2Nt : 2 * N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNt
  set a := A.toReal
  set b := (2 * N).toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAt
  have hb : 0 < b := ENNReal.toReal_pos h2N0 h2Nt
  have h1 : fracDiffENorm μ univ p s g ^ p.toReal ≤
      eLpNorm (fracLipKernel p s a b) p μ ^ p.toReal := by
    refine (fracDiffENorm_rpow_le_of_translation hp0 hp hg
      (φ := fun h ↦ ENNReal.ofReal (min (a * ‖h‖) b)) fun h ↦ ?_).trans_eq ?_
    · rw [ENNReal.ofReal_min, ENNReal.ofReal_mul ha.le, ofReal_norm, ENNReal.ofReal_toReal hAt,
        ENNReal.ofReal_toReal h2Nt]
      exact le_min (hA h) (eLpNorm_comp_add_sub_le hp1 hg h)
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        (measurable_fracLipKernel _ _ _ _).aestronglyMeasurable, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      simp only [enorm_fracLipKernel_rpow hp0 hp ha.le hb.le]
  have h2 := (ENNReal.rpow_le_rpow_iff hq0).1 h1
  rw [eLpNorm_fracLipKernel μ hp0 hp hs0 hs1 ha.le hb.le] at h2
  refine h2.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ha.le hs0.le,
    ← ENNReal.ofReal_rpow_of_nonneg hb.le h1s.le, ENNReal.ofReal_toReal hAt,
    ENNReal.ofReal_toReal h2Nt]
  ring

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
