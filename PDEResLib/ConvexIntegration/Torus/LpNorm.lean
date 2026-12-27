import PDEResLib.ConvexIntegration.Torus.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `L^p` seminorms on the flat torus

The torus `𝕋^ι` carries the probability measure `vol ι = volume.restrict (cube ι)` (Lebesgue measure
on the periodicity cell `[0,1)^ι`), and the `L^p(𝕋^ι)` seminorm of a periodic function `f` is
the integral formula for `eLpNorm f p (vol ι)`. This module records the facts about these seminorms that
convex-integration estimates use over and over:

* `Torus.eLpNorm_add_left`, `Torus.eLpNorm_nsmul`: **translation and dilation invariance**,
  `‖f(x₀ + ·)‖_{L^p} = ‖f‖_{L^p}` and `‖f(n ·)‖_{L^p} = ‖f‖_{L^p}` for `n ∈ ℕ`, `n ≠ 0`, `p < ∞`;
* `Torus.eLpNorm_le_of_forall_le`: `‖f‖_{L^p} ≤ sup |f|` (the measure is a probability measure);
* `Torus.eLpNorm_le_eLpNorm_of_le` : `‖f‖_{L^p} ≤ ‖f‖_{L^q}` for `p ≤ q` (restated from Mathlib);
* `Torus.IsPeriodic.memLp`: continuous periodic functions are in every `L^p(𝕋^ι)`;
* `Torus.eLpNorm_mul_le`: Hölder's inequality `‖f g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}`, `1/p + 1/q = 1/r`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Torus

open PDEResLib

variable {ι : Type*} [Fintype ι]

/-- The Haar probability measure of the torus `𝕋^ι`, i.e. Lebesgue measure on the cell `[0,1)^ι`.
It is an `abbrev`, so `∫ x, f x ∂(vol ι)` is literally `∫ x in cube ι, f x`. -/
noncomputable abbrev vol (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := volume.restrict (cube ι)

/-- `vol ι univ` equals one. -/
lemma vol_univ : vol ι univ = 1 := by simp

section eLpNorm

variable {E : Type*} [NormedAddCommGroup E] {f : (ι → ℝ) → E} {p : ℝ≥0∞}

/-- Translation invariance of the `L^p(𝕋^ι)` seminorm, `p < ∞`. -/
theorem eLpNorm_add_left (hf : IsPeriodic f) (hfm : AEStronglyMeasurable f volume)
    (x₀ : ι → ℝ) (hp : p ≠ ∞) :
    eLpNorm (fun x => f (x₀ + x)) p (vol ι) = eLpNorm f p (vol ι) := by
  have hm : AEStronglyMeasurable (fun x => f (x₀ + x)) (vol ι) :=
    (hfm.comp_measurePreserving (measurePreserving_add_left volume x₀)).restrict
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hm, eLpNorm_exponent_zero hfm.restrict]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hfm.restrict]
  congr 1
  exact setLIntegral_cube_add_left (hf.comp' fun v => ‖v‖ₑ ^ p.toReal) x₀

/-- If `f` is periodic and `p ≠ ∞`, then the $L^{p}$ seminorm of `fun x => f (x + x₀)` for `vol ι`
equals the $L^{p}$ seminorm of `f` for `vol ι`. -/
theorem eLpNorm_add_right (hf : IsPeriodic f) (hfm : AEStronglyMeasurable f volume)
    (x₀ : ι → ℝ) (hp : p ≠ ∞) :
    eLpNorm (fun x => f (x + x₀)) p (vol ι) = eLpNorm f p (vol ι) := by
  simp_rw [add_comm _ x₀]; exact eLpNorm_add_left hf hfm x₀ hp

/-- Dilation invariance of the `L^p(𝕋^ι)` seminorm: `‖f(n ·)‖_{L^p} = ‖f‖_{L^p}` for `n ∈ ℕ`,
`n ≠ 0`, `p < ∞`. -/
theorem eLpNorm_nsmul (hf : IsPeriodic f) (hfm : AEStronglyMeasurable f volume)
    {n : ℕ} (hn : n ≠ 0) (hp : p ≠ ∞) :
    eLpNorm (fun x => f ((n : ℝ) • x)) p (vol ι) = eLpNorm f p (vol ι) := by
  have hm : AEStronglyMeasurable (fun x => f ((n : ℝ) • x)) (vol ι) :=
    (hfm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (Nat.cast_ne_zero.2 hn))).restrict
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hm, eLpNorm_exponent_zero hfm.restrict]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hfm.restrict]
  congr 1
  exact setLIntegral_cube_nsmul (hf.comp' fun v => ‖v‖ₑ ^ p.toReal) hn

/-- `‖f‖_{L^p(𝕋^ι)} ≤ C` whenever `‖f x‖ ≤ C` everywhere (the torus has measure one). -/
theorem eLpNorm_le_of_forall_le (hfm : AEStronglyMeasurable f (vol ι)) {C : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C) :
    eLpNorm f p (vol ι) ≤ ENNReal.ofReal C := by
  have := eLpNorm_le_of_norm_le_of_support_subset (ν := vol ι) hfm (K := univ)
    (subset_univ _) (Filter.Eventually.of_forall hfC) p
  rwa [vol_univ, ENNReal.one_rpow, one_mul] at this

/-- `‖f‖_{L^p(𝕋^ι)} ≤ C` whenever `‖f x‖ ≤ C` on the cube, for periodic `f`. -/
theorem eLpNorm_le_of_forall_mem_cube_le (hf : IsPeriodic f)
    (hfm : AEStronglyMeasurable f (vol ι)) {C : ℝ}
    (hfC : ∀ x ∈ cube ι, ‖f x‖ ≤ C) : eLpNorm f p (vol ι) ≤ ENNReal.ofReal C :=
  eLpNorm_le_of_forall_le hfm (hf.forall_of_forall_mem_cube (P := fun v => ‖v‖ ≤ C) hfC)

/-- `‖f‖_{L^p(𝕋^ι)} ≤ ‖f‖_{L^q(𝕋^ι)}` for `p ≤ q`. -/
theorem eLpNorm_le_eLpNorm_of_le {q : ℝ≥0∞} (hpq : p ≤ q) (hf : AEStronglyMeasurable f (vol ι)) :
    eLpNorm f p (vol ι) ≤ eLpNorm f q (vol ι) :=
  eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- A continuous periodic function lies in every `L^p(𝕋^ι)`. -/
theorem IsPeriodic.memLp (hf : IsPeriodic f) (hc : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (vol ι) := by
  obtain ⟨C, hC⟩ := hf.exists_bound hc
  exact MemLp.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- If `f` is periodic and `f` is continuous, then the $L^{p}$ seminorm of `f` for `vol ι` is
finite. -/
theorem IsPeriodic.eLpNorm_lt_top (hf : IsPeriodic f) (hc : Continuous f) (p : ℝ≥0∞) :
    eLpNorm f p (vol ι) < ∞ :=
  (hf.memLp hc p).eLpNorm_lt_top

/-- If `f` is periodic and `f` is continuous, then the $L^{p}$ seminorm of `f` for `vol ι` is
finite. -/
theorem IsPeriodic.eLpNorm_ne_top (hf : IsPeriodic f) (hc : Continuous f) (p : ℝ≥0∞) :
    eLpNorm f p (vol ι) ≠ ∞ :=
  (hf.memLp hc p).eLpNorm_ne_top

/-- A continuous function is integrable on the torus. -/
theorem integrable_vol_of_continuous (hc : Continuous f) : Integrable f (vol ι) :=
  integrableOn_cube_of_continuous hc

end eLpNorm

section holder

variable {𝕜 : Type*} [NormedField 𝕜] {f g : (ι → ℝ) → 𝕜}

/-- **Hölder's inequality** on the torus: `‖f g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}` when
`1/p + 1/q = 1/r` (`HolderTriple p q r`). -/
theorem eLpNorm_mul_le {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (hf : AEStronglyMeasurable f (vol ι))
    (hg : AEStronglyMeasurable g (vol ι)) :
    eLpNorm (fun x => f x * g x) r (vol ι) ≤ eLpNorm f p (vol ι) * eLpNorm g q (vol ι) := by
  have := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := r)
    (· * ·) 1 continuous_mul hf hg (Filter.Eventually.of_forall fun x => by simp [nnNorm_mul])
  simpa using this

/-- Hölder's inequality with the conjugate exponents `1/p + 1/q = 1`. -/
theorem eLpNorm_mul_le_one {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hf : AEStronglyMeasurable f (vol ι))
    (hg : AEStronglyMeasurable g (vol ι)) :
    eLpNorm (fun x => f x * g x) 1 (vol ι) ≤ eLpNorm f p (vol ι) * eLpNorm g q (vol ι) :=
  eLpNorm_mul_le hf hg

end holder

end Torus
