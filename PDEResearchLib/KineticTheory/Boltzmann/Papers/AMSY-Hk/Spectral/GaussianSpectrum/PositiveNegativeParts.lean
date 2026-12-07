import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Kernel
import PDEResearchLib.KineticTheory.AveragingLemma.FrequencyShift

/-!
# Lemma 2.2 of AMSY: the `H^s` energy of the positive and negative parts

AMSY, Lemma 2.2: for `h ∈ H^s(ℝ³)`, `0 < s < 1`, with positive and negative parts `h^±`,

  `½ ‖h‖²_{H^s} ≤ ‖h⁺‖²_{H^s} + ‖h⁻‖²_{H^s} ≤ 2 ‖h‖²_{H^s}`.   (2.8)

The proof follows the paper: by the Gagliardo identity (2.9),
`‖(-Δ)^{s/2} f‖² = c_{3,s} ∫∫ |f(y) - f(x)|² |y - x|^{-3-2s}`, and the two pointwise
inequalities `|f^±(y) - f^±(x)| ≤ |f(y) - f(x)|` and
`|f(y) - f(x)|² ≤ 2 |f⁺(y) - f⁺(x)|² + 2 |f⁻(y) - f⁻(x)|²`. The Gagliardo identity is the Toolkit's
`lintegral_lintegral_enorm_sub_comp_add_right_sq` (translation form, Mathlib's Fourier transform
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, so `(-Δ)^{s/2}` is the multiplier `|ξ|^s` up to `(2π)^s`, which
cancels).

`‖h‖²_{H^s}` is read as `‖h‖²_{L²} + ‖|ξ|^s ĥ‖²_{L²}` (`sobolevEnergy`), the norm whose homogeneous
part the paper's proof treats; the `L²` parts satisfy `‖h⁺‖² + ‖h⁻‖² = ‖h‖²`. The homogeneous part
`∫ |ξ|^{2s} |ĥ|²` is `velocityFrequencyEnergy s ĥ` with the `L²` Fourier transform
(`MeasureTheory.Lp.fourierTransformₗᵢ`).

## Main definitions

* `realL2 hf`: the complexified `L²` element of a square-integrable real function.
* `sobolevEnergy s hf = ‖f‖²_{L²} + ∫ |ξ|^{2s} |f̂(ξ)|²`.

## Main results

* `velocityFrequencyEnergy_posPart_le`, `velocityFrequencyEnergy_negPart_le`:
  `E_s(f^±) ≤ E_s(f)`;
* `velocityFrequencyEnergy_le_two_mul_posPart_add_negPart`: `E_s(f) ≤ 2 (E_s(f⁺) + E_s(f⁻))`;
* `sobolevEnergy_posPart_add_negPart_bounds`: (2.8).
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The complexified `L²` element of a square-integrable real velocity function. -/
def realL2 {f : Vel d → ℝ} (hf : MemLp f 2 volume) : Lp ℂ 2 (volume : Measure (Vel d)) :=
  (hf.ofReal (K := ℂ)).toLp fun v => (f v : ℂ)

/-- If `f` belongs to $L^2$ with respect to `volume`, then `(realL2 hf : Vel d → ℂ)` agrees with
the map `fun v => (f v : ℂ)` almost everywhere with respect to `volume`. -/
theorem coeFn_realL2 {f : Vel d → ℝ} (hf : MemLp f 2 volume) :
    (realL2 hf : Vel d → ℂ) =ᵐ[volume] fun v => (f v : ℂ) :=
  MemLp.coeFn_toLp _

/-- The squared `H^s` norm `‖f‖²_{L²} + ∫ |ξ|^{2s} |f̂(ξ)|²` of a square-integrable real
function. -/
def sobolevEnergy (s : ℝ) {f : Vel d → ℝ} (hf : MemLp f 2 volume) : ℝ≥0∞ :=
  (∫⁻ v, ‖f v‖ₑ ^ 2) +
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel d)))

/-- The translation (Gagliardo) energy of order `s`,
`∫∫ |u(x + h) - u(x)|² |h|^{-d-2s} dx dh`. -/
private def translationEnergy (s : ℝ) (u : Vel d → ℂ) : ℝ≥0∞ :=
  ∫⁻ h : Vel d, (∫⁻ x, ‖u (x + h) - u x‖ₑ ^ 2) * (‖h‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹

/-- (2.9): the Gagliardo identity `T_s(f) = c_{d,s} E_s(f)`. -/
private theorem translationEnergy_eq {f : Vel d → ℝ} (hf : MemLp f 2 volume) (s : ℝ) :
    translationEnergy s (fun v => (f v : ℂ)) =
      fracFourierConst d s *
        velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel d))) := by
  have hc := lintegral_lintegral_enorm_sub_comp_add_right_sq (hf.ofReal (K := ℂ)) s
  rw [finrank_euclideanSpace_fin] at hc
  have hT : translationEnergy s (fun v => (f v : ℂ)) =
      ∫⁻ h : Vel d, (∫⁻ x, ‖(f (x + h) : ℂ) - f x‖ₑ ^ 2) *
        (‖h‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹ := rfl
  rw [hT]
  refine hc.trans ?_
  rw [homogeneousSobolevENorm_lp_sq]
  rfl

/-- If `|a - b| ≤ |c - e|`, then `‖(a : ℂ) - b‖ₑ ^ 2` is bounded above by `‖(c : ℂ) - e‖ₑ ^ 2`. -/
private theorem enorm_sub_sq_mono {a b c e : ℝ} (h : |a - b| ≤ |c - e|) :
    ‖(a : ℂ) - b‖ₑ ^ 2 ≤ ‖(c : ℂ) - e‖ₑ ^ 2 := by
  have h' : ‖((a - b : ℝ) : ℂ)‖ₑ ≤ ‖((c - e : ℝ) : ℂ)‖ₑ := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal h
  simpa only [Complex.ofReal_sub] using pow_le_pow_left₀ (zero_le) h' 2

/-- If `∀ x y, |g x - g y| ≤ |f x - f y|`, then `translationEnergy s (fun v => (g v : ℂ))` is
bounded above by `translationEnergy s (fun v => (f v : ℂ))`. -/
private theorem translationEnergy_mono {f g : Vel d → ℝ}
    (h : ∀ x y, |g x - g y| ≤ |f x - f y|) (s : ℝ) :
    translationEnergy s (fun v => (g v : ℂ)) ≤ translationEnergy s (fun v => (f v : ℂ)) :=
  lintegral_mono fun _ => mul_le_mul_left (lintegral_mono fun _ => enorm_sub_sq_mono (h _ _)) _

/-- `max a 0 - max (-a) 0` equals `a`. -/
private theorem max_sub_max_neg_eq (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- `‖(a : ℂ) - b‖ₑ ^ 2` is bounded above by `2 * ‖((max a 0 : ℝ) : ℂ) - (max b 0 : ℝ)‖ₑ ^ 2 + 2 *
‖((max (-a) 0 : ℝ) : ℂ) - (max (-b) 0 : ℝ)‖ₑ ^ 2`. -/
private theorem enorm_sub_sq_le_posPart_negPart (a b : ℝ) :
    ‖(a : ℂ) - b‖ₑ ^ 2 ≤
      2 * ‖((max a 0 : ℝ) : ℂ) - (max b 0 : ℝ)‖ₑ ^ 2 +
        2 * ‖((max (-a) 0 : ℝ) : ℂ) - (max (-b) 0 : ℝ)‖ₑ ^ 2 := by
  simp only [← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [sq_abs]
  have hab : a - b = (max a 0 - max b 0) - (max (-a) 0 - max (-b) 0) := by
    linarith [max_sub_max_neg_eq a, max_sub_max_neg_eq b]
  rw [hab]
  nlinarith [sq_nonneg ((max a 0 - max b 0) + (max (-a) 0 - max (-b) 0))]

/-- If `u` is measurable, then `fun z : Vel d => (∫⁻ x, ‖u (x + z) - u x‖ₑ ^ 2) * (‖z‖ₑ ^ ((d : ℝ)
+ 2 * s))⁻¹` is measurable. -/
private theorem measurable_translationIntegrand (s : ℝ) {u : Vel d → ℂ} (hu : Measurable u) :
    Measurable fun z : Vel d => (∫⁻ x, ‖u (x + z) - u x‖ₑ ^ 2) * (‖z‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹ :=
  Measurable.mul (Measurable.lintegral_prod_right' (f := fun p : Vel d × Vel d =>
    ‖u (p.2 + p.1) - u p.2‖ₑ ^ 2) (by fun_prop)) (by fun_prop)

/-- If `f` is measurable, then `translationEnergy s (fun v => (f v : ℂ))` is bounded above by `2 *
(translationEnergy s (fun v => ((max (f v) 0 : ℝ) : ℂ)) + translationEnergy s (fun v => ((max (-f
v) 0 : ℝ) : ℂ)))`. -/
private theorem translationEnergy_le_two_mul {f : Vel d → ℝ} (hfm : Measurable f) (s : ℝ) :
    translationEnergy s (fun v => (f v : ℂ)) ≤
      2 * (translationEnergy s (fun v => ((max (f v) 0 : ℝ) : ℂ)) +
        translationEnergy s (fun v => ((max (-f v) 0 : ℝ) : ℂ))) := by
  have hp : Measurable fun v => ((max (f v) 0 : ℝ) : ℂ) := by fun_prop
  have hn : Measurable fun v => ((max (-f v) 0 : ℝ) : ℂ) := by fun_prop
  have hA := measurable_translationIntegrand s hp
  have hB := measurable_translationIntegrand s hn
  unfold translationEnergy
  calc _ ≤ ∫⁻ z : Vel d, 2 * ((∫⁻ x, ‖((max (f (x + z)) 0 : ℝ) : ℂ) - (max (f x) 0 : ℝ)‖ₑ ^ 2) *
          (‖z‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹ +
        (∫⁻ x, ‖((max (-f (x + z)) 0 : ℝ) : ℂ) - (max (-f x) 0 : ℝ)‖ₑ ^ 2) *
          (‖z‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹) := lintegral_mono fun z => ?_
    _ = 2 * ∫⁻ z : Vel d, ((∫⁻ x, ‖((max (f (x + z)) 0 : ℝ) : ℂ) - (max (f x) 0 : ℝ)‖ₑ ^ 2) *
          (‖z‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹ +
        (∫⁻ x, ‖((max (-f (x + z)) 0 : ℝ) : ℂ) - (max (-f x) 0 : ℝ)‖ₑ ^ 2) *
          (‖z‖ₑ ^ ((d : ℝ) + 2 * s))⁻¹) := lintegral_const_mul _ (hA.add hB)
    _ = _ := by rw [lintegral_add_left hA]
  rw [← add_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hpx : Measurable fun x : Vel d =>
      ‖((max (f (x + z)) 0 : ℝ) : ℂ) - (max (f x) 0 : ℝ)‖ₑ ^ 2 := by fun_prop
  rw [mul_add, ← lintegral_const_mul _ hpx, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (hpx.const_mul _)]
  exact lintegral_mono fun x => enorm_sub_sq_le_posPart_negPart _ _

/-- `fracFourierConst 3 s` is nonzero. -/
private theorem fracFourierConst_three_ne_zero (s : ℝ) : fracFourierConst 3 s ≠ 0 :=
  (fracFourierConst_pos (by norm_num) s).ne'

variable {s : ℝ} {f : Vel 3 → ℝ}

/-- **AMSY Lemma 2.2, positive part**: `E_s(f⁺) ≤ E_s(f)`, from `|f⁺(y) - f⁺(x)| ≤ |f(y) - f(x)|`
and the Gagliardo identity (2.9). -/
theorem velocityFrequencyEnergy_posPart_le (hs : s ∈ Ioo (0 : ℝ) 1) (hf : MemLp f 2 volume) :
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  have h := translationEnergy_mono (d := 3) (f := f) (g := fun v => max (f v) 0)
    (fun x y => abs_max_sub_max_le_abs _ _ _) s
  rw [translationEnergy_eq hf.pos_part, translationEnergy_eq hf] at h
  exact (ENNReal.mul_le_mul_iff_right (fracFourierConst_three_ne_zero s)
    (fracFourierConst_ne_top 3 hs.1 hs.2)).1 h

/-- **AMSY Lemma 2.2, negative part**: `E_s(f⁻) ≤ E_s(f)`. -/
theorem velocityFrequencyEnergy_negPart_le (hs : s ∈ Ioo (0 : ℝ) 1) (hf : MemLp f 2 volume) :
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  have h := translationEnergy_mono (d := 3) (f := f) (g := fun v => max (-f v) 0)
    (fun x y => by
      have := abs_max_sub_max_le_abs (-f x) (-f y) 0
      rwa [neg_sub_neg, abs_sub_comm (f y)] at this) s
  rw [translationEnergy_eq hf.neg_part, translationEnergy_eq hf] at h
  exact (ENNReal.mul_le_mul_iff_right (fracFourierConst_three_ne_zero s)
    (fracFourierConst_ne_top 3 hs.1 hs.2)).1 h

/-- **AMSY Lemma 2.2, recombination**: `E_s(f) ≤ 2 (E_s(f⁺) + E_s(f⁻))`, from
`|f(y) - f(x)|² ≤ 2 |f⁺(y) - f⁺(x)|² + 2 |f⁻(y) - f⁻(x)|²` and (2.9). -/
theorem velocityFrequencyEnergy_le_two_mul_posPart_add_negPart (hs : s ∈ Ioo (0 : ℝ) 1)
    (hfm : Measurable f) (hf : MemLp f 2 volume) :
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
      2 * (velocityFrequencyEnergy s
          ⇑(𝓕 (realL2 hf.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3))) +
        velocityFrequencyEnergy s
          ⇑(𝓕 (realL2 hf.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3)))) := by
  have h := translationEnergy_le_two_mul hfm s
  rw [translationEnergy_eq hf, translationEnergy_eq hf.pos_part,
    translationEnergy_eq hf.neg_part, ← mul_add, mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right (fracFourierConst_three_ne_zero s)
    (fracFourierConst_ne_top 3 hs.1 hs.2)).1 h

/-- If `f` is measurable, then `(∫⁻ v, ‖max (f v) 0‖ₑ ^ 2) + (∫⁻ v, ‖max (-f v) 0‖ₑ ^ 2)` is the
integral `∫⁻ v, ‖f v‖ₑ ^ 2`. -/
private theorem lintegral_sq_posPart_add_negPart (f : Vel 3 → ℝ) (hfm : Measurable f) :
    (∫⁻ v, ‖max (f v) 0‖ₑ ^ 2) + (∫⁻ v, ‖max (-f v) 0‖ₑ ^ 2) = ∫⁻ v, ‖f v‖ₑ ^ 2 := by
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun v => ?_
  rcases le_total 0 (f v) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), enorm_zero]; simp
  · rw [max_eq_right h, max_eq_left (by linarith), enorm_zero, enorm_neg]; simp

/-- **AMSY Lemma 2.2** (2.8): `½ ‖f‖²_{H^s} ≤ ‖f⁺‖²_{H^s} + ‖f⁻‖²_{H^s} ≤ 2 ‖f‖²_{H^s}`, with
`‖f‖²_{H^s} = ‖f‖²_{L²} + ∫ |ξ|^{2s} |f̂|²`. -/
theorem sobolevEnergy_posPart_add_negPart_bounds (hs : s ∈ Ioo (0 : ℝ) 1) (hfm : Measurable f)
    (hf : MemLp f 2 volume) :
    (1 / 2 : ℝ≥0∞) * sobolevEnergy s hf ≤
        sobolevEnergy s hf.pos_part + sobolevEnergy s hf.neg_part ∧
      sobolevEnergy s hf.pos_part + sobolevEnergy s hf.neg_part ≤ 2 * sobolevEnergy s hf := by
  have hL := lintegral_sq_posPart_add_negPart f hfm
  have hE := velocityFrequencyEnergy_le_two_mul_posPart_add_negPart hs hfm hf
  have hp := velocityFrequencyEnergy_posPart_le hs hf
  have hn := velocityFrequencyEnergy_negPart_le hs hf
  unfold sobolevEnergy
  set L := ∫⁻ v, ‖f v‖ₑ ^ 2
  set Lp' := ∫⁻ v, ‖max (f v) 0‖ₑ ^ 2
  set Ln := ∫⁻ v, ‖max (-f v) 0‖ₑ ^ 2
  set E := velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel 3)))
  set Ep := velocityFrequencyEnergy s
    ⇑(𝓕 (realL2 hf.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3)))
  set En := velocityFrequencyEnergy s
    ⇑(𝓕 (realL2 hf.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3)))
  have hsum : Lp' + Ep + (Ln + En) = L + (Ep + En) := by rw [← hL]; ring
  rw [hsum]
  constructor
  · calc (1 / 2 : ℝ≥0∞) * (L + E) ≤ (1 / 2 : ℝ≥0∞) * (L + 2 * (Ep + En)) := by gcongr
      _ = (1 / 2 : ℝ≥0∞) * L + (Ep + En) := by
          rw [mul_add, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ L + (Ep + En) := by gcongr; exact mul_le_of_le_one_left (zero_le) (by norm_num)
  · calc L + (Ep + En) ≤ L + (E + E) := by gcongr
      _ = (L + E) + E := (add_assoc _ _ _).symm
      _ ≤ (L + E) + (L + E) := by gcongr; exact le_add_self
      _ = 2 * (L + E) := (two_mul _).symm

end KineticTheory.Boltzmann.AMSY
