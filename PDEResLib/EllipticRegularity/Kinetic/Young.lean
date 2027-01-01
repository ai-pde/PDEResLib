import PDEResLib.EllipticRegularity.Kinetic.KernelConvolution
import PDEResLib.EllipticRegularity.Kinetic.MaximalInequality

/-!
# Young's inequality for the kinetic convolution

Imbert, *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations*,
Lemma 4.2.8. On `ℝ^{1+2d}` with the Galilean group law
`z₀ ∘ z = (t₀ + t, x₀ + x + t v₀, v₀ + v)`, the **kinetic convolution** is

  `(f ⋆_kin g)(z) = ∫ f(ζ⁻¹ ∘ z) g(ζ) dζ`,
  `ζ⁻¹ ∘ z = (t − s, x − y − (t − s) w, v − w)` for `z = (t, x, v)`, `ζ = (s, y, w)`

(`kconv`, `kdiff`), and `(f ⋆_kin m)(z) = ∫ f(ζ⁻¹ ∘ z) dm(ζ)` for a measure `m` (`kconvMeasure`).

## Main results

* `isKernel_kdiff` — `(z, ζ) ↦ ζ⁻¹ ∘ z` is a convolution kernel for Lebesgue measure: both
  `ζ ↦ ζ⁻¹ ∘ z` and `z ↦ ζ⁻¹ ∘ z` preserve the measure (the group is unimodular).
* **Lemma 4.2.8 (i)** `eLpNorm_kconv_le` — for `p, q ∈ [1, ∞]` and `1 + 1/r = 1/p + 1/q`,
  `‖f ⋆_kin g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}`.
* **Lemma 4.2.8 (ii)**, strong part `eLpNorm_kconvMeasure_le` — for a finite measure `m` and
  `p ∈ [1, ∞]`, `‖f ⋆_kin m‖_{L^p} ≤ ‖f‖_{L^p} ‖m‖`.
* **Lemma 4.2.8 (ii)**, weak part `wnorm_kconvMeasure_le` — for `1 < p < ∞`,
  `‖g ⋆_kin m‖_{L^{p,weak}} ≤ (p/(p−1)) ‖g‖_{L^{p,weak}} ‖m‖`.

**Correction to the book.** Lemma 4.2.8(ii) states the weak bound with constant `1`. That is
false, because the weak quasinorm `sup_α α |{|g| > α}|^{1/p}` (`WeakLp.wnorm`) is not a norm.
Take `g(t, x, v) = |x₁|^{−1/2} 1_B(t, x', v)` and `m = (δ₀ + δ_{(0, e₁, 0)})/2`. The element
`(0, e₁, 0)` acts by `x`-translation, and the problem reduces to `ℝ`. There `|x|^{−1/2}` has weak
`L²` quasinorm `√2`, while `(|x|^{−1/2} + |x − 1|^{−1/2})/2` exceeds `√2` on a set of measure
`> 1.53` (so its quasinorm is `≥ 1.75`). The constant `p/(p−1)` is the standard one, obtained by
passing through the normable functional `sup_E |E|^{1/p−1} ∫_E |g|`.

The proofs are in `KernelConvolution.lean`, for any measure-preserving kernel.

## References

* C. Imbert, *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations*,
  arXiv:2601.15238, Lemma 4.2.8.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- Lebesgue measure on phase space is an additive Haar measure (product of Haar measures). -/
instance : (volume : Measure (Phase d)).IsAddHaarMeasure := by
  have :
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) volume
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))

/-- Lebesgue measure on phase space is invariant under `z ↦ −z`. -/
instance : (volume : Measure (Phase d)).IsNegInvariant :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume

/-- `ζ⁻¹ ∘ z = (t − s, x − y − (t − s) w, v − w)` for `z = (t, x, v)`, `ζ = (s, y, w)`. -/
def kdiff (z ζ : Phase d) : Phase d :=
  (z.1 - ζ.1, z.2.1 - ζ.2.1 - (z.1 - ζ.1) • ζ.2.2, z.2.2 - ζ.2.2)

/-- The kinetic difference is jointly continuous in the two phase points. -/
theorem continuous_kdiff : Continuous fun q : Phase d × Phase d ↦ kdiff q.1 q.2 := by
  unfold kdiff; fun_prop

/-- The shear `(y, w) ↦ (y + c w, w)` of `ℝᵈ × ℝᵈ` preserves Lebesgue measure. -/
theorem measurePreserving_fiberShear (c : ℝ) :
    MeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (q.1 + c • q.2, q.2))
      (volume.prod volume) (volume.prod volume) := by
  have hψ : MeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (q.1, q.2 + c • q.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (w y : EuclideanSpace ℝ (Fin d)) ↦ y + c • w) (by fun_prop)
      (Filter.Eventually.of_forall fun w ↦ map_add_right_eq_self volume (c • w))
  exact Measure.measurePreserving_swap.comp (hψ.comp Measure.measurePreserving_swap)

/-- For fixed `z`, `ζ ↦ ζ⁻¹ ∘ z` preserves Lebesgue measure. -/
theorem measurePreserving_kdiff_left (z : Phase d) :
    MeasurePreserving (kdiff z) volume volume := by
  -- `ζ ↦ (s, y + (t − s) w, w)` followed by `q ↦ z − q`
  have hS : MeasurePreserving
      (fun ζ : Phase d ↦ (ζ.1, ζ.2.1 + (z.1 - ζ.1) • ζ.2.2, ζ.2.2))
      (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (s : ℝ) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (q.1 + (z.1 - s) • q.2, q.2)) (by fun_prop)
      (Filter.Eventually.of_forall fun s ↦ (measurePreserving_fiberShear (z.1 - s)).map_eq)
  have hA : MeasurePreserving (fun q : Phase d ↦ z - q) volume volume :=
    Measure.measurePreserving_sub_left volume z
  have heq : kdiff z = (fun q : Phase d ↦ z - q) ∘
      (fun ζ : Phase d ↦ (ζ.1, ζ.2.1 + (z.1 - ζ.1) • ζ.2.2, ζ.2.2)) := by
    funext ζ
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change z.2.1 - ζ.2.1 - (z.1 - ζ.1) • ζ.2.2 = z.2.1 - (ζ.2.1 + (z.1 - ζ.1) • ζ.2.2)
    rw [sub_add_eq_sub_sub]
  rw [heq]
  exact hA.comp hS

/-- For fixed `ζ`, `z ↦ ζ⁻¹ ∘ z` preserves Lebesgue measure. -/
theorem measurePreserving_kdiff_right (ζ : Phase d) :
    MeasurePreserving (fun z : Phase d ↦ kdiff z ζ) volume volume := by
  have hT : MeasurePreserving (fun z : Phase d ↦ z - ζ) volume volume :=
    measurePreserving_sub_right volume ζ
  have hG := measurePreserving_galileanShear (volume : Measure (EuclideanSpace ℝ (Fin d))) 0
    (-ζ.2.2)
  have heq : (fun z : Phase d ↦ kdiff z ζ) = galileanShear 0 (-ζ.2.2) ∘ fun z ↦ z - ζ := by
    funext z
    simp only [kdiff, Function.comp_apply, Prod.fst_sub, Prod.snd_sub, galileanShear_apply,
      sub_zero, smul_neg, ← sub_eq_add_neg]
  rw [heq]
  exact hG.comp hT

/-- The Galilean law `(z, ζ) ↦ ζ⁻¹ ∘ z` is a convolution kernel for Lebesgue measure. -/
theorem isKernel_kdiff : KernelConvolution.IsKernel (volume : Measure (Phase d)) kdiff where
  measurable := continuous_kdiff.measurable
  left := measurePreserving_kdiff_left
  right := measurePreserving_kdiff_right

/-- The **kinetic convolution** `(f ⋆_kin g)(z) = ∫ f(ζ⁻¹ ∘ z) g(ζ) dζ` (see `kconv_apply`). -/
def kconv (f g : Phase d → ℝ) : Phase d → ℝ :=
  KernelConvolution.conv volume kdiff g f

/-- Kinetic convolution integrates the product of a kinetic translate of `f` and the function `g`.
-/
theorem kconv_apply (f g : Phase d → ℝ) (z : Phase d) :
    kconv f g z = ∫ ζ, f (kdiff z ζ) * g ζ := by
  simp only [kconv, KernelConvolution.conv, mul_comm]

/-- The kinetic convolution with a measure, `(f ⋆_kin m)(z) = ∫ f(ζ⁻¹ ∘ z) dm(ζ)`. -/
def kconvMeasure (f : Phase d → ℝ) (m : Measure (Phase d)) : Phase d → ℝ :=
  KernelConvolution.convMeasure kdiff f m

/-- **Young's inequality for the kinetic convolution** (Imbert, Lemma 4.2.8 (i)): for
`p, q ∈ [1, ∞]` and `1 + 1/r = 1/p + 1/q`, `‖f ⋆_kin g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem eLpNorm_kconv_le {f g : Phase d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹) :
    eLpNorm (kconv f g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  rw [mul_comm]
  exact KernelConvolution.eLpNorm_conv_le_of_inv_add_inv isKernel_kdiff hg hf hp hq hpqr.symm

/-- **Kinetic convolution with a finite measure** (Imbert, Lemma 4.2.8 (ii), strong part): for
`p ∈ [1, ∞]`, `‖f ⋆_kin m‖_{L^p} ≤ ‖f‖_{L^p} ‖m‖`. -/
theorem eLpNorm_kconvMeasure_le {m : Measure (Phase d)} [IsFiniteMeasure m] {f : Phase d → ℝ}
    (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (kconvMeasure f m) p volume ≤ eLpNorm f p volume * m univ :=
  KernelConvolution.eLpNorm_convMeasure_le isKernel_kdiff hf hp

/-- **Weak-type bound for the kinetic convolution with a finite measure** (Imbert,
Lemma 4.2.8 (ii), weak part, with the correct constant): for `1 < p < ∞`,
`‖g ⋆_kin m‖_{L^{p,weak}} ≤ (p/(p−1)) ‖g‖_{L^{p,weak}} ‖m‖`. The book's constant `1` is false;
see the module docstring. -/
theorem wnorm_kconvMeasure_le {m : Measure (Phase d)} [IsFiniteMeasure m] {g : Phase d → ℝ}
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 1 < p) :
    WeakLp.wnorm (kconvMeasure g m) p volume ≤
      ENNReal.ofReal (p / (p - 1)) * WeakLp.wnorm g p volume * m univ :=
  KernelConvolution.wnorm_convMeasure_le isKernel_kdiff hg hp

end EllipticRegularity.Kinetic
