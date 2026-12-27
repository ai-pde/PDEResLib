import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier

/-!
# Preliminaries for the harmonic extension: the half-space `E × (0, ∞)` and Fourier tools on `E`

Let `E` be a finite-dimensional real inner-product space with Lebesgue measure. Points of the
Euclidean space `E ⊕ ℝ` are `WithLp 2 (E × ℝ)`, written `(x, z)`; the upper half-space is
`{(x, z) : z > 0}` (`PDEResLib.Laplace.upperHalfSpace E` in
`PDE/ClassicalPDE/Elliptic/Laplace/HalfSpace/Reflection.lean`, which is definitionally the set used
below).

## Main definitions

* `PDEResLib.dirDerivSymbol ξ v a c = 2πi⟪v_x, ξ⟫ a + v_z c`: if `û(ξ, z)` is the Fourier transform
  of `u(·, z)` in `x` and `c = ∂_z û`, this is the Fourier transform of the directional derivative
  `∂_v u` (`fourier_fderiv_apply_slice` in `Extension/Slices.lean`).

## Main results

* `sum_dirDerivSymbol_mul_conj`: summed over an orthonormal basis of `E ⊕ ℝ`,
  `∑ᵢ σᵢ(a, c) conj σᵢ(a', c') = 4π²‖ξ‖² a conj a' + c conj c'`; `sum_enorm_dirDerivSymbol_sq`.
* `enorm_sq_eq_sum_enorm_apply_sq`, `inner_gradient_eq_sum`: `‖L‖² = ∑ᵢ |L bᵢ|²` and
  `⟪∇f, ∇g⟫ = ∑ᵢ ∂_{bᵢ} f ∂_{bᵢ} g` for an orthonormal basis `b` of any real inner-product space.
* `lintegral_upperHalfSpace`, `integral_upperHalfSpace`: Fubini on `{z > 0}`.
* `integrable_norm_pow_mul_exp_neg`: `‖ξ‖ᵏ e^{-a‖ξ‖}` is integrable for every additive Haar measure.
* `lintegral_enorm_fourierInv_sq_of_integrable`, `lintegral_enorm_fourier_sq_of_integrable`,
  `integral_fourierInv_mul_conj`: Plancherel and Parseval for integrable functions (both sides of
  Plancherel may be infinite; for `L²` elements see `lintegral_enorm_fourier_sq` in
  `Sobolev/Bessel/Identification/WeakDeriv.lean`).

## Implementation notes

* The half-space is written as the set `{p | 0 < (WithLp.ofLp p).2}` rather than through
  `upperHalfSpace E`, so that this file does not depend on the Laplace half-space files; the two
  are definitionally equal.
* Plancherel for integrable functions comes from the Toolkit
  (`ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable`), which does not use the Sobolev layer.
-/

open MeasureTheory FourierTransform Complex
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Directional derivatives on the Fourier side -/

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fourier symbol of the directional derivative `∂_v` on `E ⊕ ℝ`, acting on the pair
`(û, ∂_z û) = (a, c)` of a partial Fourier transform in `x` and its `z`-derivative:
`2πi⟪v_x, ξ⟫ a + v_z c`. -/
def dirDerivSymbol (ξ : E) (v : WithLp 2 (E × ℝ)) (a c : ℂ) : ℂ :=
  2 * Real.pi * I * ⟪(WithLp.ofLp v).1, ξ⟫ * a + (WithLp.ofLp v).2 * c

/-- **The symbol identity**: for an orthonormal basis `b` of `E ⊕ ℝ`,
`∑ᵢ σᵢ(a, c) conj σᵢ(a', c') = 4π²‖ξ‖² a conj a' + c conj c'`, where `σᵢ = dirDerivSymbol ξ bᵢ`. -/
theorem sum_dirDerivSymbol_mul_conj {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (E × ℝ))) (ξ : E) (a c a' c' : ℂ) :
    ∑ i, dirDerivSymbol ξ (b i) a c * starRingEnd ℂ (dirDerivSymbol ξ (b i) a' c') =
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * a * starRingEnd ℂ a' + c * starRingEnd ℂ c' := by
  set e₁ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (ξ, 0)
  set e₂ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, 1)
  have h₁ : ∀ v : WithLp 2 (E × ℝ), ⟪(WithLp.ofLp v).1, ξ⟫ = ⟪v, e₁⟫ :=
    fun v => by simp [e₁, WithLp.prod_inner_apply]
  have h₂ : ∀ v : WithLp 2 (E × ℝ), (WithLp.ofLp v).2 = ⟪v, e₂⟫ :=
    fun v => by simp [e₂, WithLp.prod_inner_apply]
  have key : ∀ i, dirDerivSymbol ξ (b i) a c * starRingEnd ℂ (dirDerivSymbol ξ (b i) a' c') =
      ((⟪e₁, b i⟫ * ⟪b i, e₁⟫ : ℝ) : ℂ) * (4 * Real.pi ^ 2 * a * starRingEnd ℂ a') +
      ((⟪e₁, b i⟫ * ⟪b i, e₂⟫ : ℝ) : ℂ) *
        (2 * Real.pi * I * a * starRingEnd ℂ c' - 2 * Real.pi * I * c * starRingEnd ℂ a') +
      ((⟪e₂, b i⟫ * ⟪b i, e₂⟫ : ℝ) : ℂ) * (c * starRingEnd ℂ c') := fun i => by
    simp only [dirDerivSymbol, h₁, h₂, map_add, map_mul, conj_ofReal, conj_I, map_ofNat]
    rw [real_inner_comm e₁, real_inner_comm e₂]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key, Finset.sum_add_distrib, ← Finset.sum_mul, ← ofReal_sum, b.sum_inner_mul_inner]
  have he₁ : ⟪e₁, e₁⟫ = ‖ξ‖ ^ 2 := by simp [e₁]
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by simp [e₁, e₂]
  have he₂ : ⟪e₂, e₂⟫ = 1 := by simp [e₂]
  rw [he₁, he₁₂, he₂]
  push_cast
  ring

/-- `∑ᵢ |σᵢ(a, c)|² = 4π²‖ξ‖² |a|² + |c|²` for an orthonormal basis of `E ⊕ ℝ`. -/
theorem sum_enorm_dirDerivSymbol_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (E × ℝ))) (ξ : E) (a c : ℂ) :
    ∑ i, ‖dirDerivSymbol ξ (b i) a c‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖a‖ₑ ^ 2 + ‖c‖ₑ ^ 2 := by
  have hsq : ∀ w : ℂ, ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := fun w => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h := congrArg Complex.re (sum_dirDerivSymbol_mul_conj b ξ a c a c)
  simp only [mul_conj, re_sum, ofReal_re, add_re, mul_assoc, re_ofReal_mul,
    normSq_eq_norm_sq] at h
  simp_rw [hsq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, h,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end Symbol

/-! ### Orthonormal-basis expansions of differentials -/

section Basis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- `‖L‖² = ∑ᵢ |L bᵢ|²` in `ℝ≥0∞` for a real linear functional `L` and an orthonormal basis `b`;
for `L = Df(p)` this is `|∇f(p)|² = ∑ᵢ (∂_{bᵢ} f(p))²`. -/
theorem enorm_sq_eq_sum_enorm_apply_sq (b : OrthonormalBasis ι ℝ V) (L : V →L[ℝ] ℝ) :
    ‖L‖ₑ ^ 2 = ∑ i, ‖L (b i)‖ₑ ^ 2 := by
  have h := b.norm_dual L
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- `⟪∇f, ∇g⟫ = ∑ᵢ ∂_{bᵢ} f ∂_{bᵢ} g` for an orthonormal basis `b`. -/
theorem inner_gradient_eq_sum [CompleteSpace V] (b : OrthonormalBasis ι ℝ V) (f g : V → ℝ)
    (p : V) : ⟪gradient f p, gradient g p⟫ = ∑ i, fderiv ℝ f p (b i) * fderiv ℝ g p (b i) := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm _ (b i), gradient, gradient, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]

end Basis

/-! ### Fubini on the half-space -/

/-- The coordinates `(x, z) ↦ (x, z)` of `E × ℝ` map `E × (0, ∞)` onto the upper half-space. -/
private theorem toLp_preimage_upperHalfSpace {E : Type*} :
    (fun q : E × ℝ => WithLp.toLp 2 q) ⁻¹' {p : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp p).2} =
      Set.univ ×ˢ Set.Ioi 0 := by
  ext q; simp

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Tonelli on the upper half-space**: `∫⁻_{z > 0} f = ∫⁻_{z > 0} ∫⁻_x f(x, z)` for `f`
a.e.-measurable on the half-space. -/
theorem lintegral_upperHalfSpace {f : WithLp 2 (E × ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {p : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp p).2})) :
    ∫⁻ p in {p : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp p).2}, f p =
      ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ x, f (WithLp.toLp 2 (x, z)) := by
  have hT := WithLp.volume_preserving_toLp E ℝ
  have hE := (MeasurableEquiv.toLp 2 (E × ℝ)).measurableEmbedding
  have hR := hT.restrict_preimage_emb hE {p : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp p).2}
  rw [← hT.setLIntegral_comp_preimage_emb hE]
  have hg := AEMeasurable.comp_quasiMeasurePreserving hf hR.quasiMeasurePreserving
  rw [toLp_preimage_upperHalfSpace, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hg ⊢
  exact lintegral_prod_symm (fun q => f (WithLp.toLp 2 q)) hg

/-- **Fubini on the upper half-space**: `∫_{z > 0} f = ∫_{z > 0} ∫_x f(x, z)` for `f` integrable
on the half-space, with values in any Banach space. -/
theorem integral_upperHalfSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : WithLp 2 (E × ℝ) → G}
    (hf : IntegrableOn f {p | 0 < (WithLp.ofLp p).2}) :
    ∫ p in {p : WithLp 2 (E × ℝ) | 0 < (WithLp.ofLp p).2}, f p =
      ∫ z in Set.Ioi (0 : ℝ), ∫ x, f (WithLp.toLp 2 (x, z)) := by
  have hT := WithLp.volume_preserving_toLp E ℝ
  have hE := (MeasurableEquiv.toLp 2 (E × ℝ)).measurableEmbedding
  have hi := ((hT.restrict_preimage_emb hE _).integrable_comp_emb hE).mpr hf
  rw [← hT.setIntegral_preimage_emb hE]
  rw [toLp_preimage_upperHalfSpace, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi ⊢
  exact integral_prod_symm _ hi

end HalfSpace

/-! ### Exponential decay -/

/-- `tᵏ e^{-at} ≤ k! / aᵏ` for `t ≥ 0` and `a > 0`. -/
theorem pow_mul_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (k : ℕ) :
    t ^ k * Real.exp (-(a * t)) ≤ k.factorial / a ^ k := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le ht) k
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (pow_pos ha k)]
  calc t ^ k * Real.exp (-(a * t)) * a ^ k = (a * t) ^ k * Real.exp (-(a * t)) := by ring
    _ ≤ Real.exp (a * t) * k.factorial * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = k.factorial := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]

/-- `‖ξ‖ᵏ e^{-a‖ξ‖}` is integrable for `a > 0`, on any finite-dimensional real normed space with
any additive Haar measure. -/
theorem integrable_norm_pow_mul_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun ξ : E => ‖ξ‖ ^ k * Real.exp (-(a * ‖ξ‖))) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Integrable.of_finite
  · refine (integrable_fun_norm_addHaar μ (f := fun y : ℝ => y ^ k * Real.exp (-(a * y)))).mpr ?_
    set n := Module.finrank ℝ E - 1
    have hn : (-1 : ℝ) < ((n + k : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + k)]
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hn le_rfl ha
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, smul_eq_mul, pow_add, neg_mul]
    ring

/-! ### Plancherel and Parseval for integrable functions -/

section Plancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Plancherel** for the inverse Fourier transform of an integrable function:
`∫⁻ |𝓕⁻H|² = ∫⁻ |H|²` (both sides may be infinite). -/
theorem lintegral_enorm_fourierInv_sq_of_integrable {H : E → ℂ} (hH : Integrable H) :
    ∫⁻ x, ‖𝓕⁻ H x‖ₑ ^ 2 = ∫⁻ ξ, ‖H ξ‖ₑ ^ 2 := by
  have h := ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable hH
  rw [_root_.Library.ConvolutionL2.eLpNorm_two_eq_of_aestronglyMeasurable
      (FourierL2.continuous_fourierInv_of_integrable hH).aestronglyMeasurable,
    _root_.Library.ConvolutionL2.eLpNorm_two_eq_of_aestronglyMeasurable hH.aestronglyMeasurable] at h
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  have := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) h
  simp only [h2, ENNReal.rpow_two] at this
  exact this

/-- **Plancherel** for the Fourier transform of an integrable function:
`∫⁻ |𝓕H|² = ∫⁻ |H|²` (both sides may be infinite). -/
theorem lintegral_enorm_fourier_sq_of_integrable {H : E → ℂ} (hH : Integrable H) :
    ∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2 = ∫⁻ x, ‖H x‖ₑ ^ 2 := by
  have hneg : MeasurePreserving (fun x : E => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hG : Integrable (fun x : E => H (-x)) :=
    (hneg.integrable_comp_emb (MeasurableEquiv.neg E).measurableEmbedding).mpr hH
  have e : 𝓕 H = 𝓕⁻ (fun x : E => H (-x)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    simp only [neg_neg]
  rw [e, lintegral_enorm_fourierInv_sq_of_integrable hG]
  exact hneg.lintegral_comp_emb (MeasurableEquiv.neg E).measurableEmbedding
    (fun x => ‖H x‖ₑ ^ 2)

/-- **Parseval**: `∫ 𝓕⁻H · conj f = ∫ H · conj (𝓕 f)` for integrable `H, f`. -/
theorem integral_fourierInv_mul_conj {H f : E → ℂ} (hH : Integrable H) (hf : Integrable f) :
    ∫ x, 𝓕⁻ H x * starRingEnd ℂ (f x) = ∫ ξ, H ξ * starRingEnd ℂ (𝓕 f ξ) := by
  have hconj : 𝓕⁻ (fun x => starRingEnd ℂ (f x)) = fun ξ => starRingEnd ℂ (𝓕 f ξ) := by
    funext ξ
    rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
      AddChar.map_neg_eq_inv, inv_inv]
  have h := FourierL2.integral_fourierInv_mul_eq hH
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf)
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at h
  rw [h, hconj]

end Plancherel

end PDEResLib
