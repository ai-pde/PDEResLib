import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.L2.FourierMultiplierL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Fourier multipliers on `L²` as bounded operators: linearity, composition, adjoints

Building on `FourierMultiplierL2` (`multiplier s g = 𝓕⁻ (s.m · 𝓕 g)` on `Lp ℂ 2 (volume : Measure V)`
for a bounded measurable symbol `s`), we record

* symbol algebra: `BoundedSymbol.conjSymbol`, `BoundedSymbol.mul`;
* linearity of `mulL2` and `multiplier` (`mulL2_add`, `mulL2_smul`, `multiplier_add`,
  `multiplier_smul`) and the operator bound `‖T_m g‖ ≤ ‖m‖_∞ ‖g‖` (`norm_multiplier_le`);
* the bounded operators `mulL2CLM s`, `multiplierCLM s : L² →L[ℂ] L²`;
* composition `T_{m₁} (T_{m₂} g) = T_{m₁ m₂} g` (`multiplier_multiplier`);
* the inner-product identity `⟪T_m f, g⟫ = ⟪f, T_{conj m} g⟫` (`inner_multiplier_left`) and hence
  the **adjoint formula** `(multiplierCLM s)† = multiplierCLM s.conjSymbol` (`adjoint_multiplierCLM`);
* **unimodular symbols** give isometries: `‖T_m g‖ = ‖g‖` when `|m| = 1` (`norm_multiplier_of_norm_eq_one`).

These are the abstract facts behind "`S(t)` is unitary, `S(t)S(s) = S(t+s)` and `S(t)* = S(−t)`"
for the propagators `S(t) = 𝓕⁻ e^{−itω(ξ)} 𝓕` of constant-coefficient dispersive equations.
-/

open MeasureTheory
open scoped FourierTransform ENNReal ComplexConjugate ComplexInnerProductSpace

noncomputable section

namespace FourierMultiplierL2

namespace BoundedSymbol

variable {V : Type*} [MeasurableSpace V]

/-- The complex conjugate symbol. -/
def conjSymbol (s : BoundedSymbol V) : BoundedSymbol V where
  m := fun x ↦ conj (s.m x)
  measurable := Complex.continuous_conj.measurable.comp s.measurable
  bound := s.bound
  norm_le := fun x ↦ by rw [Complex.norm_conj]; exact s.norm_le x

/-- `s.conjSymbol.m x` equals `starRingEnd ℂ (s.m x)`. -/
@[simp] lemma conjSymbol_m (s : BoundedSymbol V) (x : V) : s.conjSymbol.m x = starRingEnd ℂ (s.m x) := rfl

/-- The product of two symbols. -/
def mul (s₁ s₂ : BoundedSymbol V) : BoundedSymbol V where
  m := fun x ↦ s₁.m x * s₂.m x
  measurable := s₁.measurable.mul s₂.measurable
  bound := s₁.bound * s₂.bound
  norm_le := fun x ↦ by
    rw [norm_mul]
    exact mul_le_mul (s₁.norm_le x) (s₂.norm_le x) (norm_nonneg _)
      ((norm_nonneg _).trans (s₁.norm_le x))

/-- `(s₁.mul s₂).m x` equals `s₁.m x * s₂.m x`. -/
@[simp] lemma mul_m (s₁ s₂ : BoundedSymbol V) (x : V) : (s₁.mul s₂).m x = s₁.m x * s₂.m x := rfl

end BoundedSymbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Linearity and boundedness of `mulL2` -/

/-- `mulL2 s` preserves addition. -/
theorem mulL2_add (s : BoundedSymbol V) (f g : Lp ℂ 2 (volume : Measure V)) :
    mulL2 s (f + g) = mulL2 s f + mulL2 s g := by
  refine Lp.ext ?_
  have h1 := coeFn_mulL2 s (f + g)
  have h2 := coeFn_mulL2 s f
  have h3 := coeFn_mulL2 s g
  have h4 := Lp.coeFn_add (mulL2 s f) (mulL2 s g)
  have h5 := Lp.coeFn_add f g
  filter_upwards [h1, h2, h3, h4, h5] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]

/-- `mulL2 s` preserves scalar multiplication. -/
theorem mulL2_smul (s : BoundedSymbol V) (c : ℂ) (g : Lp ℂ 2 (volume : Measure V)) :
    mulL2 s (c • g) = c • mulL2 s g := by
  refine Lp.ext ?_
  have h1 := coeFn_mulL2 s (c • g)
  have h2 := coeFn_mulL2 s g
  have h4 := Lp.coeFn_smul c (mulL2 s g)
  have h5 := Lp.coeFn_smul c g
  filter_upwards [h1, h2, h4, h5] with x h1 h2 h4 h5
  rw [h1, h4, Pi.smul_apply, h2, h5, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- `‖m · g‖ ≤ ‖m‖_∞ ‖g‖`. -/
theorem norm_mulL2_le (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ‖mulL2 s g‖ ≤ s.bound * ‖g‖ := by
  have hb : 0 ≤ s.bound := s.bound_nonneg
  have hsq : ‖mulL2 s g‖ ^ 2 ≤ (s.bound * ‖g‖) ^ 2 := by
    rw [norm_mulL2_sq, mul_pow, norm_sq_eq_integral, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ by positivity)
      ((Lp.memLp g).integrable_norm_pow two_ne_zero |>.const_mul _)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have := s.norm_le x
    have h0 := norm_nonneg (s.m x)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 this 2) (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Multiplication by a bounded symbol as a bounded operator on `L²`. -/
def mulL2CLM (s : BoundedSymbol V) : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LinearMap.mkContinuous
    { toFun := mulL2 s
      map_add' := mulL2_add s
      map_smul' := mulL2_smul s } s.bound (norm_mulL2_le s)

/-- `mulL2CLM s g` equals `mulL2 s g`. -/
@[simp] lemma mulL2CLM_apply (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    mulL2CLM s g = mulL2 s g := rfl

/-- `mulL2 s₁ (mulL2 s₂ g)` equals `mulL2 (s₁.mul s₂) g`. -/
theorem mulL2_mulL2 (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    mulL2 s₁ (mulL2 s₂ g) = mulL2 (s₁.mul s₂) g := by
  refine Lp.ext ?_
  have h1 := coeFn_mulL2 s₁ (mulL2 s₂ g)
  have h2 := coeFn_mulL2 s₂ g
  have h3 := coeFn_mulL2 (s₁.mul s₂) g
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  rw [h1, h2, h3, BoundedSymbol.mul_m, mul_assoc]

/-! ### Linearity, boundedness and composition of `multiplier` -/

/-- `multiplier s` preserves addition. -/
theorem multiplier_add (s : BoundedSymbol V) (f g : Lp ℂ 2 (volume : Measure V)) :
    multiplier s (f + g) = multiplier s f + multiplier s g := by
  unfold multiplier
  rw [FourierTransform.fourier_add, mulL2_add, FourierTransform.fourierInv_add]

/-- `multiplier s` preserves scalar multiplication. -/
theorem multiplier_smul (s : BoundedSymbol V) (c : ℂ) (g : Lp ℂ 2 (volume : Measure V)) :
    multiplier s (c • g) = c • multiplier s g := by
  unfold multiplier
  rw [FourierTransform.fourier_smul, mulL2_smul, FourierTransform.fourierInv_smul]

/-- `‖T_m g‖ ≤ ‖m‖_∞ ‖g‖`. -/
theorem norm_multiplier_le (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ‖multiplier s g‖ ≤ s.bound * ‖g‖ := by
  unfold multiplier
  have h : ‖(𝓕⁻ (mulL2 s (𝓕 g)) : Lp ℂ 2 (volume : Measure V))‖ = ‖mulL2 s (𝓕 g)‖ :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
  rw [h, ← Lp.norm_fourier_eq g]
  exact norm_mulL2_le s _

/-- The Fourier multiplier `T_m` as a bounded operator on `L²`. -/
def multiplierCLM (s : BoundedSymbol V) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LinearMap.mkContinuous
    { toFun := multiplier s
      map_add' := multiplier_add s
      map_smul' := multiplier_smul s } s.bound (norm_multiplier_le s)

/-- `multiplierCLM s g` equals `multiplier s g`. -/
@[simp] lemma multiplierCLM_apply (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    multiplierCLM s g = multiplier s g := rfl

/-- Composition of multipliers: `T_{m₁} (T_{m₂} g) = T_{m₁ m₂} g`. -/
theorem multiplier_multiplier (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    multiplier s₁ (multiplier s₂ g) = multiplier (s₁.mul s₂) g := by
  unfold multiplier
  rw [FourierTransform.fourier_fourierInv_eq, mulL2_mulL2]

/-- **Unimodular symbols act isometrically**: `‖T_m g‖ = ‖g‖` if `|m(ξ)| = 1` for all `ξ`. -/
theorem norm_multiplier_of_norm_eq_one (s : BoundedSymbol V) (hs : ∀ x, ‖s.m x‖ = 1)
    (g : Lp ℂ 2 (volume : Measure V)) : ‖multiplier s g‖ = ‖g‖ := by
  have h : ‖multiplier s g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_multiplier_sq, ← Lp.norm_fourier_eq g, norm_sq_eq_integral]
    refine congrArg (fun F : V → ℝ ↦ ∫ ξ, F ξ) (funext fun ξ ↦ ?_)
    rw [hs ξ, one_pow, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-! ### Adjoints -/

/-- `⟪m · f, g⟫ = ⟪f, conj m · g⟫` in `L²`. -/
theorem inner_mulL2_left (s : BoundedSymbol V) (f g : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ (mulL2 s f) g = inner ℂ f (mulL2 s.conjSymbol g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have h1 := coeFn_mulL2 s f
  have h2 := coeFn_mulL2 s.conjSymbol g
  filter_upwards [h1, h2] with x h1 h2
  rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, BoundedSymbol.conjSymbol_m, map_mul]
  ring

/-- `⟪T_m f, g⟫ = ⟪f, T_{conj m} g⟫` in `L²` (Plancherel). -/
theorem inner_multiplier_left (s : BoundedSymbol V) (f g : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ (multiplier s f) g = inner ℂ f (multiplier s.conjSymbol g) := by
  unfold multiplier
  have e1 : inner ℂ (𝓕⁻ (mulL2 s (𝓕 f)) : Lp ℂ 2 (volume : Measure V)) g =
      inner ℂ (mulL2 s (𝓕 f)) (𝓕 g : Lp ℂ 2 (volume : Measure V)) := by
    rw [← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  have e2 : inner ℂ f (𝓕⁻ (mulL2 s.conjSymbol (𝓕 g)) : Lp ℂ 2 (volume : Measure V)) =
      inner ℂ (𝓕 f : Lp ℂ 2 (volume : Measure V)) (mulL2 s.conjSymbol (𝓕 g)) := by
    rw [← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  rw [e1, e2, inner_mulL2_left]

/-- **Adjoint of a Fourier multiplier**: `(T_m)† = T_{conj m}`. -/
theorem adjoint_multiplierCLM (s : BoundedSymbol V) :
    ContinuousLinearMap.adjoint (multiplierCLM s) = multiplierCLM s.conjSymbol := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [multiplierCLM_apply, multiplierCLM_apply, inner_multiplier_left]
  congr 1
  exact multiplier_congr (funext fun x ↦ Complex.conj_conj _) g

end FourierMultiplierL2

end
