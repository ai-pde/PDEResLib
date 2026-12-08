import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Fourier characters: two-point Fourier transforms and `W^{2,∞}` bounds

Let `V` be a finite-dimensional real inner product space and `𝓕 f(ξ) = ∫ e^{−2πi⟪v, ξ⟫} f(v) dv`
(Mathlib's normalisation). This file computes the Fourier transform on `V × V`,
at the frequency `(a, b)`, of functions of the form `g(y) h(x)` and `g(y) h(x) k(x − y)`. These are
the two computations behind Bobylev's formula for the Boltzmann collision operator (Maxwellian and
general kinetic factor `k`, see `KineticTheory/Equations/Boltzmann/Bobylev`).

## Main statements

* `integral_integral_fourierChar_mul_mul`: `∫∫ e(−⟪x, a⟫ − ⟪y, b⟫) h(x) g(y) = 𝓕h(a) 𝓕g(b)`,
  for all `g, h` (no integrability is needed: both sides are products of Bochner integrals);
* `integral_prod_fourierChar_mul_mul_sub`: `∫∫ e(−⟪x, a⟫ − ⟪y, b⟫) g(y) k(x − y) =
  𝓕g(a + b) 𝓕k(a)` for integrable `g, k`;
* `integral_prod_fourierChar_mul_mul_mul_sub`: for integrable `g, k` and `h` integrable,
  continuous, with integrable Fourier transform,
  `∫∫ e(−⟪x, a⟫ − ⟪y, b⟫) g(y) h(x) k(x − y) = ∫ 𝓕g(η) 𝓕h(a + b − η) 𝓕k(η − b) dη`;
* `differentiable_fourierChar_neg_inner`, `norm_fderiv_fourierChar_neg_inner_le`,
  `lipschitzWith_fderiv_fourierChar_neg_inner`: the character `e_ξ(v) = e^{−2πi⟪v, ξ⟫}` lies in
  `W^{2,∞}`, with `‖De_ξ‖ ≤ 2π|ξ|` and `De_ξ` Lipschitz with constant `(2π|ξ|)²`.
-/

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `𝓕 f w` is the integral `∫ v, (𝐞 (-⟪v, w⟫) : ℂ) * f v`. -/
private theorem fourier_eq_integral_mul (f : V → ℂ) (w : V) :
    𝓕 f w = ∫ v, (𝐞 (-⟪v, w⟫) : ℂ) * f v := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]

/-- `(𝐞 (-(s + t)) : ℂ)` equals `(𝐞 (-s) : ℂ) * 𝐞 (-t)`. -/
private theorem fourierChar_neg_add (s t : ℝ) :
    (𝐞 (-(s + t)) : ℂ) = (𝐞 (-s) : ℂ) * 𝐞 (-t) := by
  rw [neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- The Fourier transform of a tensor product: `∫∫ e(−⟪x, a⟫ − ⟪y, b⟫) h(x) g(y) = 𝓕h(a) 𝓕g(b)`.
No integrability is needed. -/
theorem integral_integral_fourierChar_mul_mul (g h : V → ℂ) (a b : V) :
    ∫ x, ∫ y, (𝐞 (-(⟪x, a⟫ + ⟪y, b⟫)) : ℂ) * (h x * g y) = 𝓕 h a * 𝓕 g b := by
  have hx : ∀ x, ∫ y, (𝐞 (-(⟪x, a⟫ + ⟪y, b⟫)) : ℂ) * (h x * g y) =
      (𝐞 (-⟪x, a⟫) : ℂ) * h x * 𝓕 g b := fun x => by
    rw [fourier_eq_integral_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [fourierChar_neg_add]
    ring
  simp only [hx]
  rw [integral_mul_const, fourier_eq_integral_mul h]

/-- The Fourier transform on `V × V` of `(x, y) ↦ g(y) k(x − y)`:
`∫∫ e(−⟪x, a⟫ − ⟪y, b⟫) g(y) k(x − y) = 𝓕g(a + b) 𝓕k(a)`. -/
theorem integral_prod_fourierChar_mul_mul_sub {g k : V → ℂ} (hg : Integrable g)
    (hk : Integrable k) (a b : V) :
    ∫ p : V × V, (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ) * (g p.2 * k (p.1 - p.2))
      ∂(volume.prod volume) = 𝓕 g (a + b) * 𝓕 k a := by
  have hconv : Integrable (fun p : V × V => g p.2 * k (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hk
  have hint : Integrable (fun p : V × V =>
      (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ) * (g p.2 * k (p.1 - p.2))) (volume.prod volume) :=
    hconv.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun p => (Circle.norm_coe _).le)
  rw [integral_prod_symm _ hint]
  have hy : ∀ y, ∫ x, (𝐞 (-(⟪x, a⟫ + ⟪y, b⟫)) : ℂ) * (g y * k (x - y)) =
      (𝐞 (-⟪y, a + b⟫) : ℂ) * g y * 𝓕 k a := fun y => by
    rw [← integral_add_right_eq_self _ y, fourier_eq_integral_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [add_sub_cancel_right, inner_add_left, inner_add_right]
    have : -(⟪x, a⟫ + ⟪y, a⟫ + ⟪y, b⟫) = -⟪y, a⟫ + -⟪y, b⟫ + -⟪x, a⟫ := by ring
    rw [this, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.coe_mul,
      neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp only [hy]
  rw [integral_mul_const, fourier_eq_integral_mul g]

/-- The Fourier transform on `V × V` of `(x, y) ↦ g(y) h(x) k(x − y)`, for `g, k` integrable and
`h` integrable and continuous with integrable Fourier transform (so that `h = 𝓕⁻𝓕h`):
`∫∫ e(−⟪x, a⟫ − ⟪y, b⟫) g(y) h(x) k(x − y) = ∫ 𝓕g(η) 𝓕h(a + b − η) 𝓕k(η − b) dη`. -/
theorem integral_prod_fourierChar_mul_mul_mul_sub {g h k : V → ℂ} (hg : Integrable g)
    (hh : Integrable h) (hFh : Integrable (𝓕 h)) (hhc : Continuous h) (hk : Integrable k)
    (a b : V) :
    ∫ p : V × V, (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ) * (g p.2 * h p.1 * k (p.1 - p.2))
      ∂(volume.prod volume) = ∫ η, 𝓕 g η * 𝓕 h (a + b - η) * 𝓕 k (η - b) := by
  have hinv : ∀ x, h x = ∫ ζ, (𝐞 ⟪x, ζ⟫ : ℂ) * 𝓕 h ζ := fun x => by
    rw [← congrFun (hhc.fourierInv_fourier_eq hh hFh) x, Real.fourierInv_eq]
    simp only [Circle.smul_def, smul_eq_mul, real_inner_comm]
  set G : V × V → V → ℂ := fun p ζ =>
    𝓕 h ζ * ((𝐞 (-(⟪p.1, a - ζ⟫ + ⟪p.2, b⟫)) : ℂ) * (g p.2 * k (p.1 - p.2))) with hG
  have hp : ∀ p : V × V, (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ) * (g p.2 * h p.1 * k (p.1 - p.2)) =
      ∫ ζ, G p ζ := fun p => by
    rw [hinv p.1, mul_comm (g p.2), mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [hG]
    have : -(⟪p.1, a - ζ⟫ + ⟪p.2, b⟫) = -(⟪p.1, a⟫ + ⟪p.2, b⟫) + ⟪p.1, ζ⟫ := by
      rw [inner_sub_right]; ring
    rw [this, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hconv : Integrable (fun p : V × V => g p.2 * k (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hk
  have hGint : Integrable (Function.uncurry G) ((volume.prod volume).prod volume) := by
    have h1 := hconv.mul_prod hFh
    refine (h1.bdd_mul (c := 1) (f := fun q : (V × V) × V =>
      (𝐞 (-(⟪q.1.1, a - q.2⟫ + ⟪q.1.2, b⟫)) : ℂ)) (by fun_prop)
      (ae_of_all _ fun q => (Circle.norm_coe _).le)).congr (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hG]
    ring
  rw [integral_congr_ae (ae_of_all _ hp), integral_integral_swap hGint]
  have hζ : ∀ ζ, ∫ p : V × V, G p ζ ∂(volume.prod volume) =
      𝓕 h ζ * (𝓕 g (a - ζ + b) * 𝓕 k (a - ζ)) := fun ζ => by
    simp only [hG]
    rw [integral_const_mul, integral_prod_fourierChar_mul_mul_sub hg hk]
  simp only [hζ]
  rw [← integral_sub_left_eq_self _ volume (a + b)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only
  rw [show a - (a + b - η) + b = η by abel, show a - (a + b - η) = η - b by abel]
  ring

/-! ### The character `e_ξ` is in `W^{2,∞}` -/

section Character

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `fderiv ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) v y` equals `-2 * Real.pi * Complex.I * ⟪y, ξ⟫ * 𝐞
(-⟪v, ξ⟫)`. -/
private theorem fderiv_fourierChar_neg_inner_apply (ξ v y : W) :
    fderiv ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) v y =
      -2 * Real.pi * Complex.I * ⟪y, ξ⟫ * 𝐞 (-⟪v, ξ⟫) :=
  Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) v y ξ

/-- `(fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ))` is differentiable. -/
theorem differentiable_fourierChar_neg_inner (ξ : W) :
    Differentiable ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) :=
  Real.differentiable_fourierChar_neg_bilinear_left (innerSL ℝ) ξ

/-- The norm of `fderiv ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) v y` is bounded above by `2 * Real.pi *
‖ξ‖ * ‖y‖`. -/
private theorem norm_fderiv_fourierChar_neg_inner_apply_le (ξ v y : W) :
    ‖fderiv ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) v y‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖y‖ := by
  rw [fderiv_fourierChar_neg_inner_apply]
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have := abs_real_inner_le_norm y ξ
  nlinarith [Real.pi_pos]

/-- `‖De_ξ(v)‖ ≤ 2π|ξ|` for the character `e_ξ(v) = e^{−2πi⟪v, ξ⟫}`. -/
theorem norm_fderiv_fourierChar_neg_inner_le (ξ v : W) :
    ‖fderiv ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) v‖ ≤ 2 * Real.pi * ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_fderiv_fourierChar_neg_inner_apply_le ξ v)

/-- `De_ξ` is Lipschitz with constant `(2π|ξ|)²`. -/
theorem lipschitzWith_fderiv_fourierChar_neg_inner (ξ : W) :
    LipschitzWith (Real.toNNReal ((2 * Real.pi * ‖ξ‖) ^ 2))
      (fderiv ℝ (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ))) := by
  have hC : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  have hL : LipschitzWith (Real.toNNReal (2 * Real.pi * ‖ξ‖)) (fun v : W => (𝐞 (-⟪v, ξ⟫) : ℂ)) :=
    lipschitzWith_of_nnnorm_fderiv_le (differentiable_fourierChar_neg_inner ξ) fun v => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC]
      exact norm_fderiv_fourierChar_neg_inner_le ξ v
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hvw := hL.dist_le_mul v w
  rw [Real.coe_toNNReal _ hC, dist_eq_norm, dist_eq_norm] at hvw
  rw [sub_apply, fderiv_fourierChar_neg_inner_apply,
    fderiv_fourierChar_neg_inner_apply, ← mul_sub, norm_mul]
  have h1 : ‖-2 * Real.pi * Complex.I * (⟪y, ξ⟫ : ℂ)‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖y‖ := by
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have := abs_real_inner_le_norm y ξ
    nlinarith [Real.pi_pos]
  calc _ ≤ (2 * Real.pi * ‖ξ‖ * ‖y‖) * (2 * Real.pi * ‖ξ‖ * ‖v - w‖) :=
        mul_le_mul h1 hvw (norm_nonneg _) (by positivity)
    _ = (2 * Real.pi * ‖ξ‖) ^ 2 * ‖v - w‖ * ‖y‖ := by ring

end Character

end PDEResLib
