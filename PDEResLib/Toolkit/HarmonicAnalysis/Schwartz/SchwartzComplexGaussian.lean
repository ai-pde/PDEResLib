import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Complex Gaussians `x ↦ e^{−b|x|²}` (`Re b > 0`) are Schwartz functions

On a real inner product space `V` and for `b ∈ ℂ` with `Re b > 0`, the complex Gaussian
`G_b(x) = exp(−b‖x‖²)` is a Schwartz function (`ComplexGaussianSchwartz.gaussianS b hb : 𝓢(V, ℂ)`).
The decay estimates are obtained from the Faà di Bruno bound `norm_iteratedFDeriv_comp_le` applied
to `G_b = h_b ∘ q` with `h_b(u) = e^{−bu}` on `ℝ` (all of whose derivatives are `(−b)^i e^{−bu}`)
and `q(x) = ‖x‖²` (temperate growth), together with the elementary bound
`(1+t)^N e^{−βt²} ≤ 2^N (1 + N!/β^N)` (`one_add_pow_mul_exp_le`).

With Mathlib's `𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx` on a finite-dimensional `V` of dimension `d`,
`𝓕 G_b (ξ) = (π/b)^{d/2} e^{−π²|ξ|²/b}` (`fourier_gaussianS`), so that
`|𝓕 G_b(ξ)| = (π/|b|)^{d/2} e^{−π²|ξ|² Re(1/b)}` (`norm_fourier_gaussianS`).
-/

open Real MeasureTheory SchwartzMap
open scoped FourierTransform ContDiff

noncomputable section

namespace ComplexGaussianSchwartz

/-! ### The one-dimensional profile `h_b(u) = e^{−bu}` -/

/-- `h_b(u) = exp(−b u)`, `u ∈ ℝ`. -/
def expNeg (b : ℂ) (u : ℝ) : ℂ := Complex.exp (-b * u)

/-- The derivative of `u ↦ exp (-b u)`. -/
theorem hasDerivAt_expNeg (b : ℂ) (u : ℝ) :
    HasDerivAt (expNeg b) (-b * Complex.exp (-b * u)) u := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-b * w))
      (Complex.exp (-b * (u : ℂ)) * (-b)) (u : ℂ) := by
    have h := ((hasDerivAt_id' (u : ℂ)).const_mul (-b)).cexp
    simpa using h
  have h2 := h1.comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ ↦ Complex.exp (-b * (y : ℂ)))
      (Complex.exp (-b * (u : ℂ)) * (-b)) u := h2
  unfold expNeg
  convert h3 using 1
  ring

/-- The iterated derivatives of `u ↦ exp (-b u)`. -/
theorem iteratedDeriv_expNeg (b : ℂ) (n : ℕ) :
    iteratedDeriv n (expNeg b) = fun u : ℝ ↦ (-b) ^ n * Complex.exp (-b * u) := by
  induction n with
  | zero =>
    funext u
    simp [expNeg]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h : HasDerivAt (fun u : ℝ ↦ (-b) ^ n * expNeg b u)
        ((-b) ^ n * (-b * Complex.exp (-b * u))) u := (hasDerivAt_expNeg b u).const_mul _
    have e : (fun u : ℝ ↦ (-b) ^ n * Complex.exp (-b * u)) =
        fun u : ℝ ↦ (-b) ^ n * expNeg b u := rfl
    rw [e, h.deriv]
    ring

/-- The function `u ↦ exp (-b u)` is smooth. -/
theorem contDiff_expNeg (b : ℂ) : ContDiff ℝ ∞ (expNeg b) := by
  have h1 : ContDiff ℝ ∞ (fun u : ℝ ↦ -b * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp h1

/-- The derivatives of `u ↦ exp (-b u)` up to order `n` are bounded by `(1 + ‖b‖)ⁿ exp (-re b u)`.
-/
theorem norm_iteratedFDeriv_expNeg_le (b : ℂ) {n i : ℕ} (hi : i ≤ n) (u : ℝ) :
    ‖iteratedFDeriv ℝ i (expNeg b) u‖ ≤ (1 + ‖b‖) ^ n * Real.exp (-b.re * u) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expNeg]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_exp]
  have hre : (-b * (u : ℂ)).re = -b.re * u := by
    simp [Complex.mul_re]
  rw [hre]
  gcongr
  calc ‖b‖ ^ i ≤ (1 + ‖b‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖b‖) ^ n := pow_le_pow_right₀ (by linarith [norm_nonneg b]) hi

/-! ### The elementary bound `(1+t)^N e^{−βt²} ≤ 2^N (1 + N!/β^N)` -/

/-- A Gaussian dominates every even power. -/
theorem pow_mul_exp_neg_le {β : ℝ} (hβ : 0 < β) (N : ℕ) (t : ℝ) :
    t ^ (2 * N) * Real.exp (-β * t ^ 2) ≤ N.factorial / β ^ N := by
  have h := Real.pow_div_factorial_le_exp (β * t ^ 2) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  calc t ^ (2 * N) * Real.exp (-β * t ^ 2) * β ^ N
      = (β * t ^ 2) ^ N * Real.exp (-β * t ^ 2) := by
        rw [mul_pow, pow_mul]
        ring
    _ ≤ Real.exp (β * t ^ 2) * N.factorial * Real.exp (-β * t ^ 2) := by gcongr
    _ = N.factorial := by
        rw [neg_mul, Real.exp_neg, mul_comm (Real.exp _) _, mul_assoc,
          mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- A Gaussian dominates every power of `1 + t`. -/
theorem one_add_pow_mul_exp_le {β : ℝ} (hβ : 0 < β) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ N * Real.exp (-β * t ^ 2) ≤ 2 ^ N * (1 + N.factorial / β ^ N) := by
  have h1 : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ (2 * N)) := by
    rcases le_or_gt t 1 with h | h
    · calc (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ ≤ 2 ^ N * (1 + t ^ (2 * N)) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht (2 * N)])
    · calc (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = 2 ^ N * t ^ N := mul_pow 2 t N
        _ ≤ 2 ^ N * (1 + t ^ (2 * N)) := by
          gcongr
          calc t ^ N ≤ t ^ (2 * N) := pow_le_pow_right₀ h.le (by omega)
            _ ≤ 1 + t ^ (2 * N) := by linarith
  have h2 := pow_mul_exp_neg_le hβ N t
  have h3 : Real.exp (-β * t ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  have h4 : 0 ≤ Real.exp (-β * t ^ 2) := (Real.exp_pos _).le
  calc (1 + t) ^ N * Real.exp (-β * t ^ 2)
      ≤ 2 ^ N * (1 + t ^ (2 * N)) * Real.exp (-β * t ^ 2) := by gcongr
    _ = 2 ^ N * (Real.exp (-β * t ^ 2) + t ^ (2 * N) * Real.exp (-β * t ^ 2)) := by ring
    _ ≤ 2 ^ N * (1 + N.factorial / β ^ N) := by gcongr

/-! ### The complex Gaussian on `V` -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complex Gaussian `G_b(x) = exp(−b‖x‖²)`. -/
def gaussianFn (b : ℂ) (x : V) : ℂ := Complex.exp (-b * ‖x‖ ^ 2)

omit [InnerProductSpace ℝ V] in
/-- The complex Gaussian is an exponential composed with the squared norm. -/
theorem gaussianFn_eq_comp (b : ℂ) :
    gaussianFn (V := V) b = expNeg b ∘ (fun x : V ↦ ‖x‖ ^ 2) := by
  funext x
  simp only [gaussianFn, expNeg, Function.comp_apply]
  push_cast
  rfl

/-- The complex Gaussian is smooth. -/
theorem contDiff_gaussianFn (b : ℂ) : ContDiff ℝ ∞ (gaussianFn (V := V) b) := by
  rw [gaussianFn_eq_comp]
  exact (contDiff_expNeg b).comp (contDiff_norm_sq ℝ)

omit [InnerProductSpace ℝ V] in
/-- The modulus of the complex Gaussian depends only on `re b`. -/
theorem norm_gaussianFn (b : ℂ) (x : V) : ‖gaussianFn b x‖ = Real.exp (-b.re * ‖x‖ ^ 2) := by
  rw [gaussianFn, Complex.norm_exp]
  congr 1
  have h1 : (((‖x‖ : ℂ)) ^ 2).im = 0 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  have h2 : (((‖x‖ : ℂ)) ^ 2).re = ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  rw [Complex.mul_re, h1, h2, Complex.neg_re]
  ring

/-- **Schwartz decay** of the complex Gaussian: `‖x‖^k ‖D^n G_b(x)‖` is bounded. -/
theorem decay_gaussianFn (b : ℂ) (hb : 0 < b.re) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : V, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (gaussianFn b) x‖ ≤ C := by
  obtain ⟨m, C', hC'0, hC'⟩ :=
    (Function.hasTemperateGrowth_norm_sq V).norm_iteratedFDeriv_le_uniform n
  refine ⟨(n.factorial : ℝ) * (1 + ‖b‖) ^ n * (1 + C') ^ n *
    (2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n))), fun x ↦ ?_⟩
  set D : ℝ := (1 + C') * (1 + ‖x‖) ^ m with hD
  have hD1 : 1 ≤ D := by
    rw [hD]
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg x])
    nlinarith
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (expNeg b) ((fun x : V ↦ ‖x‖ ^ 2) x)‖ ≤
      (1 + ‖b‖) ^ n * Real.exp (-b.re * ‖x‖ ^ 2) := fun i hi ↦
    norm_iteratedFDeriv_expNeg_le b hi _
  have hDi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun x : V ↦ ‖x‖ ^ 2) x‖ ≤ D ^ i := by
    intro i hi1 hin
    calc ‖iteratedFDeriv ℝ i (fun x : V ↦ ‖x‖ ^ 2) x‖ ≤ C' * (1 + ‖x‖) ^ m := hC' i hin x
      _ ≤ D := by
          rw [hD]
          have : 0 ≤ (1 + ‖x‖) ^ m := by positivity
          nlinarith
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  have hbound := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (contDiff_expNeg b) (contDiff_norm_sq ℝ)
    (WithTop.coe_le_coe.mpr le_top) x hC hDi
  rw [gaussianFn_eq_comp]
  have hkey : ‖x‖ ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2) ≤
      2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n)) := by
    calc ‖x‖ ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2)
        ≤ (1 + ‖x‖) ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2) := by
          gcongr
          linarith
      _ = (1 + ‖x‖) ^ (k + m * n) * Real.exp (-b.re * ‖x‖ ^ 2) := by rw [pow_add]
      _ ≤ 2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n)) :=
          one_add_pow_mul_exp_le hb _ (norm_nonneg x)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (expNeg b ∘ fun x : V ↦ ‖x‖ ^ 2) x‖
      ≤ ‖x‖ ^ k * ((n.factorial : ℝ) * ((1 + ‖b‖) ^ n * Real.exp (-b.re * ‖x‖ ^ 2)) * D ^ n) := by
        gcongr
    _ = (n.factorial : ℝ) * (1 + ‖b‖) ^ n * (1 + C') ^ n *
        (‖x‖ ^ k * (1 + ‖x‖) ^ (m * n) * Real.exp (-b.re * ‖x‖ ^ 2)) := by
        rw [hD, mul_pow, ← pow_mul]
        ring
    _ ≤ (n.factorial : ℝ) * (1 + ‖b‖) ^ n * (1 + C') ^ n *
        (2 ^ (k + m * n) * (1 + (k + m * n).factorial / b.re ^ (k + m * n))) := by
        gcongr

/-- The complex Gaussian `x ↦ exp(−b‖x‖²)`, `Re b > 0`, as a Schwartz function. -/
def gaussianS (b : ℂ) (hb : 0 < b.re) : 𝓢(V, ℂ) where
  toFun := gaussianFn b
  smooth' := contDiff_gaussianFn b
  decay' := decay_gaussianFn b hb

/-- If `0 < b.re`, then `gaussianS b hb x` equals `Complex.exp (-b * ‖x‖ ^ 2)`. -/
@[simp] theorem gaussianS_apply (b : ℂ) (hb : 0 < b.re) (x : V) :
    gaussianS b hb x = Complex.exp (-b * ‖x‖ ^ 2) := rfl

/-- The complex Gaussian as a Schwartz function has the expected values. -/
theorem coe_gaussianS (b : ℂ) (hb : 0 < b.re) :
    (gaussianS b hb : V → ℂ) = fun x ↦ Complex.exp (-b * ‖x‖ ^ 2) := rfl

/-- The modulus of the complex Gaussian as a Schwartz function. -/
theorem norm_gaussianS (b : ℂ) (hb : 0 < b.re) (x : V) :
    ‖gaussianS b hb x‖ = Real.exp (-b.re * ‖x‖ ^ 2) := norm_gaussianFn b x

/-! ### Fourier transform -/

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `𝓕 G_b (ξ) = (π/b)^{d/2} e^{−π²|ξ|²/b}`. -/
theorem fourier_gaussianS (b : ℂ) (hb : 0 < b.re) (ξ : V) :
    𝓕 (gaussianS b hb : V → ℂ) ξ =
      (π / b) ^ (Module.finrank ℝ V / 2 : ℂ) * Complex.exp (-π ^ 2 * ‖ξ‖ ^ 2 / b) := by
  rw [coe_gaussianS]
  exact fourier_gaussian_innerProductSpace hb ξ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- The modulus of the complex power `z^{d/2}`. -/
theorem norm_cpow_half_finrank [NormedSpace ℝ V] (z : ℂ) :
    ‖z ^ (Module.finrank ℝ V / 2 : ℂ)‖ = ‖z‖ ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  have e : (Module.finrank ℝ V / 2 : ℂ) = (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_cpow_real]

/-- `|𝓕 G_b(ξ)| = (π/|b|)^{d/2} e^{−π²|ξ|² Re(1/b)}`. -/
theorem norm_fourier_gaussianS (b : ℂ) (hb : 0 < b.re) (ξ : V) :
    ‖𝓕 (gaussianS b hb : V → ℂ) ξ‖ =
      (π / ‖b‖) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2) * b⁻¹.re) := by
  rw [fourier_gaussianS, norm_mul, norm_cpow_half_finrank (V := V), norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_exp]
  congr 2
  have e : (-π ^ 2 * ((‖ξ‖ : ℂ)) ^ 2 / b) = ((-(π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * b⁻¹ := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul]

end ComplexGaussianSchwartz

end
