import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BesovNegativeIndexNorm
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungBilinear

/-!
# The smooth Littlewood–Paley square function `Sf = (Σ_k |P_k f|²)^{1/2}`

Let `ψ ∈ 𝓢(V, ℂ)` be a Schwartz function on a finite-dimensional real inner product space `V`
(`d = dim V`) and put `ψ_k(x) = 2^{kd} ψ(2^k x)`, `k ∈ ℤ` (`dilatedKernel ψ k`). The
**Littlewood–Paley pieces** are the convolutions `P_k f = ψ_k ⋆ f`,
`P_k f(x) = ∫ ψ_k(x − y) f(y) dy` (`proj ψ k f`), and the **square function** is

  `Sf(x) = (Σ_{k ∈ ℤ} |P_k f(x)|²)^{1/2}`

(`squareFunction ψ f`, valued in `ℝ≥0∞` so that divergent sums are recorded as `∞` rather than
as a junk value). A **smooth Littlewood–Paley decomposition** `f = Σ_k P_k f` is obtained when
`ψ ≠ 0` has annular Fourier support `{r₁ ≤ |ξ| ≤ r₂}`, `0 < r₁ < r₂`, and
`Σ_k ψ̂(2^{-k} ξ) = 1` for `ξ ≠ 0` (`IsSmoothDecomposition ψ`).

## Main declarations

* `dilatedKernel`, `dilatedKernel_apply` — `ψ_k(x) = 2^{kd} ψ(2^k x)` as a Schwartz function;
* `fourier_dilatedKernel` — `𝓕 ψ_k (ξ) = 𝓕 ψ (2^{-k} ξ)` (the pieces are the Fourier multipliers
  with symbols `ψ̂(2^{-k}·)`);
* `proj`, `proj_eq_convolution` — `P_k f = ψ_k ⋆ f` (Mathlib's convolution, so Young's
  inequality `YoungConvolution.eLpNorm_convolution_mul_le` applies);
* `squareFunction`, `squareFunction_sq`, `squareFunction_eq_zero_iff`;
* `IsSmoothDecomposition.exists_fourier_eq_zero_of_norm_lt`,
  `IsSmoothDecomposition.integral_eq_zero`, `IsSmoothDecomposition.integral_dilatedKernel_eq_zero` —
  `ψ̂ = 0` near `0`, hence `∫ ψ = ∫ ψ_k = 0` (the mean-zero property of the kernels).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The dilated kernels `ψ_k(x) = 2^{kd} ψ(2^k x)` -/

/-- `(2 : ℝ) ^ k` is nonzero. -/
theorem two_zpow_ne_zero (k : ℤ) : ((2 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k two_ne_zero

/-- `ψ_k(x) = 2^{kd} ψ(2^k x)`, `d = dim V`, as a Schwartz function. -/
def dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) : 𝓢(V, ℂ) :=
  (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) •
    FourierSchwartz.dilate ((2 : ℝ) ^ k) (two_zpow_ne_zero k) ψ

omit [MeasurableSpace V] [BorelSpace V] in
/-- `dilatedKernel ψ k x` equals `(((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k
• x)`. -/
@[simp] theorem dilatedKernel_apply (ψ : 𝓢(V, ℂ)) (k : ℤ) (x : V) :
    dilatedKernel ψ k x = (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k • x) := by
  simp [dilatedKernel]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The dilated kernel is `x ↦ 2^{k n} ψ(2^k x)`. -/
theorem coe_dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) :
    ((dilatedKernel ψ k : 𝓢(V, ℂ)) : V → ℂ) =
      fun x ↦ (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k • x) :=
  funext (dilatedKernel_apply ψ k)

/-- `|((2^k)^d)⁻¹| · 2^{kd} = 1`. -/
theorem two_zpow_mul_abs_inv_pow (k : ℤ) (d : ℕ) :
    ((2 : ℝ) ^ (k * d)) * |(((2 : ℝ) ^ k) ^ d)⁻¹| = 1 := by
  have h : ((2 : ℝ) ^ k) ^ d = (2 : ℝ) ^ (k * d) := by
    rw [← zpow_natCast, ← zpow_mul]
  rw [h, abs_of_pos (inv_pos.mpr (zpow_pos (by norm_num) _)), mul_inv_cancel₀]
  exact (zpow_pos (by norm_num) _).ne'

/-- **Fourier transform of the dilated kernel**: `𝓕 ψ_k (ξ) = 𝓕 ψ (2^{-k} ξ)`. -/
theorem fourier_dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) (ξ : V) :
    𝓕 (dilatedKernel ψ k) ξ = 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ) := by
  have h1 : ((dilatedKernel ψ k : 𝓢(V, ℂ)) : V → ℂ) =
      fun x ↦ (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) •
        (FourierSchwartz.dilate ((2 : ℝ) ^ k) (two_zpow_ne_zero k) ψ : V → ℂ) x := by
    funext x; simp [dilatedKernel]
  rw [fourier_coe, h1, FourierSchwartz.fourier_const_smul_apply, ← fourier_coe,
    FourierSchwartz.fourier_dilate_apply, zpow_neg, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, two_zpow_mul_abs_inv_pow, Complex.ofReal_one, one_mul]

/-- `∫ ψ_k = ∫ ψ`. -/
theorem integral_dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) :
    ∫ x, dilatedKernel ψ k x = ∫ x, ψ x := by
  simp_rw [dilatedKernel_apply]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x ↦ ψ x) ((2 : ℝ) ^ k),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, two_zpow_mul_abs_inv_pow,
    Complex.ofReal_one, one_mul]

/-! ### The pieces `P_k f = ψ_k ⋆ f` and the square function -/

/-- The Littlewood–Paley piece `P_k f(x) = ∫ ψ_k(x − y) f(y) dy`. -/
def proj (ψ : 𝓢(V, ℂ)) (k : ℤ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ y, dilatedKernel ψ k (x - y) * f y

/-- `P_k f = ψ_k ⋆ f` (Mathlib's convolution with the multiplication pairing). -/
theorem proj_eq_convolution (ψ : 𝓢(V, ℂ)) (k : ℤ) (f : V → ℂ) :
    proj ψ k f = (dilatedKernel ψ k : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := by
  funext x
  rw [YoungConvolution.convolution_mulC_apply]
  rfl

/-- The **Littlewood–Paley square function** `Sf(x) = (Σ_k |P_k f(x)|²)^{1/2} ∈ [0, ∞]`. -/
def squareFunction (ψ : 𝓢(V, ℂ)) (f : V → ℂ) (x : V) : ℝ≥0∞ :=
  (∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- The square of the square function is the sum of the squares of the pieces. -/
theorem squareFunction_sq (ψ : 𝓢(V, ℂ)) (f : V → ℂ) (x : V) :
    squareFunction ψ f x ^ 2 = ∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2 := by
  rw [squareFunction, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The square function vanishes exactly where all the pieces vanish. -/
theorem squareFunction_eq_zero_iff (ψ : 𝓢(V, ℂ)) (f : V → ℂ) (x : V) :
    squareFunction ψ f x = 0 ↔ ∀ k : ℤ, proj ψ k f x = 0 := by
  rw [squareFunction, ENNReal.rpow_eq_zero_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, hlt⟩)
    · intro k
      have := (tsum_eq_zero_iff.mp h) k
      simpa using this
    · exact absurd hlt (by norm_num)
  · intro h
    left
    exact ⟨tsum_eq_zero_iff.mpr fun k ↦ by simp [h k], by norm_num⟩

/-! ### Smooth Littlewood–Paley decompositions -/

/-- `ψ` generates a **smooth Littlewood–Paley decomposition** `f = Σ_k ψ_k ⋆ f`: `ψ ≠ 0` is a
Schwartz function with annular Fourier support `{r₁ ≤ |ξ| ≤ r₂}`, `0 < r₁ < r₂`, and the dilated
symbols form a partition of unity `Σ_k ψ̂(2^{-k} ξ) = 1` on `ξ ≠ 0`. -/
structure IsSmoothDecomposition (ψ : 𝓢(V, ℂ)) : Prop where
  /-- `ψ` is not zero. -/
  ne_zero : ψ ≠ 0
  /-- The Fourier transform of `ψ` is supported in an annulus. -/
  annular : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ ξ : V, 𝓕 ψ ξ ≠ 0 → r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂
  /-- The dilated symbols form a partition of unity away from the origin. -/
  partition : ∀ ξ : V, ξ ≠ 0 → HasSum (fun k : ℤ ↦ 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)) 1

namespace IsSmoothDecomposition

variable {ψ : 𝓢(V, ℂ)} (h : IsSmoothDecomposition ψ)
include h

/-- `ψ̂` vanishes on a ball about the origin. -/
theorem exists_fourier_eq_zero_of_norm_lt :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ : V, ‖ξ‖ < r → 𝓕 ψ ξ = 0 := by
  obtain ⟨r₁, r₂, hr₁, -, hsupp⟩ := h.annular
  refine ⟨r₁, hr₁, fun ξ hξ ↦ ?_⟩
  by_contra hne
  exact absurd (hsupp ξ hne).1 (not_le.mpr hξ)

/-- `ψ̂(0) = 0`. -/
theorem fourier_zero : 𝓕 ψ 0 = 0 := by
  obtain ⟨r, hr, hzero⟩ := h.exists_fourier_eq_zero_of_norm_lt
  exact hzero 0 (by simpa using hr)

/-- The **mean-zero property** `∫ ψ = 0` (`ψ̂(0) = ∫ ψ`). -/
theorem integral_eq_zero : ∫ x, ψ x = 0 := by
  have h0 := h.fourier_zero
  rw [fourier_coe, Real.fourier_eq] at h0
  simpa using h0

/-- `∫ ψ_k = 0` for every `k`. -/
theorem integral_dilatedKernel_eq_zero (k : ℤ) : ∫ x, dilatedKernel ψ k x = 0 := by
  rw [integral_dilatedKernel, h.integral_eq_zero]

end IsSmoothDecomposition

end LittlewoodPaleySquare

end
