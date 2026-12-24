import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ShortTimeFourier
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.Symbols
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzComplexGaussian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space

/-!
# Weighted Sobolev norms in phase space

For a window `w ∈ 𝓢(E, ℂ)`, `w ≠ 0`, and the short-time Fourier transform `V_w f(x, ξ)`
(`Toolkit/HarmonicAnalysis/Fourier/ShortTimeFourier.lean`), the weighted phase-space
(modulation-space) norm is

  `‖f‖_{a, b} = ‖⟨x⟩^a ⟨ξ⟩^b V_w f(x, ξ)‖_{L²(E × E)}`   (`PDEResLib.modulationNorm w a b f`),

`⟨x⟩ = (1 + ‖x‖²)^{1/2}` (`PDEResLib.bracket`). This file shows, for Schwartz functions `f` with
values in a complex Hilbert space and all real `a, b, m, ℓ`, that

* `‖f‖_{a, 0} ≈ ‖⟨y⟩^a f‖_{L²}` (position weights) and, by the phase-space symmetry,
  `‖f‖_{0, b} ≈ ‖⟨ξ⟩^b 𝓕f‖_{L²} = ‖⟨D⟩^b f‖_{L²}`;
* multiplication by a symbol `φ` of order `c` (`‖D^i φ(y)‖ ≤ A ⟨y⟩^c`) shifts the position weight:
  `‖φ f‖_{a, b} ≤ C ‖f‖_{a + c, b}`; dually `⟨D⟩^m` shifts the frequency weight;

hence **both orders of the weighted norm are equivalent to `‖f‖_{ℓ, m}`**:

  `‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≈ ‖⟨x⟩^ℓ ⟨ξ⟩^m V f‖_{L²(E × E)} ≈ ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²}`.

The constants depend only on the window, `m`, `ℓ` and `E`.

## Main definitions

* `PDEResLib.modulationNorm w a b f`: the weighted phase-space norm.
* `PDEResLib.gaussianWindow`: the window `e^{-‖x‖²}` used for the final statements.

## Main results

* `exists_norm_iteratedFDeriv_bracket_rpow_le`, `exists_norm_iteratedFDeriv_bracketWeight_le`:
  `⟨y⟩^ℓ` is a symbol of order `ℓ`, `‖D^i ⟨y⟩^ℓ‖ ≤ C ⟨y⟩^ℓ`.
* `exists_norm_fourierInv_stftKernel_le` (**phase-space kernel bound**): the kernel
  `𝓕⁻ψ(ξ' - ξ)` of the reproducing formula for `V_w(φ f)` satisfies
  `|𝓕⁻ψ(η)| ≤ K ⟨x'⟩^c (1 + ‖x - x'‖)^{-M} (1 + ‖η‖)^{-N}`.
* `exists_modulationNorm_smulLeftCLM_le` (**multiplication by symbols**):
  `‖φ f‖_{a, b} ≤ C ‖f‖_{a + c, b}`, by Peetre's inequality and Young's inequality on `E × E`.
* `modulationNorm_fourier` (**symmetry**): `‖𝓕f‖_{b, a} = ‖f‖_{a, b}` (window `𝓕⁻w`).
* `modulationNorm_sq_eq`, `modulationNorm_le_eLpNorm`, `eLpNorm_le_modulationNorm`:
  `‖f‖_{a, 0} ≈ ‖⟨y⟩^a f‖_{L²}`.
* `exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le`,
  `exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le` (**equivalence of the two orders on
  Schwartz functions**, all real `m, ℓ`): `‖⟨v⟩^ℓ ⟨D⟩^m f‖ ≤ C ‖⟨D⟩^m (⟨v⟩^ℓ f)‖` and conversely.
  The extension to tempered distributions is `Sobolev/Bessel/Weighted/OrderEquivalence.lean`.

## Implementation notes

All weighted norms are `ℝ≥0∞`-valued (`eLpNorm` and lower integrals), so no integrability has to
be checked for the weighted functions. Young's inequality on the phase space `E × E` is
`PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le` for the Haar measure `volume` of `E × E`.
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped Real RealInnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### `⟨y⟩^ℓ` is a symbol of order `ℓ` -/

section BracketSymbol

/-- The derivatives of `y ↦ ⟪y, ·⟫` are bounded by `⟨y⟩`. -/
theorem norm_iteratedFDeriv_innerSL_le (k : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ k (fun y : E => innerSL ℝ y) y‖ ≤ bracket y := by
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero, innerSL_apply_norm]
    exact norm_le_bracket y
  · rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (fun y : E => innerSL ℝ y) = fun _ => innerSL ℝ := by
      funext y
      exact (innerSL ℝ).fderiv
    rw [h]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      exact (norm_innerSL_le (𝕜 := ℝ) (E := E)).trans (one_le_bracket y)
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      exact (bracket_pos y).le

/-- The Fréchet derivative of `(fun y : E => bracket y ^ ℓ)` is given pointwise by `fun y => ℓ •
(bracket y ^ (ℓ - 2) • innerSL ℝ y)`. -/
theorem fderiv_bracket_rpow_eq (ℓ : ℝ) :
    fderiv ℝ (fun y : E => bracket y ^ ℓ) =
      fun y => ℓ • (bracket y ^ (ℓ - 2) • innerSL ℝ y) := by
  funext y
  rw [(hasFDerivAt_bracket_rpow ℓ y).fderiv, smul_smul,
    Real.rpow_sub (bracket_pos y), Real.rpow_two, mul_div_assoc]

/-- **`⟨y⟩^ℓ` is a symbol of order `ℓ`**: `‖D^i ⟨y⟩^ℓ‖ ≤ C ⟨y⟩^ℓ` for `i ≤ k`. -/
theorem exists_norm_iteratedFDeriv_bracket_rpow_le (k : ℕ) (ℓ : ℝ) :
    ∃ C, ∀ i ≤ k, ∀ y : E, ‖iteratedFDeriv ℝ i (fun y => bracket y ^ ℓ) y‖ ≤ C * bracket y ^ ℓ := by
  induction k generalizing ℓ with
  | zero =>
    refine ⟨1, fun i hi y => ?_⟩
    rw [Nat.le_zero.1 hi, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_pos (bracket_rpow_pos y ℓ), one_mul]
  | succ k ih =>
    obtain ⟨C₁, hC₁⟩ := ih ℓ
    obtain ⟨C₂, hC₂⟩ := ih (ℓ - 2)
    have hC₂0 : 0 ≤ C₂ := by
      have := hC₂ 0 (Nat.zero_le _) 0
      rw [norm_iteratedFDeriv_zero] at this
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (bracket_rpow_pos 0 _)
    refine ⟨max C₁ (|ℓ| * 2 ^ k * C₂), fun i hi y => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · exact (hC₁ i (Nat.lt_succ_iff.1 hik) y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (bracket_rpow_pos y ℓ).le)
    obtain rfl : i = k + 1 := le_antisymm hi hik
    have hG : ContDiffAt ℝ k (fun y : E => bracket y ^ (ℓ - 2) • innerSL ℝ y) y :=
      ((contDiff_bracket_rpow (E := E) (ℓ - 2)).smul ((innerSL ℝ).contDiff (E := E))).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
    rw [← norm_iteratedFDeriv_fderiv, fderiv_bracket_rpow_eq,
      iteratedFDeriv_const_smul_apply' hG, norm_smul, Real.norm_eq_abs]
    have hb := norm_iteratedFDeriv_smul_le (contDiff_bracket_rpow (E := E) (ℓ - 2))
      ((innerSL ℝ).contDiff (E := E)) y (n := k)
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
    have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => bracket y ^ (ℓ - 2)) y‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun y : E => innerSL ℝ y) y‖ ≤
          2 ^ k * C₂ * bracket y ^ (ℓ - 2) * bracket y := by
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C₂ * bracket y ^ (ℓ - 2)) *
            bracket y := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := hC₂ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) y
            have h2 := norm_iteratedFDeriv_innerSL_le (k - i) y
            have h3 : 0 ≤ C₂ * bracket y ^ (ℓ - 2) :=
              mul_nonneg hC₂0 (bracket_rpow_pos y _).le
            gcongr
        _ = 2 ^ k * C₂ * bracket y ^ (ℓ - 2) * bracket y := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            norm_cast
            rw [Nat.sum_range_choose]
            push_cast
            ring
    have hpow : bracket y ^ (ℓ - 2) * bracket y ≤ bracket y ^ ℓ := by
      calc bracket y ^ (ℓ - 2) * bracket y = bracket y ^ (ℓ - 1) := by
            rw [← Real.rpow_add_one (bracket_pos y).ne']
            ring_nf
        _ ≤ bracket y ^ ℓ := bracket_rpow_mono (by linarith)
    calc |ℓ| * ‖iteratedFDeriv ℝ k (fun y => bracket y ^ (ℓ - 2) • innerSL ℝ y) y‖
        ≤ |ℓ| * (2 ^ k * C₂ * (bracket y ^ (ℓ - 2) * bracket y)) := by
          gcongr
          exact hb.trans (hsum.trans_eq (by ring))
      _ ≤ |ℓ| * (2 ^ k * C₂ * bracket y ^ ℓ) := by gcongr
      _ = |ℓ| * 2 ^ k * C₂ * bracket y ^ ℓ := by ring
      _ ≤ max C₁ (|ℓ| * 2 ^ k * C₂) * bracket y ^ ℓ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (bracket_rpow_pos y ℓ).le

end BracketSymbol

/-! ### Elementary inequalities -/

section Elementary

omit [InnerProductSpace ℝ E] in
/-- `bracket u ^ |c|` is bounded above by `(1 + ‖u‖) ^ ⌈|c|⌉₊`. -/
theorem bracket_rpow_le_one_add_pow (u : E) (c : ℝ) :
    bracket u ^ |c| ≤ (1 + ‖u‖) ^ ⌈|c|⌉₊ := by
  calc bracket u ^ |c| ≤ (1 + ‖u‖) ^ |c| :=
        Real.rpow_le_rpow (bracket_pos u).le (bracket_le_one_add u) (abs_nonneg c)
    _ ≤ (1 + ‖u‖) ^ (⌈|c|⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (Nat.le_ceil _)
    _ = (1 + ‖u‖) ^ ⌈|c|⌉₊ := Real.rpow_natCast _ _

omit [InnerProductSpace ℝ E] in
/-- `1 + ‖x - x'‖ ≤ (1 + ‖y - x‖) (1 + ‖y - x'‖)`. -/
theorem one_add_norm_sub_le_mul (x x' y : E) :
    1 + ‖x - x'‖ ≤ (1 + ‖y - x‖) * (1 + ‖y - x'‖) := by
  have h : ‖x - x'‖ ≤ ‖y - x‖ + ‖y - x'‖ := by
    calc ‖x - x'‖ = ‖(y - x') - (y - x)‖ := by congr 1; abel
      _ ≤ ‖y - x'‖ + ‖y - x‖ := norm_sub_le _ _
      _ = ‖y - x‖ + ‖y - x'‖ := add_comm _ _
  nlinarith [norm_nonneg (y - x), norm_nonneg (y - x'), mul_nonneg (norm_nonneg (y - x))
    (norm_nonneg (y - x'))]

end Elementary

/-! ### The phase-space kernel of a multiplication -/

section PhaseSpace

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Kernel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Decay of the derivatives of a Schwartz function: `‖D^i w(u)‖ ≤ S (1 + ‖u‖)^{-M}`, `i ≤ n`. -/
theorem exists_norm_iteratedFDeriv_le_inv_one_add_pow (w : 𝓢(E, ℂ)) (M n : ℕ) :
    ∃ S, 0 ≤ S ∧ ∀ i ≤ n, ∀ u : E, ‖iteratedFDeriv ℝ i w u‖ ≤ S * ((1 + ‖u‖) ^ M)⁻¹ := by
  refine ⟨2 ^ M * (Finset.Iic (M, n)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) w,
    by positivity, fun i hi u => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, n)) le_rfl hi w u
  rw [le_mul_inv_iff₀ (by positivity), mul_comm]
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound for the derivatives of the kernel
`ψ(y) = w(y - x) φ(y) conj(w(y - x'))` of a symbol `φ` of order `c`. -/
theorem exists_norm_iteratedFDeriv_stftKernel_le (w : 𝓢(E, ℂ)) {φ : E → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {N : ℕ} {A c : ℝ}
    (hA : ∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ A * bracket y ^ c) (M : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ j ≤ N, ∀ x x' y : E, ‖iteratedFDeriv ℝ j (stftKernel w φ x x') y‖ ≤
      K * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹ *
        ((1 + ‖y - x'‖) ^ (Module.finrank ℝ E + 1))⁻¹ := by
  set d := Module.finrank ℝ E
  set M' := M + ⌈|c|⌉₊ + (d + 1)
  obtain ⟨S₁, hS₁0, hS₁⟩ := exists_norm_iteratedFDeriv_le_inv_one_add_pow w M N
  obtain ⟨S₂, hS₂0, hS₂⟩ := exists_norm_iteratedFDeriv_le_inv_one_add_pow w M' N
  have hA0 : 0 ≤ A := by
    have := hA 0 (Nat.zero_le _) 0
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (bracket_rpow_pos 0 _)
  refine ⟨4 ^ N * S₁ * A * S₂ * 2 ^ (|c| / 2), by positivity, fun j hj x x' y => ?_⟩
  have hw : ContDiff ℝ (⊤ : ℕ∞) (w : E → ℂ) := w.smooth ⊤
  have hwx : ContDiff ℝ (⊤ : ℕ∞) (fun y => w (y - x)) := hw.comp (contDiff_id.sub contDiff_const)
  have hwx' : ContDiff ℝ (⊤ : ℕ∞) (fun y => conj (w (y - x'))) :=
    Complex.conjLIE.contDiff.comp (hw.comp (contDiff_id.sub contDiff_const))
  -- bounds for the three factors at `y`, for orders `i ≤ j`
  have b₁ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => w (y - x)) y‖ ≤
      S₁ * ((1 + ‖y - x‖) ^ M)⁻¹ := fun i hi => by
    rw [iteratedFDeriv_comp_sub]
    exact hS₁ i (hi.trans hj) _
  have b₂ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i φ y‖ ≤ A * bracket y ^ c := fun i hi =>
    hA i (hi.trans hj) y
  have b₃ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => conj (w (y - x'))) y‖ ≤
      S₂ * ((1 + ‖y - x'‖) ^ M')⁻¹ := fun i hi => by
    have e := Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (fun y => w (y - x')) y i
    rw [show (fun y => conj (w (y - x'))) = Complex.conjLIE ∘ fun y => w (y - x') from rfl, e,
      iteratedFDeriv_comp_sub]
    exact hS₂ i (hi.trans hj) _
  have b₁₂ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => w (y - x) * φ y) y‖ ≤
      2 ^ j * (S₁ * ((1 + ‖y - x‖) ^ M)⁻¹) * (A * bracket y ^ c) := fun i hi => by
    refine (Mikhlin.norm_iteratedFDeriv_mul_le_of_bounds hwx hφ i y
      (fun k hk => b₁ k (hk.trans hi)) (fun k hk => b₂ k (hk.trans hi))).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two hi) (mul_nonneg hS₁0 (by positivity)))
      (mul_nonneg hA0 (bracket_rpow_pos y c).le)
  have hψ := Mikhlin.norm_iteratedFDeriv_mul_le_of_bounds (hwx.mul hφ) hwx' j y b₁₂ b₃
  have hψ' : stftKernel w φ x x' = fun y => (w (y - x) * φ y) * conj (w (y - x')) := rfl
  rw [hψ']
  refine hψ.trans ?_
  -- the weights
  have hP₁ : ((1 + ‖y - x‖) ^ M)⁻¹ ≤ ((1 + ‖x - x'‖) ^ M)⁻¹ * (1 + ‖y - x'‖) ^ M := by
    have hpow := pow_le_pow_left₀ (by positivity) (one_add_norm_sub_le_mul x x' y) M
    rw [mul_pow] at hpow
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact hpow
  have hP₂ : bracket y ^ c ≤ 2 ^ (|c| / 2) * bracket x' ^ c * (1 + ‖y - x'‖) ^ ⌈|c|⌉₊ := by
    exact (rpow_bracket_le_mul y x' c).trans
      (mul_le_mul_of_nonneg_left (bracket_rpow_le_one_add_pow _ c)
        (mul_nonneg (by positivity) (bracket_rpow_pos x' c).le))
  have hP₃ : (1 + ‖y - x'‖) ^ M * (1 + ‖y - x'‖) ^ ⌈|c|⌉₊ * ((1 + ‖y - x'‖) ^ M')⁻¹ =
      ((1 + ‖y - x'‖) ^ (d + 1))⁻¹ := by
    have hpos : (0 : ℝ) < 1 + ‖y - x'‖ := by positivity
    rw [pow_add (1 + ‖y - x'‖) (M + ⌈|c|⌉₊) (d + 1), ← pow_add (1 + ‖y - x'‖) M ⌈|c|⌉₊,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc 2 ^ j * (2 ^ j * (S₁ * ((1 + ‖y - x‖) ^ M)⁻¹) * (A * bracket y ^ c)) *
        (S₂ * ((1 + ‖y - x'‖) ^ M')⁻¹)
      ≤ 2 ^ N * (2 ^ N * (S₁ * (((1 + ‖x - x'‖) ^ M)⁻¹ * (1 + ‖y - x'‖) ^ M)) *
          (A * (2 ^ (|c| / 2) * bracket x' ^ c * (1 + ‖y - x'‖) ^ ⌈|c|⌉₊))) *
        (S₂ * ((1 + ‖y - x'‖) ^ M')⁻¹) := by
        have h2 : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj
        have := bracket_rpow_pos y c
        gcongr
    _ = 4 ^ N * S₁ * A * S₂ * 2 ^ (|c| / 2) * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹ *
        ((1 + ‖y - x'‖) ^ M * (1 + ‖y - x'‖) ^ ⌈|c|⌉₊ * ((1 + ‖y - x'‖) ^ M')⁻¹) := by
        rw [show (4 : ℝ) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num]
        ring
    _ = _ := by rw [hP₃]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ` is of differentiability order `(⊤ : ℕ∞)`, then `stftKernel w φ x x'` is of
differentiability order `(⊤ : ℕ∞)`. -/
theorem contDiff_stftKernel (w : 𝓢(E, ℂ)) {φ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x x' : E) :
    ContDiff ℝ (⊤ : ℕ∞) (stftKernel w φ x x') := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (w : E → ℂ) := w.smooth ⊤
  exact ((hw.comp (contDiff_id.sub contDiff_const)).mul hφ).mul
    (Complex.conjLIE.contDiff.comp (hw.comp (contDiff_id.sub contDiff_const)))

/-- **Phase-space kernel bound**: for a symbol `φ` of order `c` (derivatives up to order `N`),
`|𝓕⁻ψ(η)| ≤ K ⟨x'⟩^c (1 + ‖x - x'‖)^{-M} (1 + ‖η‖)^{-N}`, where
`ψ(y) = w(y - x) φ(y) conj(w(y - x'))` (`PDEResLib.stftKernel`). -/
theorem exists_norm_fourierInv_stftKernel_le (w : 𝓢(E, ℂ)) {φ : E → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {N : ℕ} {A c : ℝ}
    (hA : ∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ A * bracket y ^ c) (M : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x x' η : E, ‖𝓕⁻ (stftKernel w φ x x') η‖ ≤
      K * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹ * ((1 + ‖η‖) ^ N)⁻¹ := by
  set d := Module.finrank ℝ E
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_stftKernel_le w hφ hA M
  set I : ℝ := ∫ u : E, ((1 + ‖u‖) ^ (d + 1))⁻¹
  have hIi : Integrable (fun u : E => ((1 + ‖u‖) ^ (d + 1))⁻¹) := by
    have h := integrable_one_add_norm (E := E) (μ := volume) (r := (d + 1 : ℕ))
      (by push_cast; linarith)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hI0 : 0 ≤ I := integral_nonneg fun u => by positivity
  refine ⟨2 ^ (N + 1) * I * K, by positivity, fun x x' η => ?_⟩
  set ψ := stftKernel w φ x x'
  set B : ℝ := K * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hK0 (bracket_rpow_pos x' c).le) (by positivity)
  have hψ := contDiff_stftKernel w hφ x x'
  have hbi : Integrable (fun y : E => B * ((1 + ‖y - x'‖) ^ (d + 1))⁻¹) :=
    (hIi.comp_sub_right x').const_mul B
  have hint : ∀ j ≤ N, Integrable (iteratedFDeriv ℝ j ψ) := fun j hj =>
    hbi.mono' ((hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => hK j hj x x' y)
  have hle : ∀ j ≤ N, ∫ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B * I := fun j hj => by
    calc ∫ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ ∫ y, B * ((1 + ‖y - x'‖) ^ (d + 1))⁻¹ :=
          integral_mono (hint j hj).norm hbi fun y => hK j hj x x' y
      _ = B * I := by
          rw [integral_const_mul, integral_sub_right_eq_self
            (fun u : E => ((1 + ‖u‖) ^ (d + 1))⁻¹) x']
  have h0 : ‖𝓕⁻ ψ η‖ ≤ B * I := by
    have e : ∫ y, ‖iteratedFDeriv ℝ 0 ψ y‖ = ∫ y, ‖ψ y‖ := by
      simp only [norm_iteratedFDeriv_zero]
    calc ‖𝓕⁻ ψ η‖ ≤ ∫ y, ‖ψ y‖ := by
          rw [Real.fourierInv_eq]
          exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Circle.norm_smul])
      _ = _ := e.symm
      _ ≤ B * I := hle 0 (Nat.zero_le _)
  have hN : ‖η‖ ^ N * ‖𝓕⁻ ψ η‖ ≤ B * I :=
    (FourierDecayTopOrder.pow_mul_norm_fourierInv_le' (hψ.of_le (by exact_mod_cast le_top))
      hint η).trans (hle N le_rfl)
  have hpos : (0 : ℝ) < (1 + ‖η‖) ^ N := by positivity
  have e : 2 ^ (N + 1) * I * K * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹ * ((1 + ‖η‖) ^ N)⁻¹ =
      2 ^ (N + 1) * (B * I) * ((1 + ‖η‖) ^ N)⁻¹ := by
    simp only [B]
    ring
  rw [e, le_mul_inv_iff₀ hpos]
  calc ‖𝓕⁻ ψ η‖ * (1 + ‖η‖) ^ N ≤ ‖𝓕⁻ ψ η‖ * (2 ^ N * (1 + ‖η‖ ^ N)) :=
        mul_le_mul_of_nonneg_left ((show (1 + ‖η‖) ^ N ≤ 2 ^ (N - 1) * (1 + ‖η‖ ^ N) by
          simpa using add_pow_le zero_le_one (norm_nonneg η) N).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le N 1))
            (by positivity))) (norm_nonneg _)
    _ = 2 ^ N * (‖𝓕⁻ ψ η‖ + ‖η‖ ^ N * ‖𝓕⁻ ψ η‖) := by ring
    _ ≤ 2 ^ N * (B * I + B * I) := by gcongr
    _ = 2 ^ (N + 1) * (B * I) := by ring

end Kernel

/-! ### The weighted phase-space norm and multiplication by symbols -/

section Shift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The weighted phase-space (modulation-space) norm
`‖⟨x⟩^a ⟨ξ⟩^b V_w f(x, ξ)‖_{L²(E × E)}` of a Schwartz function `f`. -/
def modulationNorm (w : 𝓢(E, ℂ)) (a b : ℝ) (f : 𝓢(E, F)) : ℝ≥0∞ :=
  eLpNorm (fun z : E × E => (bracket z.1 ^ a * bracket z.2 ^ b) • shortTimeFourier w f z) 2
    volume

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] in
/-- The extended norm of `(bracket z.1 ^ a * bracket z.2 ^ b) • v` equals `ENNReal.ofReal (bracket
z.1 ^ a * bracket z.2 ^ b) * ‖v‖ₑ`. -/
theorem enorm_bracket_smul (a b : ℝ) (z : E × E) (v : F) :
    ‖(bracket z.1 ^ a * bracket z.2 ^ b) • v‖ₑ =
      ENNReal.ofReal (bracket z.1 ^ a * bracket z.2 ^ b) * ‖v‖ₑ := by
  rw [enorm_smul, Real.enorm_eq_ofReal (mul_pos (bracket_rpow_pos _ _)
    (bracket_rpow_pos _ _)).le]

/-- `‖w‖₂² > 0` for a nonzero Schwartz function. -/
theorem integral_norm_sq_pos (w : 𝓢(E, ℂ)) (hw : w ≠ 0) : 0 < ∫ u, ‖w u‖ ^ 2 := by
  have hi : Integrable (fun u => ‖w u‖ ^ 2) := (w.memLp 2 volume).integrable_norm_pow two_ne_zero
  refine (integral_nonneg fun u => by positivity).lt_of_ne fun h => hw ?_
  have h0 := (integral_eq_zero_iff_of_nonneg (fun u => by positivity) hi).1 h.symm
  have hc : Continuous fun u => ‖w u‖ ^ 2 := by fun_prop
  have h1 : (fun u => ‖w u‖ ^ 2) = 0 := (hc.ae_eq_iff_eq volume continuous_const).1 h0
  ext u
  simpa using congrFun h1 u

set_option linter.unusedSectionVars false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Peetre's inequality against a decaying factor:
`⟨x⟩^a (1 + ‖x - x'‖)^{-(⌈|a|⌉ + k)} ≤ 2^{|a|/2} ⟨x'⟩^a (1 + ‖x - x'‖)^{-k}`. -/
theorem bracket_rpow_mul_inv_le (a : ℝ) (x x' : E) (k : ℕ) :
    bracket x ^ a * ((1 + ‖x - x'‖) ^ (⌈|a|⌉₊ + k))⁻¹ ≤
      2 ^ (|a| / 2) * bracket x' ^ a * ((1 + ‖x - x'‖) ^ k)⁻¹ := by
  have hpos : (0 : ℝ) < 1 + ‖x - x'‖ := by positivity
  calc bracket x ^ a * ((1 + ‖x - x'‖) ^ (⌈|a|⌉₊ + k))⁻¹
      ≤ 2 ^ (|a| / 2) * bracket x' ^ a * (1 + ‖x - x'‖) ^ ⌈|a|⌉₊ *
          ((1 + ‖x - x'‖) ^ (⌈|a|⌉₊ + k))⁻¹ := by
        gcongr
        exact (rpow_bracket_le_mul x x' a).trans (mul_le_mul_of_nonneg_left
          (bracket_rpow_le_one_add_pow _ a) (mul_nonneg (by positivity) (bracket_rpow_pos _ _).le))
    _ = 2 ^ (|a| / 2) * bracket x' ^ a * ((1 + ‖x - x'‖) ^ k)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, ← mul_assoc ((1 + ‖x - x'‖) ^ ⌈|a|⌉₊),
          mul_inv_cancel₀ (by positivity), one_mul]

/-- **Multiplication by a symbol in phase space.** If `φ` has temperate growth and
`‖D^i φ(y)‖ ≤ A ⟨y⟩^c` for `i ≤ ⌈|b|⌉ + d + 1`, then for every window `w ≠ 0`
`‖⟨x⟩^a ⟨ξ⟩^b V_w(φ f)‖_{L²} ≤ C ‖⟨x⟩^{a + c} ⟨ξ⟩^b V_w f‖_{L²}`. -/
theorem exists_modulationNorm_smulLeftCLM_le (w : 𝓢(E, ℂ)) (hw : w ≠ 0) {φ : E → ℂ}
    (hφ : φ.HasTemperateGrowth) {A c : ℝ} (a b : ℝ)
    (hA : ∀ i ≤ ⌈|b|⌉₊ + Module.finrank ℝ E + 1, ∀ y,
      ‖iteratedFDeriv ℝ i φ y‖ ≤ A * bracket y ^ c) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      modulationNorm w a b (SchwartzMap.smulLeftCLM F φ f) ≤ C * modulationNorm w (a + c) b f := by
  set d := Module.finrank ℝ E
  set N := ⌈|b|⌉₊ + d + 1
  set M := ⌈|a|⌉₊ + (d + 1)
  obtain ⟨K, hK0, hK⟩ := exists_norm_fourierInv_stftKernel_le w hφ.1 hA M
  set c₀ : ℝ := ∫ u, ‖w u‖ ^ 2
  have hc₀ : 0 < c₀ := integral_norm_sq_pos w hw
  set C₁ : ℝ := c₀⁻¹ * K * 2 ^ (|a| / 2) * 2 ^ (|b| / 2) with hC₁
  have hC₁0 : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hc₀.le) hK0) (by positivity)) (by positivity)
  set L : E × E → ℝ≥0∞ := fun u => ENNReal.ofReal
    (((1 + ‖u.1‖) ^ (d + 1))⁻¹ * ((1 + ‖u.2‖) ^ (d + 1))⁻¹)
  have hLm : Measurable L := by fun_prop
  have hL : ∫⁻ u, L u ≠ ⊤ := by
    have hIi : Integrable (fun u : E => ((1 + ‖u‖) ^ (d + 1))⁻¹) := by
      have h := integrable_one_add_norm (E := E) (μ := volume) (r := (d + 1 : ℕ))
        (by push_cast; linarith)
      refine h.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have e : ∫⁻ u, L u = (∫⁻ u : E, ENNReal.ofReal (((1 + ‖u‖) ^ (d + 1))⁻¹)) *
        ∫⁻ u : E, ENNReal.ofReal (((1 + ‖u‖) ^ (d + 1))⁻¹) := by
      rw [← lintegral_prod_mul (by fun_prop) (by fun_prop)]
      simp only [L, Measure.volume_eq_prod]
      congr 1 with u
      rw [ENNReal.ofReal_mul (by positivity)]
    rw [e]
    exact ENNReal.mul_ne_top (hIi.lintegral_lt_top.ne) (hIi.lintegral_lt_top.ne)
  refine ⟨ENNReal.ofReal C₁ * ∫⁻ u, L u, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL,
    fun f => ?_⟩
  set g : E × E → F := fun z => (bracket z.1 ^ (a + c) * bracket z.2 ^ b) • shortTimeFourier w f z
  have hgm : AEStronglyMeasurable g volume :=
    ((((continuous_bracket_rpow (a + c)).comp continuous_fst).mul
      ((continuous_bracket_rpow b).comp continuous_snd)).smul
        (continuous_shortTimeFourier w f)).aestronglyMeasurable
  have hpt : ∀ z : E × E, ‖(bracket z.1 ^ a * bracket z.2 ^ b) •
      shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f) z‖ₑ ≤
        ∫⁻ z', (ENNReal.ofReal C₁ • L) (z - z') * ‖g z'‖ₑ := by
    rintro ⟨x, ξ⟩
    set G : E → E → F := fun x' ξ' =>
      𝓕⁻ (stftKernel w φ x x') (ξ' - ξ) • shortTimeFourier w f (x', ξ')
    set Kb : E → E → ℝ := fun x' ξ' => K * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹ *
      ((1 + ‖ξ' - ξ‖) ^ N)⁻¹
    have hV : shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f) (x, ξ) =
        ((c₀⁻¹ : ℝ) : ℂ) • ∫ x', ∫ ξ', G x' ξ' := by
      rw [← smul_shortTimeFourier_smulLeftCLM w hφ f x ξ, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc₀.ne', Complex.ofReal_one, one_smul]
    have h2 : ‖∫ x', ∫ ξ', G x' ξ'‖ₑ ≤
        ∫⁻ x', ∫⁻ ξ', ENNReal.ofReal (Kb x' ξ') * ‖shortTimeFourier w f (x', ξ')‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x' => ?_)
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ξ' => ?_)
      simp only [G, Kb, enorm_smul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hK x x' (ξ' - ξ))
    have hwt : 0 ≤ bracket x ^ a * bracket ξ ^ b :=
      (mul_pos (bracket_rpow_pos _ _) (bracket_rpow_pos _ _)).le
    have hreal : ∀ x' ξ', bracket x ^ a * bracket ξ ^ b * (c₀⁻¹ * Kb x' ξ') ≤
        C₁ * (((1 + ‖(x - x')‖) ^ (d + 1))⁻¹ * ((1 + ‖(ξ - ξ')‖) ^ (d + 1))⁻¹) *
          (bracket x' ^ (a + c) * bracket ξ' ^ b) := fun x' ξ' => by
      have ha := bracket_rpow_mul_inv_le a x x' (d + 1)
      have hb := bracket_rpow_mul_inv_le b ξ ξ' (d + 1)
      have hN : N = ⌈|b|⌉₊ + (d + 1) := by simp only [N]; omega
      rw [← hN] at hb
      have e : bracket x ^ a * bracket ξ ^ b * (c₀⁻¹ * Kb x' ξ') =
          c₀⁻¹ * K * bracket x' ^ c * (bracket x ^ a * ((1 + ‖x - x'‖) ^ M)⁻¹) *
            (bracket ξ ^ b * ((1 + ‖ξ' - ξ‖) ^ N)⁻¹) := by
        simp only [Kb]
        ring
      rw [e, Real.rpow_add (bracket_pos x'), norm_sub_rev ξ' ξ]
      have hc0 : 0 ≤ c₀⁻¹ * K * bracket x' ^ c :=
        mul_nonneg (mul_nonneg (inv_nonneg.2 hc₀.le) hK0) (bracket_rpow_pos _ _).le
      calc c₀⁻¹ * K * bracket x' ^ c * (bracket x ^ a * ((1 + ‖x - x'‖) ^ M)⁻¹) *
            (bracket ξ ^ b * ((1 + ‖ξ - ξ'‖) ^ N)⁻¹)
          ≤ c₀⁻¹ * K * bracket x' ^ c *
              (2 ^ (|a| / 2) * bracket x' ^ a * ((1 + ‖x - x'‖) ^ (d + 1))⁻¹) *
              (2 ^ (|b| / 2) * bracket ξ' ^ b * ((1 + ‖ξ - ξ'‖) ^ (d + 1))⁻¹) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ha hc0) hb
              (mul_nonneg (bracket_rpow_pos _ _).le (by positivity))
              (mul_nonneg hc0 (mul_nonneg (mul_nonneg (by positivity)
                (bracket_rpow_pos _ _).le) (by positivity)))
        _ = _ := by rw [hC₁]; ring
    -- assemble
    rw [enorm_bracket_smul, hV, enorm_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hc₀.le)]
    calc ENNReal.ofReal (bracket (x, ξ).1 ^ a * bracket (x, ξ).2 ^ b) *
          (ENNReal.ofReal c₀⁻¹ * ‖∫ x', ∫ ξ', G x' ξ'‖ₑ)
        ≤ ENNReal.ofReal (bracket x ^ a * bracket ξ ^ b) * (ENNReal.ofReal c₀⁻¹ *
            ∫⁻ x', ∫⁻ ξ', ENNReal.ofReal (Kb x' ξ') * ‖shortTimeFourier w f (x', ξ')‖ₑ) := by
          gcongr
      _ = ∫⁻ x', ∫⁻ ξ', ENNReal.ofReal (bracket x ^ a * bracket ξ ^ b * (c₀⁻¹ * Kb x' ξ')) *
            ‖shortTimeFourier w f (x', ξ')‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1 with x'
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1 with ξ'
          have hKb : 0 ≤ Kb x' ξ' := mul_nonneg (mul_nonneg (mul_nonneg hK0
            (bracket_rpow_pos _ _).le) (by positivity)) (by positivity)
          rw [ENNReal.ofReal_mul hwt, ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le)]
          ring
      _ ≤ ∫⁻ x', ∫⁻ ξ', (ENNReal.ofReal C₁ • L) ((x, ξ) - (x', ξ')) * ‖g (x', ξ')‖ₑ := by
          refine lintegral_mono fun x' => lintegral_mono fun ξ' => ?_
          have e1 : (ENNReal.ofReal C₁ • L) ((x, ξ) - (x', ξ')) = ENNReal.ofReal
              (C₁ * (((1 + ‖x - x'‖) ^ (d + 1))⁻¹ * ((1 + ‖ξ - ξ'‖) ^ (d + 1))⁻¹)) := by
            simp only [L, Pi.smul_apply, smul_eq_mul, Prod.mk_sub_mk]
            rw [ENNReal.ofReal_mul hC₁0]
          have e2 : ‖g (x', ξ')‖ₑ = ENNReal.ofReal (bracket x' ^ (a + c) * bracket ξ' ^ b) *
              ‖shortTimeFourier w f (x', ξ')‖ₑ := enorm_bracket_smul (a + c) b (x', ξ') _
          rw [e1, e2]
          conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC₁0 (by positivity))]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hreal x' ξ')) zero_le
      _ = ∫⁻ z', (ENNReal.ofReal C₁ • L) ((x, ξ) - z') * ‖g z'‖ₑ := by
          rw [Measure.volume_eq_prod, lintegral_prod _ (by
            refine ((hLm.const_smul _).comp (measurable_const.sub measurable_id)).aemeasurable.mul
              ?_
            exact hgm.enorm)]
  haveI : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := eLpNorm_le_lintegral_mul_of_enorm_le (μ := (volume : Measure (E × E))) (p := 2)
    one_le_two (hLm.const_smul (ENNReal.ofReal C₁)).aemeasurable hgm
    (Filter.Eventually.of_forall hpt)
  have hm : AEStronglyMeasurable
      (fun z : E × E => (bracket z.1 ^ a * bracket z.2 ^ b) •
        shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f) z) volume :=
    ((((continuous_bracket_rpow a).comp continuous_fst).mul
      ((continuous_bracket_rpow b).comp continuous_snd)).smul
        (continuous_shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f))).aestronglyMeasurable
  rw [eLpNormWithoutMeasurability_eq hm] at h
  refine h.trans_eq ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end Shift

/-! ### Phase-space symmetry of the weighted norm -/

section Symmetry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- `(fun z : E × E => (z.2, -z.1))` pushes `volume` forward to `volume`. -/
theorem measurePreserving_swap_neg :
    MeasurePreserving (fun z : E × E => (z.2, -z.1)) volume volume := by
  have h1 : MeasurePreserving (Prod.swap : E × E → E × E) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving (Prod.map id (fun x : E => -x)) (volume : Measure (E × E))
      volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact h2.comp h1

/-- **Phase-space symmetry**: `‖⟨x⟩^a ⟨ξ⟩^b V_w f‖ = ‖⟨x⟩^b ⟨ξ⟩^a V_{𝓕⁻w} (𝓕f)‖`. -/
theorem modulationNorm_fourier (w : 𝓢(E, ℂ)) (a b : ℝ) (f : 𝓢(E, F)) :
    modulationNorm (𝓕⁻ w) b a (𝓕 f) = modulationNorm w a b f := by
  simp only [modulationNorm]
  have hT := measurePreserving_swap_neg (E := E)
  have hm : AEStronglyMeasurable (fun z : E × E => (bracket z.1 ^ b * bracket z.2 ^ a) •
      shortTimeFourier (𝓕⁻ w) (𝓕 f) z) volume :=
    ((((continuous_bracket_rpow b).comp continuous_fst).mul ((continuous_bracket_rpow a).comp
      continuous_snd)).smul (continuous_shortTimeFourier _ _)).aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving hm hT]
  have hm' : AEStronglyMeasurable
      (fun z : E × E => (bracket z.1 ^ a * bracket z.2 ^ b) • shortTimeFourier w f z)
      volume :=
    ((((continuous_bracket_rpow a).comp continuous_fst).mul ((continuous_bracket_rpow b).comp
      continuous_snd)).smul (continuous_shortTimeFourier w f)).aestronglyMeasurable
  refine eLpNorm_congr_norm_ae (hm.comp_measurePreserving hT) hm'
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, norm_smul]
  rw [show z = (z.1, z.2) from rfl, shortTimeFourier_eq_fourier w f z.1 z.2, Circle.norm_smul]
  simp only [mul_comm (bracket z.2 ^ b), bracket_neg]

end Symmetry

/-! ### The position weight: `‖⟨x⟩^a V_w f‖ ≈ ‖⟨y⟩^a f‖` -/

section Position

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `x ≤ K^{1/2} y` from `x² ≤ K y²` in `ℝ≥0∞`. -/
theorem le_rpow_inv_two_mul_of_sq_le {x y K : ℝ≥0∞} (h : x ^ 2 ≤ K * y ^ 2) :
    x ≤ K ^ (2⁻¹ : ℝ) * y := by
  have e : ∀ t : ℝ≥0∞, (t ^ 2) ^ (2⁻¹ : ℝ) = t := fun t => by
    simpa using ENNReal.pow_rpow_inv_natCast (n := 2) two_ne_zero t
  calc x = (x ^ 2) ^ (2⁻¹ : ℝ) := (e x).symm
    _ ≤ (K * y ^ 2) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = K ^ (2⁻¹ : ℝ) * y := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e]

omit [CompleteSpace F] in
/-- The weighted `L²` norm `‖⟨y⟩^a f‖_{L²}`. -/
theorem eLpNorm_bracket_smul_sq (a : ℝ) (g : E → F) :
    eLpNormWithoutMeasurability (fun y => bracket y ^ a • g y) 2 volume ^ 2 =
      ∫⁻ y, ENNReal.ofReal (bracket y ^ (2 * a)) * ‖g y‖ₑ ^ 2 := by
  rw [eLpNorm_two_sq]
  congr 1 with y
  rw [enorm_smul, Real.enorm_eq_ofReal (bracket_rpow_pos y a).le, mul_pow,
    ← ENNReal.ofReal_pow (bracket_rpow_pos y a).le, ← Real.rpow_natCast,
    ← Real.rpow_mul (bracket_pos y).le]
  norm_num [mul_comm]

omit [CompleteSpace F] in
/-- The weighted square integral expressed using Mathlib's norm for an a.e. measurable function. -/
theorem eLpNorm_bracket_smul_sq_of_aestronglyMeasurable (a : ℝ) {g : E → F}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun y => bracket y ^ a • g y) 2 volume ^ 2 =
      ∫⁻ y, ENNReal.ofReal (bracket y ^ (2 * a)) * ‖g y‖ₑ ^ 2 := by
  have hm : AEStronglyMeasurable (fun y => bracket y ^ a • g y) volume :=
    (continuous_bracket_rpow a).aestronglyMeasurable.smul hg
  rw [← eLpNormWithoutMeasurability_eq hm, eLpNorm_bracket_smul_sq]

/-- The position-weighted phase-space norm as a single integral:
`‖⟨x⟩^a V_w f‖² = ∫ ‖f(y)‖² (∫ ⟨x⟩^{2a} |w(y - x)|² dx) dy`. -/
theorem modulationNorm_sq_eq (w : 𝓢(E, ℂ)) (a : ℝ) (f : 𝓢(E, F)) :
    modulationNorm w a 0 f ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 *
      ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2 := by
  have hc : Continuous (fun z : E × E => (bracket z.1 ^ a * bracket z.2 ^ (0 : ℝ)) •
      shortTimeFourier w f z) :=
    ((((continuous_bracket_rpow a).comp continuous_fst).mul
      ((continuous_bracket_rpow 0).comp continuous_snd)).smul (continuous_shortTimeFourier w f))
  rw [modulationNorm, ← eLpNormWithoutMeasurability_eq hc.aestronglyMeasurable,
    eLpNorm_two_sq, Measure.volume_eq_prod,
    lintegral_prod _ (hc.enorm.measurable.pow_const 2).aemeasurable]
  have h1 : ∀ x : E, ∫⁻ ξ, ‖(bracket (x, ξ).1 ^ a * bracket (x, ξ).2 ^ (0 : ℝ)) •
      shortTimeFourier w f (x, ξ)‖ₑ ^ 2 = ENNReal.ofReal (bracket x ^ (2 * a)) *
        ∫⁻ y, ‖w (y - x)‖ₑ ^ 2 * ‖f y‖ₑ ^ 2 := fun x => by
    rw [← lintegral_enorm_sq_shortTimeFourier w f x,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1 with ξ
    rw [Real.rpow_zero, mul_one, enorm_smul, Real.enorm_eq_ofReal (bracket_rpow_pos x a).le,
      mul_pow, ← ENNReal.ofReal_pow (bracket_rpow_pos x a).le, ← Real.rpow_natCast,
      ← Real.rpow_mul (bracket_pos x).le]
    norm_num [mul_comm]
  simp_rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by
    exact (((continuous_bracket_rpow (2 * a)).comp continuous_fst).measurable.ennreal_ofReal.mul
      (((w.continuous.comp (continuous_snd.sub continuous_fst)).enorm.measurable.pow_const 2).mul
        ((f.continuous.comp continuous_snd).enorm.measurable.pow_const 2))).aemeasurable)]
  congr 1 with y
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.pow_ne_top enorm_ne_top)]
  congr 1 with x
  ring

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `∫ ⟨u⟩^s |w(u)|² du < ∞` for a Schwartz function `w`. -/
theorem lintegral_bracket_rpow_mul_enorm_sq_ne_top (w : 𝓢(E, ℂ)) (s : ℝ) :
    ∫⁻ u, ENNReal.ofReal (bracket u ^ s) * ‖w u‖ₑ ^ 2 ≠ ⊤ := by
  set d := Module.finrank ℝ E
  obtain ⟨S, hS0, hS⟩ := exists_norm_iteratedFDeriv_le_inv_one_add_pow w (⌈|s|⌉₊ + (d + 1)) 0
  have hIi : Integrable (fun u : E => ((1 + ‖u‖) ^ (d + 1))⁻¹) := by
    have h := integrable_one_add_norm (E := E) (μ := volume) (r := (d + 1 : ℕ))
      (by push_cast; linarith)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ne_top_of_le_ne_top ((hIi.const_mul (S * S)).lintegral_lt_top.ne)
    (lintegral_mono fun u => ?_)
  have hw := hS 0 le_rfl u
  rw [norm_iteratedFDeriv_zero] at hw
  have hb : bracket u ^ s ≤ (1 + ‖u‖) ^ ⌈|s|⌉₊ :=
    (bracket_rpow_mono (le_abs_self s)).trans (bracket_rpow_le_one_add_pow u s)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
    (bracket_rpow_pos u s).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : (0 : ℝ) < 1 + ‖u‖ := by positivity
  calc bracket u ^ s * ‖w u‖ ^ 2 ≤ (1 + ‖u‖) ^ ⌈|s|⌉₊ * (S * ((1 + ‖u‖) ^ (⌈|s|⌉₊ + (d + 1)))⁻¹)
        * (S * ((1 + ‖u‖) ^ (⌈|s|⌉₊ + (d + 1)))⁻¹) := by
        rw [sq, ← mul_assoc]
        gcongr
    _ ≤ (1 + ‖u‖) ^ ⌈|s|⌉₊ * (S * ((1 + ‖u‖) ^ (⌈|s|⌉₊ + (d + 1)))⁻¹) * S := by
        have hX : ((1 + ‖u‖) ^ (⌈|s|⌉₊ + (d + 1)))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg u]))
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hS0 hX)
          (mul_nonneg (by positivity) (mul_nonneg hS0 (by positivity)))
    _ = S * S * ((1 + ‖u‖) ^ (d + 1))⁻¹ := by
        rw [pow_add, mul_inv]
        field_simp

/-- `∫ ⟨u⟩^s |w(u)|² du > 0` for a nonzero Schwartz function `w`. -/
theorem lintegral_bracket_rpow_mul_enorm_sq_pos (w : 𝓢(E, ℂ)) (hw : w ≠ 0) (s : ℝ) :
    0 < ∫⁻ u, ENNReal.ofReal (bracket u ^ s) * ‖w u‖ₑ ^ 2 := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, w u₀ ≠ 0 := by
    by_contra h
    exact hw (SchwartzMap.ext fun u => not_not.1 (not_exists.1 h u))
  have hm : Measurable fun u : E => ENNReal.ofReal (bracket u ^ s) * ‖w u‖ₑ ^ 2 :=
    (continuous_bracket_rpow s).measurable.ennreal_ofReal.mul
      (w.continuous.enorm.measurable.pow_const 2)
  rw [lintegral_pos_iff_support hm]
  have hopen : IsOpen {u : E | w u ≠ 0} := isOpen_ne_fun w.continuous continuous_const
  refine (hopen.measure_pos volume ⟨u₀, hu₀⟩).trans_le (measure_mono fun u hu => ?_)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or, not_le,
    pow_eq_zero_iff two_ne_zero, enorm_eq_zero]
  exact ⟨bracket_rpow_pos u s, hu⟩

/-- **Position weights in phase space (upper bound)**:
`‖⟨x⟩^a V_w f‖_{L²} ≤ C ‖⟨y⟩^a f‖_{L²}`. -/
theorem modulationNorm_le_eLpNorm (w : 𝓢(E, ℂ)) (a : ℝ) (f : 𝓢(E, F)) :
    modulationNorm w a 0 f ≤ (ENNReal.ofReal (2 ^ (|2 * a| / 2)) *
      ∫⁻ u, ENNReal.ofReal (bracket u ^ |2 * a|) * ‖w u‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
        eLpNorm (fun y => bracket y ^ a • f y) 2 volume := by
  refine le_rpow_inv_two_mul_of_sq_le ?_
  rw [modulationNorm_sq_eq,
    eLpNorm_bracket_smul_sq_of_aestronglyMeasurable a f.continuous.aestronglyMeasurable, ← lintegral_const_mul' _ _ (by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_bracket_rpow_mul_enorm_sq_ne_top w _))]
  refine lintegral_mono fun y => ?_
  have h : ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ (|2 * a| / 2) * bracket y ^ (2 * a)) *
        ∫⁻ u, ENNReal.ofReal (bracket u ^ |2 * a|) * ‖w u‖ₑ ^ 2 := by
    rw [← lintegral_sub_left_eq_self (μ := volume) (fun u => ENNReal.ofReal (bracket u ^ |2 * a|) *
      ‖w u‖ₑ ^ 2) y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos (by positivity) (bracket_rpow_pos y _)).le]
    gcongr
    rw [bracket_sub_comm]
    exact rpow_bracket_le_mul x y (2 * a)
  calc ‖f y‖ₑ ^ 2 * ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2
      ≤ ‖f y‖ₑ ^ 2 * (ENNReal.ofReal (2 ^ (|2 * a| / 2) * bracket y ^ (2 * a)) *
        ∫⁻ u, ENNReal.ofReal (bracket u ^ |2 * a|) * ‖w u‖ₑ ^ 2) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      ring

/-- **Position weights in phase space (lower bound)**:
`‖⟨y⟩^a f‖_{L²} ≤ C ‖⟨x⟩^a V_w f‖_{L²}` for a window `w ≠ 0`. -/
theorem eLpNorm_le_modulationNorm (w : 𝓢(E, ℂ)) (hw : w ≠ 0) (a : ℝ) (f : 𝓢(E, F)) :
    eLpNorm (fun y => bracket y ^ a • f y) 2 volume ≤ ((ENNReal.ofReal (2 ^ (-(|2 * a| / 2))) *
      ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2)⁻¹) ^ (2⁻¹ : ℝ) *
        modulationNorm w a 0 f := by
  set c := ENNReal.ofReal (2 ^ (-(|2 * a| / 2))) *
    ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (lintegral_bracket_rpow_mul_enorm_sq_pos w hw _).ne'
  have hcw : ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2 ≤
      ∫⁻ u, ENNReal.ofReal (bracket u ^ |2 * a|) * ‖w u‖ₑ ^ 2 :=
    lintegral_mono fun u => mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (bracket_rpow_mono (ξ := u) (by linarith [abs_nonneg (2 * a)]))) _
  have hcT : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (lintegral_bracket_rpow_mul_enorm_sq_ne_top w (|2 * a|)) hcw)
  refine le_rpow_inv_two_mul_of_sq_le ?_
  have hcm : c * eLpNorm (fun y => bracket y ^ a • f y) 2 volume ^ 2 ≤
      modulationNorm w a 0 f ^ 2 := by
    rw [modulationNorm_sq_eq,
    eLpNorm_bracket_smul_sq_of_aestronglyMeasurable a f.continuous.aestronglyMeasurable, ← lintegral_const_mul' _ _ hcT]
    refine lintegral_mono fun y => ?_
    have h : ENNReal.ofReal (2 ^ (-(|2 * a| / 2)) * bracket y ^ (2 * a)) *
        ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2 ≤
          ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2 := by
      rw [← lintegral_sub_left_eq_self (μ := volume)
        (fun u => ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2) y,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos (by positivity) (bracket_rpow_pos y _)).le]
      gcongr
      have hp := rpow_bracket_le_mul y x (2 * a)
      have hR : 0 < bracket (y - x) ^ |2 * a| := bracket_rpow_pos _ _
      rw [Real.rpow_neg (bracket_pos _).le, Real.rpow_neg (by positivity)]
      calc (2 ^ (|2 * a| / 2))⁻¹ * bracket y ^ (2 * a) * (bracket (y - x) ^ |2 * a|)⁻¹
          ≤ (2 ^ (|2 * a| / 2))⁻¹ * (2 ^ (|2 * a| / 2) * bracket x ^ (2 * a) *
              bracket (y - x) ^ |2 * a|) * (bracket (y - x) ^ |2 * a|)⁻¹ := by gcongr
        _ = bracket x ^ (2 * a) := by field_simp
    calc c * (ENNReal.ofReal (bracket y ^ (2 * a)) * ‖f y‖ₑ ^ 2)
        = ‖f y‖ₑ ^ 2 * (ENNReal.ofReal (2 ^ (-(|2 * a| / 2)) * bracket y ^ (2 * a)) *
            ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ _ := by gcongr
  calc eLpNorm (fun y => bracket y ^ a • f y) 2 volume ^ 2
      = c⁻¹ * (c * eLpNorm (fun y => bracket y ^ a • f y) 2 volume ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, one_mul]
    _ ≤ c⁻¹ * modulationNorm w a 0 f ^ 2 := by gcongr

end Position

/-! ### The order equivalence on Schwartz functions -/

section OrderEquivalence

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `⟨v⟩^ℓ` (`PDEResLib.bracketWeight`) is a symbol of order `ℓ`. -/
theorem exists_norm_iteratedFDeriv_bracketWeight_le (k : ℕ) (ℓ : ℝ) :
    ∃ C, ∀ i ≤ k, ∀ y : E, ‖iteratedFDeriv ℝ i (bracketWeight ℓ) y‖ ≤ C * bracket y ^ ℓ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_bracket_rpow_le (E := E) k ℓ
  refine ⟨C, fun i hi y => ?_⟩
  have e : (bracketWeight ℓ : E → ℂ) = Complex.ofRealLI ∘ fun y => bracket y ^ ℓ := by
    funext y
    rw [Function.comp_apply, bracketWeight_eq]
    rfl
  rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left _
    (contDiff_bracket_rpow ℓ).contDiffAt (by exact_mod_cast le_top)]
  exact hC i hi y

omit [InnerProductSpace ℂ F] in
/-- Multiplication by `⟨v⟩^ℓ` shifts the position weight of the phase-space norm by `ℓ`. -/
theorem exists_modulationNorm_smulLeftCLM_bracketWeight_le [NormedSpace ℂ F] (w : 𝓢(E, ℂ))
    (hw : w ≠ 0) (a b ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm w a b
      (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ≤ C * modulationNorm w (a + ℓ) b f := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_bracketWeight_le (E := E)
    (⌈|b|⌉₊ + Module.finrank ℝ E + 1) ℓ
  exact exists_modulationNorm_smulLeftCLM_le w hw (hasTemperateGrowth_bracketWeight ℓ) a b hA

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- `SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) (SchwartzMap.smulLeftCLM F (bracketWeight ℓ)
f)` equals `f`. -/
theorem smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight_schwartz [NormedSpace ℂ F]
    (ℓ : ℝ) (f : 𝓢(E, F)) :
    SchwartzMap.smulLeftCLM F (bracketWeight (-ℓ)) (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f)
      = f := by
  rw [SchwartzMap.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_bracketWeight (-ℓ))
    (hasTemperateGrowth_bracketWeight ℓ), bracketWeight_mul_bracketWeight, neg_add_cancel,
    bracketWeight_zero, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply]

omit [InnerProductSpace ℂ F] in
/-- The converse shift: `‖⟨x⟩^{a+ℓ} ⟨ξ⟩^b V_w f‖ ≤ C ‖⟨x⟩^a ⟨ξ⟩^b V_w(⟨v⟩^ℓ f)‖`. -/
theorem exists_modulationNorm_le_smulLeftCLM_bracketWeight [NormedSpace ℂ F] (w : 𝓢(E, ℂ))
    (hw : w ≠ 0) (a b ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm w (a + ℓ) b f ≤
      C * modulationNorm w a b (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) := by
  obtain ⟨C, hC, h⟩ := exists_modulationNorm_smulLeftCLM_bracketWeight_le (F := F) w hw (a + ℓ) b
    (-ℓ)
  refine ⟨C, hC, fun f => ?_⟩
  have := h (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f)
  rwa [smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight_schwartz,
    show a + ℓ + -ℓ = a by ring] at this

/-- A fixed nonzero window, the Gaussian `e^{-‖x‖²}`. -/
def gaussianWindow : 𝓢(E, ℂ) := ComplexGaussianSchwartz.gaussianS 1 (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(gaussianWindow : 𝓢(E, ℂ))` is nonzero. -/
theorem gaussianWindow_ne_zero : (gaussianWindow : 𝓢(E, ℂ)) ≠ 0 := fun h => by
  have := congrArg (fun g : 𝓢(E, ℂ) => g 0) h
  simp [gaussianWindow] at this

/-- If `w ≠ 0`, then the inverse Fourier transform of `w` is nonzero. -/
theorem fourierInv_ne_zero {w : 𝓢(E, ℂ)} (hw : w ≠ 0) : 𝓕⁻ w ≠ 0 := fun h => hw <| by
  rw [← (FourierTransform.fourier_fourierInv_eq w : 𝓕 (𝓕⁻ w) = w), h,
    FourierTransform.fourier_zero]

/-- `‖⟨x⟩^a V_w f‖ ≤ C ‖⟨y⟩^a f‖` with a constant independent of `f`. -/
theorem exists_modulationNorm_le_eLpNorm (w : 𝓢(E, ℂ)) (a : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      modulationNorm w a 0 f ≤ C * eLpNorm (fun y => bracket y ^ a • f y) 2 volume :=
  ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_bracket_rpow_mul_enorm_sq_ne_top w _)), modulationNorm_le_eLpNorm w a⟩

/-- `‖⟨y⟩^a f‖ ≤ C ‖⟨x⟩^a V_w f‖` for a window `w ≠ 0`. -/
theorem exists_eLpNorm_le_modulationNorm (w : 𝓢(E, ℂ)) (hw : w ≠ 0) (a : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun y => bracket y ^ a • f y) 2 volume ≤ C * modulationNorm w a 0 f := by
  refine ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.2 (mul_ne_zero
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (lintegral_bracket_rpow_mul_enorm_sq_pos w hw _).ne')),
    eLpNorm_le_modulationNorm w hw a⟩

/-- The Fourier transform of `SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f` equals
`SchwartzMap.smulLeftCLM F (bracketWeight m) (𝓕 f)`. -/
theorem fourier_fourierMultiplierCLM_bracketWeight_eq (m : ℝ) (f : 𝓢(E, F)) :
    𝓕 (SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f) =
      SchwartzMap.smulLeftCLM F (bracketWeight m) (𝓕 f) := by
  ext ξ
  rw [fourier_fourierMultiplierCLM_bracketWeight,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight m)]

/-- **The modulation-space description of `‖⟨v⟩^ℓ ⟨D⟩^m f‖`**:
`‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≈ ‖⟨x⟩^ℓ ⟨ξ⟩^m V_w f‖_{L²}`, upper bound. -/
theorem exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le_modulationNorm (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun x => bracket x ^ ℓ • SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume ≤ C * modulationNorm gaussianWindow ℓ m f := by
  set w : 𝓢(E, ℂ) := gaussianWindow
  have hw : w ≠ 0 := gaussianWindow_ne_zero
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_le_modulationNorm (F := F) w hw ℓ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_smulLeftCLM_bracketWeight_le (F := F) (𝓕⁻ w)
    (fourierInv_ne_zero hw) 0 ℓ m
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, fun f => ?_⟩
  refine (h₁ _).trans ?_
  rw [← modulationNorm_fourier, fourier_fourierMultiplierCLM_bracketWeight_eq, mul_assoc]
  gcongr
  refine (h₂ _).trans_eq ?_
  rw [zero_add, modulationNorm_fourier]

/-- **The modulation-space description of `‖⟨v⟩^ℓ ⟨D⟩^m f‖`**, lower bound. -/
theorem exists_modulationNorm_le_eLpNorm_bracket_smul_fourierMultiplierCLM (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm gaussianWindow ℓ m f ≤
      C * eLpNorm (fun x => bracket x ^ ℓ •
        SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume := by
  set w : 𝓢(E, ℂ) := gaussianWindow
  have hw : w ≠ 0 := gaussianWindow_ne_zero
  obtain ⟨C₁, hC₁, h₁⟩ := exists_modulationNorm_le_eLpNorm (F := F) w ℓ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_le_smulLeftCLM_bracketWeight (F := F) (𝓕⁻ w)
    (fourierInv_ne_zero hw) 0 ℓ m
  refine ⟨C₂ * C₁, ENNReal.mul_ne_top hC₂ hC₁, fun f => ?_⟩
  have h2 := h₂ (𝓕 f)
  rw [zero_add, modulationNorm_fourier] at h2
  refine h2.trans ?_
  rw [mul_assoc, ← fourier_fourierMultiplierCLM_bracketWeight_eq, modulationNorm_fourier]
  gcongr
  exact h₁ _

/-- **The modulation-space description of `‖⟨D⟩^m (⟨v⟩^ℓ f)‖`**, upper bound. -/
theorem exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le_modulationNorm (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun ξ => bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ)
        2 volume ≤ C * modulationNorm gaussianWindow ℓ m f := by
  set w : 𝓢(E, ℂ) := gaussianWindow
  have hw : w ≠ 0 := gaussianWindow_ne_zero
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_le_modulationNorm (F := F) (𝓕⁻ w)
    (fourierInv_ne_zero hw) m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_smulLeftCLM_bracketWeight_le (F := F) w hw 0 m ℓ
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, fun f => ?_⟩
  refine (h₁ _).trans ?_
  rw [modulationNorm_fourier, mul_assoc]
  gcongr
  refine (h₂ _).trans_eq ?_
  rw [zero_add]

/-- **The modulation-space description of `‖⟨D⟩^m (⟨v⟩^ℓ f)‖`**, lower bound. -/
theorem exists_modulationNorm_le_eLpNorm_bracket_smul_fourier_smulLeftCLM (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm gaussianWindow ℓ m f ≤
      C * eLpNorm (fun ξ => bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ)
        2 volume := by
  set w : 𝓢(E, ℂ) := gaussianWindow
  have hw : w ≠ 0 := gaussianWindow_ne_zero
  obtain ⟨C₁, hC₁, h₁⟩ := exists_modulationNorm_le_eLpNorm (F := F) (𝓕⁻ w) m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_le_smulLeftCLM_bracketWeight (F := F) w hw 0 m ℓ
  refine ⟨C₂ * C₁, ENNReal.mul_ne_top hC₂ hC₁, fun f => ?_⟩
  have h2 := h₂ f
  rw [zero_add] at h2
  refine h2.trans ?_
  rw [mul_assoc, ← modulationNorm_fourier]
  gcongr
  exact h₁ _

/-- **Equivalence of the two orders on Schwartz functions**:
`‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≤ C ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²}` for all real `m, ℓ`, where
`‖⟨D⟩^m g‖_{L²} = ‖⟨ξ⟩^m 𝓕g‖_{L²}`. -/
theorem exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun x => bracket x ^ ℓ • SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume ≤ C * eLpNorm (fun ξ => bracket ξ ^ m •
          𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ) 2 volume := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le_modulationNorm
    (E := E) (F := F) m ℓ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_le_eLpNorm_bracket_smul_fourier_smulLeftCLM
    (E := E) (F := F) m ℓ
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, fun f => (h₁ f).trans ?_⟩
  rw [mul_assoc]
  gcongr
  exact h₂ f

/-- **Equivalence of the two orders on Schwartz functions**, converse:
`‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²} ≤ C ‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²}` for all real `m, ℓ`. -/
theorem exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun ξ => bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ)
        2 volume ≤ C * eLpNorm (fun x => bracket x ^ ℓ •
          SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x) 2 volume := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le_modulationNorm
    (E := E) (F := F) m ℓ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_le_eLpNorm_bracket_smul_fourierMultiplierCLM
    (E := E) (F := F) m ℓ
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, fun f => (h₁ f).trans ?_⟩
  rw [mul_assoc]
  gcongr
  exact h₂ f

end OrderEquivalence

end PhaseSpace

end PDEResLib
