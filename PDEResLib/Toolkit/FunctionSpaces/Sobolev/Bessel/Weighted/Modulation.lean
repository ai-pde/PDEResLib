import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ShortTimeFourier
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierDecayTopOrder
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.Symbols
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.FourierL1KernelBound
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
    ‖iteratedFDeriv ℝ k (fun y : E ↦ innerSL ℝ y) y‖ ≤ bracket y := by
  rcases k with _ | k
  · simpa using norm_le_bracket y
  have h : fderiv ℝ (fun y : E ↦ innerSL ℝ y) = fun _ ↦ innerSL ℝ :=
    funext fun _ ↦ (innerSL ℝ).fderiv
  rw [← norm_iteratedFDeriv_fderiv, h]
  rcases k with _ | k
  · simpa using (norm_innerSL_le (𝕜 := ℝ) (E := E)).trans (one_le_bracket y)
  · simpa [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)] using (bracket_pos y).le

/-- The Fréchet derivative of `(fun y : E ↦ bracket y ^ ℓ)` is given pointwise by `fun y ↦ ℓ •
(bracket y ^ (ℓ - 2) • innerSL ℝ y)`. -/
theorem fderiv_bracket_rpow_eq (ℓ : ℝ) :
    fderiv ℝ (fun y : E ↦ bracket y ^ ℓ) =
      fun y ↦ ℓ • (bracket y ^ (ℓ - 2) • innerSL ℝ y) := by
  funext y
  rw [(hasFDerivAt_bracket_rpow ℓ y).fderiv, smul_smul,
    Real.rpow_sub (bracket_pos y), Real.rpow_two, mul_div_assoc]

omit [InnerProductSpace ℝ E] in
/-- Leibniz bound for the product of a scalar and a vector-valued function with derivatives bounded
at a point: `‖D^j (f • g)(x)‖ ≤ 2^j A B` if `‖D^i f(x)‖ ≤ A` and `‖D^i g(x)‖ ≤ B` for `i ≤ j`. -/
theorem norm_iteratedFDeriv_smul_le_of_bounds [NormedSpace ℝ E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → ℝ} {g : E → G} {j : ℕ}
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g) (x : E) {A B : ℝ}
    (hA : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y • g y) x‖ ≤ 2 ^ j * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (j - i) g x‖ := norm_iteratedFDeriv_smul_le hf hg x le_rfl
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        gcongr
        · exact hA i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
        · exact hB _ (Nat.sub_le _ _)
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
        exact_mod_cast congrArg (· * (A * B)) (congrArg Nat.cast (Nat.sum_range_choose j))

/-- **`⟨y⟩^ℓ` is a symbol of order `ℓ`**: `‖D^i ⟨y⟩^ℓ‖ ≤ C ⟨y⟩^ℓ` for `i ≤ k`. -/
theorem exists_norm_iteratedFDeriv_bracket_rpow_le (k : ℕ) (ℓ : ℝ) :
    ∃ C, ∀ i ≤ k, ∀ y : E, ‖iteratedFDeriv ℝ i (fun y ↦ bracket y ^ ℓ) y‖ ≤ C * bracket y ^ ℓ := by
  induction k generalizing ℓ with
  | zero =>
    refine ⟨1, fun i hi y ↦ ?_⟩
    rw [Nat.le_zero.1 hi, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (bracket_rpow_pos y ℓ).le,
      one_mul]
  | succ k ih =>
    obtain ⟨C₁, hC₁⟩ := ih ℓ
    obtain ⟨C₂, hC₂⟩ := ih (ℓ - 2)
    refine ⟨max C₁ (|ℓ| * 2 ^ k * C₂), fun i hi y ↦ ?_⟩
    have hy := bracket_pos y
    rcases hi.lt_or_eq with hik | rfl
    · exact (hC₁ i (Nat.lt_succ_iff.1 hik) y).trans (by gcongr; exact le_max_left _ _)
    have h₁ : ContDiff ℝ k (fun y : E ↦ bracket y ^ (ℓ - 2)) :=
      (contDiff_bracket_rpow _).of_le (by exact_mod_cast le_top)
    have h₂ : ContDiff ℝ k (fun y : E ↦ innerSL ℝ y) := (innerSL ℝ).contDiff
    have hG : ContDiffAt ℝ k (fun y : E ↦ bracket y ^ (ℓ - 2) • innerSL ℝ y) y :=
      (h₁.smul h₂).contDiffAt
    have hpow : bracket y ^ (ℓ - 2) * bracket y ≤ bracket y ^ ℓ := by
      rw [← Real.rpow_add_one hy.ne']
      exact bracket_rpow_mono (by linarith)
    have hC₂0 : 0 ≤ C₂ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hC₂ 0 (Nat.zero_le _) y)) (bracket_rpow_pos y _)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_bracket_rpow_eq,
      iteratedFDeriv_const_smul_apply' hG, norm_smul, Real.norm_eq_abs]
    calc _ ≤ |ℓ| * (2 ^ k * (C₂ * bracket y ^ (ℓ - 2) * bracket y)) := by
          gcongr
          exact norm_iteratedFDeriv_smul_le_of_bounds h₁ h₂ y (fun i hi ↦ hC₂ i hi y)
            fun i _ ↦ norm_iteratedFDeriv_innerSL_le i y
      _ = |ℓ| * 2 ^ k * C₂ * (bracket y ^ (ℓ - 2) * bracket y) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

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
    simpa [norm_sub_rev x y] using norm_sub_le_norm_sub_add_norm_sub x y x'
  nlinarith [mul_nonneg (norm_nonneg (y - x)) (norm_nonneg (y - x'))]

omit [InnerProductSpace ℝ E] in
/-- Peetre's inequality against a decaying factor:
`⟨x⟩^a (1 + ‖x - x'‖)^{-(⌈|a|⌉ + k)} ≤ 2^{|a|/2} ⟨x'⟩^a (1 + ‖x - x'‖)^{-k}`. -/
theorem bracket_rpow_mul_inv_le (a : ℝ) (x x' : E) (k : ℕ) :
    bracket x ^ a * ((1 + ‖x - x'‖) ^ (⌈|a|⌉₊ + k))⁻¹ ≤
      2 ^ (|a| / 2) * bracket x' ^ a * ((1 + ‖x - x'‖) ^ k)⁻¹ := by
  have hx := bracket_pos x'
  rw [pow_add, mul_inv, ← mul_assoc, ← div_eq_mul_inv (bracket x ^ a)]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact (rpow_bracket_le_mul x x' a).trans (by gcongr; exact bracket_rpow_le_one_add_pow _ a)

end Elementary

/-! ### The phase-space kernel of a multiplication -/

section PhaseSpace

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Kernel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- Decay of the derivatives of a Schwartz function: `‖D^i w(u)‖ ≤ S (1 + ‖u‖)^{-M}`, `i ≤ n`. -/
theorem exists_norm_iteratedFDeriv_le_inv_one_add_pow [NormedSpace ℝ E] (w : 𝓢(E, ℂ)) (M n : ℕ) :
    ∃ S, 0 ≤ S ∧ ∀ i ≤ n, ∀ u : E, ‖iteratedFDeriv ℝ i w u‖ ≤ S * ((1 + ‖u‖) ^ M)⁻¹ := by
  refine ⟨2 ^ M * (Finset.Iic (M, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) w,
    by positivity, fun i hi u ↦ ?_⟩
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
  set M' := ⌈|c|⌉₊ + (M + (d + 1))
  obtain ⟨S₁, hS₁0, hS₁⟩ := exists_norm_iteratedFDeriv_le_inv_one_add_pow w M N
  obtain ⟨S₂, hS₂0, hS₂⟩ := exists_norm_iteratedFDeriv_le_inv_one_add_pow w M' N
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)) (bracket_rpow_pos 0 _)
  refine ⟨2 ^ N * 2 ^ N * S₁ * A * S₂ * 2 ^ (|c| / 2), by positivity, fun j hj x x' y ↦ ?_⟩
  have hy := bracket_pos y
  have hx' := bracket_pos x'
  have hw (z : E) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ w (y - z)) :=
    (w.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have b₁ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y ↦ w (y - x)) y‖ ≤
      S₁ * ((1 + ‖y - x‖) ^ M)⁻¹ := fun i hi ↦ by
    simpa [iteratedFDeriv_comp_sub] using hS₁ i (hi.trans hj) _
  have b₃ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y ↦ conj (w (y - x'))) y‖ ≤
      S₂ * ((1 + ‖y - x'‖) ^ M')⁻¹ := fun i hi ↦ by
    refine (Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) _ y i).trans_le ?_
    simpa [iteratedFDeriv_comp_sub] using hS₂ i (hi.trans hj) _
  have b₁₂ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y ↦ w (y - x) * φ y) y‖ ≤
      2 ^ N * (S₁ * ((1 + ‖y - x‖) ^ M)⁻¹) * (A * bracket y ^ c) := fun i hi ↦
    (Mikhlin.norm_iteratedFDeriv_mul_le_of_bounds (hw x) hφ i y (fun k hk ↦ b₁ k (hk.trans hi))
      fun k hk ↦ hA k (hk.trans (hi.trans hj)) y).trans
        (by gcongr; exacts [one_le_two, hi.trans hj])
  calc _ ≤ 2 ^ j * (2 ^ N * (S₁ * ((1 + ‖y - x‖) ^ M)⁻¹) * (A * bracket y ^ c)) *
        (S₂ * ((1 + ‖y - x'‖) ^ M')⁻¹) := Mikhlin.norm_iteratedFDeriv_mul_le_of_bounds
          ((hw x).mul hφ) (Complex.conjLIE.contDiff.comp (hw x')) j y b₁₂ b₃
    _ ≤ 2 ^ N * (2 ^ N * (S₁ * ((1 + ‖y - x‖) ^ M)⁻¹) * (A * bracket y ^ c)) *
        (S₂ * ((1 + ‖y - x'‖) ^ M')⁻¹) := by gcongr; exact one_le_two
    _ = 2 ^ N * 2 ^ N * S₁ * A * S₂ * ((1 + ‖y - x‖) ^ M)⁻¹ *
          (bracket y ^ c * ((1 + ‖y - x'‖) ^ M')⁻¹) := by ring
    _ ≤ 2 ^ N * 2 ^ N * S₁ * A * S₂ * ((1 + ‖y - x‖) ^ M)⁻¹ *
          (2 ^ (|c| / 2) * bracket x' ^ c * ((1 + ‖y - x'‖) ^ (M + (d + 1)))⁻¹) :=
        mul_le_mul_of_nonneg_left (bracket_rpow_mul_inv_le c y x' _) (by positivity)
    _ = 2 ^ N * 2 ^ N * S₁ * A * S₂ * 2 ^ (|c| / 2) * bracket x' ^ c *
          (((1 + ‖y - x‖) * (1 + ‖y - x'‖)) ^ M)⁻¹ * ((1 + ‖y - x'‖) ^ (d + 1))⁻¹ := by
        rw [pow_add _ M, mul_inv, mul_pow, mul_inv]
        ring
    _ ≤ _ := by
        gcongr
        exact one_add_norm_sub_le_mul x x' y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ` is of differentiability order `(⊤ : ℕ∞)`, then `stftKernel w φ x x'` is of
differentiability order `(⊤ : ℕ∞)`. -/
theorem contDiff_stftKernel (w : 𝓢(E, ℂ)) {φ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x x' : E) :
    ContDiff ℝ (⊤ : ℕ∞) (stftKernel w φ x x') := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (w : E → ℂ) := w.smooth ⊤
  exact ((hw.comp (contDiff_id.sub contDiff_const)).mul hφ).mul
    (Complex.conjLIE.contDiff.comp (hw.comp (contDiff_id.sub contDiff_const)))

/-- `u ↦ (1 + ‖u‖)^{-(d + 1)}` is integrable on a `d`-dimensional space. -/
theorem integrable_inv_one_add_norm_pow :
    Integrable (fun u : E ↦ ((1 + ‖u‖) ^ (Module.finrank ℝ E + 1))⁻¹) := by
  refine (integrable_one_add_norm (r := (Module.finrank ℝ E + 1 : ℕ)) (by simp)).congr
    (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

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
  refine ⟨2 ^ N * 2 * I * K, by positivity, fun x x' η ↦ ?_⟩
  set ψ := stftKernel w φ x x'
  set B : ℝ := K * bracket x' ^ c * ((1 + ‖x - x'‖) ^ M)⁻¹
  have hψ := contDiff_stftKernel w hφ x x'
  have hbi : Integrable (fun y : E ↦ B * ((1 + ‖y - x'‖) ^ (d + 1))⁻¹) :=
    (integrable_inv_one_add_norm_pow.comp_sub_right x').const_mul B
  have hint : ∀ j ≤ N, Integrable (iteratedFDeriv ℝ j ψ) := fun j hj ↦
    hbi.mono' ((hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ hK j hj x x' y)
  have hle : ∀ j ≤ N, ‖η‖ ^ j * ‖𝓕⁻ ψ η‖ ≤ B * I := fun j hj ↦ by
    refine (FourierDecayTopOrder.pow_mul_norm_fourierInv_le' (hψ.of_le (by exact_mod_cast le_top))
      (fun i hi ↦ hint i (hi.trans hj)) η).trans ?_
    refine (integral_mono (hint j hj).norm hbi fun y ↦ hK j hj x x' y).trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun u : E ↦ ((1 + ‖u‖) ^ (d + 1))⁻¹) x']
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖𝓕⁻ ψ η‖ * (1 + ‖η‖) ^ N ≤ ‖𝓕⁻ ψ η‖ * (2 ^ N * (1 + ‖η‖ ^ N)) := by
        gcongr
        exact FourierL1Kernel.one_add_pow_le_two_pow_mul (norm_nonneg η) N
    _ = 2 ^ N * (‖η‖ ^ 0 * ‖𝓕⁻ ψ η‖ + ‖η‖ ^ N * ‖𝓕⁻ ψ η‖) := by ring
    _ ≤ 2 ^ N * (B * I + B * I) :=
        mul_le_mul_of_nonneg_left (add_le_add (hle 0 N.zero_le) (hle N le_rfl)) (by positivity)
    _ = _ := by ring

end Kernel

/-! ### The weighted phase-space norm and multiplication by symbols -/

section Shift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The weighted phase-space (modulation-space) norm
`‖⟨x⟩^a ⟨ξ⟩^b V_w f(x, ξ)‖_{L²(E × E)}` of a Schwartz function `f`. -/
def modulationNorm (w : 𝓢(E, ℂ)) (a b : ℝ) (f : 𝓢(E, F)) : ℝ≥0∞ :=
  eLpNorm (fun z : E × E ↦ (bracket z.1 ^ a * bracket z.2 ^ b) • shortTimeFourier w f z) 2
    volume

omit [CompleteSpace F] in
/-- The weighted short-time Fourier transform `⟨x⟩^a ⟨ξ⟩^b V_w f(x, ξ)` is continuous. -/
theorem continuous_bracket_smul_shortTimeFourier (w : 𝓢(E, ℂ)) (a b : ℝ) (f : 𝓢(E, F)) :
    Continuous fun z : E × E ↦ (bracket z.1 ^ a * bracket z.2 ^ b) • shortTimeFourier w f z :=
  (((continuous_bracket_rpow a).comp continuous_fst).mul
    ((continuous_bracket_rpow b).comp continuous_snd)).smul (continuous_shortTimeFourier w f)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] in
/-- The extended norm of `(bracket z.1 ^ a * bracket z.2 ^ b) • v` equals `ENNReal.ofReal (bracket
z.1 ^ a * bracket z.2 ^ b) * ‖v‖ₑ`. -/
theorem enorm_bracket_smul (a b : ℝ) (z : E × E) (v : F) :
    ‖(bracket z.1 ^ a * bracket z.2 ^ b) • v‖ₑ =
      ENNReal.ofReal (bracket z.1 ^ a * bracket z.2 ^ b) * ‖v‖ₑ := by
  rw [eNorm_smul, Real.eNorm_eq_ofReal (mul_pos (bracket_rpow_pos _ _)
    (bracket_rpow_pos _ _)).le]

/-- `‖w‖₂² > 0` for a nonzero Schwartz function. -/
theorem integral_norm_sq_pos (w : 𝓢(E, ℂ)) (hw : w ≠ 0) : 0 < ∫ u, ‖w u‖ ^ 2 := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hw
  exact integral_pos_of_integrable_nonneg_ne_zero (x := u) (by fun_prop)
    ((w.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero) (fun _ ↦ sq_nonneg _)
    (by simpa using hu)

/-- The phase-space kernel bound with weights on both sides: for a symbol `φ` of order `c`, the
kernel `⟨x⟩^a ⟨ξ⟩^b 𝓕⁻ψ(ξ' - ξ)` is at most `K ⟨x'⟩^{a + c} ⟨ξ'⟩^b` times an integrable function of
`(x - x', ξ - ξ')`. -/
theorem exists_mul_norm_fourierInv_stftKernel_le (w : 𝓢(E, ℂ)) {φ : E → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {A c : ℝ} (a b : ℝ)
    (hA : ∀ i ≤ ⌈|b|⌉₊ + (Module.finrank ℝ E + 1), ∀ y,
      ‖iteratedFDeriv ℝ i φ y‖ ≤ A * bracket y ^ c) :
    ∃ K, 0 ≤ K ∧ ∀ x x' ξ ξ' : E,
      bracket x ^ a * bracket ξ ^ b * ‖𝓕⁻ (stftKernel w φ x x') (ξ' - ξ)‖ ≤
        K * (((1 + ‖x - x'‖) ^ (Module.finrank ℝ E + 1))⁻¹ *
          ((1 + ‖ξ - ξ'‖) ^ (Module.finrank ℝ E + 1))⁻¹) *
            (bracket x' ^ (a + c) * bracket ξ' ^ b) := by
  set d := Module.finrank ℝ E
  obtain ⟨K, hK0, hK⟩ := exists_norm_fourierInv_stftKernel_le w hφ hA (⌈|a|⌉₊ + (d + 1))
  refine ⟨K * 2 ^ (|a| / 2) * 2 ^ (|b| / 2), by positivity, fun x x' ξ ξ' ↦ ?_⟩
  have hx := bracket_pos x
  have hx' := bracket_pos x'
  have hξ := bracket_pos ξ
  have hξ' := bracket_pos ξ'
  calc _ ≤ bracket x ^ a * bracket ξ ^ b * (K * bracket x' ^ c *
        ((1 + ‖x - x'‖) ^ (⌈|a|⌉₊ + (d + 1)))⁻¹ * ((1 + ‖ξ' - ξ‖) ^ (⌈|b|⌉₊ + (d + 1)))⁻¹) := by
        gcongr
        exact hK x x' _
    _ = K * bracket x' ^ c * (bracket x ^ a * ((1 + ‖x - x'‖) ^ (⌈|a|⌉₊ + (d + 1)))⁻¹) *
        (bracket ξ ^ b * ((1 + ‖ξ - ξ'‖) ^ (⌈|b|⌉₊ + (d + 1)))⁻¹) := by
        rw [norm_sub_rev ξ']
        ring
    _ ≤ K * bracket x' ^ c *
        (2 ^ (|a| / 2) * bracket x' ^ a * ((1 + ‖x - x'‖) ^ (d + 1))⁻¹) *
        (2 ^ (|b| / 2) * bracket ξ' ^ b * ((1 + ‖ξ - ξ'‖) ^ (d + 1))⁻¹) := by
        have ha := bracket_rpow_mul_inv_le a x x' (d + 1)
        have hb := bracket_rpow_mul_inv_le b ξ ξ' (d + 1)
        gcongr
    _ = _ := by
        rw [Real.rpow_add hx']
        ring

/-- **Multiplication by a symbol in phase space.** If `φ` has temperate growth and
`‖D^i φ(y)‖ ≤ A ⟨y⟩^c` for `i ≤ ⌈|b|⌉ + d + 1`, then for every window `w ≠ 0`
`‖⟨x⟩^a ⟨ξ⟩^b V_w(φ f)‖_{L²} ≤ C ‖⟨x⟩^{a + c} ⟨ξ⟩^b V_w f‖_{L²}`. -/
theorem exists_modulationNorm_smulLeftCLM_le (w : 𝓢(E, ℂ)) (hw : w ≠ 0) {φ : E → ℂ}
    (hφ : φ.HasTemperateGrowth) {A c : ℝ} (a b : ℝ)
    (hA : ∀ i ≤ ⌈|b|⌉₊ + Module.finrank ℝ E + 1, ∀ y,
      ‖iteratedFDeriv ℝ i φ y‖ ≤ A * bracket y ^ c) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      modulationNorm w a b (SchwartzMap.smulLeftCLM F φ f) ≤ C * modulationNorm w (a + c) b f := by
  obtain ⟨K, hK0, hK⟩ := exists_mul_norm_fourierInv_stftKernel_le w hφ.1 a b
    (by simpa only [← add_assoc] using hA)
  set c₀ : ℝ := ∫ u, ‖w u‖ ^ 2
  have hc₀ : 0 < c₀ := integral_norm_sq_pos w hw
  set L : E × E → ℝ := fun u ↦ c₀⁻¹ * (K * (((1 + ‖u.1‖) ^ (Module.finrank ℝ E + 1))⁻¹ *
    ((1 + ‖u.2‖) ^ (Module.finrank ℝ E + 1))⁻¹))
  have hLi : Integrable L volume :=
    ((integrable_inv_one_add_norm_pow.mul_prod integrable_inv_one_add_norm_pow).const_mul
      _).const_mul _
  have hLm : Measurable fun u ↦ ENNReal.ofReal (L u) := by fun_prop
  refine ⟨∫⁻ u, ENNReal.ofReal (L u), hLi.lintegral_lt_top.ne, fun f ↦ ?_⟩
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hgm := (continuous_bracket_smul_shortTimeFourier w (a + c) b f).aestronglyMeasurable
    (μ := (volume : Measure (E × E)))
  refine eLpNorm_le_lintegral_mul_of_enorm_le one_le_two
    (continuous_bracket_smul_shortTimeFourier w a b _).aestronglyMeasurable hLm.aemeasurable hgm
    (Filter.Eventually.of_forall ?_)
  rintro ⟨x, ξ⟩
  have hV : (bracket x ^ a * bracket ξ ^ b) •
      shortTimeFourier w (SchwartzMap.smulLeftCLM F φ f) (x, ξ) =
        ∫ x', ∫ ξ', (bracket x ^ a * bracket ξ ^ b * c₀⁻¹) •
          𝓕⁻ (stftKernel w φ x x') (ξ' - ξ) • shortTimeFourier w f (x', ξ') := by
    simp_rw [integral_smul]
    rw [← smul_shortTimeFourier_smulLeftCLM w hφ f x ξ, Complex.coe_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc₀.ne', mul_one]
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (L ((x, ξ) - z)) *
      ‖(bracket z.1 ^ (a + c) * bracket z.2 ^ b) • shortTimeFourier w f z‖ₑ)
      (volume : Measure (E × E)) :=
    (hLm.comp (measurable_const.sub measurable_id)).aemeasurable.mul hgm.eNorm
  rw [hV, Measure.volume_eq_prod, lintegral_prod _ hm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x' ↦
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξ' ↦ ?_))
  have hx := bracket_pos x
  have hξ := bracket_pos ξ
  have hx' := bracket_pos x'
  have hξ' := bracket_pos ξ'
  rw [← ofReal_norm, ← ofReal_norm (_ • _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc _ = c₀⁻¹ * (bracket x ^ a * bracket ξ ^ b * ‖𝓕⁻ (stftKernel w φ x x') (ξ' - ξ)‖) *
          ‖shortTimeFourier w f (x', ξ')‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK x x' ξ ξ') (by positivity)) (norm_nonneg _)
    _ = _ := by simp only [L, Prod.mk_sub_mk]; ring

end Shift

/-! ### Phase-space symmetry of the weighted norm -/

section Symmetry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- `(fun z : E × E ↦ (z.2, -z.1))` pushes `volume` forward to `volume`. -/
theorem measurePreserving_swap_neg :
    MeasurePreserving (fun z : E × E ↦ (z.2, -z.1)) volume volume := by
  exact ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
    Measure.measurePreserving_swap

/-- **Phase-space symmetry**: `‖⟨x⟩^a ⟨ξ⟩^b V_w f‖ = ‖⟨x⟩^b ⟨ξ⟩^a V_{𝓕⁻w} (𝓕f)‖`. -/
theorem modulationNorm_fourier (w : 𝓢(E, ℂ)) (a b : ℝ) (f : 𝓢(E, F)) :
    modulationNorm (𝓕⁻ w) b a (𝓕 f) = modulationNorm w a b f := by
  simp only [modulationNorm]
  have hT := measurePreserving_swap_neg (E := E)
  have hm := (continuous_bracket_smul_shortTimeFourier (𝓕⁻ w) b a (𝓕 f)).aestronglyMeasurable
    (μ := (volume : Measure (E × E)))
  rw [← eLpNorm_comp_measurePreserving hm hT]
  refine eLpNorm_congr_norm_ae (hm.comp_measurePreserving hT)
    (continuous_bracket_smul_shortTimeFourier w a b f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply, norm_smul]
  rw [show z = (z.1, z.2) from rfl, shortTimeFourier_eq_fourier w f z.1 z.2, Circle.norm_smul]
  simp only [mul_comm (bracket z.2 ^ b), bracket_neg]

end Symmetry

/-! ### The position weight: `‖⟨x⟩^a V_w f‖ ≈ ‖⟨y⟩^a f‖` -/

section Position

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- The weighted `L²` norm `‖⟨y⟩^a f‖_{L²}`. -/
theorem eLpNorm_bracket_smul_sq [NormedSpace ℂ F] (a : ℝ) {g : E → F}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun y ↦ bracket y ^ a • g y) 2 volume ^ 2 =
      ∫⁻ y, ENNReal.ofReal (bracket y ^ (2 * a)) * ‖g y‖ₑ ^ 2 := by
  rw [eLpNorm_two_sq ((continuous_bracket_rpow a).aestronglyMeasurable.fun_smul hg)]
  simp_rw [eNorm_smul, mul_pow, enorm_bracket_rpow_sq]

/-- The position-weighted phase-space norm as a single integral:
`‖⟨x⟩^a V_w f‖² = ∫ ‖f(y)‖² (∫ ⟨x⟩^{2a} |w(y - x)|² dx) dy`. -/
theorem modulationNorm_sq_eq (w : 𝓢(E, ℂ)) (a : ℝ) (f : 𝓢(E, F)) :
    modulationNorm w a 0 f ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 *
      ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2 := by
  have hc := continuous_bracket_smul_shortTimeFourier w a 0 f
  rw [modulationNorm, eLpNorm_two_sq hc.aestronglyMeasurable, Measure.volume_eq_prod,
    lintegral_prod _ (hc.eNorm.measurable.pow_const 2).aemeasurable]
  have h1 : ∀ x : E, ∫⁻ ξ, ‖(bracket (x, ξ).1 ^ a * bracket (x, ξ).2 ^ (0 : ℝ)) •
      shortTimeFourier w f (x, ξ)‖ₑ ^ 2 = ENNReal.ofReal (bracket x ^ (2 * a)) *
        ∫⁻ y, ‖w (y - x)‖ₑ ^ 2 * ‖f y‖ₑ ^ 2 := fun x ↦ by
    simp_rw [Real.rpow_zero, mul_one, eNorm_smul, mul_pow, enorm_bracket_rpow_sq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_sq_shortTimeFourier]
  simp_rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by
    exact (((continuous_bracket_rpow (2 * a)).comp continuous_fst).measurable.ennreal_ofReal.mul
      (((w.continuous.comp (continuous_snd.sub continuous_fst)).eNorm.measurable.pow_const 2).mul
        ((f.continuous.comp continuous_snd).eNorm.measurable.pow_const 2))).aemeasurable)]
  congr 1 with y
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  congr 1 with x
  ring

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `∫ ⟨u⟩^s |w(u)|² du < ∞` for a Schwartz function `w`. -/
theorem lintegral_bracket_rpow_mul_enorm_sq_ne_top (w : 𝓢(E, ℂ)) (s : ℝ) :
    ∫⁻ u, ENNReal.ofReal (bracket u ^ s) * ‖w u‖ₑ ^ 2 ≠ ⊤ := by
  have h := eLpNorm_bracket_smul_sq (s / 2) w.continuous.aestronglyMeasurable
  have e : ⇑(SchwartzMap.smulLeftCLM ℂ (bracketWeight (s / 2)) w) =
      fun u ↦ bracket u ^ (s / 2) • w u := funext fun u ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
      bracketWeight_eq, Complex.coe_smul]
  rw [mul_div_cancel₀ s two_ne_zero, ← e] at h
  exact h ▸ ENNReal.pow_ne_top (SchwartzMap.memLp _ 2 two_ne_zero volume).eLpNorm_ne_top

/-- `∫ ⟨u⟩^s |w(u)|² du > 0` for a nonzero Schwartz function `w`. -/
theorem lintegral_bracket_rpow_mul_enorm_sq_pos (w : 𝓢(E, ℂ)) (hw : w ≠ 0) (s : ℝ) :
    0 < ∫⁻ u, ENNReal.ofReal (bracket u ^ s) * ‖w u‖ₑ ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.1 hw
  have hm : Measurable fun u : E ↦ ENNReal.ofReal (bracket u ^ s) * ‖w u‖ₑ ^ 2 :=
    (continuous_bracket_rpow s).measurable.ennreal_ofReal.mul
      (w.continuous.eNorm.measurable.pow_const 2)
  rw [lintegral_pos_iff_support hm]
  have hopen : IsOpen {u : E | w u ≠ 0} := isOpen_ne_fun w.continuous continuous_const
  refine (hopen.measure_pos volume ⟨u₀, hu₀⟩).trans_le (measure_mono fun u hu ↦ ?_)
  simpa using ⟨bracket_rpow_pos u s, hu⟩

/-- **Position weights in phase space (upper bound)**:
`‖⟨x⟩^a V_w f‖_{L²} ≤ C ‖⟨y⟩^a f‖_{L²}`. -/
theorem modulationNorm_le_eLpNorm (w : 𝓢(E, ℂ)) (a : ℝ) (f : 𝓢(E, F)) :
    modulationNorm w a 0 f ≤ (ENNReal.ofReal (2 ^ (|2 * a| / 2)) *
      ∫⁻ u, ENNReal.ofReal (bracket u ^ |2 * a|) * ‖w u‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
        eLpNorm (fun y ↦ bracket y ^ a • f y) 2 volume := by
  refine le_rpow_inv_two_mul_of_sq_le ?_
  have hK := lintegral_bracket_rpow_mul_enorm_sq_ne_top w |2 * a|
  rw [modulationNorm_sq_eq, eLpNorm_bracket_smul_sq a f.continuous.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun y ↦ ?_
  have h : ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ (|2 * a| / 2) * bracket y ^ (2 * a)) *
        ∫⁻ u, ENNReal.ofReal (bracket u ^ |2 * a|) * ‖w u‖ₑ ^ 2 := by
    rw [← lintegral_sub_left_eq_self (μ := volume) (fun u ↦ ENNReal.ofReal (bracket u ^ |2 * a|) *
      ‖w u‖ₑ ^ 2) y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos (by positivity) (bracket_rpow_pos y _)).le]
    gcongr
    simpa [bracket_sub_comm] using rpow_bracket_le_mul x y (2 * a)
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Position weights in phase space (lower bound)**:
`‖⟨y⟩^a f‖_{L²} ≤ C ‖⟨x⟩^a V_w f‖_{L²}` for a window `w ≠ 0`. -/
theorem eLpNorm_le_modulationNorm (w : 𝓢(E, ℂ)) (hw : w ≠ 0) (a : ℝ) (f : 𝓢(E, F)) :
    eLpNorm (fun y ↦ bracket y ^ a • f y) 2 volume ≤ ((ENNReal.ofReal (2 ^ (-(|2 * a| / 2))) *
      ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2)⁻¹) ^ (2⁻¹ : ℝ) *
        modulationNorm w a 0 f := by
  have hI := lintegral_bracket_rpow_mul_enorm_sq_ne_top w (-|2 * a|)
  refine le_rpow_inv_two_mul_of_sq_le ((ENNReal.mul_le_iff_le_inv
    (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (lintegral_bracket_rpow_mul_enorm_sq_pos w hw _).ne') (by finiteness)).1 ?_)
  rw [modulationNorm_sq_eq, eLpNorm_bracket_smul_sq a f.continuous.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun y ↦ ?_
  have h : ENNReal.ofReal (2 ^ (-(|2 * a| / 2)) * bracket y ^ (2 * a)) *
      ∫⁻ u, ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2 ≤
        ∫⁻ x, ENNReal.ofReal (bracket x ^ (2 * a)) * ‖w (y - x)‖ₑ ^ 2 := by
    rw [← lintegral_sub_left_eq_self (μ := volume)
      (fun u ↦ ENNReal.ofReal (bracket u ^ (-|2 * a|)) * ‖w u‖ₑ ^ 2) y,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos (by positivity) (bracket_rpow_pos y _)).le]
    gcongr
    rw [Real.rpow_neg (bracket_pos _).le, Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
      div_le_iff₀ (bracket_rpow_pos _ _), inv_mul_le_iff₀ (by positivity), ← mul_assoc]
    exact rpow_bracket_le_mul y x (2 * a)
  refine le_of_eq_of_le ?_ (mul_le_mul_right h (‖f y‖ₑ ^ 2))
  rw [ENNReal.ofReal_mul (by positivity)]
  ring

end Position

/-! ### The order equivalence on Schwartz functions -/

section OrderEquivalence

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Bounds `u ≤ C v` and `v ≤ C' w` with finite constants give `u ≤ C'' w` with a finite
constant. -/
theorem exists_le_mul_trans {ι : Type*} {u v w : ι → ℝ≥0∞}
    (huv : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, u i ≤ C * v i) (hvw : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, v i ≤ C * w i) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, u i ≤ C * w i := by
  obtain ⟨C₁, hC₁, h₁⟩ := huv
  obtain ⟨C₂, hC₂, h₂⟩ := hvw
  exact ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, fun i ↦ (h₁ i).trans <| by
    rw [mul_assoc]; exact mul_le_mul_right (h₂ i) _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `⟨v⟩^ℓ` (`PDEResLib.bracketWeight`) is a symbol of order `ℓ`. -/
theorem exists_norm_iteratedFDeriv_bracketWeight_le (k : ℕ) (ℓ : ℝ) :
    ∃ C, ∀ i ≤ k, ∀ y : E, ‖iteratedFDeriv ℝ i (bracketWeight ℓ) y‖ ≤ C * bracket y ^ ℓ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_bracket_rpow_le (E := E) k ℓ
  refine ⟨C, fun i hi y ↦ ?_⟩
  rw [show (bracketWeight ℓ : E → ℂ) = Complex.ofRealLI ∘ fun y ↦ bracket y ^ ℓ from
      funext fun y ↦ by simp [bracketWeight_eq], LinearIsometry.norm_iteratedFDeriv_comp_left _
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

omit [InnerProductSpace ℂ F] in
/-- The converse shift: `‖⟨x⟩^{a+ℓ} ⟨ξ⟩^b V_w f‖ ≤ C ‖⟨x⟩^a ⟨ξ⟩^b V_w(⟨v⟩^ℓ f)‖`. -/
theorem exists_modulationNorm_le_smulLeftCLM_bracketWeight [NormedSpace ℂ F] (w : 𝓢(E, ℂ))
    (hw : w ≠ 0) (a b ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm w (a + ℓ) b f ≤
      C * modulationNorm w a b (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) := by
  obtain ⟨C, hC, h⟩ := exists_modulationNorm_smulLeftCLM_bracketWeight_le (F := F) w hw (a + ℓ) b
    (-ℓ)
  refine ⟨C, hC, fun f ↦ ?_⟩
  have := h (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f)
  rwa [smulLeftCLM_bracketWeight_neg_smulLeftCLM_bracketWeight_schwartz,
    show a + ℓ + -ℓ = a by ring] at this

/-- A fixed nonzero window, the Gaussian `e^{-‖x‖²}`. -/
def gaussianWindow : 𝓢(E, ℂ) := ComplexGaussianSchwartz.gaussianS 1 (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(gaussianWindow : 𝓢(E, ℂ))` is nonzero. -/
theorem gaussianWindow_ne_zero : (gaussianWindow : 𝓢(E, ℂ)) ≠ 0 := fun h ↦ by
  have := congrArg (fun g : 𝓢(E, ℂ) ↦ g 0) h
  simp [gaussianWindow] at this

/-- If `w ≠ 0`, then the inverse Fourier transform of `w` is nonzero. -/
theorem fourierInv_ne_zero {w : 𝓢(E, ℂ)} (hw : w ≠ 0) : 𝓕⁻ w ≠ 0 := fun h ↦ hw <| by
  rw [← (FourierTransform.fourier_fourierInv_eq w : 𝓕 (𝓕⁻ w) = w), h,
    FourierTransform.fourier_zero]

/-- `‖⟨x⟩^a V_w f‖ ≤ C ‖⟨y⟩^a f‖` with a constant independent of `f`. -/
theorem exists_modulationNorm_le_eLpNorm (w : 𝓢(E, ℂ)) (a : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      modulationNorm w a 0 f ≤ C * eLpNorm (fun y ↦ bracket y ^ a • f y) 2 volume :=
  ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_bracket_rpow_mul_enorm_sq_ne_top w _)), modulationNorm_le_eLpNorm w a⟩

/-- `‖⟨y⟩^a f‖ ≤ C ‖⟨x⟩^a V_w f‖` for a window `w ≠ 0`. -/
theorem exists_eLpNorm_le_modulationNorm (w : 𝓢(E, ℂ)) (hw : w ≠ 0) (a : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun y ↦ bracket y ^ a • f y) 2 volume ≤ C * modulationNorm w a 0 f := by
  refine ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.2 (mul_ne_zero
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (lintegral_bracket_rpow_mul_enorm_sq_pos w hw _).ne')),
    eLpNorm_le_modulationNorm w hw a⟩

omit [InnerProductSpace ℂ F] in
/-- The Fourier transform of `SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f` equals
`SchwartzMap.smulLeftCLM F (bracketWeight m) (𝓕 f)`. -/
theorem fourier_fourierMultiplierCLM_bracketWeight_eq [NormedSpace ℂ F] (m : ℝ) (f : 𝓢(E, F)) :
    𝓕 (SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f) =
      SchwartzMap.smulLeftCLM F (bracketWeight m) (𝓕 f) := by
  ext ξ
  rw [fourier_fourierMultiplierCLM_bracketWeight,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight m)]

omit [InnerProductSpace ℂ F] in
/-- The phase-space norm of `⟨D⟩^m f` is the phase-space norm of `⟨ξ⟩^m 𝓕f`, with the window and
the two weights exchanged. -/
theorem modulationNorm_fourierMultiplierCLM_bracketWeight [NormedSpace ℂ F] (w : 𝓢(E, ℂ))
    (a b m : ℝ) (f : 𝓢(E, F)) :
    modulationNorm w a b (SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f) =
      modulationNorm (𝓕⁻ w) b a (SchwartzMap.smulLeftCLM F (bracketWeight m) (𝓕 f)) := by
  rw [← modulationNorm_fourier, fourier_fourierMultiplierCLM_bracketWeight_eq]

/-- **The modulation-space description of `‖⟨v⟩^ℓ ⟨D⟩^m f‖`**:
`‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≈ ‖⟨x⟩^ℓ ⟨ξ⟩^m V_w f‖_{L²}`, upper bound. -/
theorem exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le_modulationNorm (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun x ↦ bracket x ^ ℓ • SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume ≤ C * modulationNorm gaussianWindow ℓ m f := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_le_modulationNorm (E := E) (F := F) _
    gaussianWindow_ne_zero ℓ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_smulLeftCLM_bracketWeight_le (E := E) (F := F) _
    (fourierInv_ne_zero gaussianWindow_ne_zero) 0 ℓ m
  refine exists_le_mul_trans ⟨C₁, hC₁, fun f ↦ h₁ _⟩ ⟨C₂, hC₂, fun f ↦ ?_⟩
  simpa only [modulationNorm_fourierMultiplierCLM_bracketWeight, zero_add,
    modulationNorm_fourier] using h₂ (𝓕 f)

/-- **The modulation-space description of `‖⟨v⟩^ℓ ⟨D⟩^m f‖`**, lower bound. -/
theorem exists_modulationNorm_le_eLpNorm_bracket_smul_fourierMultiplierCLM (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm gaussianWindow ℓ m f ≤
      C * eLpNorm (fun x ↦ bracket x ^ ℓ •
        SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_modulationNorm_le_eLpNorm (E := E) (F := F) gaussianWindow ℓ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_modulationNorm_le_smulLeftCLM_bracketWeight (E := E) (F := F) _
    (fourierInv_ne_zero gaussianWindow_ne_zero) 0 ℓ m
  refine exists_le_mul_trans ⟨C₂, hC₂, fun f ↦ ?_⟩ ⟨C₁, hC₁, fun f ↦ h₁ _⟩
  simpa only [modulationNorm_fourierMultiplierCLM_bracketWeight, zero_add,
    modulationNorm_fourier] using h₂ (𝓕 f)

/-- **The modulation-space description of `‖⟨D⟩^m (⟨v⟩^ℓ f)‖`**, upper bound. -/
theorem exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le_modulationNorm (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun ξ ↦ bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ)
        2 volume ≤ C * modulationNorm gaussianWindow ℓ m f := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_le_modulationNorm (E := E) (F := F) _
    (fourierInv_ne_zero gaussianWindow_ne_zero) m
  refine exists_le_mul_trans ⟨C₁, hC₁, fun f ↦ h₁ _⟩ ?_
  simpa only [modulationNorm_fourier, zero_add] using
    exists_modulationNorm_smulLeftCLM_bracketWeight_le (F := F) _ gaussianWindow_ne_zero 0 m ℓ

/-- **The modulation-space description of `‖⟨D⟩^m (⟨v⟩^ℓ f)‖`**, lower bound. -/
theorem exists_modulationNorm_le_eLpNorm_bracket_smul_fourier_smulLeftCLM (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F), modulationNorm gaussianWindow ℓ m f ≤
      C * eLpNorm (fun ξ ↦ bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ)
        2 volume := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_modulationNorm_le_eLpNorm (E := E) (F := F)
    (𝓕⁻ (gaussianWindow : 𝓢(E, ℂ))) m
  refine exists_le_mul_trans ?_ ⟨C₁, hC₁, fun f ↦ h₁ _⟩
  simpa only [modulationNorm_fourier, zero_add] using
    exists_modulationNorm_le_smulLeftCLM_bracketWeight (F := F) _ gaussianWindow_ne_zero 0 m ℓ

/-- **Equivalence of the two orders on Schwartz functions**:
`‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²} ≤ C ‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²}` for all real `m, ℓ`, where
`‖⟨D⟩^m g‖_{L²} = ‖⟨ξ⟩^m 𝓕g‖_{L²}`. -/
theorem exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun x ↦ bracket x ^ ℓ • SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x)
        2 volume ≤ C * eLpNorm (fun ξ ↦ bracket ξ ^ m •
          𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ) 2 volume :=
  exists_le_mul_trans (exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le_modulationNorm m ℓ)
    (exists_modulationNorm_le_eLpNorm_bracket_smul_fourier_smulLeftCLM m ℓ)

/-- **Equivalence of the two orders on Schwartz functions**, converse:
`‖⟨D⟩^m (⟨v⟩^ℓ f)‖_{L²} ≤ C ‖⟨v⟩^ℓ ⟨D⟩^m f‖_{L²}` for all real `m, ℓ`. -/
theorem exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le (m ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, F),
      eLpNorm (fun ξ ↦ bracket ξ ^ m • 𝓕 (SchwartzMap.smulLeftCLM F (bracketWeight ℓ) f) ξ)
        2 volume ≤ C * eLpNorm (fun x ↦ bracket x ^ ℓ •
          SchwartzMap.fourierMultiplierCLM F (bracketWeight m) f x) 2 volume :=
  exists_le_mul_trans (exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le_modulationNorm m ℓ)
    (exists_modulationNorm_le_eLpNorm_bracket_smul_fourierMultiplierCLM m ℓ)

end OrderEquivalence

end PhaseSpace

end PDEResLib
