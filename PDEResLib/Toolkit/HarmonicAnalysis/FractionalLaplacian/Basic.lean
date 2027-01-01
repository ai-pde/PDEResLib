import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Kernel

/-!
# The fractional Laplacian

For `0 < s < 1` the fractional Laplacian on an `n`-dimensional real inner-product space `E` is the
singular integral of second differences

`(−Δ)ˢ f(x) = −C_{n,s} ∫ (f(x + y) + f(x − y) − 2 f(x)) ‖y‖^{−n−2s} dy`,

where `C_{n,s} = (2π)^{2s} / c_{n,s}` and `c_{n,s} = fracFourierConst n s`. With this constant it is
the Fourier multiplier `(2π‖ξ‖)^{2s}`.

## Main definitions

* `PDEResLib.fracLaplacianConst n s`: the constant `C_{n,s}`.
* `PDEResLib.fracLaplacian s f`: the fractional Laplacian of `f : E → F`.

## Main results

* `integral_norm_translationDiffSymbol_sq`:
  `∫ |e^{2πi⟪y, ξ⟫} − 1|² ‖y‖^{−n−2s} dy = c_{n,s} ‖ξ‖^{2s}`.
* `fracLaplacian_fourierInv`: `(−Δ)ˢ 𝓕⁻g = 𝓕⁻((2π‖ξ‖)^{2s} g)` at every point, for `g` and
  `‖ξ‖^{2s} g` integrable; the singular integral converges absolutely
  (`integrable_secondDiff_fourierInv`).
* `fracLaplacian_schwartz`: the case of Schwartz functions.
* `fracLaplacian_comp_smul`, `fracLaplacian_comp_add_right`: scaling and translation.
* `fracLaplacian_ofReal`: compatibility with complexification.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bull. Sci. Math. 136 (2012), §3.
-/

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap Real RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-- The constant `C_{n,s} = (2π)^{2s} / c_{n,s}` of the fractional Laplacian. -/
def fracLaplacianConst (n : ℕ) (s : ℝ) : ℝ := (2 * π) ^ (2 * s) / (fracFourierConst n s).toReal

/-- `C_{n,s} ≥ 0`. -/
theorem fracLaplacianConst_nonneg (n : ℕ) (s : ℝ) : 0 ≤ fracLaplacianConst n s := by
  unfold fracLaplacianConst
  positivity

/-- `C_{n,s} > 0` for `n ≠ 0` and `0 < s < 1`. -/
theorem fracLaplacianConst_pos {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < fracLaplacianConst n s :=
  div_pos (by positivity)
    (ENNReal.toReal_pos (fracFourierConst_pos hn s).ne' (fracFourierConst_ne_top n hs0 hs1))

/-- `C_{n,s} c_{n,s} = (2π)^{2s}`. -/
theorem fracLaplacianConst_mul {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fracLaplacianConst n s * (fracFourierConst n s).toReal = (2 * π) ^ (2 * s) :=
  div_mul_cancel₀ _
    (ENNReal.toReal_pos (fracFourierConst_pos hn s).ne' (fracFourierConst_ne_top n hs0 hs1)).ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extended-real form of the integrand `‖y‖^{−p} |e^{2πi⟪y, ξ⟫} − 1|²`. -/
theorem ofReal_norm_translationDiffSymbol_sq (p : ℝ) (y ξ : E) :
    ENNReal.ofReal (‖y‖ ^ (-p) * ‖translationDiffSymbol y ξ‖ ^ 2) =
      ‖translationDiffSymbol y ξ‖ₑ ^ 2 * (‖y‖ₑ ^ p)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hy' := norm_pos_iff.2 hy
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), Real.rpow_neg hy'.le,
      ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_pos hy',
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- `|e^{2πi⟪y, ξ⟫} − 1|² = 2 − e^{2πi⟪y, ξ⟫} − e^{−2πi⟪y, ξ⟫}`. -/
theorem norm_translationDiffSymbol_sq (y ξ : E) :
    ((‖translationDiffSymbol y ξ‖ ^ 2 : ℝ) : ℂ) =
      2 - (𝐞 ⟪y, ξ⟫ : ℂ) - (𝐞 (-⟪y, ξ⟫) : ℂ) := by
  have h1 : (𝐞 (-⟪y, ξ⟫) : ℂ) = starRingEnd ℂ (𝐞 ⟪y, ξ⟫ : ℂ) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have h2 : (𝐞 ⟪y, ξ⟫ : ℂ) * starRingEnd ℂ (𝐞 ⟪y, ξ⟫ : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [h1, Complex.ofReal_pow, ← Complex.mul_conj', translationDiffSymbol_apply, map_sub, map_one]
  linear_combination h2

/-- Measurability of the integrand `‖y‖^{−p} |e^{2πi⟪y, ξ⟫} − 1|²` in `y`. -/
theorem measurable_norm_translationDiffSymbol_sq_left [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) (ξ : E) :
    Measurable fun y : E ↦ ‖y‖ ^ (-p) * ‖translationDiffSymbol y ξ‖ ^ 2 :=
  (measurable_norm.pow_const _).mul ((continuous_translationDiffSymbol.comp
    (continuous_id.prodMk continuous_const)).norm.pow 2).measurable

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Definition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The fractional Laplacian**
`(−Δ)ˢ f(x) = −C_{n,s} ∫ (f(x + y) + f(x − y) − 2 f(x)) ‖y‖^{−n−2s} dy`, `n = dim E`. -/
def fracLaplacian (s : ℝ) (f : E → F) (x : E) : F :=
  -(fracLaplacianConst (Module.finrank ℝ E) s •
    ∫ y : E, ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) • (f (x + y) + f (x - y) - (2 : ℝ) • f x))

/-- The fractional Laplacian of a constant vanishes. -/
@[simp]
theorem fracLaplacian_const (s : ℝ) (c : F) : fracLaplacian s (fun _ : E ↦ c) = 0 := by
  funext x
  simp [fracLaplacian, two_smul]

/-- `(−Δ)ˢ(−f) = −(−Δ)ˢ f`. -/
theorem fracLaplacian_neg (s : ℝ) (f : E → F) (x : E) :
    fracLaplacian s (fun y ↦ -f y) x = -fracLaplacian s f x := by
  have h : ∀ y : E, ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      (-f (x + y) + -f (x - y) - (2 : ℝ) • -f x) =
      -(‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
        (f (x + y) + f (x - y) - (2 : ℝ) • f x)) := fun y ↦ by
    rw [← smul_neg, smul_neg (2 : ℝ) (f x)]
    congr 1
    abel
  rw [fracLaplacian, fracLaplacian, integral_congr_ae (.of_forall h), integral_neg, smul_neg]

/-- `(−Δ)ˢ(c f) = c (−Δ)ˢ f`. -/
theorem fracLaplacian_const_smul (s c : ℝ) (f : E → F) (x : E) :
    fracLaplacian s (fun y ↦ c • f y) x = c • fracLaplacian s f x := by
  have h : ∀ y : E, ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      (c • f (x + y) + c • f (x - y) - (2 : ℝ) • c • f x) =
      c • (‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
        (f (x + y) + f (x - y) - (2 : ℝ) • f x)) := fun y ↦ by
    rw [smul_comm c, smul_sub c, smul_add c, smul_comm c (2 : ℝ)]
  simp only [fracLaplacian, h, integral_smul, smul_neg]
  rw [smul_comm]

/-- The fractional Laplacian commutes with translations. -/
theorem fracLaplacian_comp_add_right (s : ℝ) (f : E → F) (a x : E) :
    fracLaplacian s (fun y ↦ f (y + a)) x = fracLaplacian s f (x + a) := by
  simp only [fracLaplacian, add_right_comm x a, add_sub_right_comm x a]

/-- **Scaling**: `(−Δ)ˢ(f(r ·))(x) = r^{2s} ((−Δ)ˢ f)(r x)` for `r > 0`. -/
theorem fracLaplacian_comp_smul (s : ℝ) (f : E → F) {r : ℝ} (hr : 0 < r) (x : E) :
    fracLaplacian s (fun y ↦ f (r • y)) x = r ^ (2 * s) • fracLaplacian s f (r • x) := by
  set p : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set G : E → F := fun y ↦ ‖y‖ ^ (-p) • (f (r • x + y) + f (r • x - y) - (2 : ℝ) • f (r • x))
  have h1 : ∀ y : E, ‖y‖ ^ (-p) • (f (r • (x + y)) + f (r • (x - y)) - (2 : ℝ) • f (r • x)) =
      r ^ p • G (r • y) := fun y ↦ by
    have h : r ^ p * ‖r • y‖ ^ (-p) = ‖y‖ ^ (-p) := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg y), ← mul_assoc,
        ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [smul_add r x y, smul_sub r x y, ← h, mul_smul]
  have h2 : r ^ p * |(r ^ Module.finrank ℝ E)⁻¹| = r ^ (2 * s) := by
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1
    linarith
  simp only [fracLaplacian]
  rw [integral_congr_ae (.of_forall h1), integral_smul, Measure.integral_comp_smul,
    smul_smul (r ^ p), h2, smul_comm, smul_neg]

/-- **Complexification**: `(−Δ)ˢ` of the complexification of a real function `f` is the
complexification of `(−Δ)ˢ f`. -/
theorem fracLaplacian_ofReal (s : ℝ) (f : E → ℝ) (x : E) :
    fracLaplacian s (fun y ↦ (f y : ℂ)) x = ((fracLaplacian s f x : ℝ) : ℂ) := by
  simp only [fracLaplacian, Complex.ofReal_neg, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [← integral_complex_ofReal]
  simp

end Definition

/-! ### The Fourier multiplier -/

/-- Measurability of the integrand `‖y‖^{−p} |e^{2πi⟪y, ξ⟫} − 1|²`, jointly in `(y, ξ)`. -/
theorem measurable_norm_translationDiffSymbol_sq (p : ℝ) :
    Measurable fun z : E × E ↦ ‖z.1‖ ^ (-p) * ‖translationDiffSymbol z.1 z.2‖ ^ 2 :=
  (measurable_fst.norm.pow_const _).mul (measurable_translationDiffSymbol.norm.pow_const 2)

/-- The symbol integral, in `ℝ≥0∞`, for every `ξ`. -/
theorem lintegral_ofReal_translationDiffSymbol {s : ℝ} (hs0 : 0 < s) (ξ : E) :
    ∫⁻ y : E, ENNReal.ofReal (‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ‖translationDiffSymbol y ξ‖ ^ 2) =
      ‖ξ‖ₑ ^ (2 * s) * fracFourierConst (Module.finrank ℝ E) s := by
  simp only [ofReal_norm_translationDiffSymbol_sq]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < 2 * s)]
  · exact lintegral_translationDiffSymbol_eq hξ s

/-- `|e^{2πi⟪y, ξ⟫} − 1|² ‖y‖^{−n−2s}` is integrable in `y` for `0 < s < 1`. -/
theorem integrable_norm_translationDiffSymbol_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ξ : E) :
    Integrable fun y : E ↦
      ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ‖translationDiffSymbol y ξ‖ ^ 2 := by
  have hm := measurable_norm_translationDiffSymbol_sq_left ((Module.finrank ℝ E : ℝ) + 2 * s) ξ
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by positivity),
    lintegral_ofReal_translationDiffSymbol hs0]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) eNorm_ne_top)
    (fracFourierConst_lt_top _ hs0 hs1)

/-- **The symbol integral**: `∫ |e^{2πi⟪y, ξ⟫} − 1|² ‖y‖^{−n−2s} dy = c_{n,s} ‖ξ‖^{2s}`. -/
theorem integral_norm_translationDiffSymbol_sq {s : ℝ} (hs0 : 0 < s) (ξ : E) :
    ∫ y : E, ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ‖translationDiffSymbol y ξ‖ ^ 2 =
      (fracFourierConst (Module.finrank ℝ E) s).toReal * ‖ξ‖ ^ (2 * s) := by
  have hm := measurable_norm_translationDiffSymbol_sq_left ((Module.finrank ℝ E : ℝ) + 2 * s) ξ
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ by positivity)
    hm.aestronglyMeasurable, lintegral_ofReal_translationDiffSymbol hs0, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, toReal_eNorm, mul_comm]

section Multiplier

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F}

/-- **Second differences on the Fourier side**: `f(x + y) + f(x − y) − 2 f(x) =
−∫ |e^{2πi⟪y, ξ⟫} − 1|² e^{2πi⟪ξ, x⟫} g(ξ) dξ` for `f = 𝓕⁻g`, `g` integrable. -/
theorem secondDiff_fourierInv (hg : Integrable g) (x y : E) :
    𝓕⁻ g (x + y) + 𝓕⁻ g (x - y) - (2 : ℝ) • 𝓕⁻ g x =
      -∫ ξ, ‖translationDiffSymbol y ξ‖ ^ 2 • (𝐞 ⟪ξ, x⟫ • g ξ) := by
  have hi : ∀ z : E, Integrable fun ξ ↦ 𝐞 ⟪ξ, z⟫ • g ξ := fun z ↦ by
    simpa using (Real.fourierIntegral_convergent_iff (-z)).2 hg
  simp only [Real.fourierInv_eq]
  have hi2 : Integrable fun ξ ↦ (2 : ℝ) • (𝐞 ⟪ξ, x⟫ • g ξ) := (hi x).smul (2 : ℝ)
  have hi3 : Integrable fun ξ ↦ 𝐞 ⟪ξ, x + y⟫ • g ξ + 𝐞 ⟪ξ, x - y⟫ • g ξ := (hi _).add (hi _)
  rw [← integral_add (hi _) (hi _), ← integral_smul, ← integral_sub hi3 hi2, ← integral_neg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h1 : (𝐞 ⟪ξ, x + y⟫ : ℂ) = 𝐞 ⟪y, ξ⟫ * 𝐞 ⟪ξ, x⟫ := by
    rw [inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm, real_inner_comm y ξ]
  have h2 : (𝐞 ⟪ξ, x - y⟫ : ℂ) = 𝐞 (-⟪y, ξ⟫) * 𝐞 ⟪ξ, x⟫ := by
    rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm,
      real_inner_comm y ξ]
  simp only [Circle.smul_def]
  rw [← Complex.coe_smul (‖translationDiffSymbol y ξ‖ ^ 2), norm_translationDiffSymbol_sq,
    ← Complex.coe_smul (2 : ℝ), h1, h2]
  simp only [smul_smul, ← add_smul, ← sub_smul, ← neg_smul]
  congr 1
  push_cast
  ring

variable {s : ℝ}

/-- Joint integrability of `‖y‖^{−n−2s} |e^{2πi⟪y, ξ⟫} − 1|² H(ξ)`, for `H` measurable and
`‖ξ‖^{2s} H` integrable. -/
theorem integrable_prod_translationDiffSymbol_sq {H : E → F} (hs0 : 0 < s) (hs1 : s < 1)
    (hH : AEStronglyMeasurable H volume) (hH' : Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) • H ξ) :
    Integrable (fun z : E × E ↦ (‖z.1‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
      ‖translationDiffSymbol z.1 z.2‖ ^ 2) • H z.2) (volume.prod volume) := by
  have h1 := (measurable_norm_translationDiffSymbol_sq (E := E)
    ((Module.finrank ℝ E : ℝ) + 2 * s)).aestronglyMeasurable (μ := volume.prod volume)
  have h2 : AEStronglyMeasurable (fun z : E × E ↦ H z.2) (volume.prod volume) := hH.comp_snd
  refine (integrable_prod_iff' (h1.smul h2)).2 ⟨.of_forall fun ξ ↦
    (integrable_norm_translationDiffSymbol_sq hs0 hs1 ξ).smul_const (H ξ), ?_⟩
  refine (hH'.norm.const_mul (fracFourierConst (Module.finrank ℝ E) s).toReal).congr
    (.of_forall fun ξ ↦ ?_)
  have h : ∀ y : E, ‖(‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
      ‖translationDiffSymbol y ξ‖ ^ 2) • H ξ‖ =
      ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ‖translationDiffSymbol y ξ‖ ^ 2 * ‖H ξ‖ :=
    fun y ↦ by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall h)
  rw [integral_mul_const, integral_norm_translationDiffSymbol_sq hs0] at h3
  refine Eq.trans ?_ h3.symm
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]

/-- Joint integrability of `‖y‖^{−n−2s} |e^{2πi⟪y, ξ⟫} − 1|² e^{2πi⟪ξ, x⟫} g(ξ)`, for `g` and
`‖ξ‖^{2s} g` integrable. -/
theorem integrable_prod_translationDiffSymbol_sq_fourierChar (hs0 : 0 < s) (hs1 : s < 1)
    (hg : Integrable g) (hg' : Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) • g ξ) (x : E) :
    Integrable (fun z : E × E ↦ (‖z.1‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
      ‖translationDiffSymbol z.1 z.2‖ ^ 2) • (𝐞 ⟪z.2, x⟫ • g z.2)) (volume.prod volume) := by
  have hi : ∀ {G : E → F}, Integrable G → Integrable fun ξ ↦ 𝐞 ⟪ξ, x⟫ • G ξ := fun {G} hG ↦ by
    simpa using (Real.fourierIntegral_convergent_iff (-x)).2 hG
  refine integrable_prod_translationDiffSymbol_sq (H := fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ) hs0 hs1
    (hi hg).aestronglyMeasurable ((hi hg').congr (.of_forall fun ξ ↦ ?_))
  exact smul_comm _ _ _

/-- **Absolute convergence** of the singular integral `(−Δ)ˢ 𝓕⁻g(x)`. -/
theorem integrable_secondDiff_fourierInv (hs0 : 0 < s) (hs1 : s < 1) (hg : Integrable g)
    (hg' : Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) • g ξ) (x : E) :
    Integrable fun y : E ↦ ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      (𝓕⁻ g (x + y) + 𝓕⁻ g (x - y) - (2 : ℝ) • 𝓕⁻ g x) := by
  have h := integrable_prod_translationDiffSymbol_sq_fourierChar hs0 hs1 hg hg' x
  refine h.integral_prod_left.neg.congr (.of_forall fun y ↦ ?_)
  simp only [Pi.neg_apply, mul_smul]
  rw [integral_smul, secondDiff_fourierInv hg, smul_neg]

variable [CompleteSpace F]

/-- **The fractional Laplacian is the Fourier multiplier `(2π‖ξ‖)^{2s}`**: for `g` and
`‖ξ‖^{2s} g` integrable, `(−Δ)ˢ 𝓕⁻g(x) = 𝓕⁻((2π‖ξ‖)^{2s} g)(x)` at every `x`. -/
theorem fracLaplacian_fourierInv (hs0 : 0 < s) (hs1 : s < 1) (hg : Integrable g)
    (hg' : Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) • g ξ) (x : E) :
    fracLaplacian s (𝓕⁻ g) x = 𝓕⁻ (fun ξ ↦ (2 * π * ‖ξ‖) ^ (2 * s) • g ξ) x := by
  have hsplit : ∀ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) = (2 * π) ^ (2 * s) * ‖ξ‖ ^ (2 * s) := fun ξ ↦
    Real.mul_rpow (by positivity) (norm_nonneg ξ)
  have h1 : ∫ y : E, ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) •
      (𝓕⁻ g (x + y) + 𝓕⁻ g (x - y) - (2 : ℝ) • 𝓕⁻ g x) =
      -∫ ξ, ((fracFourierConst (Module.finrank ℝ E) s).toReal * ‖ξ‖ ^ (2 * s)) •
        (𝐞 ⟪ξ, x⟫ • g ξ) := by
    simp only [secondDiff_fourierInv hg, smul_neg, ← integral_smul, smul_smul]
    rw [integral_neg, integral_integral_swap
      (integrable_prod_translationDiffSymbol_sq_fourierChar hs0 hs1 hg hg' x)]
    simp only [integral_smul_const, integral_norm_translationDiffSymbol_sq hs0]
  rw [fracLaplacian, h1, smul_neg, neg_neg, ← integral_smul, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_smul, smul_comm (𝐞 ⟪ξ, x⟫), hsplit, ← mul_assoc]
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim ξ 0, norm_zero, Real.zero_rpow (by linarith), mul_zero, mul_zero]
  · rw [fracLaplacianConst_mul Module.finrank_pos.ne' hs0 hs1]

end Multiplier

/-- `‖ξ‖^r φ(ξ)` is in `Lᵖ` for a Schwartz function `φ`, `r ≥ 0` and `p ≠ 0`. -/
theorem memLp_norm_rpow_smul_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 ≤ r) (φ : 𝓢(E, F)) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (fun ξ ↦ ‖ξ‖ ^ r • φ ξ) p volume := by
  have h := (SchwartzMap.smulLeftCLM F (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2)) φ).memLp p hp volume
  refine h.mono ((measurable_norm.pow_const _).aestronglyMeasurable.smul
    φ.continuous.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_one_add_norm_sq_rpow E _),
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  calc ‖ξ‖ ^ r = (‖ξ‖ ^ 2) ^ (r / 2) := by
        rw [← Real.rpow_natCast_mul (norm_nonneg ξ)]
        congr 1
        push_cast
        ring
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by gcongr; linarith

/-- `‖ξ‖^{2s} φ(ξ)` is integrable for a Schwartz function `φ` and `s ≥ 0`. -/
theorem integrable_norm_rpow_smul_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (φ : 𝓢(E, F)) :
    Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) • φ ξ := by
  have _ := hs1
  exact memLp_one_iff_integrable.1 (memLp_norm_rpow_smul_schwartz (by positivity) φ one_ne_zero)

/-- **The fractional Laplacian of a Schwartz function**:
`(−Δ)ˢ φ(x) = 𝓕⁻((2π‖ξ‖)^{2s} 𝓕φ)(x)`. -/
theorem fracLaplacian_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(E, F)) (x : E) :
    fracLaplacian s φ x = 𝓕⁻ (fun ξ ↦ (2 * π * ‖ξ‖) ^ (2 * s) • 𝓕 (φ : E → F) ξ) x := by
  have h : 𝓕⁻ ((𝓕 φ : 𝓢(E, F)) : E → F) = φ := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [← SchwartzMap.fourier_coe, ← fracLaplacian_fourierInv hs0 hs1 (𝓕 φ).integrable
    (integrable_norm_rpow_smul_schwartz hs0.le hs1.le (𝓕 φ)), h]

end PDEResLib
