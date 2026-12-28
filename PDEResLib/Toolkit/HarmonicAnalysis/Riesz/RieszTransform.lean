import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.L2.FourierMultiplierAdjoint
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierPositiveBounded
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolClassZero

/-!
# Riesz transforms: the symbol and the `L²` operator

The canonical home of the basic facts about the Riesz transforms `R_j` on `ℝⁿ`, each proved once.
Their mapping properties are built on top of this file:

* `Toolkit/BMO/Riesz.lean` — `R_j` maps `L² ∩ L^∞` into BMO (`BMO.memBMO_riesz`);
* `Toolkit/Mikhlin/Riesz.lean` — `R_j` on `L^p`, `1 < p < ∞`, via the Mikhlin theorem
  (`Mikhlin.riesz`), and its agreement with the `L²` operator below for `p = 2`.

Contents:

* `rieszSymbol j` — the symbol `−i ξ_j / |ξ|` (`0` at `ξ = 0`) as a `BoundedSymbol` with bound `1`
  (`measurable_rieszSymbol_fun`, `norm_rieszSymbol_fun_le`), and its real profile
  `rieszReal j ξ = ξ_j / |ξ|` (`rieszSymbol_m`);
* homogeneity of degree `0` (`rieszReal_smul`, `rieszSymbol_m_smul`) and smoothness away from the
  origin (`contDiffAt_rieszReal`, `contDiffAt_rieszSymbol`);
* `exists_isSymbolZero_rieszSymbol` — hence a symbol of order `0`
  (`SymbolClassZero.IsSymbolZero`) up to every order `N`;
* `riesz j` — the Riesz transform on `L²(ℝⁿ)`, the Fourier multiplier `T_m g = 𝓕⁻(m · 𝓕 g)`;
  `rieszCLM j` (the same operator as a continuous linear map, `‖R_j g‖ ≤ ‖g‖`), and
  `coeFn_riesz_toLp` (`R_j F = 𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)` a.e. on Schwartz `F`).
-/

open MeasureTheory FourierTransform FourierMultiplierL2 Filter
open scoped ENNReal ContDiff SchwartzMap

noncomputable section

namespace RieszTransform

variable {n : ℕ}

/-! ### The symbol -/

/-- `ξ ↦ −i ξ_j / |ξ|` is measurable. -/
theorem measurable_rieszSymbol_fun (j : Fin n) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ -Complex.I * (ξ j : ℂ) / (‖ξ‖ : ℂ) := by
  fun_prop

/-- `|−i ξ_j / |ξ|| ≤ 1`. -/
theorem norm_rieszSymbol_fun_le (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖-Complex.I * (ξ j : ℂ) / (‖ξ‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    norm_norm]
  exact div_le_one_of_le₀ (PiLp.norm_apply_le ξ j) (norm_nonneg _)

/-- The Riesz symbol `−i ξ_j / |ξ|` (`0` at `ξ = 0`). -/
def rieszSymbol (j : Fin n) : BoundedSymbol (EuclideanSpace ℝ (Fin n)) where
  m ξ := -Complex.I * (ξ j : ℂ) / (‖ξ‖ : ℂ)
  measurable := measurable_rieszSymbol_fun j
  bound := 1
  norm_le := norm_rieszSymbol_fun_le j

/-- The real profile `ξ_j / |ξ|` of the Riesz symbol. -/
def rieszReal (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := ξ j / ‖ξ‖

/-- `(rieszSymbol j).m ξ` equals `-Complex.I * ((rieszReal j ξ : ℝ) : ℂ)`. -/
theorem rieszSymbol_m (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    (rieszSymbol j).m ξ = -Complex.I * ((rieszReal j ξ : ℝ) : ℂ) := by
  simp only [rieszSymbol, rieszReal, Complex.ofReal_div]
  ring

/-- `ξ_j/|ξ|` is homogeneous of degree `0`. -/
theorem rieszReal_smul (j : Fin n) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszReal j (t • ξ) = rieszReal j ξ := by
  simp only [rieszReal, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_div_mul_left _ _ ht.ne'

/-- The Riesz symbol `−i ξ_j/|ξ|` is homogeneous of degree `0`. -/
theorem rieszSymbol_m_smul (j : Fin n) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    (rieszSymbol j).m (t • ξ) = (rieszSymbol j).m ξ := by
  rw [rieszSymbol_m, rieszSymbol_m, rieszReal_smul j ht]

/-- `ξ_j/|ξ|` is smooth away from the origin. -/
theorem contDiffAt_rieszReal (j : Fin n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (rieszReal j) ξ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff.contDiffAt.div (contDiffAt_norm ℝ hξ)
    (norm_ne_zero_iff.2 hξ)

/-- If `ξ ≠ 0`, then `(rieszSymbol j).m` is smooth at `ξ`. -/
theorem contDiffAt_rieszSymbol (j : Fin n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (rieszSymbol j).m ξ := by
  have hfun : (rieszSymbol j).m =
      fun ξ ↦ -Complex.I * ((rieszReal j ξ : ℝ) : ℂ) := funext (rieszSymbol_m j)
  rw [hfun]
  exact contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiffAt_rieszReal j hξ))

/-- There exists `A : ℕ → ℝ` such that `SymbolClassZero.IsSymbolZero N A (rieszSymbol j).m`. -/
theorem exists_isSymbolZero_rieszSymbol (j : Fin n) (N : ℕ) :
    ∃ A : ℕ → ℝ, SymbolClassZero.IsSymbolZero N A (rieszSymbol j).m := by
  refine SymbolClassZero.isSymbolZero_of_homogeneous N (fun ξ hξ ↦ ?_) fun t ht ξ ↦
    rieszSymbol_m_smul j ht ξ
  exact ((contDiffAt_rieszSymbol j hξ).of_le (by exact_mod_cast le_top)).contDiffWithinAt

/-! ### The `L²` Riesz transform -/

/-- The Riesz transform `R_j` on `L²(ℝⁿ)`. -/
def riesz (j : Fin n) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  multiplier (rieszSymbol j) g

/-- The `L²` Riesz transform `R_j` as a continuous linear map. -/
def rieszCLM (j : Fin n) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  multiplierCLM (rieszSymbol j)

/-- `rieszCLM j g` equals `riesz j g`. -/
@[simp] theorem rieszCLM_apply (j : Fin n)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    rieszCLM j g = riesz j g := rfl

/-- `‖R_j g‖_{L²} ≤ ‖g‖_{L²}`. -/
theorem norm_riesz_le (j : Fin n) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖riesz j g‖ ≤ ‖g‖ :=
  (norm_multiplier_le (rieszSymbol j) g).trans_eq (one_mul _)

/-- On Schwartz functions, `R_j F = 𝓕⁻(−i ξ_j/|ξ| · 𝓕 F)` almost everywhere. -/
theorem coeFn_riesz_toLp (j : Fin n) (F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    riesz j (F.toLp 2) =ᵐ[volume]
      𝓕⁻ (fun w ↦ (rieszSymbol j).m w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w) := by
  set G := mulL2 (rieszSymbol j) ((𝓕 F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).toLp 2)
  have hG : (G : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun w ↦ (rieszSymbol j).m w * 𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ) w := by
    filter_upwards [coeFn_mulL2 (rieszSymbol j) ((𝓕 F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).toLp 2),
      (𝓕 F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).coeFn_toLp two_ne_zero] with w h1 h2
    rw [h1, h2, SchwartzMap.fourier_coe]
  have hFi : Integrable (𝓕 (F : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).integrable
  have hGi : Integrable (G : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (hFi.bdd_mul (c := 1) (rieszSymbol j).measurable.aestronglyMeasurable
      (Eventually.of_forall (norm_rieszSymbol_fun_le j))).congr hG.symm
  have hR : riesz j (F.toLp 2) = 𝓕⁻ G := by
    rw [riesz, multiplier, SchwartzMap.toLp_fourier_eq]
  rw [hR]
  filter_upwards [FourierL2.coeFn_fourierInv_ae_eq G hGi] with x hx
  rw [hx, FourierPositiveBounded.fourierInv_congr_ae hG x]

end RieszTransform
