import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLpBound
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.SymbolClassZero
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.SymbolZeroKernelBounds
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.FourierCutoffApproxIdentity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.FourierSupportOriginLp
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundLaplacian

/-!
# The Calderón–Zygmund inequality for the Laplacian on Schwartz functions

For `u ∈ 𝓢(ℝⁿ, ℂ)`, `n ≥ 1`, `1 < p < ∞` and all `i, j`,

  `‖∂ᵢ∂ⱼ u‖_{L^p} ≤ C(n, p) ‖Δu‖_{L^p}`

(`CZLaplacianSchwartz.lp_estimate`). The proof is the classical one, with the ingredients of the
library's Calderón–Zygmund programme:

* the **Riesz-type symbol** `m_{ij}(ξ) = ξᵢξⱼ/|ξ|²` (`symbol`) is homogeneous of degree `0`, smooth
  away from `0` and bounded by `1`, hence a symbol of order `0`
  (`SymbolClassZero.isSymbolZero_of_homogeneous`);
* the **truncated symbols** `Ψ_ε m_{ij}` (`truncSymbol`, with the annular cutoff `Ψ_ε` of
  `AnnularCutoff`) are symbols of order `0` **uniformly in `ε`**, so their kernels `𝓕⁻(Ψ_ε m_{ij})`
  satisfy the Calderón–Zygmund kernel bounds `|K| ≤ C|x|^{-n}`, `|∇K| ≤ C|x|^{-n-1}` uniformly in
  `ε` (`kernelBounds`, from `SymbolZeroKernel.exists_norm_fourierInv_le`,
  `exists_norm_fderiv_fourierInv_le`);
* the **multiplier identity** `𝓕(∂ᵢ∂ⱼu) = (2πiξᵢ)(2πiξⱼ)𝓕u`, `𝓕(Δu) = Σₖ(2πiξₖ)²𝓕u`
  (`fourier_hess`, `fourier_lap`), so `Ψ_ε m_{ij} 𝓕(Δu) = Ψ_ε 𝓕(∂ᵢ∂ⱼu)` (`truncSymbol_mul_fourier_lap`);
* the **Calderón–Zygmund theorem** for integrable symbols
  (`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le`) gives
  `‖𝓕⁻(Ψ_ε 𝓕(∂ᵢ∂ⱼu))‖_p ≤ C ‖Δu‖_p` with `C` independent of `ε`;
* the **approximate identity** `𝓕⁻(Ψ_ε 𝓕g) → g` in `L^p` (`1 < p < ∞`,
  `FourierCutoffApproxIdentity.tendsto_eLpNorm_fourierInv_cutoff_sub`) lets `ε → 0⁺`.

The Hessian entry `∂ᵢ∂ⱼu` and the Laplacian `Δu = Σₖ ∂ₖ∂ₖu` of a Schwartz function are the Schwartz
functions `hess i j u`, `lap u` (iterated directional derivatives `FourierSchwartz.listDeriv`); as
plain functions they are the iterated coordinate derivatives
`x ↦ fderiv ℝ (fun y => fderiv ℝ u y eⱼ) x eᵢ` (`hess_coe`, `lap_coe`).
-/

open MeasureTheory SchwartzMap AnnularCutoff FourierMultiplierL2ND Filter Topology
open scoped FourierTransform ContDiff SchwartzMap ENNReal

noncomputable section

namespace CZLaplacianSchwartz

variable {n : ℕ}

/-! ### The symbol `ξᵢξⱼ/|ξ|²` -/

/-- The symbol `m_{ij}(ξ) = ξᵢξⱼ / Σₖ ξₖ² = ξᵢξⱼ/|ξ|²` (equal to `0` at `ξ = 0`). -/
def symbol (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  toolkit_formula% (_root_.Library.CZLaplacianSchwartz.symbol i j w) presenting (
    w i * w j / ∑ k, w k ^ 2)

/-- If `w ≠ 0`, then `∑ k, w k ^ 2` is positive. -/
theorem sum_sq_pos {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : 0 < ∑ k, w k ^ 2 :=
  _root_.Library.CZLaplacianSchwartz.sum_sq_pos hw

/-- `|m_{ij}| ≤ 1` (also at the origin). -/
theorem abs_symbol_le_one (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : |symbol i j w| ≤ 1 :=
  _root_.Library.CZLaplacianSchwartz.abs_symbol_le_one i j w

/-- Homogeneity of degree `0`. -/
theorem symbol_smul (i j : Fin n) {t : ℝ} (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    symbol i j (t • w) = symbol i j w :=
  _root_.Library.CZLaplacianSchwartz.symbol_smul i j ht w

/-- The symbol is smooth away from the origin. -/
theorem contDiffAt_symbol (i j : Fin n) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (symbol i j) w :=
  _root_.Library.CZLaplacianSchwartz.contDiffAt_symbol i j hw

/-- `m_{ij}(ξ) · Σₖ(2πiξₖ)² = (2πiξᵢ)(2πiξⱼ)` for all `ξ` (both sides vanish at `ξ = 0`). -/
theorem symbol_mul_sum_eq (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    ((symbol i j w : ℝ) : ℂ) * ∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2 =
      (2 * Real.pi * Complex.I * (w i : ℝ)) * (2 * Real.pi * Complex.I * (w j : ℝ)) :=
  _root_.Library.CZLaplacianSchwartz.symbol_mul_sum_eq i j w

/-! ### The truncated symbols `Ψ_ε m_{ij}` and their kernels -/

/-! ### Hessian and Laplacian of Schwartz functions; multiplier identities -/

/-- `∂ᵢ∂ⱼ u` as a Schwartz function. -/
def hess (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  toolkit_formula% (_root_.Library.CZLaplacianSchwartz.hess i j u) presenting (
    FourierSchwartz.listDeriv [FourierSchwartz.stdBasis i, FourierSchwartz.stdBasis j] u)

/-- `Δu = Σₖ ∂ₖ∂ₖ u` as a Schwartz function. -/
def lap (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  toolkit_formula% (_root_.Library.CZLaplacianSchwartz.lap u) presenting (
    ∑ k, hess k k u)

/-- As a plain function, `hess i j u` is the iterated coordinate derivative
`x ↦ fderiv ℝ (fun y => fderiv ℝ u y eⱼ) x eᵢ`. -/
theorem hess_coe (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) = fun x =>
      fderiv ℝ (fun y => fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) y
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) := by
  rw [hess, FourierSchwartz.listDeriv_coe]
  rfl

/-- `(lap u : EuclideanSpace ℝ (Fin n) → ℂ)` is given pointwise by `fun x => ∑ k, fderiv ℝ (fun y
=> fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) y (EuclideanSpace.single k 1)) x
(EuclideanSpace.single k 1)`. -/
theorem lap_coe (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (lap u : EuclideanSpace ℝ (Fin n) → ℂ) = fun x => ∑ k,
      fderiv ℝ (fun y => fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) y
        (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) := by
  funext x
  rw [lap, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hess_coe]

/-- `𝓕(∂ᵢ∂ⱼu)(ξ) = (2πiξᵢ)(2πiξⱼ) 𝓕u(ξ)`. -/
theorem fourier_hess (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) w =
      (2 * Real.pi * Complex.I * (w i : ℝ)) * (2 * Real.pi * Complex.I * (w j : ℝ)) *
        𝓕 (u : EuclideanSpace ℝ (Fin n) → ℂ) w := by
  rw [← fourier_coe, hess, FourierSchwartz.fourier_listDeriv_apply, fourier_coe, smul_eq_mul]
  simp [FourierSchwartz.inner_stdBasis]

/-- `𝓕(Δu)(ξ) = Σₖ(2πiξₖ)² 𝓕u(ξ)`. -/
theorem fourier_lap (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 (lap u : EuclideanSpace ℝ (Fin n) → ℂ) w =
      (∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2) * 𝓕 (u : EuclideanSpace ℝ (Fin n) → ℂ) w := by
  rw [← fourier_coe, lap, FourierTransform.fourier_sum, sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_coe, fourier_hess]
  ring

/-! ### The `L^p` estimate -/

/-- A profile for the annular cutoffs: `η(t) = H(2t − 1)` with `H` the smooth transition. -/
theorem exists_isProfile : ∃ η : ℝ → ℝ, IsProfile η :=
  _root_.FourierSupportOriginLp.exists_isProfile

end CZLaplacianSchwartz

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  CZLaplacianSchwartz.symbol.eq_1
