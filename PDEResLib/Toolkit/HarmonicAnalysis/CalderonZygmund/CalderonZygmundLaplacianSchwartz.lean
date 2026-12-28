import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.AnnularCutoffMultiplier
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLpBound
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolClassZero
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Symbols.SymbolZeroKernelBounds
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.FourierCutoffApproxIdentity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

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
`x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y eⱼ) x eᵢ` (`hess_coe`, `lap_coe`).
-/

open MeasureTheory SchwartzMap AnnularCutoff FourierMultiplierL2ND Filter Topology
open scoped FourierTransform ContDiff SchwartzMap ENNReal

noncomputable section

namespace CZLaplacianSchwartz

variable {n : ℕ}

/-! ### The symbol `ξᵢξⱼ/|ξ|²` -/

/-- The symbol `m_{ij}(ξ) = ξᵢξⱼ / Σₖ ξₖ² = ξᵢξⱼ/|ξ|²` (equal to `0` at `ξ = 0`). -/
def symbol (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : ℝ := w i * w j / ∑ k, w k ^ 2

theorem sum_sq_nonneg (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ ∑ k, w k ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If `w ≠ 0`, then `∑ k, w k ^ 2` is positive. -/
theorem sum_sq_pos {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : 0 < ∑ k, w k ^ 2 := by
  rcases lt_or_eq_of_le (sum_sq_nonneg w) with h | h
  · exact h
  · exfalso
    apply hw
    have h0 : ∀ k ∈ Finset.univ, (w k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h.symm
    ext k
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h0 k (Finset.mem_univ k))

/-- `|m_{ij}| ≤ 1` (also at the origin). -/
theorem abs_symbol_le_one (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : |symbol i j w| ≤ 1 := by
  unfold symbol
  by_cases hw : w = 0
  · subst hw
    simp
  · have hS := sum_sq_pos hw
    rw [abs_div, abs_of_pos hS, div_le_one hS, abs_mul]
    have hi : w i ^ 2 ≤ ∑ k, w k ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ w k ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hj : w j ^ 2 ≤ ∑ k, w k ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ w k ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h2 := two_mul_le_add_sq |w i| |w j|
    rw [sq_abs, sq_abs] at h2
    nlinarith [abs_nonneg (w i), abs_nonneg (w j)]

/-- Homogeneity of degree `0`. -/
theorem symbol_smul (i j : Fin n) {t : ℝ} (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    symbol i j (t • w) = symbol i j w := by
  unfold symbol
  have h1 : (t • w) i * (t • w) j = t ^ 2 * (w i * w j) := by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : ∑ k, (t • w) k ^ 2 = t ^ 2 * ∑ k, w k ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- The symbol is smooth away from the origin. -/
theorem contDiffAt_symbol (i j : Fin n) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (symbol i j) w := by
  have hcoord : ∀ k : Fin n, ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).contDiff
  have hnum : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) ↦ v i * v j) :=
    (hcoord i).mul (hcoord j)
  have hden : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ k, v k ^ 2) :=
    ContDiff.sum fun k _ ↦ (hcoord k).pow _
  exact hnum.contDiffAt.div hden.contDiffAt (sum_sq_pos hw).ne'

theorem contDiffOn_symbol (i j : Fin n) :
    ContDiffOn ℝ ∞ (symbol i j) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun _ hw ↦
  (contDiffAt_symbol i j (Set.mem_compl_singleton_iff.mp hw)).contDiffWithinAt

/-- `m_{ij}` is a symbol of order `0`. -/
theorem exists_isSymbolZero_symbol (i j : Fin n) (N : ℕ) :
    ∃ A : ℕ → ℝ, SymbolClassZero.IsSymbolZero N A (symbol i j) :=
  SymbolClassZero.isSymbolZero_of_homogeneous N
    ((contDiffOn_symbol i j).of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤)))
    fun t ht w ↦ symbol_smul i j ht.ne' w

/-- `m_{ij}(ξ) · Σₖ(2πiξₖ)² = (2πiξᵢ)(2πiξⱼ)` for all `ξ` (both sides vanish at `ξ = 0`). -/
theorem symbol_mul_sum_eq (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    ((symbol i j w : ℝ) : ℂ) * ∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2 =
      (2 * Real.pi * Complex.I * (w i : ℝ)) * (2 * Real.pi * Complex.I * (w j : ℝ)) := by
  by_cases hw : w = 0
  · subst hw
    simp [symbol]
  · have hS : (∑ k, (w k) ^ 2 : ℝ) ≠ 0 := (sum_sq_pos hw).ne'
    have h1 : ∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2 =
        (2 * Real.pi * Complex.I) ^ 2 * ((∑ k, (w k) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1]
    unfold symbol
    have hS' : ((∑ k, (w k) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp

/-! ### The truncated symbols `Ψ_ε m_{ij}` and their kernels -/

/-- The truncated symbol `Ψ_ε m_{ij}` (complex-valued). -/
def truncSymbol (η : ℝ → ℝ) (i j : Fin n) (ε : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((cutoff η ε w * symbol i j w : ℝ) : ℂ)

/-- `Ψ_ε m_{ij}` is a symbol of order `0` with constants independent of `ε > 0`. -/
theorem exists_isSymbolZero_truncSymbol {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n) (N : ℕ) :
    ∃ A : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → SymbolClassZero.IsSymbolZero N A (truncSymbol η i j ε) := by
  obtain ⟨A₁, hA₁⟩ := SymbolClassZero.exists_isSymbolZero_cutoff (V := EuclideanSpace ℝ (Fin n)) hη N
  obtain ⟨A₂, hA₂⟩ := exists_isSymbolZero_symbol i j N
  exact ⟨SymbolClassZero.mulConst A₁ A₂, fun ε hε ↦
    ((hA₁ ε hε).mul hA₂).ofReal.congr fun w ↦ rfl⟩

theorem contDiff_truncSymbol {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n) {ε : ℝ}
    (hε : 0 < ε) : ContDiff ℝ ∞ (truncSymbol η i j ε) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_cutoff_mul hη hε fun _ hw ↦ contDiffAt_symbol i j hw)

theorem hasCompactSupport_truncSymbol {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (truncSymbol η i j ε) :=
  (hasCompactSupport_cutoff_mul hη hε (symbol i j)).comp_left Complex.ofReal_zero

theorem integrable_truncSymbol {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n) {ε : ℝ}
    (hε : 0 < ε) : Integrable (truncSymbol η i j ε) :=
  (contDiff_truncSymbol hη i j hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_truncSymbol hη i j hε)

theorem norm_truncSymbol_le {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ε : ℝ) (w : EuclideanSpace ℝ (Fin n)), ‖truncSymbol η i j ε w‖ ≤ B := by
  obtain ⟨B, hB1, hB⟩ := abs_cutoff_le (V := EuclideanSpace ℝ (Fin n)) hη
  refine ⟨B, hB1, fun ε w ↦ ?_⟩
  unfold truncSymbol
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |cutoff η ε w| * |symbol i j w| ≤ B * 1 :=
        mul_le_mul (hB ε w) (abs_symbol_le_one i j w) (abs_nonneg _) (by linarith)
    _ = B := mul_one B

/-- **Kernel bounds, uniform in `ε`**: `K_ε = 𝓕⁻(Ψ_ε m_{ij})` is differentiable with
`|K_ε(x)| ≤ C|x|^{-n}` and `|∇K_ε(x)| ≤ C|x|^{-n-1}` for `x ≠ 0`, `C = C(n, η)`. -/
theorem kernelBounds {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      Differentiable ℝ (𝓕⁻ (truncSymbol η i j ε)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ (truncSymbol η i j ε) x‖ ≤ C / ‖x‖ ^ n ∧
          ‖fderiv ℝ (𝓕⁻ (truncSymbol η i j ε)) x‖ ≤ C / ‖x‖ ^ (n + 1) := by
  obtain ⟨A, hA⟩ := exists_isSymbolZero_truncSymbol hη i j (n + 2)
  obtain ⟨C₁, hC₁⟩ := SymbolZeroKernel.exists_norm_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A
  obtain ⟨C₂, hC₂⟩ :=
    SymbolZeroKernel.exists_norm_fderiv_fourierInv_le (V := EuclideanSpace ℝ (Fin n)) hη A
  refine ⟨max C₁ C₂, fun ε hε ↦ ⟨?_, fun x hx ↦ ⟨?_, ?_⟩⟩⟩
  · exact SymbolZeroKernel.differentiable_fourierInv_of_hasCompactSupport
      (contDiff_truncSymbol hη i j hε).continuous (hasCompactSupport_truncSymbol hη i j hε)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := hC₁ _ (contDiff_truncSymbol hη i j hε) (hasCompactSupport_truncSymbol hη i j hε)
      ((hA ε hε).of_le (by rw [finrank_euclideanSpace_fin]; omega)) x hx
    rw [finrank_euclideanSpace_fin] at h
    rw [le_div_iff₀ (pow_pos hx0 n), mul_comm]
    exact h.trans (le_max_left _ _)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := hC₂ _ (contDiff_truncSymbol hη i j hε) (hasCompactSupport_truncSymbol hη i j hε)
      ((hA ε hε).of_le (by rw [finrank_euclideanSpace_fin])) x hx
    rw [finrank_euclideanSpace_fin] at h
    rw [le_div_iff₀ (pow_pos hx0 (n + 1)), mul_comm]
    exact h.trans (le_max_right _ _)

/-! ### Hessian and Laplacian of Schwartz functions; multiplier identities -/

/-- `∂ᵢ∂ⱼ u` as a Schwartz function. -/
def hess (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  FourierSchwartz.listDeriv [FourierSchwartz.stdBasis i, FourierSchwartz.stdBasis j] u

/-- `Δu = Σₖ ∂ₖ∂ₖ u` as a Schwartz function. -/
def lap (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ k, hess k k u

/-- As a plain function, `hess i j u` is the iterated coordinate derivative
`x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y eⱼ) x eᵢ`. -/
theorem hess_coe (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) y
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) := by
  rw [hess, FourierSchwartz.listDeriv_coe]
  rfl

/-- `(lap u : EuclideanSpace ℝ (Fin n) → ℂ)` is given pointwise by `fun x ↦ ∑ k, fderiv ℝ (fun y
↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) y (EuclideanSpace.single k 1)) x
(EuclideanSpace.single k 1)`. -/
theorem lap_coe (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (lap u : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ ∑ k,
      fderiv ℝ (fun y ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) y
        (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) := by
  funext x
  rw [lap, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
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
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourier_coe, fourier_hess]
  ring

/-- **The multiplier identity**: `Ψ_ε m_{ij} · 𝓕(Δu) = Ψ_ε · 𝓕(∂ᵢ∂ⱼu)`. -/
theorem truncSymbol_mul_fourier_lap (η : ℝ → ℝ) (i j : Fin n) (ε : ℝ)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (fun w ↦ truncSymbol η i j ε w * 𝓕 (lap u : EuclideanSpace ℝ (Fin n) → ℂ) w) =
      fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) w := by
  funext w
  rw [fourier_lap, fourier_hess]
  have h := symbol_mul_sum_eq i j w
  calc truncSymbol η i j ε w *
        ((∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2) * 𝓕 (u : EuclideanSpace ℝ (Fin n) → ℂ) w)
      = ((cutoff η ε w : ℝ) : ℂ) * ((((symbol i j w : ℝ) : ℂ) *
          ∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2) *
            𝓕 (u : EuclideanSpace ℝ (Fin n) → ℂ) w) := by
        unfold truncSymbol; push_cast; ring
    _ = _ := by rw [h]

/-- For `g` Schwartz, `𝓕⁻(Ψ_ε 𝓕g)` is a Schwartz function (Mathlib's Fourier multiplier). -/
theorem cutoff_multiplier_eq {η : ℝ → ℝ} (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) w) =
      (fourierMultiplierCLM ℂ (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) : ℂ)) g :
        EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hm : Function.HasTemperateGrowth
      (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) : ℂ)) := by
    have := hasTemperateGrowth_cutoff_mul (V := EuclideanSpace ℝ (Fin n)) hη hε
      (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ contDiffAt_const)
    simpa using this
  exact (coe_fourierMultiplierCLM hm g).symm

/-! ### The `L^p` estimate -/

/-- **`‖∂ᵢ∂ⱼu‖_p ≤ C ‖Δu‖_p` for Schwartz `u`**, one pair `(i, j)`, `1 < p < ∞`, `n ≥ 1`:
the Calderón–Zygmund theorem for the truncated symbols and the limit `ε → 0⁺`. -/
theorem lp_estimate_pair (hn : 0 < n) {η : ℝ → ℝ} (hη : IsProfile η) (i j : Fin n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
  obtain ⟨A, hA⟩ := kernelBounds hη i j
  obtain ⟨B, -, hB⟩ := norm_truncSymbol_le hη i j
  obtain ⟨C, hC⟩ := CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le n hp1 hp2 A B
  refine ⟨C, fun u ↦ ?_⟩
  set g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hess i j u with hg
  have hbound : ∀ ε : ℝ, 0 < ε →
      eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume +
        eLpNorm (𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) w) -
          (g : EuclideanSpace ℝ (Fin n) → ℂ)) p volume := by
    intro ε hε
    obtain ⟨hdiff, hker⟩ := hA ε hε
    have hT := hC (truncSymbol η i j ε) (integrable_truncSymbol hη i j hε) (hB ε) hdiff hker (lap u)
    rw [truncSymbol_mul_fourier_lap η i j ε u] at hT
    set F := 𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) w)
      with hF
    have hFmeas : AEStronglyMeasurable F volume := by
      rw [hF, cutoff_multiplier_eq hη hε g]
      exact (SchwartzMap.continuous _).aestronglyMeasurable
    have hgmeas : AEStronglyMeasurable (g : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
      (SchwartzMap.continuous _).aestronglyMeasurable
    calc eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) p volume
        = eLpNorm (F - (F - (g : EuclideanSpace ℝ (Fin n) → ℂ))) p volume := by
          congr 1; funext x; simp
      _ ≤ eLpNorm F p volume + eLpNorm (F - (g : EuclideanSpace ℝ (Fin n) → ℂ)) p volume :=
          eLpNorm_sub_le hp1.le
      _ ≤ _ := add_le_add hT le_rfl
  have hlim : Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal C * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume +
        eLpNorm (𝓕⁻ (fun w ↦ ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) w) -
          (g : EuclideanSpace ℝ (Fin n) → ℂ)) p volume) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal C * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume + 0)) :=
    tendsto_const_nhds.add
      (FourierCutoffApproxIdentity.tendsto_eLpNorm_fourierInv_cutoff_sub hη hp1 hp2 g)
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)

/-- A profile for the annular cutoffs: `η(t) = H(2t − 1)` with `H` the smooth transition. -/
theorem exists_isProfile : ∃ η : ℝ → ℝ, IsProfile η := by
  refine ⟨fun t ↦ Real.smoothTransition (2 * t - 1), ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- **The Calderón–Zygmund inequality for the Laplacian on Schwartz functions**: for `n ≥ 1` and
`1 < p < ∞` there is `C = C(n, p) ≥ 0` with `‖∂ᵢ∂ⱼu‖_{L^p} ≤ C ‖Δu‖_{L^p}` for all `i, j` and all
`u ∈ 𝓢(ℝⁿ, ℂ)`. -/
theorem lp_estimate (hn : 0 < n) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      eLpNorm (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  classical
  obtain ⟨η, hη⟩ := exists_isProfile
  have hall : ∀ ij : Fin n × Fin n, ∃ C : ℝ, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eLpNorm (hess ij.1 ij.2 u : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
        ENNReal.ofReal C * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume :=
    fun ij ↦ lp_estimate_pair hn hη ij.1 ij.2 hp1 hp2
  choose Cf hCf using hall
  refine ⟨∑ ij : Fin n × Fin n, |Cf ij|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i j u ↦ ?_⟩
  have hle : Cf (i, j) ≤ ∑ ij : Fin n × Fin n, |Cf ij| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun ij : Fin n × Fin n ↦ |Cf ij|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j)))
  calc eLpNorm (hess i j u : EuclideanSpace ℝ (Fin n) → ℂ) p volume
      ≤ ENNReal.ofReal (Cf (i, j)) * eLpNorm (lap u : EuclideanSpace ℝ (Fin n) → ℂ) p volume :=
        hCf (i, j) u
    _ ≤ _ := by gcongr

end CZLaplacianSchwartz

end
