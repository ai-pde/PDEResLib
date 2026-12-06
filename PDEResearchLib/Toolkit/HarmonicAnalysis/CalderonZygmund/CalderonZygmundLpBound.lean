import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundHormanderCondition
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundAdjointKernel
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundWeakType11
import PDEResearchLib.Toolkit.HarmonicAnalysis.Interpolation.MarcinkiewiczWeak11Strong22
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals

/-!
# The Calderón–Zygmund theorem: `L^p` bounds for convolution multipliers

Let `m : ℝⁿ → ℂ` be an integrable symbol with `|m| ≤ C₀`, whose kernel `K = 𝓕⁻m` is
differentiable with the Calderón–Zygmund bounds

  `|K(x)| ≤ A |x|^{−n}`, `|∇K(x)| ≤ A |x|^{−n−1}`   (`x ≠ 0`).

Then the convolution operator `T f = K ∗ f = 𝓕⁻(m · 𝓕f)` satisfies, for every `1 < p < ∞`,

  `‖T f‖_{L^p} ≤ C(n, p, A, C₀) ‖f‖_{L^p}`   for all Schwartz `f`

(`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le`), with a constant **independent of `m`**.

The proof is the classical one:

* the gradient bound gives the Hörmander condition `∫_{|x−c|>2r} |K(x−y) − K(x−c)| dx ≤ 2^n σ_n A`
  (`CZKernel.lintegral_enorm_sub_le`), the sup bound gives the `L²` bound `∫|K ∗ h|² ≤ C₀² ∫|h|²`
  by Plancherel (`CZKernel.lintegral_enorm_conv_fourierInv_sq_le`), hence the Calderón–Zygmund
  decomposition gives the **weak type `(1,1)`** bound (`CZKernel.weakType11`);
* **Marcinkiewicz interpolation** between weak `(1,1)` and strong `(2,2)` gives the strong `(p,p)`
  bound for `1 < p < 2` on all integrable functions (`MarcinkiewiczWeak11.exists_lintegral_rpow_le`,
  `CZKernel.exists_lintegral_rpow_conv_le`);
* **duality** gives `2 < p < ∞`: with `q = p/(p−1) ∈ (1,2)` and the adjoint kernel
  `K̃(z) = conj K(−z) = 𝓕⁻(conj m)(z)` (same bounds), for `h = K ∗ f` and the truncated test
  functions `g_R = 𝟙_{B_R} |h|^{p−2} h`,
  `∫_{B_R} |h|^p = ∫ h conj g_R = ∫ f conj (K̃ ∗ g_R) ≤ ‖f‖_p ‖K̃ ∗ g_R‖_q ≤ C ‖f‖_p (∫_{B_R}|h|^p)^{1/q}`,
  so `(∫_{B_R} |h|^p)^{1/p} ≤ C ‖f‖_p` and `R → ∞` (`CZKernel.lintegral_rpow_conv_le_of_dual`);
* `p = 2` is Plancherel, and `n = 0` is trivial (`CZKernel.eLpNorm_fourierInv_mul_fourier_le_zero_dim`).

Convention: `conv K h x = ∫ K(x − y) h(y) dy` (`ConvolutionL2.conv`); `L^p` norms are
`MeasureTheory.eLpNorm · p volume`.
-/

open MeasureTheory Metric Set ConvolutionL2
open scoped FourierTransform ENNReal SchwartzMap

noncomputable section

namespace CZKernel

variable {n : ℕ}

/-! ### Packaging the hypotheses on a Calderón–Zygmund symbol -/

/-- The sup bound `|m| ≤ C₀` forces `0 ≤ C₀`. -/
theorem nonneg_of_norm_le {m : EuclideanSpace ℝ (Fin n) → ℂ} {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) :
    0 ≤ C₀ :=
  _root_.Library.CZKernel.nonneg_of_norm_le hC₀

/-- For `n ≥ 1` the kernel bound `|K(x)| ≤ A/|x|^n` at one point `x ≠ 0` forces `0 ≤ A`. -/
theorem nonneg_of_kernel_bound (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ} {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n) : 0 ≤ A :=
  _root_.Library.CZKernel.nonneg_of_kernel_bound hn hA

/-- The Hörmander constant `C_H = 2^n σ_n A`. -/
def hormanderConst (n : ℕ) (A : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ n * UnitSphereArea.unitSphereArea n * A)

/-! ### `p = 2`: Plancherel -/

/-- `‖K ∗ f‖₂ ≤ C₀ ‖f‖₂` for integrable `f`. -/
theorem eLpNorm_conv_two_le {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    eLpNorm (conv (𝓕⁻ m) f) 2 volume ≤ ENNReal.ofReal C₀ * eLpNorm f 2 volume :=
  _root_.Library.CZKernel.eLpNorm_conv_two_le hm hC₀ hf

/-! ### `2 < p < ∞`: duality -/

/-- The test function `g_R = 𝟙_{B(0,R)} |h|^{p−2} h` for a bounded continuous `h`. -/
def dualTest (h : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ) (R : ℝ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  toolkit_unfold% (_root_.Library.CZKernel.dualTest h p R)

/-! ### `1 < p < 2`: Marcinkiewicz interpolation -/

/-! ### Assembly -/

/-- **The Calderón–Zygmund theorem** for convolution multipliers: for `1 < p < ∞` and constants
`A`, `C₀` there is `C = C(n, p, A, C₀)` such that for every integrable symbol `m` with `|m| ≤ C₀`
whose kernel `K = 𝓕⁻m` is differentiable with `|K(x)| ≤ A/|x|^n`, `|∇K(x)| ≤ A/|x|^{n+1}` (`x ≠ 0`),
`‖𝓕⁻(m · 𝓕f)‖_p ≤ C ‖f‖_p` for all Schwartz `f`. -/
theorem exists_eLpNorm_fourierInv_mul_fourier_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    (A C₀ : ℝ) :
    ∃ C : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        eLpNorm (𝓕⁻ (fun w => m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
          ENNReal.ofReal C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume :=
  _root_.Library.CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le n hp1 hp2 A C₀

end CZKernel

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  CZKernel.dualTest.eq_1
