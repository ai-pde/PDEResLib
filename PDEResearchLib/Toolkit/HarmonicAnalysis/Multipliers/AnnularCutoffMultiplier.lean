import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.CalderonZygmundQuartic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B285.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundHomogeneous
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.RieszPotentialInversion.Library.RieszPotentialInversion

/-!
# Smooth annular cutoffs, the quartic symbol `ω^I/Σωᵢ⁴`, and `L²` bounds for multipliers

Tools for truncated Fourier multipliers `(T_ε f)^ = Ψ_ε m f̂` (Calderón–Zygmund theory of
constant-coefficient operators, e.g. MIT 18.156 S16 Pset 5 Problem 2).

## The cutoff family

A **cutoff profile** `η : ℝ → ℝ` is a smooth function with `η = 1` on `[1, ∞)` and `η = 0` on
`(−∞, 1/2]` (`AnnularCutoff.IsProfile`). The associated **smooth radial cutoff** at scale `ε` is

  `cutoff η ε w = η(‖w‖/ε) · η(1/(ε‖w‖))`,

which equals `1` for `ε < ‖w‖ < ε⁻¹`, vanishes unless `ε/2 < ‖w‖ < 2ε⁻¹`, is `C^∞`
(`contDiff_cutoff`), compactly supported (`hasCompactSupport_cutoff`) and bounded uniformly in `ε`
(`exists_bound`). Multiplying a function which is smooth away from the origin by the cutoff gives a
smooth compactly supported function (`contDiff_cutoff_mul`, `hasCompactSupport_cutoff_mul`), hence
a Schwartz function and a symbol of temperate growth.

## The quartic symbol

`QuarticSymbol.symbol I w = (∏ᵢ wᵢ^{I i}) / Σᵢ wᵢ⁴` on `EuclideanSpace ℝ (Fin n)`; for `|I| = 4`
it is bounded by `1` (weighted AM–GM, `abs_symbol_le_one`) and smooth away from `0`
(`contDiffAt_symbol`).

## `L²` bound for bounded multipliers (Plancherel)

`FourierMultiplierL2ND.eLpNorm_fourierInv_mul_fourier_le`: if `m` has temperate growth and
`‖m‖ ≤ C`, then `‖𝓕⁻(m · 𝓕 f)‖_{L²} ≤ C ‖f‖_{L²}` for every Schwartz `f`, in `eLpNorm` form, on
any finite-dimensional real inner product space. Also `eLpNorm_fourier_two_eq`
(`‖𝓕 f‖_{L²} = ‖f‖_{L²}`) and the identification of `𝓕⁻(m · 𝓕 f)` with Mathlib's
`fourierMultiplierCLM` (`coe_fourierMultiplierCLM`).
-/

open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform SchwartzMap ENNReal

noncomputable section

namespace AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V]

/-- A smooth profile `η` with `η = 1` on `[1, ∞)` and `η = 0` on `(−∞, 1/2]`. -/
structure IsProfile (η : ℝ → ℝ) : Prop where
  /-- `η` is smooth. -/
  smooth : toolkit_field% (@_root_.Library.AnnularCutoff.IsProfile.mk η)
  /-- For every `t : ℝ`, if `1` is bounded above by `t`, then `η t` equals one. -/
  eq_one : toolkit_field% (@_root_.Library.AnnularCutoff.IsProfile.mk η smooth)
  /-- For every `t : ℝ`, if `t` is bounded above by `1 / 2`, then `η t` vanishes. -/
  eq_zero : toolkit_field% (@_root_.Library.AnnularCutoff.IsProfile.mk η smooth eq_one)

/-- Fieldwise conversion to the migrated predicate. -/
theorem IsProfile.iffMigrated (η : ℝ → ℝ) :
    @IsProfile η ↔ @_root_.Library.AnnularCutoff.IsProfile η :=
  ⟨fun h => ⟨h.smooth, h.eq_one, h.eq_zero⟩,
   fun h => ⟨h.smooth, h.eq_one, h.eq_zero⟩⟩

/-- The smooth radial cutoff `Ψ_ε(w) = η(‖w‖/ε) η(1/(ε‖w‖))`: equal to `1` on
`ε < ‖w‖ < ε⁻¹` and supported in `ε/2 < ‖w‖ < 2ε⁻¹`. -/
def cutoff (η : ℝ → ℝ) (ε : ℝ) (w : V) : ℝ :=
  toolkit_unfold% (_root_.Library.AnnularCutoff.cutoff η ε w)

variable {η : ℝ → ℝ}

/-- Assume `IsProfile η`, `0 < ε`, `ε < ‖w‖`, and `‖w‖ < ε⁻¹`. Then `cutoff η ε w` equals one. -/
theorem cutoff_eq_one (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V} (h1 : ε < ‖w‖)
    (h2 : ‖w‖ < ε⁻¹) : cutoff η ε w = 1 := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.cutoff_eq_one hη hε h1 h2

/-- Assume `IsProfile η`, `0 < ε`, and `‖w‖ ≤ ε / 2`. Then `cutoff η ε w` vanishes. -/
theorem cutoff_eq_zero_of_le (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : ‖w‖ ≤ ε / 2) : cutoff η ε w = 0 := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.cutoff_eq_zero_of_le hη hε h

/-- Assume `IsProfile η`, `0 < ε`, and `2 * ε⁻¹ ≤ ‖w‖`. Then `cutoff η ε w` vanishes. -/
theorem cutoff_eq_zero_of_ge (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : 2 * ε⁻¹ ≤ ‖w‖) : cutoff η ε w = 0 := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.cutoff_eq_zero_of_ge hη hε h

/-- A profile is bounded. -/
theorem exists_bound (hη : IsProfile η) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, |η t| ≤ B := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.exists_bound hη

/-- Uniform bound for the cutoff family: `|Ψ_ε(w)| ≤ B²` for all `ε` and `w`. -/
theorem abs_cutoff_le (hη : IsProfile η) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (ε : ℝ) (w : V), |cutoff η ε w| ≤ B := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.abs_cutoff_le hη

variable [InnerProductSpace ℝ V]

/-- Smoothness of `w ↦ Ψ_ε(w) g(w)` for `g` smooth away from the origin. -/
theorem contDiff_cutoff_mul (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {g : V → ℝ}
    (hg : ∀ w : V, w ≠ 0 → ContDiffAt ℝ ∞ g w) :
    ContDiff ℝ ∞ (fun w => cutoff η ε w * g w) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.contDiff_cutoff_mul hη hε hg

/-- If `IsProfile η` and `0 < ε`, then `(cutoff η ε : V → ℝ)` is smooth. -/
theorem contDiff_cutoff (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (cutoff η ε : V → ℝ) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.contDiff_cutoff hη hε

/-- If `IsProfile η` and `0 < ε`, then the map `fun w => cutoff η ε w * g w` has compact support.
-/
theorem hasCompactSupport_cutoff_mul [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) (g : V → ℝ) : HasCompactSupport (fun w => cutoff η ε w * g w) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.hasCompactSupport_cutoff_mul hη hε g

/-- Ported support declaration (see the module docstring). -/
theorem hasCompactSupport_cutoff [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (cutoff η ε : V → ℝ) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.hasCompactSupport_cutoff hη hε

end AnnularCutoff

/-! ### The quartic symbol `ω^I / Σᵢ ωᵢ⁴` -/

namespace QuarticSymbol

variable {n : ℕ}

/-- `m_I(w) = w^I / Σᵢ wᵢ⁴` on `ℝⁿ`. -/
def symbol (I : Fin n → ℕ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.QuarticSymbol.symbol I w)

end QuarticSymbol

/-! ### `L²` bounds for Fourier multipliers on Schwartz functions (Plancherel), `n` dimensions -/

namespace FourierMultiplierL2ND

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierMultiplierL2ND

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  AnnularCutoff.cutoff.eq_1
