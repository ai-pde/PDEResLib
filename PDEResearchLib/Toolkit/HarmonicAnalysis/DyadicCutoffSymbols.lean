import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.ScaledSchwartzKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dyadic Littlewood–Paley cutoffs: supports, telescoping, annular bumps and `|ξ|^σ θ(ξ)` symbols

A **dyadic cutoff of radius `r > 0`** (`DyadicCutoff.IsCutoff φ r`) is a smooth `φ : V → ℝ` with
`φ = 1` on `‖ξ‖ ≤ r` and `φ = 0` for `‖ξ‖ > 2r` (the lecture-note cutoff has `r = 1`; the
`2π`-rescaled cutoff of Mathlib's Fourier convention has `r = 1/(2π)`). We set

* `dil φ N ξ = φ(ξ / 2^N)` (`φ_N`, `N : ℤ`), `psi φ ξ = φ(ξ) − φ(2ξ)` (`ψ`), so `ψ_N = φ_N − φ_{N−1}`
  (`dil_psi`), with the support facts `φ_N = 1` on `‖ξ‖ ≤ r 2^N`, `φ_N = 0` for `‖ξ‖ > 2r 2^N`,
  `ψ_N = 0` for `‖ξ‖ ≤ r 2^N / 2` and for `‖ξ‖ > 2r 2^N`, `φ_{N+1} φ_N = φ_N`, `φ_{N−1}(1 − φ_N) = 0`;
* the **telescoping identities** `∑_{i<n} ψ_{a+i} = φ_{a+n−1} − φ_{a−1}` (`sum_dil_psi`) and
  `∑_{i<n} ψ_{a−i} = φ_a − φ_{a−n}` (`sum_dil_psi_desc`) — the finite truncations of the homogeneous
  dyadic partition `∑_{j∈ℤ} ψ_j = 1`;
* the auxiliary smooth bumps `wide hr` (`= 1` on `‖ξ‖ ≤ 2r`, `= 0` for `‖ξ‖ ≥ 4r`) and
  `annular hr` (`= 1` on `r/2 ≤ ‖ξ‖ ≤ 2r`, `= 0` for `‖ξ‖ ≤ r/4` and for `‖ξ‖ ≥ 4r`), with
  `wide · φ = φ` and `annular · ψ = ψ`, and their complex Schwartz versions `wideS`, `annularS`;
* **power symbols**: for `θ` smooth, compactly supported and vanishing on `‖ξ‖ ≤ ρ` (`IsAnnularBump θ ρ`;
  e.g. `θ = ψ` or `θ = annular`), `|ξ|^σ θ(ξ)` is smooth with compact support, hence a Schwartz
  function `powSymbol σ hθ : 𝓢(V, ℂ)` (`σ ∈ ℝ` arbitrary, negative allowed), with the scaling law
  `powSymbol σ hθ (N⁻¹ ξ) = N^{−σ} |ξ|^σ θ(N⁻¹ ξ)` (`powSymbol_smul`).

These are the fixed symbols `m_±(η) = ψ(η)|η|^{±s}`, `|η|^{±s}χ(η)` and cutoffs `χ`, `χ₀` of the
lecture-note proof of the Bernstein inequalities (USTC PDE2 Exercise 5.3.1).
-/

open MeasureTheory SchwartzMap Metric Filter Topology
open scoped FourierTransform ENNReal ContDiff

noncomputable section

namespace DyadicCutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A dyadic cutoff of radius `r`: smooth, `= 1` on `‖ξ‖ ≤ r`, `= 0` for `‖ξ‖ > 2r`. -/
structure IsCutoff (φ : V → ℝ) (r : ℝ) : Prop where
  /-- `r` is positive. -/
  r_pos : 0 < r
  /-- `φ` is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- For every `ξ : V`, if the norm of `ξ` is bounded above by `r`, then `φ ξ` equals one. -/
  eq_one : ∀ ξ : V, ‖ξ‖ ≤ r → φ ξ = 1
  /-- For every `ξ : V`, if `2 * r` is strictly less than the norm of `ξ`, then `φ ξ` vanishes. -/
  eq_zero : ∀ ξ : V, 2 * r < ‖ξ‖ → φ ξ = 0

/-- Dyadic dilation `φ_N(ξ) = φ(ξ / 2^N)`. -/
def dil (φ : V → ℝ) (N : ℤ) (ξ : V) : ℝ := φ (((2 : ℝ) ^ N)⁻¹ • ξ)

/-- `(2 : ℝ) ^ N` is positive. -/
theorem two_zpow_pos (N : ℤ) : (0 : ℝ) < (2 : ℝ) ^ N := zpow_pos (by norm_num) N

/-! ### Telescoping -/

/-! ### Support properties of `φ_N`, `ψ_N` -/

namespace IsCutoff

variable {φ : V → ℝ} {r : ℝ} (hφ : IsCutoff φ r)
include hφ

end IsCutoff

/-! ### Annular bumps vanishing near the origin and the symbols `|ξ|^σ θ(ξ)` -/

/-- A smooth compactly supported real function vanishing on the ball `‖ξ‖ ≤ ρ` (`ρ > 0`). -/
structure IsAnnularBump (θ : V → ℝ) (ρ : ℝ) : Prop where
  /-- `ρ` is positive. -/
  ρ_pos : 0 < ρ
  /-- `θ` is smooth. -/
  smooth : ContDiff ℝ ∞ θ
  /-- `θ` has compact support. -/
  compact : HasCompactSupport θ
  /-- For every `ξ : V`, if the norm of `ξ` is bounded above by `ρ`, then `θ ξ` vanishes. -/
  eq_zero : ∀ ξ : V, ‖ξ‖ ≤ ρ → θ ξ = 0

/-- `|ξ|^σ θ(ξ)` is smooth when `θ` vanishes near the origin. -/
theorem IsAnnularBump.contDiff_rpow_mul {θ : V → ℝ} {ρ : ℝ} (hθ : IsAnnularBump θ ρ) (σ : ℝ) :
    ContDiff ℝ ∞ fun ξ : V => ‖ξ‖ ^ σ * θ ξ := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    have : (fun ξ : V => ‖ξ‖ ^ σ * θ ξ) =ᶠ[𝓝 (0 : V)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : V) hθ.ρ_pos] with η hη
      rw [hθ.eq_zero η (by rw [mem_ball_zero_iff] at hη; exact hη.le), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact ((contDiffAt_norm ℝ hξ).rpow_const_of_ne (norm_ne_zero_iff.mpr hξ)).mul
      hθ.smooth.contDiffAt

/-- If `IsAnnularBump θ ρ`, then `fun ξ : V => ‖ξ‖ ^ σ * θ ξ` has compact support. -/
theorem IsAnnularBump.hasCompactSupport_rpow_mul {θ : V → ℝ} {ρ : ℝ} (hθ : IsAnnularBump θ ρ)
    (σ : ℝ) : HasCompactSupport fun ξ : V => ‖ξ‖ ^ σ * θ ξ :=
  hθ.compact.mul_left

/-- The Schwartz symbol `|ξ|^σ θ(ξ)` (complex-valued). -/
def powSymbol (σ : ℝ) {θ : V → ℝ} {ρ : ℝ} (hθ : IsAnnularBump θ ρ) : 𝓢(V, ℂ) :=
  ((hθ.hasCompactSupport_rpow_mul σ).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hθ.contDiff_rpow_mul σ))

/-- If `IsAnnularBump θ ρ`, then `powSymbol σ hθ ξ` equals `((‖ξ‖ ^ σ * θ ξ : ℝ) : ℂ)`. -/
@[simp] theorem powSymbol_apply (σ : ℝ) {θ : V → ℝ} {ρ : ℝ} (hθ : IsAnnularBump θ ρ) (ξ : V) :
    powSymbol σ hθ ξ = ((‖ξ‖ ^ σ * θ ξ : ℝ) : ℂ) := rfl

/-! ### The wide and annular bumps -/

variable (V) in
/-- Outer bump: `1` on `‖ξ‖ ≤ 2r`, `0` for `‖ξ‖ ≥ 4r`. -/
def bumpOut {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : V) :=
  ⟨2 * r, 4 * r, by linarith, by linarith⟩

variable (V) in
/-- Inner bump: `1` on `‖ξ‖ ≤ r/4`, `0` for `‖ξ‖ ≥ r/2`. -/
def bumpIn {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : V) :=
  ⟨r / 4, r / 2, by linarith, by linarith⟩

/-- The wide cutoff `χ₀ = bumpOut`: `1` on `‖ξ‖ ≤ 2r`. -/
def wide {r : ℝ} (hr : 0 < r) (ξ : V) : ℝ := bumpOut V hr ξ

/-- The annular cutoff `χ = bumpOut − bumpIn`: `1` on `r/2 ≤ ‖ξ‖ ≤ 2r`, `0` on `‖ξ‖ ≤ r/4`. -/
def annular {r : ℝ} (hr : 0 < r) (ξ : V) : ℝ := bumpOut V hr ξ - bumpIn V hr ξ

variable {r : ℝ} (hr : 0 < r)

/-- `(wide hr : V → ℝ)` is smooth. -/
theorem contDiff_wide : ContDiff ℝ ∞ (wide hr : V → ℝ) := (bumpOut V hr).contDiff

/-- `(wide hr : V → ℝ)` has compact support. -/
theorem hasCompactSupport_wide : HasCompactSupport (wide hr : V → ℝ) :=
  (bumpOut V hr).hasCompactSupport

/-- `(annular hr : V → ℝ)` is smooth. -/
theorem contDiff_annular : ContDiff ℝ ∞ (annular hr : V → ℝ) :=
  (bumpOut V hr).contDiff.sub (bumpIn V hr).contDiff

/-- `(annular hr : V → ℝ)` has compact support. -/
theorem hasCompactSupport_annular : HasCompactSupport (annular hr : V → ℝ) :=
  (bumpOut V hr).hasCompactSupport.sub (bumpIn V hr).hasCompactSupport

/-- The wide cutoff as a complex Schwartz function. -/
def wideS : 𝓢(V, ℂ) :=
  ((hasCompactSupport_wide hr).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_wide hr))

/-- `wideS hr ξ` equals `(wide hr ξ : ℂ)`. -/
@[simp] theorem wideS_apply (ξ : V) : wideS hr ξ = (wide hr ξ : ℂ) := rfl

/-- The annular cutoff as a complex Schwartz function. -/
def annularS : 𝓢(V, ℂ) :=
  ((hasCompactSupport_annular hr).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_annular hr))

/-- `annularS hr ξ` equals `(annular hr ξ : ℂ)`. -/
@[simp] theorem annularS_apply (ξ : V) : annularS hr ξ = (annular hr ξ : ℂ) := rfl

variable {φ : V → ℝ}

end DyadicCutoff

end
