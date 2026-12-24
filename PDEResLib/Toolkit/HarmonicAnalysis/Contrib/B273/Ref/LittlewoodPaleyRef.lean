import PDEResLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef

namespace GraduateBatchB273
open _root_.Library

/-! Reference dependency of batch B273: dyadic cutoffs, Bernstein inequalities, Littlewood–Paley projections and square functions.

Ported from the reference snapshot `PDE/Background/HarmonicAnalysis` (and its dependencies) with
namespaces moved under `Library`; names clashing with the batch contract carry a `Ref` namespace
suffix or a `_ref` suffix.
Reuse rationale: reference infrastructure behind the batch contract theorems; kept in Contrib. -/

noncomputable section

/-! ### From `PDE/Background/HarmonicAnalysis/DyadicCutoffSymbols.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Metric Filter Topology
open scoped FourierTransform ENNReal ContDiff
namespace DyadicCutoffRef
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
namespace IsCutoff
variable {φ : V → ℝ} {r : ℝ} (hφ : IsCutoff φ r)
include hφ
end IsCutoff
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
end DyadicCutoffRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/BernsteinInequalities.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Filter Topology DyadicCutoffRef FourierSchwartz
open scoped FourierTransform ENNReal ContDiff
namespace LittlewoodPaleyBernsteinRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {φ : V → ℝ} {r : ℝ}
end LittlewoodPaleyBernsteinRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/BesovNegativeIndexNorm.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform Convolution ENNReal
namespace FourierSchwartz
open _root_.Library.FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The dilation `θ(A·)` of a Schwartz function, `A ≠ 0`. -/
def dilate (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (scaleEquiv A hA) θ
/-- If `A ≠ 0`, then `dilate A hA θ x` equals `θ (A • x)`. -/
@[simp] theorem dilate_apply (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) (x : V) :
    dilate A hA θ x = θ (A • x) := by
  simp [dilate]
end FourierSchwartz
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/BernsteinShellLp.lean` -/
namespace Library
open _root_.Library
open Real MeasureTheory SchwartzMap FourierSchwartz Metric
open scoped FourierTransform ENNReal Convolution LineDeriv
namespace BernsteinShellRef
variable {n : ℕ}
/-- The real Euclidean space of dimension `n`. -/
local notation "E" => EuclideanSpace ℝ (Fin n)
/-- The dyadic shell `S_k = {ξ : 2^k ≤ |ξ| ≤ 2^{k+1}}`. -/
def shell (k : ℤ) : Set E := {ξ | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1)}
/-- The outer bump: `1` on `|ξ| ≤ 2`, `0` on `|ξ| ≥ 3`. -/
def bumpOut : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
/-- The inner bump: `1` on `|ξ| ≤ 1/2`, `0` on `|ξ| ≥ 3/4`. -/
def bumpIn : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
/-- The radial cutoff `χ = bumpOut − bumpIn`: smooth, compactly supported, `χ = 1` on
`3/4 ≤ |ξ| ≤ 2`, `χ = 0` on `|ξ| ≤ 1/2`. -/
def chi (ξ : E) : ℝ := (bumpOut (n := n)) ξ - (bumpIn (n := n)) ξ
/-- `chi (n := n)` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
theorem contDiff_chi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chi (n := n)) :=
  (bumpOut.contDiff).sub (bumpIn.contDiff)
/-- `chi (n := n)` has compact support. -/
theorem hasCompactSupport_chi : HasCompactSupport (chi (n := n)) :=
  (bumpOut.hasCompactSupport).sub (bumpIn.hasCompactSupport)
/-- `(bumpOut (n := n)).rIn` equals `2`. -/
theorem bumpOut_rIn : (bumpOut (n := n)).rIn = 2 := rfl
/-- `(bumpIn (n := n)).rIn` equals `1 / 2`. -/
theorem bumpIn_rIn : (bumpIn (n := n)).rIn = 1 / 2 := rfl
/-- `(bumpIn (n := n)).rOut` equals `3 / 4`. -/
theorem bumpIn_rOut : (bumpIn (n := n)).rOut = 3 / 4 := rfl
/-- If `3 / 4 ≤ ‖ξ‖` and `‖ξ‖ ≤ 2`, then `chi ξ` equals one. -/
theorem chi_eq_one {ξ : E} (h1 : 3 / 4 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 2) : chi ξ = 1 := by
  unfold chi
  rw [bumpOut.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, bumpOut_rIn]; exact h2),
    bumpIn.zero_of_le_dist (by rw [dist_zero_right, bumpIn_rOut]; exact h1), sub_zero]
/-- If `‖ξ‖ ≤ 1 / 2`, then `chi ξ` vanishes. -/
theorem chi_eq_zero {ξ : E} (h : ‖ξ‖ ≤ 1 / 2) : chi ξ = 0 := by
  unfold chi
  rw [bumpOut.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, bumpOut_rIn]; linarith),
    bumpIn.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, bumpIn_rIn]; exact h),
    sub_self]
/-- The base symbol `m₀(η) = χ(2πη)`, as a complex-valued function. -/
def mZero (η : E) : ℂ := (chi ((2 * π) • η) : ℂ)
/-- `mZero (n := n)` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
theorem contDiff_mZero : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mZero (n := n)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun η : E => (2 * π) • η :=
    contDiff_const_smul (2 * π)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_chi.comp h1)
/-- `mZero (n := n)` has compact support. -/
theorem hasCompactSupport_mZero : HasCompactSupport (mZero (n := n)) :=
  (hasCompactSupport_chi.comp_smul (by positivity : (2 * π : ℝ) ≠ 0)).comp_left
    Complex.ofReal_zero
/-- `m₀(η) = 0` for `|η| ≤ 1/(4π)`. -/
theorem mZero_eq_zero {η : E} (hη : ‖η‖ ≤ 1 / (4 * π)) : mZero η = 0 := by
  unfold mZero
  rw [chi_eq_zero, Complex.ofReal_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hπ : 0 < π := pi_pos
  calc 2 * π * ‖η‖ ≤ 2 * π * (1 / (4 * π)) := by gcongr
    _ = 1 / 2 := by field_simp; ring
/-- The coordinate function `η ↦ η_j` as a complex-valued smooth function. -/
theorem contDiff_coord (j : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun η : E => ((η j : ℝ) : ℂ) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun η : E => η j := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
    exact this
  exact Complex.ofRealCLM.contDiff.comp h
/-- The symbol `σ_j(η) = 2πi η_j m₀(η)`. -/
def sigmaFun (j : Fin n) (η : E) : ℂ := (2 * π * Complex.I * (η j : ℂ)) * mZero η
/-- `sigmaFun j` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
theorem contDiff_sigmaFun (j : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sigmaFun j) :=
  (contDiff_const.mul (contDiff_coord j)).mul contDiff_mZero
/-- `sigmaFun j` has compact support. -/
theorem hasCompactSupport_sigmaFun (j : Fin n) : HasCompactSupport (sigmaFun j) :=
  hasCompactSupport_mZero.mul_left
/-- `σ_j` as a Schwartz function. -/
def sigma (j : Fin n) : 𝓢(E, ℂ) :=
  (hasCompactSupport_sigmaFun j).toSchwartzMap (contDiff_sigmaFun j)
/-- `sigma j η` equals `(2 * π * Complex.I * (η j : ℂ)) * mZero η`. -/
@[simp] theorem sigma_apply (j : Fin n) (η : E) :
    sigma j η = (2 * π * Complex.I * (η j : ℂ)) * mZero η := rfl
/-- The base kernel `L_{j,0} = 𝓕⁻ σ_j`. -/
def kernelU (j : Fin n) : 𝓢(E, ℂ) := 𝓕⁻ (sigma j)
/-- The rescaled kernel `L_{j,k}(x) = 2^k 2^{kn} L_{j,0}(2^k x)`, as a Schwartz function. -/
def kernelUk (j : Fin n) (k : ℤ) : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ Module.finrank ℝ E : ℝ) : ℂ) •
    dilate ((2 : ℝ) ^ k) (zpow_pos two_pos k).ne' (kernelU j)
/-- The symbol `τ_j(η) = m₀(η) η_j (2πi |η|²)⁻¹`. -/
def tauFun (j : Fin n) (η : E) : ℂ :=
  mZero η * (η j : ℂ) * (2 * π * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ))⁻¹
/-- If `‖η‖ ≤ 1 / (4 * π)`, then `tauFun j η` vanishes. -/
theorem tauFun_eq_zero (j : Fin n) {η : E} (hη : ‖η‖ ≤ 1 / (4 * π)) : tauFun j η = 0 := by
  rw [tauFun, mZero_eq_zero hη, zero_mul, zero_mul]
/-- `tauFun j` is of differentiability order `((⊤ : ℕ∞) : WithTop ℕ∞)`. -/
theorem contDiff_tauFun (j : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tauFun j) := by
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : ‖η‖ < 1 / (4 * π)
  · have hmem : ball (0 : E) (1 / (4 * π)) ∈ nhds η :=
      isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hη)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with ζ hζ
    rw [mem_ball_zero_iff] at hζ
    exact tauFun_eq_zero j hζ.le
  · rw [not_lt] at hη
    have hη0 : ‖η‖ ≠ 0 := by
      intro h
      rw [h] at hη
      have : (0 : ℝ) < 1 / (4 * π) := by positivity
      linarith
    have hden : 2 * π * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero) ?_
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hη0)
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ : E => mZero ζ * (ζ j : ℂ)) η :=
      contDiff_mZero.contDiffAt.mul (contDiff_coord j).contDiffAt
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun ζ : E => 2 * π * Complex.I * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) η :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt
    exact h1.mul (h2.inv hden)
/-- `tauFun j` has compact support. -/
theorem hasCompactSupport_tauFun (j : Fin n) : HasCompactSupport (tauFun j) :=
  hasCompactSupport_mZero.mul_right.mul_right
/-- `τ_j` as a Schwartz function. -/
def tau (j : Fin n) : 𝓢(E, ℂ) :=
  (hasCompactSupport_tauFun j).toSchwartzMap (contDiff_tauFun j)
/-- `tau j η` equals `mZero η * (η j : ℂ) * (2 * π * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ))⁻¹`. -/
@[simp] theorem tau_apply (j : Fin n) (η : E) :
    tau j η = mZero η * (η j : ℂ) * (2 * π * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ))⁻¹ := rfl
end BernsteinShellRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierProjections.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform Set
open scoped ENNReal ComplexInnerProductSpace
namespace HarmonicAnalysisRef
/-- `L²(ℝ, ℂ)` with respect to Lebesgue measure. -/
noncomputable abbrev L2R := Lp (α := ℝ) ℂ 2 (volume : Measure ℝ)
/-- Multiplication by the indicator of a measurable set `A`, as an element of `L²`. -/
noncomputable def indicatorL2 {A : Set ℝ} (hA : MeasurableSet A) (g : L2R) : L2R :=
  ((Lp.memLp g).indicator hA.nullMeasurableSet).toLp
/-- The frequency projection `P_A f = 𝓕⁻(𝟙_A 𝓕 f)`. -/
noncomputable def freqProj {A : Set ℝ} (hA : MeasurableSet A) (f : L2R) : L2R :=
  𝓕⁻ (indicatorL2 hA (𝓕 f))
end HarmonicAnalysisRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleySquareFunction.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- `(2 : ℝ) ^ k` is nonzero. -/
theorem two_zpow_ne_zero (k : ℤ) : ((2 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k two_ne_zero
/-- `ψ_k(x) = 2^{kd} ψ(2^k x)`, `d = dim V`, as a Schwartz function. -/
def dilatedKernel (ψ : 𝓢(V, ℂ)) (k : ℤ) : 𝓢(V, ℂ) :=
  (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) •
    FourierSchwartz.dilate ((2 : ℝ) ^ k) (two_zpow_ne_zero k) ψ
/-- `dilatedKernel ψ k x` equals `(((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k
• x)`. -/
@[simp] theorem dilatedKernel_apply (ψ : 𝓢(V, ℂ)) (k : ℤ) (x : V) :
    dilatedKernel ψ k x = (((2 : ℝ) ^ (k * Module.finrank ℝ V) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ k • x) := by
  simp [dilatedKernel]
/-- The Littlewood–Paley piece `P_k f(x) = ∫ ψ_k(x − y) f(y) dy`. -/
def proj (ψ : 𝓢(V, ℂ)) (k : ℤ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ y, dilatedKernel ψ k (x - y) * f y
/-- The **Littlewood–Paley square function** `Sf(x) = (Σ_k |P_k f(x)|²)^{1/2} ∈ [0, ∞]`. -/
def squareFunction_ref (ψ : 𝓢(V, ℂ)) (f : V → ℂ) (x : V) : ℝ≥0∞ :=
  (∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
/-- `ψ` generates a **smooth Littlewood–Paley decomposition** `f = Σ_k ψ_k ⋆ f`: `ψ ≠ 0` is a
Schwartz function with annular Fourier support `{r₁ ≤ |ξ| ≤ r₂}`, `0 < r₁ < r₂`, and the dilated
symbols form a partition of unity `Σ_k ψ̂(2^{-k} ξ) = 1` on `ξ ≠ 0`. -/
structure IsSmoothDecomposition_ref (ψ : 𝓢(V, ℂ)) : Prop where
  /-- `ψ` is nonzero. -/
  ne_zero : ψ ≠ 0
  /-- The Fourier transform of `ψ` vanishes outside a closed annulus with strictly positive inner
  radius. -/
  annular : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ ξ : V, 𝓕 ψ ξ ≠ 0 → r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂
  /-- For every `ξ : V`, if `ξ` is nonzero, then `(fun k : ℤ => 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ))` has sum
  `1`. -/
  partition : ∀ ξ : V, ξ ≠ 0 → HasSum (fun k : ℤ => 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)) 1
namespace IsSmoothDecomposition_ref
variable {ψ : 𝓢(V, ℂ)} (h : IsSmoothDecomposition_ref ψ)
include h
end IsSmoothDecomposition_ref
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyKernelEstimates.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Metric
open scoped ENNReal
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyLinftyCounterexample.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap FourierTransform Filter Topology Metric
open scoped ENNReal Convolution Pointwise
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- `a(m) = ∫_{2^m Q} ψ(−z) dz`. -/
def chunkIntegral (ψ : 𝓢(V, ℂ)) (Q : Set V) (m : ℤ) : ℂ :=
  ∫ z in (2 : ℝ) ^ m • Q, ψ (-z)
/-- The dyadic copies `Q_j = 2^{−Lj} Q`, `j ∈ ℕ`. -/
def dyadicCopy (Q : Set V) (L : ℕ) (j : ℕ) : Set V := (2 : ℝ) ^ (-((L : ℤ) * j)) • Q
/-- The counterexample `f = 𝟙_{⋃_j Q_j}`. -/
def counterexample (Q : Set V) (L : ℕ) : V → ℂ :=
  (⋃ j, dyadicCopy Q L j).indicator fun _ => (1 : ℂ)
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyL1Counterexample.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap FourierTransform Filter Topology Metric
open scoped ENNReal Convolution Pointwise
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyProjectionL2.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Metric
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff
namespace LittlewoodPaleyRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- A **Littlewood–Paley bump**: a smooth radial function `ψ` with `0 ≤ ψ ≤ 1`, `ψ = 1` on the
annulus `3/4 ≤ |ξ| ≤ 5/4` and `ψ = 0` for `|ξ| ≤ 1/2` or `|ξ| ≥ 2` (hence compactly supported). -/
structure Bump (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The bump function. -/
  ψ : V → ℝ
  /-- `ψ` is smooth. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- For every `ξ η : V`, if the norm of `ξ` equals the norm of `η`, then `ψ ξ` equals `ψ η`. -/
  radial : ∀ ξ η : V, ‖ξ‖ = ‖η‖ → ψ ξ = ψ η
  /-- For every `ξ`, `ψ ξ` is nonnegative. -/
  nonneg : ∀ ξ, 0 ≤ ψ ξ
  /-- For every `ξ`, `ψ ξ` is bounded above by `1`. -/
  le_one : ∀ ξ, ψ ξ ≤ 1
  /-- The cutoff equals one on the closed annulus with radii $3/4$ and $5/4$. -/
  eq_one : ∀ ξ : V, 3 / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 5 / 4 → ψ ξ = 1
  /-- For every `ξ : V`, if the norm of `ξ` is bounded above by `1 / 2` or `2` is bounded above by
  the norm of `ξ`, then `ψ ξ` vanishes. -/
  eq_zero : ∀ ξ : V, ‖ξ‖ ≤ 1 / 2 ∨ 2 ≤ ‖ξ‖ → ψ ξ = 0
namespace Bump
variable (b : Bump V)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The absolute value of `b.ψ ξ` is bounded above by `1`. -/
theorem abs_le_one (ξ : V) : |b.ψ ξ| ≤ 1 :=
  abs_le.mpr ⟨by linarith [b.nonneg ξ], b.le_one ξ⟩
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `2 ≤ ‖ξ‖`, then `b.ψ ξ` vanishes. -/
theorem eq_zero_of_two_le {ξ : V} (h : 2 ≤ ‖ξ‖) : b.ψ ξ = 0 := b.eq_zero ξ (Or.inr h)
omit [MeasurableSpace V] [BorelSpace V] in
/-- `b.ψ` has compact support. -/
theorem hasCompactSupport : HasCompactSupport b.ψ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 2) ?_
  intro ξ hξ
  by_contra h
  rw [mem_closedBall, dist_zero_right, not_le] at h
  exact hξ (b.eq_zero_of_two_le h.le)
omit [MeasurableSpace V] [BorelSpace V] in
/-- `(fun ξ : V => (b.ψ ξ : ℂ))` has compact support. -/
theorem hasCompactSupport_complex : HasCompactSupport (fun ξ : V => (b.ψ ξ : ℂ)) :=
  b.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(fun ξ : V => (b.ψ ξ : ℂ))` is smooth. -/
theorem contDiff_complex : ContDiff ℝ ∞ (fun ξ : V => (b.ψ ξ : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp b.smooth
omit [MeasurableSpace V] [BorelSpace V] in
/-- `ψ` as a complex-valued Schwartz function. -/
def toSchwartz : 𝓢(V, ℂ) := b.hasCompactSupport_complex.toSchwartzMap b.contDiff_complex
omit [MeasurableSpace V] [BorelSpace V] in
/-- `b.toSchwartz ξ` equals `(b.ψ ξ : ℂ)`. -/
@[simp] theorem toSchwartz_apply (ξ : V) : b.toSchwartz ξ = (b.ψ ξ : ℂ) := rfl
omit [FiniteDimensional ℝ V] in
/-- The bounded symbol `ξ ↦ ψ(ξ/N)`. -/
def symbol (N : ℝ) : FourierMultiplierL2.BoundedSymbol V :=
  FourierMultiplierL2.BoundedSymbol.ofReal (fun ξ => b.ψ (N⁻¹ • ξ))
    (b.smooth.continuous.measurable.comp (measurable_const_smul _)) 1
    (fun _ => b.abs_le_one _)
omit [FiniteDimensional ℝ V] in
/-- `(b.symbol N).m ξ` equals `(b.ψ (N⁻¹ • ξ) : ℂ)`. -/
@[simp] theorem symbol_m (N : ℝ) (ξ : V) : (b.symbol N).m ξ = (b.ψ (N⁻¹ • ξ) : ℂ) := rfl
/-- The kernel `K = 𝓕⁻ ψ`, a Schwartz function. -/
def kernel : 𝓢(V, ℂ) := 𝓕⁻ b.toSchwartz
end Bump
namespace Bump
variable (b : Bump V)
end Bump
end LittlewoodPaleyRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyProjectionLp.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution
namespace LittlewoodPaleyRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
namespace Bump
variable (b : Bump V)
end Bump
end LittlewoodPaleyRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyProjectionReproducing.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Metric
open scoped FourierTransform ENNReal Convolution ContDiff
namespace LittlewoodPaleyRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The smooth bump with `rIn = 2`, `rOut = 3` centred at `0`. -/
def wideCutoffBump (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ContDiffBump (0 : V) :=
  ⟨2, 3, by norm_num, by norm_num⟩
omit [MeasurableSpace V] [BorelSpace V] in
/-- `fun ξ : V => (((wideCutoffBump V) ξ : ℝ) : ℂ)` has compact support. -/
theorem wideCutoffBump_hasCompactSupport_complex :
    HasCompactSupport fun ξ : V => (((wideCutoffBump V) ξ : ℝ) : ℂ) :=
  (wideCutoffBump V).hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
omit [MeasurableSpace V] [BorelSpace V] in
/-- `fun ξ : V => (((wideCutoffBump V) ξ : ℝ) : ℂ)` is smooth. -/
theorem wideCutoffBump_contDiff_complex :
    ContDiff ℝ ∞ fun ξ : V => (((wideCutoffBump V) ξ : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (wideCutoffBump V).contDiff
omit [MeasurableSpace V] [BorelSpace V] in
/-- The wide cutoff `ψ̃ ∈ C_c^∞(V)` (`ψ̃ = 1` on `|ξ| ≤ 2`, `supp ψ̃ ⊆ {|ξ| ≤ 3}`) as a complex
Schwartz function. -/
def wideCutoff (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : 𝓢(V, ℂ) :=
  wideCutoffBump_hasCompactSupport_complex.toSchwartzMap wideCutoffBump_contDiff_complex
omit [MeasurableSpace V] [BorelSpace V] in
/-- `wideCutoff V ξ` equals `(((wideCutoffBump V) ξ : ℝ) : ℂ)`. -/
@[simp] theorem wideCutoff_apply (ξ : V) :
    wideCutoff V ξ = (((wideCutoffBump V) ξ : ℝ) : ℂ) := rfl
namespace Bump
variable (b : Bump V)
end Bump
end LittlewoodPaleyRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleySquareL2.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleySquareSublinear.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap
open scoped ENNReal
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The integrand of `P_k f (x)` is integrable. -/
theorem integrable_proj_integrand (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) (x : V) :
    Integrable (fun y => dilatedKernel ψ k (x - y) * f y) :=
  hf.bdd_mul (c := SchwartzMap.seminorm ℂ 0 0 (dilatedKernel ψ k))
    ((dilatedKernel ψ k).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => SchwartzMap.norm_le_seminorm ℂ _ _)
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/LittlewoodPaleyWeakType.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Metric Set CalderonZygmund
open scoped ENNReal
namespace LittlewoodPaleySquare
open _root_.Library.LittlewoodPaleySquare
variable {n : ℕ}
end LittlewoodPaleySquare
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SharpDyadicSquareFunction.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform Set Filter Topology
open scoped ENNReal
namespace HarmonicAnalysisRef
end HarmonicAnalysisRef
end Library

end

end GraduateBatchB273
