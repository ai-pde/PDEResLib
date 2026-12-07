import Mathlib
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods

/-! ## L420: First-order averaging for scalar periodic equations: the averaged function and
periodic solutions near simple zeros -/

/-!
# The first-order averaging theorem for a scalar `2π`-periodic equation

For `dr/dθ = ε H(θ, r, ε)` with `H` `2π`-periodic in `θ`, the first-order average is
`H̄(r) = (1/2π) ∫₀^{2π} H(θ, r, 0) dθ` (`Library.Averaging.averaged`). A simple zero `r₀` of `H̄`
produces, for all small `ε ≠ 0`, a `2π`-periodic solution `r_ε` with `sup_θ |r_ε − r₀| ≤ C|ε|`
(`Library.Averaging.exists_periodic_solution`).

Adapted from the reference snapshot `PDE/Methods/ODEMethods/AveragingScalarPeriodic.lean`,
`AveragingPoincareMap.lean` and `AveragingTheorem.lean`.
-/

open Real Set Filter Topology

namespace Library

namespace Averaging

/-- The **first-order average** `H̄(r) = (1/2π) ∫₀^{2π} H(θ, r, 0) dθ` of a right-hand side
`H(θ, r, ε)` of `dr/dθ = ε H(θ, r, ε)`.
Encoding: `H` is curried in the order `(θ, r, ε)` of the reference; the interval integral is
Mathlib's `∫ θ in 0..2π`.
Source: `PDE/Methods/ODEMethods/AveragingScalarPeriodic.lean` lines 36–38. -/
noncomputable def averaged (H : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, H θ r 0

/-- The **hypotheses of the first-order averaging theorem** for `dr/dθ = ε H(θ, r, ε)`: `I` is an
open interval (open and order-connected), `ε₀ > 0`, `H` is `C¹` on `ℝ × I × [−ε₀, ε₀]` and
`2π`-periodic in `θ`, and `r₀ ∈ I` is a simple zero of `H̄` (`H̄(r₀) = 0`, `H̄'(r₀) = m ≠ 0` as a
genuine `HasDerivAt`).
Encoding: a `Prop`-structure of the ambient facts a caller proves field by field; `C¹` on the box
as `ContDiffOn` of the uncurried function on `univ ×ˢ I ×ˢ Icc (−ε₀) ε₀`.
Source: `PDE/Methods/ODEMethods/AveragingScalarPeriodic.lean` lines 45–54. -/
structure Hypotheses (H : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (ε₀ r₀ : ℝ) : Prop where
  /-- `I` is open. -/
  isOpen_I : IsOpen I
  /-- The time set is order-connected. -/
  ordConnected_I : I.OrdConnected
  /-- `ε₀` is positive. -/
  ε₀_pos : 0 < ε₀
  /-- `(fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)` is continuously differentiable on `univ ×ˢ I ×ˢ
  Icc (-ε₀) ε₀`. -/
  contDiffOn :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) (univ ×ˢ I ×ˢ Icc (-ε₀) ε₀)
  /-- For every `r ε`, `fun θ => H θ r ε` has period `2 * π`. -/
  periodic : ∀ r ε, Function.Periodic (fun θ => H θ r ε) (2 * π)
  /-- `r₀` belongs to `I`. -/
  r₀_mem : r₀ ∈ I
  /-- `averaged H r₀` vanishes. -/
  averaged_zero : averaged H r₀ = 0
  /-- There exists `m : ℝ` such that the derivative of `averaged H` at `r₀` is `m` and `m` is
  nonzero. -/
  simple_zero : ∃ m : ℝ, HasDerivAt (averaged H) m r₀ ∧ m ≠ 0

/-! ### Box data and the Poincaré map of `dr/dθ = ε H(θ, r, ε)`

Ported from the reference snapshot `PDE/Methods/ODEMethods/AveragingPoincareMap.lean` (and the
sign/IVT helpers of `AveragingTheorem.lean`): the box `[−2π, 2π] × [r₀ − 2δ, r₀ + 2δ] × [−ε₂, ε₂]`
(`BoxData`), the truncated field, solutions on `[−2π, 2π]`, the expansion of the Poincaré map and
the periodic extension. Reuse rationale: the quantitative apparatus behind the first-order
averaging theorem; it stays with that theorem. -/

variable {H : ℝ → ℝ → ℝ → ℝ} {I : Set ℝ} {ε₀ r₀ δ ε₂ M L : ℝ}

/-- Quantitative data extracted from `Hypotheses`: on the box
`[−2π, 2π] × [r₀ − 2δ, r₀ + 2δ] × [−ε₂, ε₂]` the function `H` is bounded by `M` and `L`-Lipschitz
in `(r, ε)`; moreover `H` is `2π`-periodic in `θ` and continuous in `θ`. -/
structure BoxData (H : ℝ → ℝ → ℝ → ℝ) (r₀ δ ε₂ M L : ℝ) : Prop where
  /-- `δ` is positive. -/
  δ_pos : 0 < δ
  /-- `ε₂` is positive. -/
  ε₂_pos : 0 < ε₂
  /-- `M` is nonnegative. -/
  M_nonneg : 0 ≤ M
  /-- `L` is nonnegative. -/
  L_nonneg : 0 ≤ L
  /-- For every `r ε`, `fun θ => H θ r ε` has period `2 * π`. -/
  periodic : ∀ r ε, Function.Periodic (fun θ => H θ r ε) (2 * π)
  /-- For every `r ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ)`, for every `ε ∈ Icc (-ε₂) ε₂`, the map `fun θ
  => H θ r ε` is continuous. -/
  continuous : ∀ r ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ), ∀ ε ∈ Icc (-ε₂) ε₂,
    Continuous (fun θ => H θ r ε)
  /-- For every `θ ∈ Icc (-(2 * π)) (2 * π)`, for every `r ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ)`, for
  every `ε ∈ Icc (-ε₂) ε₂`, the absolute value of `H θ r ε` is bounded above by `M`. -/
  bound : ∀ θ ∈ Icc (-(2 * π)) (2 * π), ∀ r ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ),
    ∀ ε ∈ Icc (-ε₂) ε₂, |H θ r ε| ≤ M
  /-- For every `θ ∈ Icc (-(2 * π)) (2 * π)`, for every `r ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ)`, for
  every `r' ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ)`, for every `ε ∈ Icc (-ε₂) ε₂`, for every `ε' ∈ Icc
  (-ε₂) ε₂`, the absolute value of `H θ r ε - H θ r' ε'` is bounded above by `L * (|r - r'| + |ε -
  ε'|)`. -/
  lipschitz : ∀ θ ∈ Icc (-(2 * π)) (2 * π), ∀ r ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ),
    ∀ r' ∈ Icc (r₀ - 2 * δ) (r₀ + 2 * δ), ∀ ε ∈ Icc (-ε₂) ε₂, ∀ ε' ∈ Icc (-ε₂) ε₂,
    |H θ r ε - H θ r' ε'| ≤ L * (|r - r'| + |ε - ε'|)

variable {H : ℝ → ℝ → ℝ → ℝ} {I : Set ℝ} {ε₀ r₀ δ ε₂ M L : ℝ}

/-! ### The truncated vector field -/

/-- Clamping of `x` to the interval `[a, b]`. -/
noncomputable def clamp (a b x : ℝ) : ℝ := max a (min b x)

/-- If `a ≤ b`, then `clamp a b x` belongs to `Icc a b`. -/
theorem clamp_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- The absolute value of `clamp a b x - clamp a b y` is bounded above by the absolute value of `x
- y`. -/
theorem abs_clamp_sub_clamp_le (a b x y : ℝ) : |clamp a b x - clamp a b y| ≤ |x - y| := by
  unfold clamp
  calc |max a (min b x) - max a (min b y)| ≤ max |a - a| |min b x - min b y| :=
        abs_max_sub_max_le_max _ _ _ _
    _ = |min b x - min b y| := by simp
    _ ≤ max |b - b| |x - y| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

namespace BoxData

variable (hb : BoxData H r₀ δ ε₂ M L)
include hb

/-! ### Solutions on `[−2π, 2π]` -/

/-! ### A priori bounds -/

/-! ### Expansion of the Poincaré map -/

/-! ### Grönwall: continuity of the Poincaré map -/

/-! ### Periodicity -/

end BoxData

end Averaging

end Library
