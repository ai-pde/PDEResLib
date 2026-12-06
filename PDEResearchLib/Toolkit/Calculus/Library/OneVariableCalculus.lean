import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.HyperplaneReflection

/-! ## L156: One-variable calculus: the second-order chain rule, one-sided extrema -/

/-!
# One-variable differential calculus

Pointwise and monotonicity facts about real functions of one real variable, phrased with
Mathlib's `deriv` and `HasDerivAt`:

* `deriv_deriv_comp` — `(F ∘ u)'' = F''(u) (u')² + F'(u) u''` at a point where `F` and `u` are
  `C²`;
* `nonpos_of_hasDerivAt_of_eventually_le` — a derivative at a right-sided maximum is `≤ 0`;
* `antitoneOn_Icc_of_hasDerivAt_nonpos` — `f' ≤ 0` on `(b, c)` makes `f` antitone on `[b, c]`;
* `strictAntiOn_Icc_of_hasDerivAt_neg` — `f' < 0` on `(b, c)` makes `f` strictly decreasing on
  `[b, c]`;
* `bijective_of_hasDerivAt_ge` — `F' ≥ c > 0` everywhere makes `F` a bijection of `ℝ`;
* `hasDerivAt_ite_le` — gluing two functions with equal values and derivatives at a junction;
* `hasDerivAt_invFunOn_Icc` — the inverse `Function.invFunOn f (Icc a b)` of a continuous strictly
  increasing `f` has derivative `1/f'` inside `(f a, f b)`;
* `slope_nonpos_of_affine_le_atTop`, `slope_nonneg_of_affine_le_atBot` — an affine minorant of a
  function with `f(y)/|y| → 0` at `±∞` has slope of the matching sign;
* `tendsto_const_mul_sqrt_one_add_div_atTop`, `tendsto_add_div_sq_atTop` — `C √(1 + R)/R → 0`,
  `((r + c)/r)² → 1`;
* `tendsto_log_one_div_nhdsGT_zero` — `log(1/λ) → +∞` as `λ → 0⁺`.
-/

open Set Filter Topology

namespace Library

section
open Set

end

end Library

namespace Library

section
open Set Filter Topology

end

section
open Set Filter Topology

end

end Library

namespace Library

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end

end Library

namespace Library

section
open Set Filter Topology

end

end Library

namespace Library

section
open Set

end

end Library

namespace Library

section
open Set Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end

section
open Filter Topology

end

end Library

namespace Library

section
open Set Filter Topology MeasureTheory

end

end Library

namespace Library

/-! ### `C^n` gluing at a point, extension from a half-line, primitives (L156) -/

section
open Set Filter Topology

end

end Library

namespace Library

section

open Set Filter Topology Asymptotics

/-! ### Taylor expansions with Peano remainder; coefficient matching -/

end

end Library


namespace Library

/-! ### The Lorentzian profile `1/(1 + x²)` -/

section

open Set

end

end Library


namespace Library

/-! ### Second derivatives of the exponential and sine modes -/

end Library

namespace Library

open Real

end Library


namespace Library

section
open Set Filter Asymptotics
open scoped Topology

end

end Library

namespace Library

open Set Filter Topology intervalIntegral MeasureTheory

section SincQuotient

open Real

/-!
### The regularised sine quotient `t sinc(βt) = sin(βt)/β`

The quotient `sin(βt)/β`, read as `t` at `β = 0`, is the fundamental solution of
`y'' + β²y = 0` (`y(0) = 0`, `y'(0) = 1`) and the multiplier of the wave equation on the Fourier
side. Encoding: it is written with Mathlib's `Real.sinc x = sin x / x` (`sinc 0 = 1`) as
`t * Real.sinc (β * t)` — one closed, entire expression in `(β, t)`, so no new definition and no
case split on `β` is needed in statements; `mul_sinc_mul_eq_sin_div` is the exit for `β ≠ 0`.
-/

end SincQuotient

end Library

namespace Library

section KinkObstructsDifferentiability

open Set Filter Topology

end KinkObstructsDifferentiability

end Library

namespace Library

end Library

namespace Library

end Library

namespace Library

/-! ## L170: The odd real cube root -/

/-!
Mathlib's `x ^ (1/3 : ℝ)` (`Real.rpow`) is the cube root only for `x ≥ 0`; solution formulas
`u = [w]^{1/3}`, `u = [w]^{-1/3}` of ODEs and transport equations need the odd branch on all of
`ℝ`. `realCbrt x = sign x · |x|^{1/3}` is that branch; it is the two-sided inverse of `y ↦ y³`
(`realCbrt_pow_three`, `realCbrt_pow_three_self`) and is differentiable off `0`
(`hasDerivAt_realCbrt`). The power `w^{-1/3}` is written `(realCbrt w)⁻¹`.

The profile `|x|^{4/3}` (Aronsson's separated profile, L216; the standard `C¹`-not-`C²` example):
`hasDerivAt_abs_rpow_four_thirds` (`(|x|^{4/3})' = (4/3) realCbrt x` everywhere),
`not_contDiffAt_two_const_mul_abs_rpow_four_thirds`; and `contDiffAt_abs_rpow` (`|y|^p` is `Cⁿ`,
every `n`, off `0`).
Reference: `RealCubeRoot.realCbrt` (`PDE/Background/CalculusMeasureTheory/RealCubeRoot.lean`).
-/

/-- **`|y|^p` is smooth away from `0`** (every exponent `p` and every order `n`, analytic
included): for `x ≠ 0`, `y ↦ |y|^p` is `Cⁿ` at `x`. Regularity of power profiles `|x|^p` off the
origin (Mathlib's `contDiffAt_abs` does not cover `n = ω`).
[uses: ] -/
theorem contDiffAt_abs_rpow {p : ℝ} {n : WithTop ℕ∞} {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : ℝ => |y| ^ p) x := by
  have habs : ContDiffAt ℝ n (fun y : ℝ => |y|) x := by
    rcases hx.lt_or_gt with h | h
    · exact contDiffAt_id.neg.congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun y hy => by simp [abs_of_neg hy])
    · exact contDiffAt_id.congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun y hy => by simp [abs_of_pos hy])
  exact habs.rpow_const_of_ne (abs_ne_zero.mpr hx)

end Library

namespace Library

/-! ## L432: The entire function `cos √s` -/

/-!
`cosSqrt s = Σₙ (−1)ⁿ sⁿ/(2n)!` is the entire function with `cosSqrt (r²) = cos r`: the even
function `cos r` as a function of `r²`.
Reference: `PDE/Background/HarmonicAnalysis/CosSqrtTemperateGrowth.lean`.
-/

open Set Filter Topology

end Library

/-! ## L458: The real-power flat glue `s ↦ s^{-β} p(1/s) e^{-1/s}` extended by zero -/

namespace Library

namespace RpowExpNegInvGlue

open scoped Topology ContDiff
open Polynomial Real Filter Set

end RpowExpNegInvGlue

end Library

namespace Library

/-! ## L517: Zeros and extremal points of `sin` and `cos` -/

end Library
