import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus

/-! ## L198: Reflected extensions of functions on the line: odd extensions from the half-line, odd periodic extensions from an interval, the sawtooth and the triangular wave -/

/-!
# Reflected extensions of functions on the line

The method of reflection for one-dimensional boundary value problems extends data given on the
half-line `[0, ∞)` or on an interval `(0, L)` to the whole line:

* `oddExtension f` — the odd extension of `f` from `[0, ∞)` (`f` on `x ≥ 0`, `−f(−x)` on `x < 0`),
  `continuous_oddExtension` (compatibility `f 0 = 0`);
* `IsOddPeriodicExtension L g G` — `G` is odd, `2L`-periodic and agrees with `g` on `(0, L)`;
  uniqueness `IsOddPeriodicExtension.ext`; the reflection identity about `L`
  (`apply_add_eq_neg_apply_sub_of_odd_of_periodic`); vanishing integrals over a period
  (`integral_add_eq_zero_of_odd_of_periodic`);
* `oddSawtooth l` — the odd `2l`-periodic extension of `y ↦ y` (value `0` at the jumps), its band
  formulas and the identifications `IsOddPeriodicExtension.eq_oddSawtooth`,
  `IsOddPeriodicExtension.eq_sin`;
* `triangleWave l` — the even `2l`-periodic extension `(l/π) arccos(cos(πy/l))` of `y ↦ y` from
  `[0, l]`: continuity, evenness, periodicity, symmetry about `l` and its piecewise formula.

Adapted from the reference modules `PDE/Basics/Wave/WaveBVP1D.lean`,
`WaveDirichletInterval1D.lean`, `WaveDirichletIntervalPeriodic1D.lean`,
`WaveOddPeriodicSawtooth1D.lean`, `WaveOddPeriodicExtensionOpen1D.lean` and
`TriangleWaveNeumannInterval1D.lean`. Oddness, evenness and periodicity are Mathlib's
`Function.Odd`, `Function.Even`, `Function.Periodic`.
-/

namespace Library

section
open MeasureTheory Set intervalIntegral

/-! ### The odd extension from the half-line -/

/-! ### Odd `2L`-periodic extensions from an interval -/

/-- [tbnode: ref:f4d8ee04234cefe1ea2bcae8] **`G` is an odd `2L`-periodic extension of `g` from
`(0, L)`**: `G` is odd, `2L`-periodic, and `G = g` on the open interval `(0, L)`.
Encoding: agreement on the **open** interval. Every odd `2L`-periodic `G` has `G 0 = G L = 0`, so
the reference's closed-interval form (`G = g` on `[0, L]`, `Wave.IsOddPeriodicExtension`) is this
predicate together with the compatibility `g 0 = g L = 0` (enter it with
`⟨hodd, hper, fun x hx => heq x (Ioo_subset_Icc_self hx)⟩`); the open form is the only one
admitting incompatible data such as `g(x) = x` on `(0, π)` (the sawtooth), and as a hypothesis it
is weaker, so one predicate serves both reference structures (`IsOddPeriodicExtension` and
`IsOddPeriodicExtensionIoo`). Fields are Mathlib's `Function.Odd`, `Function.Periodic`, `EqOn`.
Reference: `Wave.IsOddPeriodicExtension` (`PDE/Basics/Wave/WaveDirichletInterval1D.lean`,
lines 22–25) and `Wave.IsOddPeriodicExtensionIoo` (`WaveOddPeriodicExtensionOpen1D.lean`). -/
structure IsOddPeriodicExtension (L : ℝ) (g G : ℝ → ℝ) : Prop where
  /-- `G` is odd. -/
  odd : Function.Odd G
  /-- `G` is `2L`-periodic. -/
  periodic : Function.Periodic G (2 * L)
  /-- `G` agrees with `g` on `(0, L)`. -/
  eqOn : EqOn G g (Ioo 0 L)

/-! ### The odd sawtooth -/

/-! ### The triangular wave -/

end

end Library

namespace Library

section
open MeasureTheory Set

end

end Library

namespace Library

section
open Set Filter Topology

/-! ### Oddness and regularity of the odd extension

Oddness under `f 0 = 0`, `C¹`/`C²` regularity under the compatibility conditions at `0` (the odd
counterparts of `Library.contDiff_one_comp_abs`, `Library.contDiff_two_comp_abs`), joint `C¹`
regularity of the spatial odd extension `oddExtension (fun z => f z s) y` of a source, and the
zero extension of half-line data vanishing near the boundary. -/

end

end Library

namespace Library

section
open Set

end

end Library

namespace Library

section
open Set

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal

end

end Library
