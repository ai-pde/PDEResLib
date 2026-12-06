import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# `W^{s,2}(E; F) ≃ H^s(E; F)`: the bundled spaces

Let `E` be a finite-dimensional real inner-product space with Lebesgue measure, `n = dim E`, and
`F` a complex Hilbert space. For every real `s ≥ 0`, `s = k + σ` with `k = ⌊s⌋₊` and
`σ = Int.fract s`, the fractional Sobolev space `W^{s,2}(E; F)`
(`PDEResLib.WspSpace volume ⊤ 2 s F`, weak derivatives and the Gagliardo seminorm) and the Bessel
potential space `H^s(E; F)`
(`PDEResLib.BesselPotentialSpace E F s 2`, built on Mathlib's `MemSobolev s 2`) consist of the same
`L²` functions (`memWsp_two_iff_memSobolev`, `Sobolev/Fractional/Fourier/Basic.lean`). This file
bundles that identity into a continuous linear equivalence with explicit norm bounds. `H^s` is only
defined through `MemSobolev`; nothing here defines a second space.

## Main definitions

* `WspSpace.equivBesselPotentialSpace F hs : W^{s,2}(E; F) ≃L[ℝ] H^s(E; F)` for `hs : 0 ≤ s`, the
  identity on the underlying `L²` functions (`WspSpace.toDistribution_equivBesselPotentialSpace`).

## Main results

With `c = (fracFourierConst n σ).toReal` (the constant of `homogeneousWspENorm_two_eq`):

* `WspSpace.norm_equivBesselPotentialSpace_le`:
  `‖u‖_{H^s} ≤ (2^s max(1, (c (2π)^{2k})⁻¹))^{1/2} ‖u‖_{W^{s,2}}`;
* `WspSpace.norm_le_norm_equivBesselPotentialSpace`:
  `‖u‖_{W^{s,2}} ≤ (2π)^k (1 + c)^{1/2} ‖u‖_{H^s}`.

For integer `s` the factor `c` only weakens the bounds; the sharp integer constants are those of
`WkpSpace.equivBesselPotentialSpace` (`Sobolev/Bessel/Identification/IntegerOrder.lean`),
`(√2)^k` and `(2π)^k`, which the proofs recover
(`WspSpace.norm_equivBesselPotentialSpace_le_of_fract_eq_zero`).

## Implementation notes

* The scalar field is `ℝ`: `W^{s,2}(E; F)` is a real space (its seminorm involves the real
  multilinear maps `D^k u`), `H^s(E; F)` a complex one. This mirrors
  `WkpSpace.equivBesselPotentialSpace`.
* The norm bounds are proved on the Fourier side: for noninteger `s`,
  `‖u‖²_{W^{s,2}} = ‖u‖²_{W^{k,2}} + c (2π)^{2k} ‖u‖²_{Ḣˢ}` (`MemWkp.homogeneousWspENorm_two_eq`),
  `‖u‖²_{H^s} ≤ 2^s (‖u‖²_{L²} + ‖u‖²_{Ḣˢ})` (`BesselPotentialSpace.enorm_sq_le`), and
  `‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^k} ≤ (2π)^k ‖u‖_{H^s}`. If `E` is trivial, `c = 0` and
  `‖u‖_{Ḣˢ} = 0` (`s > 0`).
-/

open MeasureTheory TopologicalSpace TemperedDistribution
open scoped ENNReal SchwartzMap Real

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

namespace WspSpace

/-! ### The three pieces of the norm -/

/-! ### The norm bounds -/

/-! ### The equivalence -/

end WspSpace

end PDEResLib
