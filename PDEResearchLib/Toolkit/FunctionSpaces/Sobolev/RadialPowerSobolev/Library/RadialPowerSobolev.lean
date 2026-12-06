import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevC1Extension
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.Library.RadialPowers
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SecondOrderSobolev

/-! ## L300: Radial powers `|x − y|^α` in `W^{1,p}`: integrability, weak gradients across the singularity, the sharp membership criterion, singular lower bounds -/

/-!
# Radial powers `|x − y|^α` in `W^{1,p}`

For real `α`, `u(x) = |x|^α` (`|x| = (Σᵢ xᵢ²)^{1/2}`, written `Real.sqrt (∑ i, x i ^ 2)`) with
classical gradient `∂ᵢu = α |x|^{α−2} xᵢ` off the origin (`Library.RadialPower.fderiv_rpow_apply`):

* integrability on bounded sets and the sharp `Lᵖ` tests on the unit ball
  `euclidBall d 1`: `|x|^α ∈ Lᵖ ↔ αp > −d`, `∇|x|^α ∈ Lᵖ ↔ (α − 1)p > −d` (`α ≠ 0`);
* the weak gradient across the origin (`α > 1 − d`): `integral_rpow_mul_fderiv`,
  `isWeakPartialDerivOn_rpow` (on every set), and the identification of the weak gradient of
  any Sobolev representative (`weakDeriv_ae_eq_rpow_grad`, on every open set);
* membership `|x|^α ∈ W^{1,p}(Ω)` for bounded `Ω` (`isW1pOn_rpow_of_isBounded`), the sharp
  criterion on the unit ball for `1 ≤ p < ∞` and for `p = ∞`;
* translates `|x − y|^α`: integrability, `Lᵖ` tests and weak gradients;
* `Sobolev.lt_of_W1p_ae_rpow_le`: a `W^{1,p}` function bounded below by `c |z − y|^{−a}` forces
  `a < d/p − 1`.

Encoding: plain functions on the coordinate model `Fin d → ℝ` with the function-level
predicates `Sobolev.IsWeakPartialDerivOn` / `Sobolev.IsW1pOn`; "`u ∈ W^{1,p}(U)`" is
`∃ w : WkpU d 1 p U hU, ⇑w =ᵐ[μU d U] u`.

Reference: `PDE/FunctionSpaces/SobolevSpace/{RadialPowerSobolevLp, RadialPowerSobolevLpSharp,
InverseNormWeakGradient, RadialPowerSeriesSobolev, SobolevEmbeddingEuclideanBall}.lean`.
-/

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RadialPowerSobolev

open Sobolev

variable {d : ℕ+}

/-! ### Integrability -/

/-! ### The weak gradient across the origin -/

/-! ### Membership in `W^{1,p}` -/

/-! ### Translates `|x − y|^α` -/

end RadialPowerSobolev

end

/-! ### Singular lower bounds in `W^{1,p}` -/

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace RadialPowerSobolev

/-! ### Radial powers in `W^{k,p}` of every order -/

variable {d : ℕ+}

end RadialPowerSobolev

end Library

namespace Library

section

open MeasureTheory Set
open scoped ENNReal

namespace RadialPowerSobolev

open Sobolev

variable {d : ℕ+}

end RadialPowerSobolev

end

end Library

namespace Library

/-! ## L468: The power of the distance to the boundary `(1 − |x|²)^α` on the unit ball: `Lᵖ`, weak gradient, `W^{1,p}` membership -/

section

open MeasureTheory Set
open scoped ENNReal

namespace RadialPowerSobolev

open Sobolev

variable {d : ℕ+}

end RadialPowerSobolev

end

end Library
