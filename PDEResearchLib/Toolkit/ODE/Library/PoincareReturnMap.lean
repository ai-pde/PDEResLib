import Mathlib
import PDEResearchLib.Toolkit.ODE.Stability.Library.Stability
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import PDEResearchLib.Toolkit.ODE.Library.ODEFlows
import PDEResearchLib.Toolkit.Calculus.WindingNumber.Library.WindingNumber

/-!
# Poincaré return maps of planar periodic orbits and the openness of their basins

Let `F : ℝ² → ℝ²` be `C¹` and `Γ` a periodic orbit of `x' = F(x)`. Its **basin off `Γ`**
`Ω(Γ) = {x ∉ Γ : ω(x) = Γ}` is open. The proof runs through a transverse section and the
first-return (Poincaré) map:

* the one-dimensional **monotone-iteration argument** (`ReturnMap.iterate_pos_le`,
  `ReturnMap.lt_self_of_tendsto`, `ReturnMap.exists_ball_iterates_tendsto_of_ne`): if a continuous
  strictly increasing `P` on an open `D ∋ 0` fixes `0` and the returns `P^n s₀ → 0`, then a whole
  window around a late return `P^N s₀` has returns converging to `0`;
* the **local Poincaré return data** `PoincareReturnData F Γ` (section `σ`, return map `P`,
  return time, reach, the ω-characterisation of section points, the flow tube) and the
  openness theorem `PoincareReturnData.isOpen_setOf_omegaLimitPoint_eq` drawn from it;
* the **continuous return data** `ReturnMapData F Γ` (cut-off field with a global flow, periodic
  point, transverse direction, continuous return map and return time), **flow boxes**
  `FlowBox φ p v S`, good domains `ReturnMapData.IsGoodDom`, and the flow-tube property
  `ReturnMapData.tube`;
* **monotone crossing** of a transverse segment (`MonotoneCrossing`, `exists_monotoneCrossing`) —
  the planar-topology (Jordan-curve) input of the monotonicity of the return map;
* the existence of local Poincaré return data for every periodic orbit of a `C¹` planar field
  (`IsPeriodicOrbit.nonempty_poincareReturnData`).

Apparatus (in this file, before the headline sections): the cut-off flow of a `C¹` field
(`exists_isODEFlow_cutoff`), forward solutions through it
(`isForwardSolution_of_forward_orbit_mem`, `omegaLimitPoint_eq_of_forward_orbit_mem`,
`IsForwardSolution.exists_backward_extension`); the planar flow box `Planar.exists_flowBox` and
the continuous return map `Planar.exists_returnMap`; the closed loop "orbit arc + section
segment" (`Planar.loop`) and the consecutive-crossing lemmas `Planar.crossing_up` /
`Planar.crossing_down` / `Planar.crossing_eq`, giving `Planar.exists_monotone_crossing`.

Encoding: planar phase space `ℝ × ℝ`; forward solutions are `Library.ODE.IsForwardSolution`,
ω-limit sets of points `Library.ODE.omegaLimitPoint`, periodic orbits `Library.ODE.IsPeriodicOrbit`,
global flows `Library.ODE.IsODEFlow` (L36). Sections are parametrised curves `σ : ℝ → ℝ × ℝ`
(`s ↦ p + s • v` for the return data); transversality `det(v, F p) ≠ 0` is written out as
`v.1 * (F p).2 - v.2 * (F p).1 ≠ 0`.

Adapted from the reference snapshot `PDE/Methods/ODEMethods/PoincareReturnOpenness.lean`,
`FlowBox.lean`, `FlowBoxTube.lean` and `FlowBoxMonotoneCrossing.lean` (there with two-sided
derivatives at `t ≥ 0`).
-/

/-! ## L441: Poincaré return maps of planar periodic orbits: monotone iteration, flow boxes, the flow tube, openness of the basin -/

section

open Set Filter Topology Metric
open scoped NNReal

namespace Library

namespace ODE

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Flow

/-! ### The planar flow box and the continuous return map -/

namespace Planar

/-- The linear chart `(a, b) ↦ a • v + b • w` of `ℝ²`.
Reuse rationale: linear coordinates adapted to a transverse direction and a field direction
(flow boxes, sections).
Source: `PDE/Methods/ODEMethods/FlowBox.lean` lines 180–186. -/
noncomputable def frame (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

/-- The inverse chart of `frame v w` (Cramer's rule), for `v.1 * w.2 − v.2 * w.1 ≠ 0`.
Source: `PDE/Methods/ODEMethods/FlowBox.lean` lines 188–222. -/
noncomputable def frameInv (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (w.2 / (v.1 * w.2 - v.2 * w.1), -v.2 / (v.1 * w.2 - v.2 * w.1)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (-w.1 / (v.1 * w.2 - v.2 * w.1), v.1 / (v.1 * w.2 - v.2 * w.1))

variable {F : ℝ × ℝ → ℝ × ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

end Planar

end ODE

end Library

end

section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Interval

/-- The real Euclidean space of dimension `2`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Library

namespace ODE

namespace Planar

/-! ### The closed loop "orbit arc + section segment" -/

section Loop

variable {F : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ} {p v : ℝ × ℝ} {s₀ s₁ : ℝ}

end Loop

end Planar

end ODE

end Library

end

section

open Set Filter Topology Metric Function

namespace Library


end Library

end
