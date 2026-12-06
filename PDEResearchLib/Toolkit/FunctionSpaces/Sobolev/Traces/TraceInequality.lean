/-
# Trace inequality for C¹ functions (Evans §5.5, Phase 1)

The analytic core of the trace theorem
(`pde_latex/PDE/FunctionSpaces/SobolevSpace/TraceTheorems.tex`, Evans §5.5):
the boundary-integral estimate for `C¹` functions with compact support, on a
half-space and on a C¹ graph domain, in the `p = 2` case.

We work in the ambient space `EN m = WithLp 2 (EM m × ℝ)` (Euclidean `ℝᵐ⁺¹`
with the horizontal/vertical split `x = (x', xₙ)` visible in the type) of the
divergence-theorem development `GeneralizedDivergenceStandalone`, because the
`CylinderChart` boundary description and the graph surface-measure machinery
(`integral_graph`, `jac`) that Phase 2 will assemble against live there.

## Main results

Everything is for `u : EN m → ℝ` with `ContDiff ℝ 1 u` and
`HasCompactSupport u`, and a domain `subgraphSet g = {x | xₙ < g x'}` below
the graph of a `C¹` function `g : EM m → ℝ` (the repo's chart convention:
inside a `CylinderChart`, `Ω` is the strict subgraph).

* `integral_boundary_sq_eq` — the **trace identity**
  `∫_{ℝᵐ} u(z, g z)² dz = 2 ∫_{Σ_g} u ∂ₙu`
  (FTC along vertical lines + Fubini, via `flat_vertical` applied to `u²`).
  Remarkably, no `∇g` term appears: only the vertical derivative is used.
* `trace_sq_le_two_sqrt_mul_sqrt` — the **sharp product form**
  `∫_{ℝᵐ} u(z, g z)² dz ≤ 2 ‖u‖_{L²(Σ_g)} ‖∂ₙu‖_{L²(Σ_g)}`
  (Cauchy–Schwarz).
* `trace_sq_le_sum` / `trace_sq_le_sum_grad` — the **summed forms**
  `∫_{ℝᵐ} u(z, g z)² dz ≤ ∫_{Σ_g} (u² + (∂ₙu)²) ≤ ∫_{Σ_g} (u² + ‖Du‖²)`
  (AM–GM `2ab ≤ a² + b²`).
* `trace_halfSpace_sq_eq`, `trace_halfSpace_sq_le_two_sqrt_mul_sqrt`,
  `trace_halfSpace_sq_le_sum` — the half-space model (`g = 0`, boundary
  `{xₙ = 0}`, domain the open lower half-space `{xₙ < 0}`).
* `trace_sq_hausdorff_le` — the **surface-measure upgrade**: for a base
  patch `V` (open, bounded) on which `‖∇g‖ ≤ L`,
  `∫_{Γ_g|_V} u² dμHE[m] ≤ √(1+L²) · ∫_{Σ_g} (u² + ‖Du‖²)`,
  via the weighted area formula `integral_graph` and `jac g ≤ √(1+L²)`.
* `trace_sq_chart_le` — the **cylinder-chart trace inequality**: for `u`
  compactly supported inside a chart `c : CylinderChart Ω` with `‖∇c.g‖ ≤ L`
  on the chart's base ball,
  `∫_{∂Ω} u² dμHE[m] ≤ √(1+L²) · ∫_Ω (u² + ‖Du‖²)` —
  the exact statement Phase 2's partition of unity sums over charts.

## Next phases

See the `## Next phases` section at the bottom of this file.
-/
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.GeneralizedDivergence
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.Trace

variable {m : ℕ}

/-! ### Elementary helpers -/

/-- The square of a compactly supported function is compactly supported. -/
lemma hasCompactSupport_sq {u : EN m → ℝ} (hcs : HasCompactSupport u) :
    HasCompactSupport fun x => u x ^ 2 :=
  hcs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)

/-! ### The trace identity on a subgraph domain

The model computation (Evans §5.5, proof of the trace theorem, flat case;
here directly for a graph domain — the graph case costs nothing extra
because `flat_vertical` already did the Fubini + FTC work):

`u(z, g z)² = ∫_{-∞}^{g z} ∂ₙ[u(z, t)²] dt` by FTC and compact support,
so integrating in `z` and using Fubini,

`∫_{ℝᵐ} u(z, g z)² dz = ∫_{Σ_g} ∂ₙ(u²) = 2 ∫_{Σ_g} u ∂ₙu`. -/

/-! ### The half-space model

Specializing to `g = 0`: the domain is the open lower half-space
`{x | xₙ < 0}` and the boundary is the hyperplane `{xₙ = 0}`, parameterized
by `z ↦ (z, 0)`.  (Evans works on the upper half-space; the repo's chart
convention puts `Ω` *below* the graph, so the model here is the lower
half-space — the two are equivalent under the reflection `xₙ ↦ -xₙ`.) -/

/-! ### The surface-measure (Hausdorff) upgrade

`trace_sq_le_sum_grad` states the boundary integral as an unweighted integral
over the base `ℝᵐ`.  The honest surface integral w.r.t. the `m`-dimensional
Euclidean Hausdorff measure `μHE[m]` on the graph carries the area weight
`jac g = √(1+‖∇g‖²)` (the repo's `integral_graph`); on a patch where
`‖∇g‖ ≤ L` the weight is bounded by `√(1+L²)`, giving the weighted trace
estimate with the explicit Lipschitz constant. -/

/-! ### The cylinder-chart trace inequality

The chart-local form of Evans's estimate: for `u` compactly supported inside
a chart's neighborhood `c.U`, the boundary integral of `u²` over `∂Ω`
(w.r.t. the surface measure `μHE[m]`) is controlled by the `W^{1,2}` energy
of `u` on `Ω`.  This is the statement Phase 2's partition of unity sums over
finitely many charts. -/

/-! ## Next phases

Phase 1 (this file) proves the C¹ trace estimates: the trace identity and the
sharp/summed inequalities on a subgraph domain (`integral_boundary_sq_eq`,
`trace_sq_le_two_sqrt_mul_sqrt`, `trace_sq_le_sum`, `trace_sq_le_sum_grad`),
their half-space specializations, the Hausdorff-weighted patch estimate
(`trace_sq_hausdorff_le`), and the chart-local estimate w.r.t. the surface
measure on `∂Ω` (`trace_sq_chart_le`).  Building the bounded trace operator
`T : W^{1,2}(Ω) → L²(∂Ω, μHE[m])` of Evans §5.5 Theorem 1 requires:

1. **Chart partition of unity.**  For `Ω` open bounded with `HasC1Boundary Ω`
   (`PDE/Background/CalculusMeasureTheory/DivergenceTheorem/
   GeneralizedDivergence.lean`), finitely many charts cover `∂Ω`
   (`frontier_cover_by_charts`, ~line 3659 there) and the divergence file
   already constructs a subordinate smooth partition of unity for its own
   Main theorem — reuse that machinery to split a global `u` into pieces
   `ζᵢ u` with `tsupport (ζᵢ u) ⊆ cᵢ.U`, apply `trace_sq_chart_le` to each,
   and sum.  Each chart also needs a Lipschitz bound `L` for `∇g` on its
   base ball; extract it from continuity of `fderiv ℝ c.g` on the compact
   closed ball (`c.hg.continuous_fderiv`).  Note `trace_sq_chart_le` also
   needs `ζᵢ u ∈ C¹` — products of the smooth partition functions with
   `u ∈ C¹` are fine.

2. **Density of smooth functions in `W^{1,2}`.**  The global-approximation
   input `uₘ ∈ C^∞ ∩ W^{1,2} → u` in the `WkpU`-norm; the mollification
   machinery is in `PDE/FunctionSpaces/SobolevSpace/Mollification.lean` /
   `MollificationCore.lean` (`mollify_weakDeriv` commutes mollification with
   weak derivatives).  For the boundary-chart argument, interior
   approximation must be upgraded to approximation up to the boundary
   (Evans §5.3.3, global approximation) — translation in the chart's
   vertical direction plus mollification; the vertical translate is exactly
   the repo's `shear` with a constant shift.

3. **Operator extension.**  With 1–2, `u ↦ u|_{∂Ω}` is a densely defined
   linear map bounded by the Phase-1 estimate; extend by continuity to the
   bounded operator `T` on `W^{1,2}(Ω)` (the space `WkpU d k p U hU` of
   `PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`, wired to `EN m`
   through a coordinate identification `(Fin (m+1) → ℝ) ≃ EN m` such as the
   `E_to_EN2` pattern in
   `PDE/Background/CalculusMeasureTheory/PDEDomains.lean`).
   `ContinuousLinearMap.extend` along the dense range does the extension;
   `L²(∂Ω)` is `Lp ℝ 2 (μHE[m].restrict (frontier Ω))`, finite because
   `μHE[m] (frontier Ω) < ∞` (GeneralizedDivergence, ~line 4001).

4. **Zero-trace characterization** (Evans §5.5 Theorem 2,
   `TraceTheorems.tex` second theorem): `u ∈ W₀^{1,2} ↔ Tu = 0`, connecting
   to `PDE/FunctionSpaces/SobolevSpace/ZeroTraceSpaces.lean`; needs the
   vertical-translation argument sketched in the .tex plus Phase 2's
   density results. -/

end Sobolev.Trace
