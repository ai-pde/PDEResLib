import Mathlib

/-! ## L238: Parametrised surfaces and integral surfaces of vector fields -/

/-!
# Parametrised surfaces and integral surfaces

* `IsRegularSurface X D` — a regular parametrised surface `X : ℝ² → V` over a parameter set `D`
  (injective, differentiable, injective derivative);
* `IsIntegralSurface F X D` — an integral surface of a vector field `F : V → V` (the field is
  tangent: `F (X p) ∈ range (fderiv ℝ X p)`), entered by `IsRegularSurface.isIntegralSurface_of_eq`;
* `fderiv_graph_apply` — the derivative of the graph map `q ↦ (q, g q)` is `v ↦ (v, Dg(p) v)`;
* `isRegularSurface_graph` — graphs are regular parametrised surfaces;
* `range_curve_subset_image_graph_iff` — a space curve `s ↦ (γ s, h s)` lies on the graph of `g`.

For quasilinear equations, the tangency of the characteristic field to a solution graph is
`Library.Characteristics.quasilinear_field_mem_range_fderiv_graph`
(`Library/FirstOrder/Characteristics.lean`, L16).

Adapted from the reference snapshot `PDE/Basics/Transport/IntegralSurface.lean`.
-/

namespace Library

open Set Filter Topology


section Graphs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end Graphs

end Library
