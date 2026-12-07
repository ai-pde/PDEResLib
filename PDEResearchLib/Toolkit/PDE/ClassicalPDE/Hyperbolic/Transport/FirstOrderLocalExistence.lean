import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicsFirstOrder2D
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.Library.Characteristics

/-!
# Local Existence and Uniqueness for First-Order Quasilinear Equations in the Plane

For `a(x,y,u) u_x + b(x,y,u) u_y = c(x,y,u)` with `C¹` coefficients and `C¹` Cauchy data
`u(γ(s)) = h(s)` on a `C¹` curve `γ`, the **noncharacteristic (transversality) condition**

`det [a(γ s, h s), b(γ s, h s); γ₁'(s), γ₂'(s)] ≠ 0`

at `s₀` gives a unique local `C¹` solution near `γ(s₀)` (characteristic parameters are local
coordinates). This is the local Cauchy theorem of the method of characteristics. This file only
*states* it (`LocalCauchyFirstOrder2D`); it is **proved** as
`Characteristics.QuasilinearFirstOrder2D.localCauchy` in
`PDE.Methods.ODEMethods.FlowDifferentiability` (characteristic flow + inverse function theorem in
`PDE.Basics.Transport.CharacteristicFlow2D`, `C¹` dependence of the flow on the initial point in
`FlowDifferentiability`). Problem files should import that module and use `E.localCauchy`.

* `QuasilinearFirstOrder2D`, `IsSolutionAt`, `IsLocalC1Solution`, `CauchyDataOnCurve`.
* `transversality E γ h s = a γ₂' − b γ₁'` — the determinant above.
-/

open Filter Topology

namespace Characteristics

/-- The quasilinear first-order equation `a(x,y,u) u_x + b(x,y,u) u_y = c(x,y,u)`. -/
structure QuasilinearFirstOrder2D where
  /-- The coefficient of the first spatial derivative in the quasilinear equation. -/
  a : ℝ × ℝ → ℝ → ℝ
  /-- The coefficient of the second coordinate derivative in the quasilinear equation. -/
  b : ℝ × ℝ → ℝ → ℝ
  /-- The source term on the right-hand side of the quasilinear equation. -/
  c : ℝ × ℝ → ℝ → ℝ

namespace QuasilinearFirstOrder2D

variable (E : QuasilinearFirstOrder2D)

/-- The equation holds at `p` (`u_x = fderiv ℝ u p (1,0)`, `u_y = fderiv ℝ u p (0,1)`). -/
def IsSolutionAt (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  E.a p (u p) * fderiv ℝ u p (1, 0) + E.b p (u p) * fderiv ℝ u p (0, 1) = E.c p (u p)

end QuasilinearFirstOrder2D

end Characteristics

/-! ## Verifying the equation from slice derivatives

To check that an explicit formula solves `a u_x + b u_y = c` it suffices to differentiate the two
one-variable slices `x ↦ u(x, y₀)`, `y ↦ u(x₀, y)`: for a function differentiable at `p`,
`u_x = fderiv ℝ u p (1,0)` and `u_y = fderiv ℝ u p (0,1)` are the slice derivatives
(`Characteristics.fderiv_apply_one_zero_eq_deriv`, `fderiv_apply_zero_one_eq_deriv`). -/

namespace Characteristics.QuasilinearFirstOrder2D

variable (E : QuasilinearFirstOrder2D)

/-- The slice derivatives of a solution satisfy the equation. -/
theorem IsSolutionAt.slices {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p)
    (hs : E.IsSolutionAt u p) :
    E.a p (u p) * deriv (fun x => u (x, p.2)) p.1 + E.b p (u p) * deriv (fun y => u (p.1, y)) p.2
      = E.c p (u p) := by
  unfold IsSolutionAt at hs
  rwa [fderiv_apply_one_zero_eq_deriv hu, fderiv_apply_zero_one_eq_deriv hu] at hs

end Characteristics.QuasilinearFirstOrder2D
