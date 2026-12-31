import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicsFirstOrder2D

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
  /-- The coefficient `a(x, y, u)` of `u_x`. -/
  a : ℝ × ℝ → ℝ → ℝ
  /-- The coefficient `b(x, y, u)` of `u_y`. -/
  b : ℝ × ℝ → ℝ → ℝ
  /-- The right-hand side `c(x, y, u)`. -/
  c : ℝ × ℝ → ℝ → ℝ

namespace QuasilinearFirstOrder2D

variable (E : QuasilinearFirstOrder2D)

/-- The equation holds at `p` (`u_x = fderiv ℝ u p (1,0)`, `u_y = fderiv ℝ u p (0,1)`). -/
def IsSolutionAt (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  E.a p (u p) * fderiv ℝ u p (1, 0) + E.b p (u p) * fderiv ℝ u p (0, 1) = E.c p (u p)

/-- A `C¹` solution on a neighbourhood of `p₀`. -/
def IsLocalC1Solution (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) : Prop :=
  ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p₀ ∈ V ∧ ContDiffOn ℝ 1 u V ∧ ∀ p ∈ V, E.IsSolutionAt u p

/-- Cauchy data `u(γ(s)) = h(s)` near `s₀`. -/
def CauchyDataOnCurve (u : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (s₀ : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 s₀, u (γ s) = h s

/-- The transversality determinant `det [a, b; γ₁', γ₂']` at `s`. -/
noncomputable def transversality (γ : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  E.a (γ s) (h s) * (deriv γ s).2 - E.b (γ s) (h s) * (deriv γ s).1

/-- **Local Cauchy theorem for first-order quasilinear equations** (statement; proved as
`QuasilinearFirstOrder2D.localCauchy` in `PDE.Methods.ODEMethods.FlowDifferentiability`):
`C¹` coefficients, a `C¹` curve and `C¹` data with nonzero transversality determinant at `s₀` give a
unique local `C¹` solution near `γ(s₀)` taking the data. -/
def LocalCauchyFirstOrder2D : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (s₀ : ℝ),
    ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ E.a q.1 q.2) →
    ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ E.b q.1 q.2) →
    ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ E.c q.1 q.2) →
    ContDiff ℝ 1 γ → ContDiff ℝ 1 h → E.transversality γ h s₀ ≠ 0 →
    ∃ u : ℝ × ℝ → ℝ, E.IsLocalC1Solution u (γ s₀) ∧ CauchyDataOnCurve u γ h s₀ ∧
      ∀ v : ℝ × ℝ → ℝ, E.IsLocalC1Solution v (γ s₀) → CauchyDataOnCurve v γ h s₀ →
        v =ᶠ[𝓝 (γ s₀)] u

end QuasilinearFirstOrder2D

end Characteristics

/-! ## Verifying the equation from slice derivatives

To check that an explicit formula solves `a u_x + b u_y = c` it suffices to differentiate the two
one-variable slices `x ↦ u(x, y₀)`, `y ↦ u(x₀, y)`: for a function differentiable at `p`,
`u_x = fderiv ℝ u p (1,0)` and `u_y = fderiv ℝ u p (0,1)` are the slice derivatives
(`Characteristics.fderiv_apply_one_zero_eq_deriv`, `fderiv_apply_zero_one_eq_deriv`). -/

namespace Characteristics.QuasilinearFirstOrder2D

variable (E : QuasilinearFirstOrder2D)

/-- **Equation from slice derivatives.** If `u` is differentiable at `p`, the slices have
derivatives `D1` (in `x`) and `D2` (in `y`), and `a D1 + b D2 = c` at `p`, then `u` solves the
equation at `p`. -/
theorem isSolutionAt_of_slices {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p)
    {D1 D2 : ℝ} (h1 : HasDerivAt (fun x ↦ u (x, p.2)) D1 p.1)
    (h2 : HasDerivAt (fun y ↦ u (p.1, y)) D2 p.2)
    (h : E.a p (u p) * D1 + E.b p (u p) * D2 = E.c p (u p)) : E.IsSolutionAt u p := by
  unfold IsSolutionAt
  rw [fderiv_apply_one_zero_eq_deriv hu, fderiv_apply_zero_one_eq_deriv hu, h1.deriv, h2.deriv]
  exact h

/-- The slice derivatives of a solution satisfy the equation. -/
theorem IsSolutionAt.slices {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p)
    (hs : E.IsSolutionAt u p) :
    E.a p (u p) * deriv (fun x ↦ u (x, p.2)) p.1 + E.b p (u p) * deriv (fun y ↦ u (p.1, y)) p.2
      = E.c p (u p) := by
  unfold IsSolutionAt at hs
  rwa [fderiv_apply_one_zero_eq_deriv hu, fderiv_apply_zero_one_eq_deriv hu] at hs

/-- **Compatibility along a data curve.** If `u` is differentiable at `γ s₀` and takes the data
`u(γ s) = h s` near `s₀`, then differentiating along the curve gives
`γ₁'(s₀) u_x + γ₂'(s₀) u_y = h'(s₀)`.  Combined with the equation at `γ s₀`, this is the strip
condition that must hold whenever the projected curve is characteristic. -/
theorem data_deriv_eq {u : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {s₀ : ℝ}
    (hu : DifferentiableAt ℝ u (γ s₀)) {γ' : ℝ × ℝ} (hγ : HasDerivAt γ γ' s₀)
    {h' : ℝ} (hh : HasDerivAt h h' s₀) (hdata : CauchyDataOnCurve u γ h s₀) :
    γ'.1 * fderiv ℝ u (γ s₀) (1, 0) + γ'.2 * fderiv ℝ u (γ s₀) (0, 1) = h' := by
  have hX : HasDerivAt (fun s ↦ (γ s).1) γ'.1 s₀ := hγ.fst
  have hY : HasDerivAt (fun s ↦ (γ s).2) γ'.2 s₀ := hγ.snd
  have hc := hasDerivAt_comp_curve (X := fun s ↦ (γ s).1) (Y := fun s ↦ (γ s).2)
    (by simpa using hu) hX hY
  have hc' : HasDerivAt (fun s ↦ u (γ s))
      (γ'.1 * fderiv ℝ u (γ s₀) (1, 0) + γ'.2 * fderiv ℝ u (γ s₀) (0, 1)) s₀ := by
    simpa using hc
  have hc'' : HasDerivAt (fun s ↦ u (γ s)) h' s₀ :=
    hh.congr_of_eventuallyEq (hdata.mono fun s hs ↦ hs)
  exact hc'.unique hc''

end Characteristics.QuasilinearFirstOrder2D
