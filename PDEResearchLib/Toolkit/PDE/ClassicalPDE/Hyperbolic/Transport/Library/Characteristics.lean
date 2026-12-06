import Mathlib
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import PDEResearchLib.Toolkit.ODE.Library.LinearODE
import PDEResearchLib.Toolkit.Calculus.Library.InverseFunction
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.Library.IntegralSurfaces
import PDEResearchLib.Toolkit.Calculus.Library.RectangleIntegrals
import PDEResearchLib.Toolkit.Calculus.QuotientBlowup.Library.QuotientBlowup
import PDEResearchLib.Toolkit.Calculus.ConnectedComponents.Library.ConnectedComponents
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Library.ConservationLaws
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus

/-!
# First-order equations: the method of characteristics

Conventions.
* Points of the plane are `p = (x, y) : ℝ × ℝ` (for Burgers' equation `p = (x, t)`).
  Partial derivatives are directional Fréchet derivatives:
  `u_x(p) = fderiv ℝ u p (1, 0)`, `u_y(p) = fderiv ℝ u p (0, 1)` (Mathlib's own vocabulary, no
  wrapper definition).
* A characteristic curve of `a u_x + b u_y = c` is a pair of real functions `X, Y : ℝ → ℝ`
  with `X' = a(X, Y)`, `Y' = b(X, Y)`, stated as `HasDerivAt`/`HasDerivWithinAt` hypotheses.
* In `ℝⁿ = EuclideanSpace ℝ (Fin n)`, for `F(x, z, p)` on `ℝⁿ × ℝ × ℝⁿ` (the order of
  `F(x, u, Du) = 0`), partials are `F_{xᵢ}(w) = fderiv ℝ F w (eᵢ, 0, 0)`,
  `F_z(w) = fderiv ℝ F w (0, 1, 0)`, `F_{pᵢ}(w) = fderiv ℝ F w (0, 0, eᵢ)` with
  `eᵢ = EuclideanSpace.single i 1`.

Contents.
* L16 — chain rule along a plane curve, constancy along characteristics, the quasilinear
  characteristic principle, graph characteristics of `(1, g)` escaping a bounded domain, and the
  constant-coefficient Cauchy problem on a half-plane, and the local Cauchy theorem for
  quasilinear equations (`quasilinear_localCauchy`, characteristics from the `C¹` local flow);
  first integrals `IsFirstIntegralAt` of the quasilinear characteristic system (criterion from the
  partials, constancy along the system, restriction to an integral surface, the implicit general
  solution), compatibility of Cauchy data along a curve and on a characteristic
  (`data_deriv_eq`, `data_deriv_eq_c_of_characteristic`,
  `not_exists_contDiffOn_solution_of_characteristic_const_data`), and the local Cauchy theorem
  with coefficients and data on open sets (`quasilinear_localCauchy_of_contDiffOn`); the general
  integral `F(I₁, I₂) = 0` on an open set (`isSolutionAt_of_generalIntegral`); the scaling
  equation `x u_x + m y u_y = k u` (general solution `x^k F(y/x^m)`, the invariant along
  `y = c x^m`, the half-plane representations `scaling_eq_pow_mul_of_pos`/`_of_neg`); Euler's
  equation `x u_x + y u_y = k u` with data on `y = 1` (`euler_pow_mul_comp_solves`,
  `euler_eq_of_upperHalfPlane`); tangency of the characteristic field `((a, b), c)` to a solution
  graph (`quasilinear_field_eq_graph_tangent_combination`,
  `quasilinear_field_mem_range_fderiv_graph`); the coordinate expansion
  `L (a, b) = a L(1, 0) + b L(0, 1)` (`clm_apply_prod_eq`) and the total polar representation
  (`exists_eq_polar`); linear equations `a u_x + b u_y = c u` along a characteristic arc
  (`eq_along_characteristic_linear`) and superposition of homogeneous solutions at a point
  (`linear_homogeneous_add`); the diagonal data curve (`hasDerivAt_diag`) and nonexistence through
  incompatible data on a characteristic (`not_exists_solution_of_characteristic_data`).
* L17 — entire `C¹` solutions of Burgers' equation: straight characteristics and constant trace;
  `Burgers.hasDerivAt_comp_characteristic_eq_zero` (`u` is constant along `X' = u(X, t)`); the
  unit-source equation `u_y + u u_x = 1` (`Burgers.UnitSource`): explicit characteristics, the
  Jacobian of the characteristic map, determinacy along a characteristic arc, and the diagonal
  data `u(r, r) = r/2` (`Burgers.UnitSource.HalfDiagonal`: explicit solution off `y = 2`,
  uniqueness on the region of determinacy, nonexistence through the focal point `(2, 2)`).
* L18 — the characteristic (Charpit) system of a fully nonlinear equation in `ℝⁿ` and the
  conservation of `F` along characteristic strips; the noncharacteristic condition
  `IsNoncharacteristicAt` (`D_pF · ν ≠ 0`): independence of the scale and sign of `ν`, the planar
  determinant form, the tangency reading via `(ℝ ∙ ν)ᗮ`, the flat case, and the tangent cone of a
  flattened hypersurface (`tangentConeAt_eq_of_flattening`); the characteristic chain rule for a
  quasilinear equation on a normed space (`quasilinearND_iff_hasDerivAt_comp`); integral curves
  `γ' = V(γ)` of a vector field: constancy of `u` with `Du[V] = 0` along them
  (`eq_of_integralCurve_ordConnected`), they stay on level sets `V` is tangent to
  (`mem_levelSet_of_integralCurve_tangent`), and the tangent cone of a regular level set is
  `∇u(p)^⊥` (`mem_tangentConeAt_levelSet_iff_inner_gradient_eq_zero`); constancy of `p` along
  strips of a gradient-only equation (`IsCharacteristicStripOn.p_eq_of_gradientOnly`).

Euler's identity for homogeneous functions and the general solutions of the radial and
rotation equations on the punctured plane (L283) are in `Library/FirstOrder/RadialTransport.lean`.

Tangential compatibility of Cauchy data on the coordinate lines
(`fderiv_apply_zero_one_of_data_line`, `fderiv_apply_one_zero_of_data_line`) is in L358,
`Library/FirstOrder/QuadraticGradientEquations.lean`.

Regular and integral surfaces (L238) are in `Library/FirstOrder/IntegralSurfaces.lean`.

The hyperbolic-rotation example `x₂ u_{x₁} + x₁ u_{x₂} = 0` (L179) is in
`Library/FirstOrder/HyperbolicRotation.lean`; the `ℝ³` scaling Cauchy problems (L237) are in
`Library/FirstOrder/LinearEquations3D.lean`.

Adapted from the reference snapshot `PDE/Basics/Transport/` (`CharacteristicsFirstOrder2D`,
`QuasilinearFirstIntegrals`, `GraphCharacteristicEscape`, `ConstantCoefficientLinearHalfPlane2D`,
`CharacteristicStripND`, `CharacteristicDataCompatibility`, `FirstOrderLocalExistence`,
`QuasilinearCauchyOpenDomain`, `ScalingEquationGeneralSolution`,
`EulerHomogeneousCauchyLine2D`, `UnitTransportLinearSource2D`, `BurgersUnitSource2D`,
`BurgersUnitSourceDiagonalData`), `PDE/Equations/HamiltonJacobi/CharpitGradientOnly.lean`, `PDE/Methods/AnalyticMethods/NoncharacteristicFlattening.lean`,
`PDE/Equations/Hyperbolic/` (`BurgersEntireSolution`, `BurgersCharacteristicCrossing`) and `PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`.
-/

namespace Library

section FirstOrder2D

open Set Filter Topology Metric

/-! ## L16: First-order equations in the plane: characteristics -/

namespace Characteristics

variable {u : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ} {s : ℝ}

/-- [tbnode: ref:cdec1aa925a1df4ced3bdda7] **Chain rule along a plane curve:** if `u` is
differentiable at `(X s, Y s)` and `X' = X'₀`, `Y' = Y'₀` at `s`, then
`(d/ds) u(X s, Y s) = X'₀ u_x + Y'₀ u_y`.

Reuse rationale: this is the parent computation of every characteristic argument in the plane
(constancy along characteristics, the quasilinear principle, slices `x ↦ u(x, y₀)`, Burgers'
characteristics); Mathlib only has the abstract `HasFDerivAt.comp_hasDerivAt`, not the
coordinate form with the partials `fderiv ℝ u p (1, 0)`, `fderiv ℝ u p (0, 1)`.
Source: `PDE/Basics/Transport/CharacteristicsFirstOrder2D.lean` (`hasDerivAt_comp_curve`).
[uses: ] -/
theorem hasDerivAt_comp_curve {X'₀ Y'₀ : ℝ} (hu : DifferentiableAt ℝ u (X s, Y s))
    (hX : HasDerivAt X X'₀ s) (hY : HasDerivAt Y Y'₀ s) :
    HasDerivAt (fun s => u (X s, Y s))
      (X'₀ * fderiv ℝ u (X s, Y s) (1, 0) + Y'₀ * fderiv ℝ u (X s, Y s) (0, 1)) s := by
  have hγ : HasDerivAt (fun s => (X s, Y s)) ((X'₀, Y'₀) : ℝ × ℝ) s := hX.prodMk hY
  have hg := hu.hasFDerivAt.comp_hasDerivAt s hγ
  have hlin : fderiv ℝ u (X s, Y s) (X'₀, Y'₀)
      = X'₀ * fderiv ℝ u (X s, Y s) (1, 0) + Y'₀ * fderiv ℝ u (X s, Y s) (0, 1) := by
    have hsplit : ((X'₀, Y'₀) : ℝ × ℝ) = X'₀ • ((1 : ℝ), (0 : ℝ)) + Y'₀ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin] at hg
  exact hg

/-! ### Graph characteristics of `(1, g)` and escape through the boundary -/

/-- `y` is a **graph characteristic** of the field `(1, g)` in `Ω` over `[a, b]`: the curve
`x ↦ (x, y x)` stays in `Ω` and solves `y' = g(x, y)` on `[a, b]` (one-sided derivatives at the
endpoints).

Encoding: since the first component of the field is `1`, characteristics are graphs over the
`x`-axis, parametrised by `x` itself; only `y` is data. The derivative is taken within
`Icc a b` so that Peano solutions on closed intervals enter without extension, and `Ω` need not
be open. This is the natural carrier of the escape argument for `u_x + g u_y = 0` with merely
continuous `g` (non-unique characteristics). -/
def IsGraphCharacteristicOn (Ω : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (y : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, (x, y x) ∈ Ω ∧ HasDerivWithinAt y (g (x, y x)) (Icc a b) x

/-! ### The constant-coefficient Cauchy problem `a u_x + b u_y = c u`, `u(x, 0) = g(x)` -/

end Characteristics

namespace Characteristics

end Characteristics

namespace Characteristics

end Characteristics

namespace Characteristics

end Characteristics

namespace Characteristics

/-! ### First integrals of the characteristic system -/
/-! ### Cauchy data along a curve; data on a characteristic -/

/-! ### The local Cauchy theorem on open domains -/

end Characteristics

/-! ### The rotation equation `x u_y − y u_x = c u` with data on the positive `y`-axis

Points `p = (x, y)`, `u_x = fderiv ℝ u p (1, 0)`, `u_y = fderiv ℝ u p (0, 1)`; the equation at
`p` is written inline (an equation `… + c u = 0` is this with `−c`), circles as
`(r * cos θ, r * sin θ)`. Adapted from `RotationTransport`
(`PDE/Basics/Transport/RotationTransportPolarCauchy.lean`, `RotationTransportUpperCauchy.lean`). -/

namespace Characteristics

open Real

end Characteristics

namespace Characteristics

open Set

end Characteristics

namespace Characteristics

/-! ### The general integral `F(I₁, I₂) = 0` -/

/-! ### The scaling equation `x u_x + m y u_y = k u`

The characteristic system is `x' = x`, `y' = m y`, `u' = k u`; `y / x^m` and `u / x^k` are
invariants, and away from `x = 0` the general solution is `u = x^k F(y / x^m)`. -/

/-! ### Exponential characteristic curves of diagonal linear fields -/

/-! ### Euler's equation `x u_x + y u_y = k u` with data on the line `y = 1`

Solution `u(x, y) = y^k g(x/y)` on `{y > 0}`. -/

end Characteristics

namespace Characteristics

end Characteristics


namespace Characteristics

/-! ### Planar coordinates -/

end Characteristics

namespace Characteristics

/-! ### Linear equations along characteristics -/

end Characteristics

namespace Characteristics

/-! ### Linear equations with unit `u_x`-coefficient: graph characteristics over the `x`-axis

`u_x + k y u_y + c u = 0` (characteristics `y = η e^{kx}`, label `y e^{−kx}`) and
`u_x + φ'(x) u_y = c u` (characteristics `y = ζ + φ(x) − φ(x₀)`): global Cauchy problems with
explicit characteristics, and the canonical form `V_ξ + c V = 0`. Adapted from the reference
snapshot `PDE/Basics/Transport/` (`CharacteristicChartCanonicalForm2D`,
`ExponentialCharacteristicsLinear2D`, `GraphCharacteristicsLinearSource`). -/

/-! ### The canonical form `V_ξ + c V = 0` -/

/-! ### `u_x + k y u_y + c u = 0`: exponential characteristics `y = η e^{kx}` -/

/-! ### `u_x + φ'(x) u_y = c u`: graph characteristics `y = ζ + φ(x) − φ(x₀)` -/

end Characteristics

end FirstOrder2D

namespace Characteristics

open Set Filter Topology Real

/-! ### Local solutions from a given characteristic flow -/

/-! ### `a u_x + b u_y = c` with data on a non-characteristic line

Data line `r ↦ (x₀ + α r, y₀ + β r)`, transversality determinant `α b − β a ≠ 0` (inline). -/

/-! ### The rotation equation `x u_y − y u_x = c u` with data on the `x`-axis

Circles `(r cos θ, r sin θ)` inline (as in `Library.Characteristics.rotation_eq_exp_mul_of_arc`).
The negative-axis branch `h(−√(x² + y²)) e^{c arctan(y/x)}` is
`rotationBranch (fun r => h (-r)) c` (definitionally), and the lower closed-half-plane branch is
`rotationUpper h (-c)`. -/

/-! ### The inhomogeneous Euler equation `x u_x + y u_y = f` on half-planes -/

end Characteristics

namespace Characteristics

open Set Filter Topology

/-! ### The characteristic field of a quasilinear equation -/

/-! ### `u_x + u_y = −u²`, `u(x, 0) = g(x)` (time `y`; the form `u_t + u_x + u² = 0`) -/

namespace NegQuadraticSource

end NegQuadraticSource

/-! ### `u_x + u_y = u²`, `u(r, −r) = h(r)` (data on the anti-diagonal `y = −x`) -/

namespace QuadraticSourceAntidiagonal

/-- The characteristic label `r = (x − y)/2`: the foot `(r, −r)` on the anti-diagonal of the
characteristic through `(x, y)`.
Reference: `Characteristics.UnitTransportQuadraticSource.Antidiagonal.foot`
(`PDE/Basics/Transport/UnitTransportQuadraticSourceAntidiagonal.lean`). -/
noncomputable def foot (p : ℝ × ℝ) : ℝ := (p.1 - p.2) / 2

end QuadraticSourceAntidiagonal

/-!
### `u_x + u_y = u²`, `u(x, 0) = g(x)` (data on the line `y = 0`)

The `+u²` companion of `NegQuadraticSource` (`u_x + u_y = −u²`, same data line) and of
`QuadraticSourceAntidiagonal` (`+u²`, data on `y = −x`): the characteristic solution
`u(x, y) = g(x − y)/(1 − y g(x − y))`, a classical solution on `{1 − y g(x − y) ≠ 0}`, with the
L16 Fréchet partials `u_x = fderiv ℝ u p (1, 0)`, `u_y = fderiv ℝ u p (0, 1)`. The two
families are bridged by the sign flip `charSol g = −NegQuadraticSource.charSol (−g)`
(`charSol_eq_neg_negQuadraticSource`, `regularSet_eq_negQuadraticSource`).
Reference: `Characteristics.UnitTransportQuadraticSource`
(`PDE/Basics/Transport/UnitTransportQuadraticSource2D.lean`).
-/

namespace QuadraticSource

open Set Filter Topology

/-! #### The determinacy domain `{y > 0, y g(x − y) < 1}` -/

end QuadraticSource

end Characteristics

namespace Characteristics

open Set Filter Topology Real

/-! ### The rotation equation `x u_y − y u_x = c u`: quasilinear form, characteristic circles,
the local Cauchy problem with data on the `x`-axis -/

end Characteristics

namespace Characteristics

open Set Filter Topology

/-! ### The equation `u_x = 0`: solutions depend on `y` only

Convention: `u_x(p) = fderiv ℝ u p (1, 0)`. The characteristics are the horizontal lines, so
solutions on a rectangle `I × J` (`I` an interval) or on `ℝ²` are functions of `y`. -/

namespace XIndependent

end XIndependent

end Characteristics



namespace Characteristics

open Set

/-! ### `a u_x + b u_y = c` with data on a non-characteristic line: regularity and uniqueness -/

/-! ### `u_x + φ'(x) u_y = c u`: the explicit solution and the graph characteristics -/

/-! ### `a u_x + u_y = u³`, `u(x, 0) = g(x)` (`x ∈ I`): characteristic solution and domain -/

namespace CubicSource

end CubicSource


/-! ### `u_t + x u_x = u³`, `u(x, 0) = g(x)`: linear speed, cubic source -/

namespace LinearSpeedCubicSource

open Function Filter Topology

/-- The **label** `ξ = x e^{−t}` of the characteristic `X' = X` (of `u_t + x u_x = …`) through
`p = (x, t)`.
Encoding: a plain function of the point, as `Library.Characteristics.QuadraticSourceAntidiagonal.foot`.
Reference: `Characteristics.LinearSpeedCubicSource.label`
(`PDE/Basics/Transport/LinearSpeedTransportCubicSource1D.lean`, line 63). -/
noncomputable def label (p : ℝ × ℝ) : ℝ := p.1 * Real.exp (-p.2)

/-- [tbnode: ref:e6677f1a3b8c5ae71dd368c5] **The characteristic `s ↦ ξ e^s` has label `ξ`**:
`label (ξ e^s, s) = ξ`.
Reference: `Characteristics.LinearSpeedCubicSource.label_char`
(`PDE/Basics/Transport/LinearSpeedTransportCubicSource1D.lean`, lines 72–73). [uses: label] -/
@[simp] theorem label_char (ξ s : ℝ) : label (ξ * Real.exp s, s) = ξ := by
  simp [label, mul_assoc, ← Real.exp_add]

/-- [tbnode: ref:565a6a0d0099ae08a7bd0014] The **characteristic solution**
`u(x, t) = g(x e^{−t})/√(1 − 2 t g(x e^{−t})²)` of `u_t + x u_x = u³`, `u(x, 0) = g(x)`: the
carried value `g(ξ)/√(1 − 2 s g(ξ)²)` of `U' = U³`
(`Library.ODE.hasDerivAt_div_sqrt_one_sub_two_mul_mul_sq`) on the characteristic
`s ↦ (ξ e^s, s)`, `ξ = x e^{−t}`.
Encoding: a plain function on `ℝ × ℝ` with Mathlib's total `Real.sqrt` and division (junk value
`0` off the domain of determinacy), as `Library.Characteristics.CubicSource.charSol`.
Reference: `Characteristics.LinearSpeedCubicSource.charSol`
(`PDE/Basics/Transport/LinearSpeedTransportCubicSource1D.lean`, line 102). -/
noncomputable def charSol (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  g (label p) / Real.sqrt (1 - 2 * p.2 * g (label p) ^ 2)

/-- [tbnode: ref:244acd18580ce202e508d867] **Initial condition**: `u(x, 0) = g(x)`.
Reference: `Characteristics.LinearSpeedCubicSource.charSol_init`
(`PDE/Basics/Transport/LinearSpeedTransportCubicSource1D.lean`, lines 109–110).
[uses: charSol, label] -/
@[simp] theorem charSol_init (g : ℝ → ℝ) (x : ℝ) : charSol g (x, 0) = g x := by
  simp [charSol, label]

end LinearSpeedCubicSource

/-! ### `u_x + φ'(x) u_y = c(u)`: the first integral `G(u) − x` -/

end Characteristics

namespace Characteristics

open Set Filter Topology

/-! ### The parabola data curve; particular plus homogeneous solutions -/

/-! ### Continuous solutions differentiable in the characteristic direction -/

/-- A **continuous solution differentiable in the characteristic direction** near `p₀` of
`a u_x + b u_y = c(p, u)`, for a characteristic flow `flow` of the field `(a, b)`: `u` is
continuous on an open set `V ∋ p₀` and, for every `p ∈ V`, `t ↦ u (flow p t)` has derivative
`c(p, u p)` at `t = 0` (the ODE along the characteristic through `p`).

Encoding: only the source `c` enters; the field `(a, b)` enters through `flow` (a family of
curves with `flow p 0 = p` and velocity `(a, b)` at `t = 0`, e.g. the explicit flow of a
`u`-independent field). This is the solution notion of the local Cauchy problem with merely
continuous data, which has no classical `C¹` solution in general; classical solutions are
characteristic solutions by `isLocalCharSolution_of_differentiableOn`. The open set is
existential (germ at `p₀`), matching the local `C¹` solutions of `quasilinear_localCauchy`.
Reference: `Characteristics.QuasilinearFirstOrder2D.IsLocalCharSolution`
(`PDE/Basics/Transport/ContinuousCharacteristicSolution2D.lean`, lines 32–38). -/
def IsLocalCharSolution (c : ℝ × ℝ → ℝ → ℝ) (flow : ℝ × ℝ → ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ)
    (p₀ : ℝ × ℝ) : Prop :=
  ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p₀ ∈ V ∧ ContinuousOn u V ∧
    ∀ p ∈ V, HasDerivAt (fun t => u (flow p t)) (c p (u p)) 0

/-- [tbnode: ref:8a475e12c9422084f81db93d] **Uniqueness of characteristic solutions.** Let
`Ψ (s, t)` be characteristic coordinates near `(s₀, 0)`: `Ψ (s, 0) = γ s` for `s` near `s₀`,
`Ψ` maps the neighbourhood filter of `(s₀, 0)` onto that of `p₀`, and the group law
`flow (Ψ (s, t)) τ = Ψ (s, t + τ)` holds near `(s₀, 0)`; let `c(p, ·)` be `K`-Lipschitz for `p`
near `p₀`. If `u, v` are continuous solutions differentiable in the characteristic direction
near `p₀` with `u (γ s) = v (γ s)` for `s` near `s₀`, then `u = v` near `p₀`.
Reference: `Characteristics.QuasilinearFirstOrder2D.IsLocalCharSolution.eventuallyEq`
(`PDE/Basics/Transport/ContinuousCharacteristicSolution2D.lean`, lines 119–191).
[uses: IsLocalCharSolution] -/
theorem IsLocalCharSolution.eventuallyEq {c : ℝ × ℝ → ℝ → ℝ} {flow : ℝ × ℝ → ℝ → ℝ × ℝ}
    {Ψ : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {s₀ : ℝ} {p₀ : ℝ × ℝ} {K : ℝ}
    (hΨγ : ∀ᶠ s in 𝓝 s₀, Ψ (s, 0) = γ s) (hmap : map Ψ (𝓝 (s₀, (0 : ℝ))) = 𝓝 p₀)
    (hgroup : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), ∀ᶠ τ in 𝓝 (0 : ℝ), flow (Ψ q) τ = Ψ (q.1, q.2 + τ))
    (hlip : ∀ᶠ p in 𝓝 p₀, ∀ z z', |c p z - c p z'| ≤ K * |z - z'|)
    {u v : ℝ × ℝ → ℝ} (hu : IsLocalCharSolution c flow u p₀)
    (hv : IsLocalCharSolution c flow v p₀) (hdata : ∀ᶠ s in 𝓝 s₀, u (γ s) = v (γ s)) :
    u =ᶠ[𝓝 p₀] v := by
  obtain ⟨Vu, hVu, hpu, -, hu'⟩ := hu
  obtain ⟨Vv, hVv, hpv, -, hv'⟩ := hv
  have hΨc : Tendsto Ψ (𝓝 (s₀, (0 : ℝ))) (𝓝 p₀) := hmap.le
  have hVmem : ∀ᶠ p in 𝓝 p₀, p ∈ Vu ∩ Vv := (hVu.inter hVv).mem_nhds ⟨hpu, hpv⟩
  have h1 : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), Ψ q ∈ Vu ∩ Vv ∧
      ∀ z z', |c (Ψ q) z - c (Ψ q) z'| ≤ K * |z - z'| :=
    hΨc.eventually (hVmem.and hlip)
  have h2 : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), Ψ (q.1, 0) = γ q.1 ∧ u (γ q.1) = v (γ q.1) :=
    (continuousAt_fst (p := (s₀, (0 : ℝ)))).eventually (hΨγ.and hdata)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (hgroup.and h2))
  have hmem : Ψ '' Metric.ball (s₀, (0 : ℝ)) δ ∈ 𝓝 p₀ := by
    rw [← hmap]; exact image_mem_map (Metric.ball_mem_nhds _ hδ)
  refine Filter.mem_of_superset hmem ?_
  rintro p ⟨q, hq, rfl⟩
  have hq' : max |q.1 - s₀| |q.2| < δ := by
    have := hq
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at this
    exact this
  have hdist : ∀ t, |t| < δ → dist (q.1, t) (s₀, (0 : ℝ)) < δ := by
    intro t ht
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (lt_of_le_of_lt (le_max_left _ _) hq') ht
  have hshift : ∀ (w : ℝ × ℝ → ℝ) (t d : ℝ),
      HasDerivAt (fun τ => w (Ψ (q.1, t + τ))) d 0 →
        HasDerivAt (fun t => w (Ψ (q.1, t))) d t := by
    intro w t d hw
    have hw' : HasDerivAt (fun τ => w (Ψ (q.1, t + τ))) d (t - t) := by rwa [sub_self]
    have := hw'.comp_sub_const t t
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    show w (Ψ (q.1, x)) = w (Ψ (q.1, t + (x - t)))
    rw [add_sub_cancel]
  have hderiv : ∀ w : ℝ × ℝ → ℝ, (∀ p ∈ Vu ∩ Vv, HasDerivAt (fun t => w (flow p t)) (c p (w p)) 0) →
      ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => w (Ψ (q.1, t))) (c (Ψ (q.1, t)) (w (Ψ (q.1, t)))) t := by
    intro w hw t ht
    obtain ⟨⟨hV, -⟩, hgr, -⟩ := hball (hdist t (abs_lt.mpr ht))
    have hw1 := hw _ hV
    have heq : (fun τ => w (Ψ (q.1, t + τ))) =ᶠ[𝓝 (0 : ℝ)]
        fun τ => w (flow (Ψ (q.1, t)) τ) := by
      filter_upwards [hgr] with τ hτ
      exact (congrArg w hτ).symm
    exact hshift w t _ (hw1.congr_of_eventuallyEq heq)
  have hK : 0 ≤ K := by
    obtain ⟨⟨-, hK⟩, -, -⟩ := hball (hdist 0 (by rw [abs_zero]; exact hδ))
    have := hK 1 0
    norm_num at this
    exact (abs_nonneg _).trans this
  have hlipW : ∀ t ∈ Ioo (-δ) δ,
      LipschitzOnWith (Real.toNNReal K) (fun z => c (Ψ (q.1, t)) z) univ := by
    intro t ht
    obtain ⟨⟨-, hK'⟩, -, -⟩ := hball (hdist t (abs_lt.mpr ht))
    refine LipschitzOnWith.of_dist_le_mul fun z _ z' _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal K hK]
    exact hK' z z'
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have heq0 : u (Ψ (q.1, 0)) = v (Ψ (q.1, 0)) := by
    obtain ⟨-, -, hγ, hd⟩ := hball (hdist 0 (by rw [abs_zero]; exact hδ))
    rw [hγ, hd]
  have hmain := ODE_solution_unique_of_mem_Ioo (v := fun t z => c (Ψ (q.1, t)) z)
    (s := fun _ => univ) hlipW h0mem
    (fun t ht => ⟨hderiv u (fun p hp => hu' p hp.1) t ht, mem_univ _⟩)
    (fun t ht => ⟨hderiv v (fun p hp => hv' p hp.2) t ht, mem_univ _⟩) heq0
  have hq2 : q.2 ∈ Ioo (-δ) δ := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hq')
  have := hmain hq2
  simp only [Prod.mk.eta] at this
  exact this

end Characteristics


section FirstOrder2D

open Set Filter Topology Metric

/-! ## L17: Burgers' equation: characteristic lines and entire solutions -/

namespace Burgers

variable {f : ℝ × ℝ → ℝ}

/-! ### The unit-source equation `u_y + u u_x = 1`: explicit characteristics -/

namespace UnitSource

namespace HalfDiagonal

/-! ### The data `u(r, r) = r/2`: explicit solution, determinacy region, focal point -/

end HalfDiagonal

end UnitSource

end Burgers

end FirstOrder2D


namespace Burgers

open Set Function Filter Topology

/-! ### The multiple-valued region -/

/-! ### The characteristic solution up to the breaking time -/

end Burgers

namespace ConservationLaw

open Set Function Filter Topology

end ConservationLaw

section CharacteristicStripND

open Set InnerProductSpace
open scoped RealInnerProductSpace

/-! ## L18: The characteristic system of a fully nonlinear first-order equation in `ℝⁿ` -/

namespace Characteristics

/-! ### Linear algebra of block derivatives -/

/-! ### The characteristic system and the conservation of `F` -/

variable {n : ℕ}

/-! ### The noncharacteristic condition -/

section Noncharacteristic

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end InnerProduct

end Noncharacteristic

end Characteristics

namespace Characteristics

/-! ### Quasilinear equations on a normed space -/

end Characteristics

namespace Characteristics

section IntegralCurvesLevelSets

open Filter Topology

/-! ### Integral curves of a vector field and the level sets of a function -/

section IntegralCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end IntegralCurves

section LevelSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end LevelSets

end IntegralCurvesLevelSets

end Characteristics

namespace Characteristics

/-! ### Gradient-only equations -/

open Filter Topology

end Characteristics


namespace Characteristics

open Filter Topology

variable {n : ℕ}

end Characteristics

end CharacteristicStripND

namespace Characteristics

end Characteristics

end Library
