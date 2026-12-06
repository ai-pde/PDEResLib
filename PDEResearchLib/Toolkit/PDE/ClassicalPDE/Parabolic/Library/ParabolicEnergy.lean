import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.NeumannProblem
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.InteriorCutoffs
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatMaximumPrinciple.Library.HeatMaximumPrinciple
import PDEResearchLib.Toolkit.ODE.Library.ODEMethods
import PDEResearchLib.Toolkit.Calculus.Library.SliceDerivatives
import PDEResearchLib.Toolkit.MeasureTheory.Library.LocalConstancy
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus

/-! ## L79: Energy methods for parabolic equations on bounded domains: time derivatives and continuity of space integrals, energy identities, adjoint dynamics -/

/-!
# Energy methods for parabolic equations on bounded domains

For a bounded open set `Ω` of a finite-dimensional real inner product space `E` and a function
`u : E → ℝ → ℝ`, `u x t`, of space and time:

* `Parabolic.hasDerivAt_integral_mul_Icc`: `d/dt ∫_Ω u v = ∫_Ω (u_t v + u v_t)` for `u, v`
  jointly `C¹` on `O × [0,T]`, `O ⊇ Ω̄` open, at every `t ∈ (0,T)`; and its square form
  `Parabolic.hasDerivAt_integral_sq_Icc`, `d/dt ∫_Ω u² = 2∫_Ω u u_t` (the first step of every
  energy method);
* continuity in time of the energy `t ↦ ∫_Ω u(·,t)²` and of the dissipation
  `t ↦ ∫_Ω ‖∇u(·,t)‖²` up to `t = 0` (`continuousOn_integral_sq_Ici`, `continuousOn_integral_sq_Icc`,
  `continuousOn_integral_norm_gradient_sq_Ici`, `intervalIntegrable_integral_norm_gradient_sq`);
* `Parabolic.NeumannHeat.energy_identity_of_contDiffOn_cylinder` (and `…_initial`): the energy
  identity `∫_Ω u(·,T)² + 2∫₀ᵀ∫_Ω ‖∇u‖² = ∫_Ω u(·,0)²` for the Neumann heat equation on a bounded
  connected `C¹` domain of `EN m`, every dimension;
* `Parabolic.adjoint_dynamics_dir`: adjoint dynamics (Evans §7.1, Problem 3) for the
  divergence-form operator `Library.Elliptic.divFormOpDir` and its formal adjoint
  `Library.Elliptic.divFormAdjointDir` (L39), without boundary regularity.

**Encoding.** Space–time regularity "`u ∈ Cᵏ(Ω̄ × [0,T])`" is `ContDiffOn ℝ k (Function.uncurry u)
(O ×ˢ Icc 0 T)` (equivalently `fun p : E × ℝ => u p.1 p.2`) for an open `O ⊇ closure Ω`, the
convention of the reference adjoint-dynamics module; "`u ∈ Cᵏ(Ω̄ × [0,∞))`" is either the same on
`O ×ˢ Ici 0`, or `ContDiffOn` on an open `W ⊆ E × ℝ` containing `closure Ω ×ˢ Ici 0` (the
reference Neumann-heat convention); by the tube lemma (`generalized_tube_lemma`) the latter gives
the former on every `O ×ˢ Icc 0 T`. Time derivatives are `deriv (u x) t` (or `HasDerivAt (u x) _ t`
in hypotheses), the spatial gradient and Laplacian of the time slice are Mathlib's
`gradient (fun y => u y t) x` and `Δ (fun y => u y t) x`. Energies are written out as integrals;
no energy functional is named.
-/

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- [tbnode: ref:7cebb1f2e8babfd8b0abe878] **Continuity of a parameter integral** `τ ↦ ∫_K f(x,τ) dμ(x)` on a compact parameter set
`I`, for `f` jointly continuous on `K' × I` with `K ⊆ K'` compact and `μ K < ∞` (dominated
convergence with a constant bound).
Reuse rationale: the basic continuity-in-time step of every energy method on bounded domains
(energies, dissipations, `∫_Ω u v`); Mathlib's `continuous_parametric_integral_of_continuous`
needs global continuity. Adapted from the B1 port
`Library.Parabolic.continuousOn_setIntegral_of_continuousOn` (`Contrib/B1/EllipticForms.lean`,
reference `PDE/Equations/Parabolic/DynamicBoundaryEnergy.lean`), generalised from `EN m` to any
topological measure space. -/
theorem continuousOn_setIntegral_of_continuousOn_prod {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {K K' : Set X}
    (hK' : IsCompact K') (hKK' : K ⊆ K') (hKm : MeasurableSet K) (hμK : μ K < ⊤)
    {f : X → ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hcont : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (K' ×ˢ I)) :
    ContinuousOn (fun τ => ∫ x in K, f x τ ∂μ) I := by
  obtain ⟨M, hM⟩ := (hK'.prod hI).exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hμK.ne
  refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro τ hτ
    exact (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hKK' hx, hτ⟩).aestronglyMeasurable hKm
  · intro τ hτ
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact hM (x, τ) ⟨hKK' hx, hτ⟩
  · filter_upwards [ae_restrict_mem hKm] with x hx
    exact hcont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hKK' hx, hτ⟩

end Parabolic

end

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Parabolic

namespace NeumannHeat

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m} {u : EN m → ℝ → ℝ}

end NeumannHeat

end Parabolic

end

end Library

/-! ### Differentiating `∫_Ω u(·,t) φ` in time for `u ∈ C¹(Ω̄ × [0,T])`

`Parabolic.hasDerivAt_integral_mul_Icc` needs `C¹` on an open neighbourhood of `Ω̄ × [0,T]`;
the textbook classes (`u ∈ C¹(Ω̄ × [0,T])`) give regularity only on the closed cylinder.
-/

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end Library

/-! ### Backward uniqueness for the Dirichlet heat equation by log-convexity of the energy

For `w` solving `w_t = Δw` in `Ω × (0,T)` with `w = 0` on `∂Ω × (0,T)`, the energy
`H(t) = ∫_Ω w²`, the dissipation `D(t) = ∫_Ω |∇w|²` and `Q(t) = ∫_Ω (Δw)²` satisfy
`H' = −2D`, `D' = −2Q` and `D² ≤ HQ`, so `log H` is convex and `H(T) = 0` forces `H ≡ 0`.
The Green identities with a factor vanishing on `∂Ω` are the frontier-vanishing ones of L45, so
no boundary regularity is needed. -/

section

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Library

namespace Parabolic

/-- [tbnode: ref:d993131bb6843189771b20c4] **Differentiating a parameter set integral under joint continuity on a compact cylinder**:
let `K ⊆ K'` with `K'` compact, `K` measurable of finite measure, and `f, f' : X → ℝ → ℝ` jointly
continuous on `K' × [t − δ, t + δ]` (`δ > 0`) with `∂_τ f(x, τ) = f'(x, τ)` for `x ∈ K`,
`τ ∈ (t − δ, t + δ)`. Then `τ ↦ ∫_K f(x, τ) dμ` has derivative `∫_K f'(x, t) dμ` at `t`.

The derivative companion of `continuousOn_setIntegral_of_continuousOn_prod`: the step
`d/dt ∫_Ω e(x,t) dx = ∫_Ω ∂ₜe(x,t) dx` of energy methods for any energy density (`w²`, `‖∇w‖²`,
`w v`, …) whose time derivative is jointly continuous, without the `C¹(O × [0,T])` packaging of
`hasDerivAt_integral_mul_Icc`.
Source: `hasDerivAt_setIntegral_of_continuousOn`
(`PDE/Background/CalculusMeasureTheory/ParametricSetIntegral.lean`). -/
theorem hasDerivAt_setIntegral_of_continuousOn_prod {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {K K' : Set X}
    (hK' : IsCompact K') (hKK' : K ⊆ K') (hKm : MeasurableSet K) (hμK : μ K < ⊤)
    {f f' : X → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hcont' : ContinuousOn (fun p : X × ℝ => f' p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hderiv : ∀ x ∈ K, ∀ τ ∈ Ioo (t - δ) (t + δ), HasDerivAt (f x) (f' x τ) τ) :
    HasDerivAt (fun τ => ∫ x in K, f x τ ∂μ) (∫ x in K, f' x t ∂μ) t := by
  have hs_mem : Ioo (t - δ) (t + δ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hKI : IsCompact (K' ×ˢ Icc (t - δ) (t + δ)) := hK'.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hKI.exists_bound_of_continuousOn hcont'
  obtain ⟨M₀, hM₀⟩ := hKI.exists_bound_of_continuousOn hcont
  have hslice : ∀ τ ∈ Icc (t - δ) (t + δ), ContinuousOn (fun x => f x τ) K := fun τ hτ =>
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hKK' hx, hτ⟩
  have hslice' : ∀ τ ∈ Icc (t - δ) (t + δ), ContinuousOn (fun x => f' x τ) K := fun τ hτ =>
    hcont'.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hKK' hx, hτ⟩
  haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hμK.ne
  have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => f x τ) (F' := fun τ x => f' x τ) (bound := fun _ => M)
    (μ := μ.restrict K) hs_mem
    (by
      filter_upwards [hs_mem] with τ hτ
      exact (hslice τ (Ioo_subset_Icc_self hτ)).aestronglyMeasurable hKm)
    (by
      refine Integrable.of_bound ((hslice t htI).aestronglyMeasurable hKm) M₀ ?_
      filter_upwards [ae_restrict_mem hKm] with x hx
      exact hM₀ (x, t) ⟨hKK' hx, htI⟩)
    ((hslice' t htI).aestronglyMeasurable hKm)
    (by
      filter_upwards [ae_restrict_mem hKm] with x hx τ hτ
      exact hM (x, τ) ⟨hKK' hx, Ioo_subset_Icc_self hτ⟩)
    (integrable_const M)
    (by
      filter_upwards [ae_restrict_mem hKm] with x hx τ hτ
      exact hderiv x hx τ hτ)
  exact key.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end Library

end

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Parabolic

end Parabolic

end

end Library

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Parabolic

end Parabolic

end

end Library

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Parabolic

end Parabolic

end

end Library

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal

namespace Parabolic

end Parabolic

end Library

namespace Library

/-! ### Energy methods for `w_t = Δw − q w` with Robin/Neumann data, every dimension

On a bounded open `Ω ⊆ EN m` (`n = m + 1 ≥ 1`, no connectedness) with `C¹` boundary and outward
unit normal field `ν`: the dissipation law, energy decay and uniqueness for
`w_t = Δw − q(x,t) w`, `∂_νw = −βw`, the integrated energy identity with boundary flux, and their
Neumann (`NeumannHeat.*`) and Robin (`RobinHeat.*`) instances; then the zero-Dirichlet energy
constancy and uniqueness on a general finite-dimensional `E`.

Classical class on `Ω̄ × [0,T]`: time slices `u(·,t)`, `t ∈ (0,T)`, `C²` on an open `O ⊇ Ω̄`;
`u` continuous on `closure Ω ×ˢ Icc 0 T`; `Δ(u(·,t))(x)` continuous on `closure Ω ×ˢ Ioo 0 T`;
the equation as `HasDerivAt (u x) (…) t`. The normal derivative is
`⟪gradient (fun y => u y t) x, ν x⟫`, the surface measure `μHE[m]` on `frontier Ω`. -/

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Parabolic

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

namespace NeumannHeat

end NeumannHeat

namespace RobinHeat

variable {O : Set (EN m)} {u : EN m → ℝ → ℝ}

end RobinHeat

end Parabolic

end

/-! ### Zero-Dirichlet energy method on a general finite-dimensional space

The Dirichlet statements need neither boundary regularity, an outward normal, nor the model
space `EN m`: the boundary term of Green's identity vanishes because `u(·,t) = 0` on `∂Ω`
(`Library.Cutoff.integral_mul_laplacian_eq_neg_of_frontier_zero`, packaged as the Library's
`Library.Parabolic.hasDerivAt_integral_sq_of_heat_dirichlet`). So they are
stated on any finite-dimensional real inner product space `E`, with `Ω` only bounded and open;
`ℝⁿ = EN m` is the instance `E := EN m`. They do not go through the `C¹`-boundary flux identity
`energy_identity_flux_of_contDiffOn_prod_Icc`. -/

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

end Library

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

end Library

/-!
### Space–time integrals over cylinders; the Dirichlet heat energy estimate with a source

* `Library.Parabolic.setIntegral_prod_eq_integral_integral` — Fubini on a cylinder `B × I` with
  time outside: `∫_{B × I} f = ∫_I ∫_B f(x, t) dx dt`;
* `Library.Parabolic.sqrt_integral_sq_add_le_of_heat_dirichlet_source` — the energy estimate
  `‖u(t)‖_{L²} + ‖u‖_{L²(0,T;H¹)} ≤ C(T) (‖f‖_{L²(0,T;L²)} + ‖g‖_{L²})` for
  `u_t − Δu = f`, `u = 0` on `∂Ω`, `u(·, 0) = g`, on any bounded open set.
-/

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

end Library

/-!
### Set integrals of solutions regular for `t > 0`; the heat flux balance in every dimension

Differentiation of `t ↦ ∫_K u(x,t) dμ` for `u` jointly `C¹` on `E × (0,∞)`, continuity on
`[0,∞)` for `u` jointly continuous on `E × [0,∞)` (`K` measurable of finite measure inside a
compact set), and `d/dt ∫_Ω u(·,t) = ∫_{∂Ω} ⟪∇u(·,t), ν⟫ dS` for `C²` heat solutions on bounded
`C¹` domains `Ω ⊆ EN m`, every `m`.
-/

namespace Library

namespace Parabolic

open Real Set MeasureTheory intervalIntegral Filter Topology

end Parabolic

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Parabolic

variable {m : ℕ} {Ω O : Set (EN m)} {ν : EN m → EN m} {u : EN m → ℝ → ℝ}

end Parabolic

end

end Library


namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

end Library


/-!
# Monotonicity of the `L²` and Dirichlet energies of the heat equation

For `u ∈ C²(Ω̄ × [0,∞))` — read, as in the Library's Neumann energy identity
`Library.Parabolic.NeumannHeat.energy_identity_of_contDiffOn_cylinder`, as "`(x,t) ↦ u x t` is
`C²` on an open `W ⊆ E × ℝ` containing `closure Ω ×ˢ Ici 0`" — solving `u_t = Δu` in
`Ω × (0,∞)`:

* the equation-free time derivative of the gradient energy,
  `d/dt ∫_Ω ‖∇ₓu‖² = 2∫_Ω ⟪∇ₓu, ∇ₓu_t⟫`, for any `u` jointly `C²` near `Ω̄ × {t}`
  (`hasDerivAt_integral_norm_gradient_sq`; equation and boundary condition are the caller's
  substitution);
* Dirichlet data (`u = 0` on `∂Ω × (0,∞)`), any bounded open `Ω` in a finite-dimensional real
  inner product space, no boundary regularity: `t ↦ ∫_Ω u²` and `t ↦ ∫_Ω ‖∇ₓu‖²` are
  nonincreasing on `[0,∞)`, with `d/dt ∫_Ω ‖∇ₓu‖² = −2∫_Ω u_t²`; and the `L²` decrease on a
  window `[0,T]` under classical (closure-continuity) hypotheses only
  (`DirichletHeat.energy_antitoneOn_Icc_of_classical`);
* Neumann data (`⟪∇ₓu, ν⟫ = 0` on `∂Ω`), `Ω ⊆ EN m` with `C¹` boundary, every `m`:
  `d/dt ∫_Ω ‖∇ₓu‖² = −2∫_Ω u_t²` (local in time) and monotonicity on `[0,∞)`;
* the ball energy derivative `d/dt ∫_{B(c,R)} v² = 2∫_{B(c,R)} v Δv` used by whole-space energy
  arguments.

The `L²`-energy statements reuse the Library's
`Library.Parabolic.hasDerivAt_integral_sq_of_heat_dirichlet` (local-in-time Dirichlet energy
derivative) and `Library.Parabolic.continuousOn_integral_sq_Icc`; both gradient dissipation
statements (Dirichlet, Neumann) are `hasDerivAt_integral_norm_gradient_sq` plus the respective
Green identity plus `Δu = u_t`.
-/

namespace Library

open MeasureTheory Set Bornology Filter Topology Metric
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace DirichletHeat

end DirichletHeat

namespace NeumannHeat

open GeneralizedDivergenceStandalone

end NeumannHeat

end Parabolic

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory Bornology
open scoped Laplacian ContDiff RealInnerProductSpace
open GeneralizedDivergenceStandalone

namespace Parabolic

variable {m : ℕ}


end Parabolic

end

end Library

/-! ## L235: Energy estimates on the line for heat equations with a gradient nonlinearity -/

namespace Library

namespace Parabolic

open MeasureTheory Filter Topology Set

end Parabolic

end Library

/-! ## L479: Energy method for semilinear heat equations `u_t − Δu + f(u) = 0` on the whole space with compactly supported slices -/

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace Laplacian

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Classical solution of `u_t − Δu + f(u) = 0` on `E × (0,∞)` with compactly supported slices,
locally uniformly in time**: `u` is jointly `C²` on `E × (0,∞)`, continuous on `E × [0,∞)`,
solves `u_t − Δu + f(u) = 0` for `t > 0` (Mathlib's `Δ` of the slice, `u_t = deriv (u x) t`),
and for every `T` the supports of the slices `u(·,t)`, `t ∈ [0,T]`, lie in one compact set.
The nonlinearity `f : ℝ → ℝ` is a parameter with no hypothesis (`f(u) = u³` is the cubic
absorption problem; signs such as `r f(r) ≥ 0` are hypotheses of the theorems that use them), and
the initial datum is not part of the class. Enter with
`IsCompactSupportSemilinearHeatSolution.of_contDiffOn` or the anonymous constructor.
Reference: `Parabolic.IsCubicHeatSolution`
(`PDE/Equations/Parabolic/SemilinearHeatEnergyWholeSpace.lean`, lines 37–47; cubic, zero data,
radius form of the support condition). -/
structure IsCompactSupportSemilinearHeatSolution (f : ℝ → ℝ) (u : E → ℝ → ℝ) : Prop where
  /-- `u` is jointly `C²` on `E × (0,∞)`. -/
  contDiffOn : ContDiffOn ℝ 2 (fun p : E × ℝ => u p.1 p.2) (univ ×ˢ Ioi 0)
  /-- `u` is jointly continuous on `E × [0,∞)`. -/
  continuousOn : ContinuousOn (fun p : E × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)
  /-- The equation `u_t − Δu + f(u) = 0` for `t > 0`. -/
  heat : ∀ x t, 0 < t → deriv (u x) t - Δ (fun y => u y t) x + f (u x t) = 0
  /-- On every `[0,T]` the slices are supported in one compact set. -/
  support : ∀ T : ℝ, ∃ K : Set E, IsCompact K ∧
    ∀ t ∈ Icc 0 T, Function.support (fun x => u x t) ⊆ K

variable [MeasurableSpace E] [BorelSpace E]

end Parabolic

end

end Library
