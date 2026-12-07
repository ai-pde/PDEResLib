import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinUniqueness
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.NeumannEnergy

/-!
# The classical Robin problem `Δu = f` in `Ω`, `∂_νu + βu = g` on `∂Ω` in `ℝⁿ`

Classical solutions of the Robin boundary-value problem

    Δu = f in Ω,   ∂u/∂ν + β u = g on ∂Ω,   β > 0,

on a bounded open set `Ω` of a finite-dimensional real inner product space `E` (Mathlib's
Laplacian `Δ`, surface measure `PDEResLib.boundaryMeasure Ω`), and the first step of the
variational existence proof.

* `IsClassicalSolution Ω β f g u` — `u` is `C²` on *some* open neighbourhood of `closure Ω`
  (the neighbourhood is part of the predicate, so that two solutions may come with different
  neighbourhoods), `Δu = f` on `Ω`, `⟪∇u, ν⟫ + βu = g` on `∂Ω` with `ν = outwardNormal Ω`.
* `IsClassicalSolution.eqOn_closure` — **uniqueness** on a connected `C¹` domain for `β > 0`
  (Green's first identity for the difference: `∫_Ω |∇w|² + β ∫_{∂Ω} w² = 0`), via
  `IsPoissonRobinSolution.unique`.
* `weak_identity` — **the weak formulation satisfied by a classical solution**: for every test
  function `v ∈ C¹` near `closure Ω`,

      ∫_Ω ∇u·∇v + β ∫_{∂Ω} u v dS = −∫_Ω f v + ∫_{∂Ω} g v dS,

  obtained by multiplying `Δu = f` by `v`, integrating by parts (Green's first identity) and
  inserting `∂_νu = g − βu`. This is the bilinear form / right-hand side pair
  `a(u,v) = ∫∇u·∇v + β∫_{∂Ω}uv`, `L(v) = −∫fv + ∫_{∂Ω}gv` of the Lax–Milgram approach.
* `ClassicalExistence E` — the **existence statement** for smooth data on a bounded connected
  domain with smooth boundary, recorded as a named proposition (its proof — trace theorem,
  trace-Poincaré inequality, Lax–Milgram in `H¹(Ω)` and elliptic regularity for the Robin
  problem up to a smooth boundary — is not yet available in the library; see
  `exists_unique_of_classicalExistence` for what it yields).
* `exists_unique_of_classicalExistence` — existence plus uniqueness on `closure Ω`, conditional
  on `ClassicalExistence E`.
-/

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace Elliptic.Robin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- **Classical solution of the Robin problem** `Δu = f` in `Ω`, `⟪∇u, ν⟫ + βu = g` on `∂Ω`,
`ν = PDEResLib.outwardNormal Ω` the outward unit normal:
`u` is `C²` on some open neighbourhood of `closure Ω` (hence `u ∈ C²(Ω̄)`, in particular
`u ∈ C²(Ω) ∩ C⁰(Ω̄)` with a well-defined normal derivative on `∂Ω`), and satisfies the equation
pointwise in `Ω` and the boundary condition pointwise on `∂Ω = frontier Ω`. -/
structure IsClassicalSolution (Ω : Set E) (β : ℝ) (f g u : E → ℝ) : Prop where
  /-- There exists `O : Set E` such that `O` is open and the closure of `Ω` is contained in `O`
  and `u` is twice continuously differentiable on `O`. -/
  smooth : ∃ O : Set E, IsOpen O ∧ closure Ω ⊆ O ∧ ContDiffOn ℝ 2 u O
  /-- For every `x ∈ Ω`, `Δ u x` equals `f x`. -/
  pde : ∀ x ∈ Ω, Δ u x = f x
  /-- For every `x ∈ frontier Ω`, `⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ + β * u x` equals
  `g x`. -/
  bc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ + β * u x = g x

/-- A classical solution which is `C²` on `O` is a `IsPoissonRobinSolution` on `O`. -/
theorem IsClassicalSolution.toPoissonRobin {β : ℝ} {f g u : E → ℝ}
    (h : IsClassicalSolution Ω β f g u) {O : Set E} (hu : ContDiffOn ℝ 2 u O) :
    IsPoissonRobinSolution Ω O β f g u where
  smooth := hu
  pde := h.pde
  bc := fun x hx => by have := h.bc x hx; linarith

/-- Conversely, a `IsPoissonRobinSolution` on an open neighbourhood of `closure Ω` is a classical
solution. -/
theorem IsPoissonRobinSolution.toClassical {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {β : ℝ} {f g u : E → ℝ} (h : IsPoissonRobinSolution Ω O β f g u) :
    IsClassicalSolution Ω β f g u where
  smooth := ⟨O, hO, hΩO, h.smooth⟩
  pde := h.pde
  bc := fun x hx => by have := h.bc x hx; linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness**: two classical solutions of the Robin problem (`β > 0`) on a bounded connected
open `C¹` domain coincide on `closure Ω`. The two solutions may be `C²` on different
neighbourhoods of `closure Ω`; the energy argument runs on their intersection. -/
theorem IsClassicalSolution.eqOn_closure [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hconn : IsPreconnected Ω) (hC1 : PDEResLib.HasCkBoundary 1 Ω) {β : ℝ} (hβ : 0 < β)
    {f g u₁ u₂ : E → ℝ}
    (h₁ : IsClassicalSolution Ω β f g u₁) (h₂ : IsClassicalSolution Ω β f g u₂) :
    EqOn u₁ u₂ (closure Ω) := by
  obtain ⟨O₁, hO₁, hΩO₁, hu₁⟩ := h₁.smooth
  obtain ⟨O₂, hO₂, hΩO₂, hu₂⟩ := h₂.smooth
  have hO : IsOpen (O₁ ∩ O₂) := hO₁.inter hO₂
  have hΩO : closure Ω ⊆ O₁ ∩ O₂ := subset_inter hΩO₁ hΩO₂
  exact IsPoissonRobinSolution.unique hΩ hb hconn hC1 hO hΩO hβ
    (h₁.toPoissonRobin (hu₁.mono inter_subset_left))
    (h₂.toPoissonRobin (hu₂.mono inter_subset_right))

/-! ### The weak formulation satisfied by a classical solution -/

/-- **Weak Robin identity.** Let `u ∈ C²(O)` with `O ⊇ closure Ω` open solve `Δu = f` in `Ω` and
`⟪∇u, ν⟫ + βu = g` on `∂Ω` (`ν = outwardNormal Ω`), with `g` continuous on `∂Ω`. Then for every
`v ∈ C¹(O)`

    ∫_Ω ⟪∇u, ∇v⟫ + β ∫_{∂Ω} u v dS = −∫_Ω f v + ∫_{∂Ω} g v dS.

Proof: Green's first identity `∫_Ω (v Δu + ⟪∇v, ∇u⟫) = ∫_{∂Ω} v ⟪∇u, ν⟫` with `Δu = f` on `Ω`
and `⟪∇u, ν⟫ = g − βu` on `∂Ω`. -/
theorem weak_identity (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : PDEResLib.HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {β : ℝ} {f g u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hpde : ∀ x ∈ Ω, Δ u x = f x)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ + β * u x = g x)
    (hg : ContinuousOn g (frontier Ω)) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v O) :
    (∫ x in Ω, ⟪gradient u x, gradient v x⟫) + β * ∫ x, u x * v x ∂PDEResLib.boundaryMeasure Ω
      = -(∫ x in Ω, f x * v x) + ∫ x, g x * v x ∂PDEResLib.boundaryMeasure Ω := by
  have hfr : frontier Ω ⊆ O := frontier_subset_closure.trans hΩO
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO hv hu
  -- continuity of the ingredients on `O`
  have hvC : ContinuousOn v O := hv.continuousOn
  have huC : ContinuousOn u O := hu.continuousOn
  have hlapC : ContinuousOn (Δ u) O := hu.continuousOn_laplacian hO
  have hgradu : ContinuousOn (fun y => gradient u y) O :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hgradv : ContinuousOn (fun y => gradient v y) O :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen hO le_rfl)
  -- the bulk integral: split and insert `Δu = f`
  have hI₁ : IntegrableOn (fun x => v x * Δ u x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hvC.mul hlapC)
  have hI₂ : IntegrableOn (fun x => ⟪gradient v x, gradient u x⟫) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hgradv.inner hgradu)
  have hL : ∫ x in Ω, (v x * Δ u x + ⟪gradient v x, gradient u x⟫)
      = (∫ x in Ω, f x * v x) + ∫ x in Ω, ⟪gradient u x, gradient v x⟫ := by
    rw [integral_add hI₁ hI₂]
    congr 1
    · exact setIntegral_congr_fun hΩ.measurableSet fun x hx => by rw [hpde x hx, mul_comm]
    · exact setIntegral_congr_fun hΩ.measurableSet fun x _ => real_inner_comm _ _
  -- the boundary integral: insert `⟪∇u, ν⟫ = g − βu` and split
  have hLip := hC1.hasLipschitzBoundary le_rfl
  have hJ₁ : Integrable (fun x => g x * v x) (PDEResLib.boundaryMeasure Ω) :=
    memLp_one_iff_integrable.1 (hLip.memLp_boundaryMeasure hb (hg.mul (hvC.mono hfr)) 1)
  have hJ₂ : Integrable (fun x => β * (u x * v x)) (PDEResLib.boundaryMeasure Ω) :=
    memLp_one_iff_integrable.1 (hLip.memLp_boundaryMeasure hb
      (continuousOn_const.mul ((huC.mono hfr).mul (hvC.mono hfr))) 1)
  have hR : ∫ x, v x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω
      = (∫ x, g x * v x ∂PDEResLib.boundaryMeasure Ω) -
        β * ∫ x, u x * v x ∂PDEResLib.boundaryMeasure Ω := by
    rw [← integral_const_mul, ← integral_sub hJ₁ hJ₂]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    have h := hbc x hx
    have : ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = g x - β * u x := by linarith
    rw [this]
    ring
  rw [hL, hR] at hG
  linarith

/-! ### The existence statement -/

/-- **Classical existence for the smooth Robin problem** (the existence half of the Robin
boundary-value problem), as a named proposition on the space `E`:

for every bounded connected open `Ω ⊆ E` with smooth boundary, every `β > 0` and all smooth data
`f, g`, there is a classical solution `u` (`C²` on a neighbourhood of `closure Ω`) of `Δu = f` in
`Ω`, `⟪∇u, ν⟫ + βu = g` on `∂Ω` (`ν = outwardNormal Ω`).

The textbook proof is variational: the weak formulation `a(u,v) = L(v)` on `H¹(Ω)` with the form
of `weak_identity`, coercivity of `a` from the trace-Poincaré inequality and `β > 0`,
boundedness from the trace theorem, Lax–Milgram, and elliptic regularity up to the smooth boundary
for the Robin problem. The variational part is in the library (`H¹(Ω) = WkpSpace volume Ω 2 1 ℝ`;
trace operator and trace Poincaré inequality: `PDEResLib.trace`,
`HasLipschitzBoundary.exists_norm_sq_le_derivLp_sq_add_trace_sq`; weak solution by Lax–Milgram and
the identification of a classical solution with it: `Elliptic.Robin.existsUnique_weak_robin`,
`IsClassicalSolution.exists_isWeakSolution` in `RobinWeakSolution`; its interior regularity in
`RobinInteriorRegularity`); the regularity of the weak solution up to the boundary is not, so
the statement is recorded here as an explicit hypothesis of the results below rather than
proved. **It is not an axiom**: nothing in the library assumes it. -/
def ClassicalExistence (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (Ω : Set E) (β : ℝ) (f g : E → ℝ),
    IsOpen Ω → IsBounded Ω → IsConnected Ω → PDEResLib.HasCkBoundary ⊤ Ω →
    0 < β → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∃ u : E → ℝ, IsClassicalSolution Ω β f g u

/-- **Existence and uniqueness of the classical solution**, conditional on the existence statement
`ClassicalExistence E`: on a bounded connected open domain with smooth boundary, for `β > 0` and
smooth data, the Robin problem has a classical solution, and every classical solution coincides
with it on `closure Ω`. -/
theorem exists_unique_of_classicalExistence [Nontrivial E] (hex : ClassicalExistence E)
    (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hconn : IsConnected Ω)
    (hsm : PDEResLib.HasCkBoundary ⊤ Ω) {β : ℝ} (hβ : 0 < β) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ u : E → ℝ, IsClassicalSolution Ω β f g u ∧
      ∀ u' : E → ℝ, IsClassicalSolution Ω β f g u' → EqOn u' u (closure Ω) := by
  obtain ⟨u, hu⟩ := hex Ω β f g hΩ hb hconn hsm hβ hf hg
  exact ⟨u, hu, fun u' hu' =>
    hu'.eqOn_closure hΩ hb hconn.isPreconnected (hsm.mono le_top) hβ hu⟩

end Elliptic.Robin
