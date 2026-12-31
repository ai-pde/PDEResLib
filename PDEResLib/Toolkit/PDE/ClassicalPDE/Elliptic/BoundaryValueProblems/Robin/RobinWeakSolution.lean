import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinLaxMilgram
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinClassicalSolution
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.Poincare
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.ContDiffOnClosure

/-!
# The weak Robin problem `Δu = f` in `Ω`, `∂_νu + βu = g` on `∂Ω`

The variational formulation of the Robin problem of `RobinClassicalSolution` on `H¹(Ω)`
(`WkpSpace volume Ω 2 1 ℝ`), for a bounded Lipschitz domain `Ω` of a finite-dimensional real inner
product space `E`, with the trace operator `PDEResLib.trace volume Ω 2 ℝ : H¹(Ω) → L²(∂Ω, σ)`
(`Sobolev/Traces/Operator.lean`, `σ = boundaryMeasure Ω`). The bilinear form and the right-hand
side are those of `RobinLaxMilgram` with this trace:

* `a(u, v) = robinForm (trace volume Ω 2 ℝ) β u v = ∫_Ω ⟪∇u, ∇v⟫ + β ∫_{∂Ω} (tr u)(tr v) dσ`
  (`robinForm_trace_eq_integral` for `C¹(Ω̄)` representatives);
* `L(v) = robinRHS (trace volume Ω 2 ℝ) (−F) G v = −⟪F, v⟫_{L²(Ω)} + ⟪G, tr v⟫_{L²(∂Ω)}` for data
  `F ∈ L²(Ω)`, `G ∈ L²(∂Ω)`; for continuous `f`, `g` (`ofContinuousDomain`, `ofContinuousBoundary`)
  and `v` continuous on `Ω̄` this is `−∫_Ω f v + ∫_{∂Ω} g v dσ` (`robinRHS_trace_eq_integral`; sign
  convention `Δu = f`, `∂_νu + βu = g`).

## Main results

* `IsWeakSolution β F G u` (`isWeakSolution_iff`): `a(u, v) = L(v)` for all `v ∈ H¹(Ω)`;
* `isCoercive_robinBilin_trace` — **coercivity** for `β > 0`, from the trace Poincaré inequality
  `HasLipschitzBoundary.exists_norm_sq_le_derivLp_sq_add_trace_sq`;
* `existsUnique_weak_robin`, `IsWeakSolution.unique` — **existence and uniqueness of the weak
  solution** (Lax–Milgram);
* `IsWeakSolution.test_of_continuous` — the weak identity tested against functions with `C¹(Ω̄)`
  representatives: `∫_Ω ⟪∇u, ∇v⟫ + β ⟪tr u, tr v⟫ = −∫_Ω f v + ∫_{∂Ω} g v dσ`;
* `isWeakSolution_of_forall_testFunction` — testing against the restrictions of test functions on
  `E` suffices (density, `WkpSpace.dense_setOf_testFunction_of_hasLipschitzBoundary`);
* with a `C¹` boundary: `IsClassicalSolution.isWeakSolution_of_ae_eq`,
  `IsClassicalSolution.exists_isWeakSolution` — **a classical solution is the weak solution**:
  every element of `H¹(Ω)` a.e. equal to a classical solution satisfies the weak identity (from
  `Elliptic.Robin.weak_identity`, i.e. Green's first identity, on test functions, extended by
  density), hence coincides with the Lax–Milgram solution (`IsWeakSolution.unique`).
-/

noncomputable section

open MeasureTheory Set Bornology Filter Topology TopologicalSpace PDEResLib
open scoped RealInnerProductSpace ENNReal Distributions

namespace Elliptic.Robin

/-! ### The weak Robin problem on a bounded Lipschitz domain -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- The `L²(Ω)` element of a continuous function `f : E → ℝ` (`Ω` bounded). -/
def ofContinuousDomain (hb : IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Continuous f) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  ((memLp_restrict_of_continuousOn (μ := volume) hb.isCompact_closure
    hf.continuousOn).mono_measure (Measure.restrict_mono subset_closure le_rfl)).toLp f

/-- If `(Ω : Set E)` is bounded and `f` is continuous, then `(ofContinuousDomain hb hf : E → ℝ)`
agrees with `f` almost everywhere with respect to `volume.restrict (Ω : Set E)`. -/
theorem ofContinuousDomain_ae_eq (hb : IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Continuous f) :
    (ofContinuousDomain hb hf : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] f :=
  MemLp.coeFn_toLp _

/-- The `L²(∂Ω, σ)` element of a continuous function `g : E → ℝ` (`Ω` bounded Lipschitz). -/
def ofContinuousBoundary (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {g : E → ℝ} (hg : Continuous g) : Lp ℝ 2 (boundaryMeasure (Ω : Set E)) :=
  (hΩ.memLp_boundaryMeasure hb hg.continuousOn 2).toLp g

/-- Assume `HasLipschitzBoundary (Ω : Set E)`, `(Ω : Set E)` is bounded, and `g` is continuous.
Then `(ofContinuousBoundary hΩ hb hg : E → ℝ)` agrees with `g` almost everywhere with respect to
`boundaryMeasure (Ω : Set E)`. -/
theorem ofContinuousBoundary_ae_eq (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {g : E → ℝ} (hg : Continuous g) :
    (ofContinuousBoundary hΩ hb hg : E → ℝ) =ᵐ[boundaryMeasure (Ω : Set E)] g :=
  MemLp.coeFn_toLp _

/-- `⟪f, w⟫_{L²(Ω)} = ∫_Ω f v` for continuous `f` and `w = v` a.e. on `Ω`. -/
theorem inner_ofContinuousDomain_toLp (hb : IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Continuous f) {w : WkpSpace volume Ω 2 1 ℝ} {v : E → ℝ}
    (hwv : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v) :
    ⟪ofContinuousDomain hb hf, w.toLp⟫ = ∫ x in Ω, f x * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ofContinuousDomain_ae_eq hb hf, hwv] with x h1 h2
  rw [Real.inner_apply, h1]
  exact congrArg (f x * ·) h2

/-- `⟪g, tr w⟫_{L²(∂Ω)} = ∫_{∂Ω} g v dσ` for continuous `g` and `w = v` a.e. on `Ω` with `v`
continuous on `Ω̄`. -/
theorem inner_ofContinuousBoundary_trace (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {g : E → ℝ} (hg : Continuous g) {w : WkpSpace volume Ω 2 1 ℝ}
    {v : E → ℝ} (hv : ContinuousOn v (closure (Ω : Set E)))
    (hwv : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v) :
    ⟪ofContinuousBoundary hΩ hb hg, trace volume Ω 2 ℝ w⟫ =
      ∫ x, g x * v x ∂boundaryMeasure (Ω : Set E) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ofContinuousBoundary_ae_eq hΩ hb hg,
    trace_ae_eq_of_continuousOn hΩ hb ENNReal.ofNat_ne_top hv hwv] with x h1 h2
  rw [Real.inner_apply, h1, h2]

/-- **The Robin form on functions with `C¹(Ω̄)` representatives**:
`a(w, w') = ∫_Ω ⟪∇v, ∇v'⟫ + β ∫_{∂Ω} v v' dσ`. -/
theorem robinForm_trace_eq_integral (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (β : ℝ) {w w' : WkpSpace volume Ω 2 1 ℝ} {v v' : E → ℝ}
    (hv : ContDiffOn ℝ 1 v (closure (Ω : Set E))) (hv' : ContDiffOn ℝ 1 v' (closure (Ω : Set E)))
    (hwv : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v)
    (hw'v' : (w' : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v') :
    robinForm (trace volume Ω 2 ℝ) β w w' =
      (∫ x in Ω, ⟪gradient v x, gradient v' x⟫) +
        β * ∫ x, v x * v' x ∂boundaryMeasure (Ω : Set E) := by
  rw [robinForm, dirichletForm_eq_integral_inner_gradient (hv.mono subset_closure)
    (hv'.mono subset_closure) hwv hw'v',
    inner_trace_trace hΩ hb hv.continuousOn hv'.continuousOn hwv hw'v']
  simp only [Real.inner_apply]

/-- **The right-hand side for continuous data** on a function `w = v` a.e. with `v` continuous on
`Ω̄`: `L(w) = −∫_Ω f v + ∫_{∂Ω} g v dσ`. -/
theorem robinRHS_trace_eq_integral (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {w : WkpSpace volume Ω 2 1 ℝ} {v : E → ℝ} (hv : ContinuousOn v (closure (Ω : Set E)))
    (hwv : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v) :
    robinRHS (trace volume Ω 2 ℝ) (-ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) w =
      -(∫ x in Ω, f x * v x) + ∫ x, g x * v x ∂boundaryMeasure (Ω : Set E) := by
  rw [robinRHS_apply, inner_neg_left, inner_ofContinuousDomain_toLp hb hf hwv,
    inner_ofContinuousBoundary_trace hΩ hb hg hv hwv]

/-- **Weak solution of the Robin problem** `Δu = f` in `Ω`, `∂_νu + βu = g` on `∂Ω`, for data
`F ∈ L²(Ω)`, `G ∈ L²(∂Ω, σ)`: `u ∈ H¹(Ω)` with `a(u, v) = −⟪F, v⟫_{L²(Ω)} + ⟪G, tr v⟫_{L²(∂Ω)}`
for all `v ∈ H¹(Ω)`. -/
def IsWeakSolution (β : ℝ) (F : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (G : Lp ℝ 2 (boundaryMeasure (Ω : Set E))) (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  IsRobinWeakSolution (trace volume Ω 2 ℝ) β (robinRHS (trace volume Ω 2 ℝ) (-F) G) u

/-- The weak Robin identity, written out. -/
theorem isWeakSolution_iff {β : ℝ} {F : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {G : Lp ℝ 2 (boundaryMeasure (Ω : Set E))} {u : WkpSpace volume Ω 2 1 ℝ} :
    IsWeakSolution β F G u ↔ ∀ w : WkpSpace volume Ω 2 1 ℝ,
      dirichletForm u w + β * ⟪trace volume Ω 2 ℝ u, trace volume Ω 2 ℝ w⟫ =
        -⟪F, w.toLp⟫ + ⟪G, trace volume Ω 2 ℝ w⟫ :=
  forall_congr' fun w ↦ by rw [robinRHS_apply, inner_neg_left]; rfl

/-- **Coercivity** of the Robin form for `β > 0` on a bounded Lipschitz domain (trace Poincaré
inequality). -/
theorem isCoercive_robinBilin_trace [Nontrivial E] (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} (hβ : 0 < β) :
    IsCoercive (robinBilin (trace volume Ω 2 ℝ) β) := by
  obtain ⟨C, hC, hP⟩ := hΩ.exists_norm_sq_le_derivLp_sq_add_trace_sq (μ := volume) (F := ℝ) hb
  exact robinBilin_isCoercive _ hβ hC hP

/-- **Existence and uniqueness of the weak solution** of the Robin problem for `β > 0`
(Lax–Milgram). -/
theorem existsUnique_weak_robin [Nontrivial E] (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} (hβ : 0 < β) (F : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (G : Lp ℝ 2 (boundaryMeasure (Ω : Set E))) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, IsWeakSolution β F G u :=
  (isCoercive_robinBilin_trace hΩ hb hβ).existsUnique_forall_eq _

/-- Uniqueness of the weak solution for `β > 0`. -/
theorem IsWeakSolution.unique [Nontrivial E] (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} (hβ : 0 < β) {F : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {G : Lp ℝ 2 (boundaryMeasure (Ω : Set E))} {u₁ u₂ : WkpSpace volume Ω 2 1 ℝ}
    (h₁ : IsWeakSolution β F G u₁) (h₂ : IsWeakSolution β F G u₂) : u₁ = u₂ :=
  (existsUnique_weak_robin hΩ hb hβ F G).unique h₁ h₂

/-- **The weak Robin identity tested against functions with `C¹(Ω̄)` representatives**, for
continuous data `f`, `g`: if `w = v` a.e. on `Ω` with `v` of class `C¹` on `Ω̄`, then
`∫_Ω ⟪∇u, ∇v⟫ + β ⟪tr u, tr w⟫_{L²(∂Ω)} = −∫_Ω f v + ∫_{∂Ω} g v dσ`. -/
theorem IsWeakSolution.test_of_continuous (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {β : ℝ} {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsWeakSolution β (ofContinuousDomain hb hf) (ofContinuousBoundary hΩ hb hg) u)
    {w : WkpSpace volume Ω 2 1 ℝ} {v : E → ℝ} (hv : ContDiffOn ℝ 1 v (closure (Ω : Set E)))
    (hwv : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v) :
    dirichletForm u w + β * ⟪trace volume Ω 2 ℝ u, trace volume Ω 2 ℝ w⟫ =
      -(∫ x in Ω, f x * v x) + ∫ x, g x * v x ∂boundaryMeasure (Ω : Set E) :=
  (hu w).trans (robinRHS_trace_eq_integral hΩ hb hf hg hv.continuousOn hwv)

/-- **Density**: if `a(u, ·) = L(·)` on the restrictions of the test functions on `E`, then `u` is
a weak solution (both sides are continuous on `H¹(Ω)`, in which these restrictions are dense). -/
theorem isWeakSolution_of_forall_testFunction (hΩ : HasLipschitzBoundary (Ω : Set E)) {β : ℝ}
    {F : Lp ℝ 2 (volume.restrict (Ω : Set E))} {G : Lp ℝ 2 (boundaryMeasure (Ω : Set E))}
    {u : WkpSpace volume Ω 2 1 ℝ}
    (h : ∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (w : WkpSpace volume Ω 2 1 ℝ),
      (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] φ →
        robinForm (trace volume Ω 2 ℝ) β u w = robinRHS (trace volume Ω 2 ℝ) (-F) G w) :
    IsWeakSolution β F G u := by
  intro w
  have hcl : IsClosed {w : WkpSpace volume Ω 2 1 ℝ |
      robinBilin (trace volume Ω 2 ℝ) β u w = robinRHS (trace volume Ω 2 ℝ) (-F) G w} :=
    isClosed_eq (robinBilin (trace volume Ω 2 ℝ) β u).continuous
      (robinRHS (trace volume Ω 2 ℝ) (-F) G).continuous
  let D := {w : WkpSpace volume Ω 2 1 ℝ | ∃ φ : 𝓓((⊤ : Opens E), ℝ),
    (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] φ}
  have hd : Dense D :=
    WkpSpace.dense_setOf_testFunction_of_hasLipschitzBoundary ENNReal.ofNat_ne_top hΩ
  refine closure_minimal (s := D) ?_ hcl (hd w)
  rintro v ⟨φ, hφ⟩
  exact h φ v hφ

/-! ### A classical solution is the weak solution -/

/-- **A classical solution satisfies the weak identity on `C¹` test functions.** Let `u` be a
classical solution (`C²` near `closure Ω`, `Δu = f` in `Ω`, `∂_νu + βu = g` on `∂Ω`) with `f`,
`g` continuous, `w ∈ H¹(Ω)` with `w = u` a.e. on `Ω` and `w' ∈ H¹(Ω)` with `w' = v` a.e. on `Ω`
for a `C¹` function `v`. Then `a(w, w') = L(w')` (Green's first identity,
`Elliptic.Robin.weak_identity`). -/
theorem IsClassicalSolution.robinForm_trace_eq (hC1 : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E))
    {β : ℝ} {f g u : E → ℝ} (h : IsClassicalSolution (Ω : Set E) β f g u)
    (hf : Continuous f) (hg : Continuous g) {w : WkpSpace volume Ω 2 1 ℝ}
    (hwu : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u) {v : E → ℝ}
    (hv : ContDiff ℝ 1 v) {w' : WkpSpace volume Ω 2 1 ℝ}
    (hw'v : (w' : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v) :
    robinForm (trace volume Ω 2 ℝ) β w w' =
      robinRHS (trace volume Ω 2 ℝ) (-ofContinuousDomain hb hf)
        (ofContinuousBoundary (hC1.hasLipschitzBoundary le_rfl) hb hg) w' := by
  obtain ⟨O, hO, hΩO, huO⟩ := h.smooth
  have hW := weak_identity Ω.isOpen.measurableSet hb hC1 hO hΩO huO h.pde h.bc hg.continuousOn
    hv.contDiffOn
  rw [robinForm_trace_eq_integral (hC1.hasLipschitzBoundary le_rfl) hb β
      ((huO.mono hΩO).of_le one_le_two) hv.contDiffOn hwu hw'v,
    robinRHS_trace_eq_integral (hC1.hasLipschitzBoundary le_rfl) hb hf hg hv.continuous.continuousOn
      hw'v]
  exact hW

/-- **An element of `H¹(Ω)` a.e. equal to a classical solution is a weak solution** (for all
`v ∈ H¹(Ω)`, by density). -/
theorem IsClassicalSolution.isWeakSolution_of_ae_eq (hC1 : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E))
    {β : ℝ} {f g u : E → ℝ} (h : IsClassicalSolution (Ω : Set E) β f g u)
    (hf : Continuous f) (hg : Continuous g) {w : WkpSpace volume Ω 2 1 ℝ}
    (hwu : (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u) :
    IsWeakSolution β (ofContinuousDomain hb hf)
      (ofContinuousBoundary (hC1.hasLipschitzBoundary le_rfl) hb hg) w :=
  isWeakSolution_of_forall_testFunction (hC1.hasLipschitzBoundary le_rfl) fun φ _ hφ ↦
    h.robinForm_trace_eq hC1 hb hf hg hwu (φ.contDiff.of_le (by exact_mod_cast le_top)) hφ

/-- **A classical solution gives a weak solution**: the class of `u` in `H¹(Ω)` (`u` is `C²` on a
neighbourhood of the compact set `closure Ω`) is the weak solution; for `β > 0` it is therefore the
Lax–Milgram solution (`IsWeakSolution.unique`). -/
theorem IsClassicalSolution.exists_isWeakSolution (hC1 : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E))
    {β : ℝ} {f g u : E → ℝ} (h : IsClassicalSolution (Ω : Set E) β f g u)
    (hf : Continuous f) (hg : Continuous g) :
    ∃ w : WkpSpace volume Ω 2 1 ℝ, (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u ∧
      IsWeakSolution β (ofContinuousDomain hb hf)
        (ofContinuousBoundary (hC1.hasLipschitzBoundary le_rfl) hb hg) w := by
  obtain ⟨O, -, hΩO, huO⟩ := h.smooth
  have hmem : MemWkp volume Ω 2 1 u := memWkp_of_contDiffOn_closure hb.isCompact_closure
    ((huO.mono hΩO).of_le (by norm_num) : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) u _)
  exact ⟨WkpSpace.ofMemWkp hmem, WkpSpace.coeFn_ofMemWkp hmem,
    h.isWeakSolution_of_ae_eq hC1 hb hf hg (WkpSpace.coeFn_ofMemWkp hmem)⟩

end General

end Elliptic.Robin

end
