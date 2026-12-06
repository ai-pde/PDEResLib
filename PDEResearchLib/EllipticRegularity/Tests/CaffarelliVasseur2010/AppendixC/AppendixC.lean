import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Equation
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Extension

/-!
# Caffarelli–Vasseur, Appendix C: existence of solutions satisfying the energy inequalities

For `θ₀ ∈ L²(ℝᴺ)` and a divergence-free `v ∈ L²((0, T) × ℝᴺ)` (every `T`), there is a weak solution `θ` of
(1) with `θ(0) = θ₀` that satisfies the level-set energy inequalities (`θ` and `−θ`) and the
localized truncated energy inequalities with drift `v` at every centre and scale for positive times.

The paper's sketch (Corollaries 11–13 and the final remark): Galerkin approximation on `B₁` in the
eigenfunctions of the Dirichlet Laplacian, with the spectral half-Laplacian and an artificial
diffusion `εΔ` (antisymmetric drift matrix, energy equality); the truncated energy inequalities pass
to the limit in the number of modes; mollify `v` (Corollary 12); rescale to `B_M` and let `M → ∞`
(Corollary 13); let `ε → 0`. The sketch omits the compactness arguments and the comparison of the
spectral half-Laplacian on `B_M` with `Λ` on `ℝᴺ`; completing it is part of the test. The Galerkin
library may be used here.

The constant `c` relates `halfEnergy` to `2‖Λ^{1/2}·‖²`.

## Status

**Parked (user decision): stated, not proved.** Nothing else in the formalization uses this
theorem. The partial proof (route (b′) below: the assembly in `Unfinished/Assembly.lean` from helper
lemmas in `Unfinished/AppC*.lean`, which still contain `sorry`s) is kept for later.


The first proof attempt found two defects in the statements, now fixed: tests were `ContDiff ℝ ⊤`
(that is `C^ω`, and compactly supported analytic functions vanish, so the weak formulation was
vacuous; now `ContDiff ℝ ∞`, also in `Equation.lean`), and `θ 0 = θ₀` with `θ` jointly measurable
needs `Measurable θ₀` (added; a non-Borel `L²` initial datum was a counterexample).

**Drift hypothesis (user decision):** `v ∈ L²((0, T) × ℝᴺ)` for every `T` (global in space), not the
paper's `L²_loc`. The a.e.-`t₁` part of `LevelSetEnergy` is global in space and its limit passage
needs strong `L²(ℝᴺ)` convergence at a.e. time (tightness); the paper's final remark gives no
argument, and for `L²_loc` drifts none is known. The global hypothesis holds for QG
(`u = A R θ ∈ L^∞(L²)`).

## Chosen route for the corrected statement: (b') on `ℝᴺ`, Galerkin in `H¹(ℝᴺ)`

The paper's bounded-domain route (Dirichlet eigenfunctions of `B_M`, spectral half-Laplacian,
`M → ∞`) needs spectral theory on the ball and the convergence of the spectral operator to `Λ`;
neither is in the core. The route below stays on `ℝᴺ`:
1. *Drift approximation*: mollify `v 𝟙_{t>0}` in `(t, x)`, write the result as `div A` with
   `A_{ij}(x) = ∫₀¹ s^{N−1} (x_i v_j(sx) − x_j v_i(sx)) ds` (Poincaré homotopy), and set
   `w = τ(t) div(χ_R A)`. This gives `w ∈ C_c^∞`, exactly divergence free, `w → v` in `L²_loc`, and
   bounded in `L²((0,T) × ℝᴺ)` when `v` is.
2. *Regularized problem* `∂ₜθ + w·∇θ + Λθ = εΔθ`: `AbstractGalerkin.exists_weakSolution` with
   `V = H¹(ℝᴺ)`, `H = L²(ℝᴺ)`, `a(u, φ) = ε⟨∇u,∇φ⟩ + ⟨Λ^{1/2}u, Λ^{1/2}φ⟩ + ⟨w·∇u, φ⟩`. The form
   is bounded because `w` is bounded, and the Gårding inequality holds with constants `(ε, ε)`
   because the drift is skew. The basis comes from `AbstractGalerkin.exists_basis`.
3. *Truncated energy inequalities at the approximate level*: the Lions–Magenes chain rule for
   `∫ ρ (θ − λ)₊²`; the Stroock–Varopoulos inequality
   `(a − b)((a−λ)₊ − (b−λ)₊) ≥ ((a−λ)₊ − (b−λ)₊)²` in Gagliardo form; `⟨w·∇θ, (θ−λ)₊⟩ = 0`; and for
   the localized form, Dirichlet-to-Neumann tested with `η²(θ* − k)₊`. The `εΔ` cross term is
   `O(√ε)`.
4. *Uniform bounds*: `L^∞(L²) ∩ L²(Ḣ^{1/2})` from step 3, and `L^∞` for `t ≥ a` from `theorem1`
   applied to each approximation.
5. *Compactness* (Aubin–Lions–Simon in `L²_loc`, weak-`L²` convergence at every `t`), *tightness*
   (needs the extra hypothesis), then *limit passage*: Fatou for the dissipation and gradient
   terms (`truncGradSq` is pointwise lower semicontinuous), weak lower semicontinuity of the convex
   `f ↦ ∫ η² (f − k)₊²` at `t₂`, strong convergence at a.e. `t₁`, and dominated convergence for the
   `∂ₜη` and drift terms (using the `L^∞` bound).
Reuse of `Galerkin/Abstract`: `exists_weakSolution`, `exists_basis` and the weak compactness cover
step 2. The strong compactness, the chain rule, `u' ∈ L²(V')`, and the real Hilbert space `H¹(ℝᴺ)`
are missing (see `Gaps/AppendixC.md`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

variable (N) in
/-- **Appendix C** (Caffarelli–Vasseur): existence of weak solutions with the energy inequalities. -/
theorem appendixC (hN : 0 < N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (θ₀ : E → ℝ) (v : ℝ → E → E), Measurable θ₀ → MemLp θ₀ 2 →
      Measurable (Function.uncurry v) →
      (∀ T : ℝ, 0 < T →
        IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ)) →
      (∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ q in Set.Ioi 0 ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0) →
      ∃ θ : ℝ → E → ℝ, θ 0 = θ₀ ∧ (∀ T : ℝ, 0 < T → IsWeakSolution θ v θ₀ T) ∧
        LevelSetEnergy c θ ∧ LevelSetEnergy c (fun t x => -θ t x) ∧
        ∀ (x₀ : E) (a b R : ℝ), 0 < a → a < b → 0 < R →
          LocalEnergyDrift (fun t x => θ t (x₀ + x)) (fun t x => v t (x₀ + x)) a b R ∧
          LocalEnergyDrift (fun t x => -θ t (x₀ + x)) (fun t x => v t (x₀ + x)) a b R := by
  sorry

end CaffarelliVasseur2010
