import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Equation
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Extension

/-!
# Appendix C, steps 1–3: smooth drifts and approximate solutions

* `AppC.SmoothDrift w`: `w` is `C^∞`, compactly supported in `(t, x)`, and divergence free.
* `AppC.IsApprox c θ w θ₀`: `θ` is a weak solution with drift `w` and datum `θ₀`. It satisfies the
  level-set energy inequalities (for `θ` and `−θ`) from **every** `t₁ ≥ 0`, and the localized
  truncated energy inequalities with drift `w` at every centre. This is the class produced at the
  approximate level, where the solution is smooth for `t > 0`.
* `AppC.exists_smoothDrift_approx` (step 1, generic): a divergence-free `v ∈ L²((0,T) × ℝᴺ)` is the
  `L²((0,T) × ℝᴺ)` limit of smooth drifts. Proof: mollify `v 𝟙_{t>0}` in `(t, x)`. Write
  `v_δ = div A` with `A_{ij}(x) = ∫₀¹ s^{N−1} (x_i v_{δ,j}(sx) − x_j v_{δ,i}(sx)) ds`
  (Poincaré homotopy), and take `w = τ(t) div(χ_R A)`. The error `∇χ_R · A` is
  `O(∫₀¹ s^{N/2−1} ‖v_δ‖_{L²(|x| > sR)} ds) → 0`.
* `AppC.exists_approx` (steps 2–3): for a smooth drift, the Cauchy problem has a solution in
  `AppC.IsApprox c`, where `c > 0` depends only on `N`. Proof: Galerkin in `H¹(ℝᴺ)` with `εΔ`
  (`AbstractGalerkin.exists_weakSolution`), or `Hˢ` energy estimates for `∂ₜθ + w·∇θ + Λθ = 0`.
  Then come the Lions–Magenes chain rule for `∫ η² (θ − k)₊²`, Stroock–Varopoulos
  `(a−b)((a−λ)₊−(b−λ)₊) ≥ ((a−λ)₊−(b−λ)₊)²`, `∫ w·∇θ (θ−λ)₊ = 0`, and Dirichlet-to-Neumann tested
  with `η² (θ* − k)₊`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A smooth drift: `C^∞`, compactly supported, divergence free (weakly, on all of `ℝ × ℝᴺ`). -/
structure AppC.SmoothDrift (w : ℝ → E → E) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  compact : HasCompactSupport (Function.uncurry w)
  div : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ q, fderiv ℝ φ q (0, w q.1 q.2) = 0

/-- Approximate solutions: weak solutions with drift `w` satisfying the level-set inequalities from
every `t₁ ≥ 0` and the localized inequalities with drift `w`. -/
structure AppC.IsApprox (c : ℝ) (θ : ℝ → E → ℝ) (w : ℝ → E → E) (θ₀ : E → ℝ) : Prop where
  meas : Measurable (Function.uncurry θ)
  init : θ 0 = θ₀
  energy : ∀ lam : ℝ, 0 ≤ lam → ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, t₁ < t₂ →
    LevelSetEnergyAt c θ lam t₁ t₂
  energy_neg : ∀ lam : ℝ, 0 ≤ lam → ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, t₁ < t₂ →
    LevelSetEnergyAt c (fun t x => -θ t x) lam t₁ t₂
  weak : ∀ T : ℝ, 0 < T → IsWeakSolution θ w θ₀ T
  localEnergy : ∀ (x₀ : E) (a b R : ℝ), 0 < a → a < b → 0 < R →
    LocalEnergyDrift (fun t x => θ t (x₀ + x)) (fun t x => w t (x₀ + x)) a b R ∧
    LocalEnergyDrift (fun t x => -θ t (x₀ + x)) (fun t x => w t (x₀ + x)) a b R

/-- **Step 1** (generic): smooth compactly supported divergence-free drifts are dense in the
divergence-free fields of `L²((0,T) × ℝᴺ)`, for every `T`. -/
theorem AppC.exists_smoothDrift_approx {v : ℝ → E → E} (hv : Measurable (Function.uncurry v))
    (hL2 : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ))
    (hdiv : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ q in Set.Ioi 0 ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0) :
    ∃ w : ℕ → ℝ → E → E, (∀ n, AppC.SmoothDrift (w n)) ∧
      ∀ T : ℝ, 0 < T → Tendsto (fun n => ∫⁻ q in Set.Icc 0 T ×ˢ Set.univ,
        ‖w n q.1 q.2 - v q.1 q.2‖ₑ ^ 2) atTop (𝓝 0) := by
  sorry

variable (N) in
/-- **Steps 2–3**: existence of approximate solutions for smooth drifts, with a dissipation
constant depending only on `N`. -/
theorem AppC.exists_approx (hN : 0 < N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : ℝ → E → E) (θ₀ : E → ℝ), AppC.SmoothDrift w → Measurable θ₀ →
      MemLp θ₀ 2 → ∃ θ : ℝ → E → ℝ, AppC.IsApprox c θ w θ₀ := by
  sorry

end CaffarelliVasseur2010
