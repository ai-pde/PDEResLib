import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.BMO.Riesz
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Caffarelli–Vasseur: the equations

* `fracLap f x = (c_N/2) ∫ (2 f(x) − f(x + y) − f(x − y)) |y|^{−N−1} dy` — `Λ = (−Δ)^{1/2}` on `C²`
  functions with bounded derivatives, `c_N = Γ((N+1)/2)/π^{(N+1)/2}` (the Poisson-kernel constant).
* `IsWeakSolution θ v θ₀ T` — `θ` is a weak solution on `(0, T)` of the drift–diffusion equation (1)
  `∂ₜθ + v · ∇θ = −Λθ` with initial value `θ₀`: `θ ∈ L^∞(0, T; L²) ∩ L²(0, T; Ḣ^{1/2})`, `v` locally
  integrable and divergence free, `vθ ∈ L¹_loc`, and for every smooth compactly supported `φ` vanishing
  near `t = T`, `∫∫ θ (∂ₜφ + v · ∇φ − Λφ) + ∫ θ₀ φ(0) = 0`.
* `IsQGVelocity A θ u` — `u = A R θ` with `R = (R₁, …, R_N)` the Riesz transforms (Toolkit's
  `BMO.riesz`, symbol `−i ξ_j/|ξ|`) and `A` a matrix; for antisymmetric `A` the velocity is divergence
  free. The critical surface quasi-geostrophic equation is `N = 2`, `A = !![0, -1; 1, 0]`
  (`u = R^⊥ θ = (−R₂θ, R₁θ)`); (2)–(3) is `IsWeakSolution θ u θ₀ T ∧ IsQGVelocity A θ u`.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The constant `c_N = Γ((N+1)/2)/π^{(N+1)/2}` of `Λ = (−Δ)^{1/2}`. -/
def lapConst (N : ℕ) : ℝ := Real.Gamma ((N + 1 : ℝ) / 2) / Real.pi ^ ((N + 1 : ℝ) / 2)

/-- `Λ f(x) = (c_N/2) ∫ (2 f(x) − f(x + y) − f(x − y)) |y|^{−N−1} dy`. -/
def fracLap (f : E → ℝ) (x : E) : ℝ :=
  lapConst N / 2 * ∫ y, (2 * f x - f (x + y) - f (x - y)) * ‖y‖ ^ (-((N : ℝ) + 1))

/-- `θ` is a **weak solution** on `(0, T)` of `∂ₜθ + v · ∇θ = −Λθ`, `div v = 0`, `θ(0) = θ₀`. -/
def IsWeakSolution (θ : ℝ → E → ℝ) (v : ℝ → E → E) (θ₀ : E → ℝ) (T : ℝ) : Prop :=
  Measurable (Function.uncurry θ) ∧ Measurable (Function.uncurry v) ∧ MemLp θ₀ 2 ∧
    (∃ K : ℝ, ∀ t ∈ Set.Ioo 0 T, ∫⁻ x, ENNReal.ofReal (θ t x ^ 2) ≤ ENNReal.ofReal K) ∧
    (∫⁻ t in Set.Ioo 0 T, halfEnergy (θ t)) < ⊤ ∧
    (∀ K : Set E, IsCompact K →
      IntegrableOn (fun q : ℝ × E => v q.1 q.2) (Set.Ioo 0 T ×ˢ K) ∧
      IntegrableOn (fun q : ℝ × E => θ q.1 q.2 • v q.1 q.2) (Set.Ioo 0 T ×ˢ K)) ∧
    (∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0) ∧
    ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Iio T ×ˢ Set.univ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ, θ q.1 q.2 *
          (fderiv ℝ φ q (1, 0) + fderiv ℝ φ q (0, v q.1 q.2) - fracLap (fun x => φ (q.1, x)) q.2)) +
        ∫ x, θ₀ x * φ (0, x) = 0

/-- The velocity of the generalized quasi-geostrophic equation: `u = A R θ`. -/
def IsQGVelocity (A : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → E → ℝ) (u : ℝ → E → E) : Prop :=
  ∀ t, ∃ g : Lp ℂ 2 (volume : Measure E), (g : E → ℂ) =ᵐ[volume] (fun x => ((θ t x : ℝ) : ℂ)) ∧
    ∀ j, (fun x => u t x j) =ᵐ[volume] fun x => ∑ k, A j k * ((BMO.riesz k g : E → ℂ) x).re

end CaffarelliVasseur2010
