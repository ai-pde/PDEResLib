import PDEResLib.KineticTheory.Equations.Landau.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The inhomogeneous Landau equation

`∂_t f + v·∇_x f = ε₀⁻¹ Q(f, f)` in `ℝ³_x × ℝ³_v` with Knudsen number `ε₀`, where
`Q = Landau.collision γ` acts in `v` for each `(t, x)`.

## Main definitions

* `IsLandauSolution γ ε₀ T f`: a smooth positive classical solution on `[0, T)` whose velocity
  slices `f(t, x, ·)` are Schwartz functions (so that the collision integrals converge, see
  `KineticTheory/Equations/Landau/CollisionIntegrable.lean`);
* `massDensity`, `momentumDensity`, `energyDensity`: `(ϱ, m, e) = ∫ f (1, v, |v|²) dv`.
-/

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Landau

/-- `ϱ(x) = ∫ f(x, v) dv`. -/
def massDensity (f : Vel 3 → Vel 3 → ℝ) (x : Vel 3) : ℝ := ∫ v, f x v

/-- `m(x) = ∫ v f(x, v) dv`. -/
def momentumDensity (f : Vel 3 → Vel 3 → ℝ) (x : Vel 3) : Vel 3 := ∫ v, f x v • v

/-- `e(x) = ∫ |v|² f(x, v) dv`. -/
def energyDensity (f : Vel 3 → Vel 3 → ℝ) (x : Vel 3) : ℝ := ∫ v, ‖v‖ ^ 2 * f x v

/-- `f` is a smooth, positive classical solution of the Landau equation on `[0, T)`, with
Schwartz velocity slices `f(t, x, ·) ∈ 𝓢(ℝ³)` (added 2026-11-18, user decision: `collision` is
built from Bochner integrals, which read `0` for non-integrable integrands; on Schwartz slices the
integrals defining `A[f]`, `b[f]` converge absolutely, `IsLandauSolution.collision_integrable`). -/
def IsLandauSolution (γ ε₀ T : ℝ) (f : ℝ → Vel 3 → Vel 3 → ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ x v, 0 < f t x v) ∧
  (∀ t ∈ Ico 0 T, ∀ x, ∃ φ : 𝓢(Vel 3, ℝ), ⇑φ = f t x) ∧
  (∀ t ∈ Ico 0 T, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : Vel 3 × Vel 3 => f t p.1 p.2)) ∧
  (∀ x v, ContinuousOn (fun t => f t x v) (Ico 0 T)) ∧
  ∀ t ∈ Ioo 0 T, ∀ x v, ∃ ft : ℝ, HasDerivAt (fun τ => f τ x v) ft t ∧
    ft + fderiv ℝ (fun y => f t y v) x v = ε₀⁻¹ * collision γ (f t x) (f t x) v

end KineticTheory.Landau

end
