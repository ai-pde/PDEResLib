import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Nonlocal extremal operators and viscosity solutions

Caffarelli–Silvestre, *Regularity theory for fully nonlinear integro-differential equations*
(CPAM 2009), §2–3. In `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`), order `σ ∈ (0, 2)`, ellipticity
`0 < λ ≤ Λ`:

* `secondDiff v x y = v(x + y) + v(x − y) − 2 v(x)`;
* `nonlocalPucciPlus σ λ Λ v x = (2 − σ) ∫ (Λ δ⁺ − λ δ⁻) |y|^{−d−σ} dy` and `nonlocalPucciMinus`
  (`Λ ↔ λ`), the extremal operators of the class of kernels
  `(2 − σ) λ |y|^{−d−σ} ≤ K(y) ≤ (2 − σ) Λ |y|^{−d−σ}`;
* `IsNonlocalPucciSub σ λ Λ f Ω u` — `𝓜⁺_σ u ≥ f` in `Ω` in the viscosity sense: `u` is continuous
  on `Ω` and integrable against `(1 + |y|)^{−d−σ}`; whenever a bounded `C²` function `φ` on an
  open `N ∋ x` (`N ⊆ Ω`) touches `u` from above at `x` on `N`, the function `v = φ` on `N`, `v = u`
  outside, satisfies `𝓜⁺_σ v(x) ≥ f(x)`; `IsNonlocalPucciSuper` with `𝓜⁻_σ` and `≤`.
* `IsNonlocalUpperSub σ I f Ω u`, `IsNonlocalLowerSuper σ I f Ω u` — upper semicontinuous
  subsolutions of `I u ≥ f` and lower semicontinuous supersolutions of `I u ≤ f`, for a general
  operator `I`.

The factor `2 − σ` makes the operators converge to the second-order Pucci operators as `σ → 2`, and
the estimates (`Nonlocal/Viscosity/KrylovSafonov.lean`) are uniform for `σ ∈ [σ₀, 2)`.
The weighted integrability of `u` and the boundedness of `φ` on `N` are part of the definition so
that the integrals defining `𝓜^±_σ v(x)` are genuine (not Bochner junk) at every test function: for
`φ` unbounded near `∂N` the integral may diverge, and its value `0` would impose the false condition
`f(x) ≤ 0` on subsolutions.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §§2–3.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The second difference `δ(v, x, y) = v(x + y) + v(x − y) − 2 v(x)`. -/
def secondDiff (v : E → ℝ) (x y : E) : ℝ := v (x + y) + v (x - y) - 2 * v x

/-- The nonlocal maximal operator `𝓜⁺_σ v(x) = (2 − σ) ∫ (Λ δ⁺ − λ δ⁻) |y|^{−d−σ} dy`. -/
def nonlocalPucciPlus (σ lam Lam : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  (2 - σ) * ∫ y, (Lam * max (secondDiff v x y) 0 - lam * max (-secondDiff v x y) 0) *
    ‖y‖ ^ (-((d : ℝ) + σ))

/-- The nonlocal minimal operator `𝓜⁻_σ v(x) = (2 − σ) ∫ (λ δ⁺ − Λ δ⁻) |y|^{−d−σ} dy`. -/
def nonlocalPucciMinus (σ lam Lam : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  (2 - σ) * ∫ y, (lam * max (secondDiff v x y) 0 - Lam * max (-secondDiff v x y) 0) *
    ‖y‖ ^ (-((d : ℝ) + σ))

/-- `u` is integrable against the weight `(1 + |y|)^{−d−σ}`. -/
def IntegrableWeighted (σ : ℝ) (u : E → ℝ) : Prop :=
  Integrable (fun y ↦ u y * (1 + ‖y‖) ^ (-((d : ℝ) + σ)))

open Classical in
/-- `𝓜⁺_σ u ≥ f` in `Ω` in the viscosity sense. -/
def IsNonlocalPucciSub (σ lam Lam : ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableWeighted σ u ∧ ContinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, u y ≤ φ y) →
        f x ≤ nonlocalPucciPlus σ lam Lam (N.piecewise φ u) x

open Classical in
/-- `𝓜⁻_σ u ≤ f` in `Ω` in the viscosity sense. -/
def IsNonlocalPucciSuper (σ lam Lam : ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableWeighted σ u ∧ ContinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, φ y ≤ u y) →
        nonlocalPucciMinus σ lam Lam (N.piecewise φ u) x ≤ f x

open Classical in
/-- **Upper semicontinuous viscosity subsolutions** `I u ≥ f` in `Ω`. -/
def IsNonlocalUpperSub (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableWeighted σ u ∧ UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, u y ≤ φ y) → f x ≤ I (N.piecewise φ u) x

open Classical in
/-- **Lower semicontinuous viscosity supersolutions** `I u ≤ f` in `Ω`. -/
def IsNonlocalLowerSuper (σ : ℝ) (I : (E → ℝ) → E → ℝ) (f : E → ℝ) (Ω : Set E) (u : E → ℝ) :
    Prop :=
  IntegrableWeighted σ u ∧ LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ N : Set E, IsOpen N → x ∈ N → N ⊆ Ω → ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ N →
      (∃ M, ∀ y ∈ N, |φ y| ≤ M) → φ x = u x → (∀ y ∈ N, φ y ≤ u y) → I (N.piecewise φ u) x ≤ f x

end EllipticRegularity
