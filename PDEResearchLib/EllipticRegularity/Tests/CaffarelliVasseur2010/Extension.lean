import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonIntegral
import PDEResearchLib.Toolkit.FunctionSpaces.BMO.Basic

/-!
# Caffarelli–Vasseur: the extension and the local energy inequalities

Points of `ℝᴺ × ℝ` are `WithLp 2 (ℝᴺ × ℝ)` (`pt x z`), the half-space is `z > 0`
(`upperHalfSpace E`, `E = ℝᴺ`), and `θ*(t, ·) = poissonExtension (θ t)` is the
harmonic extension of `θ(t)` (`Toolkit/FunctionSpaces/Sobolev/Fractional/Extension/Poisson.lean`);
`θ* − k` is the extension of `θ − k`.

The paper's cubes: `B_R = (−R, R)ᴺ` (`BMO.cube 0 R`), `B*_R = B_R × (0, R)`, and `box R` is the
open set `B_R × (−R, R)` in which cutoffs `η(x, z)` are supported (they may be nonzero on `z = 0`).

* `LocalEnergyDrift θ v a b R` — the **localized truncated energy inequality with drift**: for every
  level `k`, every `C²` cutoff `η(t, x, z)` supported in `box R`, almost every `t₁ ∈ (a, b)` and
  every `t₂ ∈ (t₁, b]` (a.e. `t₁`, as for weak limits),
  `∫_{t₁}^{t₂} ∫_{z>0} |∇(η (θ* − k)₊)|² + ½ ∫ η(t₂)² (θ(t₂) − k)₊²
     ≤ ½ ∫ η(t₁)² (θ(t₁) − k)₊² + ∫_{t₁}^{t₂} ∫_{z>0} |∇η|² (θ* − k)₊²
       + ∫_{t₁}^{t₂} ∫ η ∂ₜη (θ − k)₊² + ∫_{t₁}^{t₂} ∫ η ∇ₓη · v (θ − k)₊²`,
  the bottom integrals at `z = 0`. This is what testing (1) against `η² (θ − k)₊` (and the extension
  against `η² (θ* − k)₊`) gives, **before** the drift term is estimated. It is the paper's solution
  concept: Theorem 2 needs only these inequalities, and the class is invariant under the moving
  frames `y ↦ y − x(s)` of §7 (the `∂ₜη` term turns `v` into `v − ẋ`). The nonnegative terms are in
  `ℝ≥0∞`; the left-hand ones are required finite.
* `LocalEnergy Φ θ a b R` — inequality **(9)**, the output of Proposition 5: time-independent
  cutoffs, the drift term absorbed into a constant `Φ`.
-/

open MeasureTheory PDEResLib

open PDEResLib.Laplace (poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)
local notation "P" => WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)

/-- The point `(x, z)` of `ℝᴺ × ℝ`. -/
def pt (x : E) (z : ℝ) : P := WithLp.toLp 2 (x, z)

/-- The open box `B_R × (−R, R)` where cutoffs live. -/
def box (R : ℝ) : Set P := {p | (WithLp.ofLp p).1 ∈ BMO.cube 0 R ∧ |(WithLp.ofLp p).2| < R}

/-- The cylinder `Q_r = (−r, 0] × B_r` (the paper's `[−r, 0] × B_r`; time scales like space). -/
def cyl (r : ℝ) : Set (ℝ × E) := Set.Ioc (-r) 0 ×ˢ BMO.cube 0 r

/-- The extended cylinder `Q*_r = (−r, 0] × B*_r`, `B*_r = B_r × (0, r)`. -/
def cylStar (r : ℝ) : Set (ℝ × P) := Set.Ioc (-r) 0 ×ˢ (box r ∩ upperHalfSpace E)

/-- `θ*(t, p)`, the harmonic extension of `θ(t)` at `p`. -/
def ext (θ : ℝ → E → ℝ) (q : ℝ × P) : ℝ := poissonExtension (θ q.1) q.2

/-- `|∇(η (F − k)₊)|²` at `p` (with `∇(F − k)₊ = 1_{F>k} ∇F`). -/
def truncGradSq (η F : P → ℝ) (k : ℝ) (p : P) : ℝ :=
  ‖max (F p - k) 0 • fderiv ℝ η p + (if k < F p then η p else 0) • fderiv ℝ F p‖ ^ 2

/-- `|∇η|² (F − k)₊²` at `p`. -/
def cutoffGradSq (η F : P → ℝ) (k : ℝ) (p : P) : ℝ :=
  ‖fderiv ℝ η p‖ ^ 2 * max (F p - k) 0 ^ 2

/-- Cutoffs supported in `box R`: compact support inside the open box. -/
def IsBoxCutoff (R : ℝ) (η : P → ℝ) : Prop :=
  ContDiff ℝ 2 η ∧ HasCompactSupport η ∧ tsupport η ⊆ box R

/-- The **localized truncated energy inequality with drift** on `(a, b] × box R`. -/
def LocalEnergyDrift (θ : ℝ → E → ℝ) (v : ℝ → E → E) (a b R : ℝ) : Prop :=
  ∀ k : ℝ, ∀ η : ℝ → P → ℝ, ContDiff ℝ 2 (Function.uncurry η) → (∀ t, IsBoxCutoff R (η t)) →
    ∀ᵐ t₁ ∂(volume.restrict (Set.Ioo a b)), ∀ t₂ : ℝ, t₁ < t₂ → t₂ ≤ b →
      let grad := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq (η t) (poissonExtension (θ t)) k p)
      let bottom := fun t => ∫⁻ x, ENNReal.ofReal (η t (pt x 0) ^ 2 * max (θ t x - k) 0 ^ 2)
      let cut := ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (cutoffGradSq (η t) (poissonExtension (θ t)) k p)
      grad < ⊤ ∧ bottom t₂ < ⊤ ∧
        grad.toReal + (bottom t₂).toReal / 2 ≤ (bottom t₁).toReal / 2 + cut.toReal +
          (∫ t in Set.Ioc t₁ t₂, ∫ x, η t (pt x 0) * deriv (fun s => η s (pt x 0)) t *
            max (θ t x - k) 0 ^ 2) +
          ∫ t in Set.Ioc t₁ t₂, ∫ x, η t (pt x 0) * fderiv ℝ (η t) (pt x 0) (pt (v t x) 0) *
            max (θ t x - k) 0 ^ 2

/-- Inequality **(9)** with constant `Φ` on `(a, b] × box R`, for every level. -/
def LocalEnergy (Φ : ℝ) (θ : ℝ → E → ℝ) (a b R : ℝ) : Prop :=
  ∀ k : ℝ, ∀ η : P → ℝ, IsBoxCutoff R η →
    ∀ᵐ t₁ ∂(volume.restrict (Set.Ioo a b)), ∀ t₂ : ℝ, t₁ < t₂ → t₂ ≤ b →
    (∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
        ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) k p)) +
      ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t₂ x - k) 0 ^ 2) ≤
    (∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t₁ x - k) 0 ^ 2)) +
      ENNReal.ofReal Φ *
        ((∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ x,
            ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ t x - k) 0 ^ 2)) +
          ∫⁻ t in Set.Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) k p))

end CaffarelliVasseur2010
