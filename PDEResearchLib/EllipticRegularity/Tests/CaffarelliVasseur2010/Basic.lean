import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Caffarelli–Vasseur (2010): basic notions

Space `ℝᴺ = EuclideanSpace ℝ (Fin N)`, time `ℝ`; a time-dependent function is `θ : ℝ → ℝᴺ → ℝ`.

* `halfEnergy f = ∫∫ |f(x) − f(y)|² |x − y|^{−N−1} dx dy` — the `Ḣ^{1/2}` energy in Gagliardo form;
  it equals `c_N ‖Λ^{1/2} f‖²_{L²}` (`Λ = (−Δ)^{1/2}`), and the constant `c_N` is absorbed in the
  constants of the theorems.
* `LevelSetEnergy c θ` — the **level-set energy inequalities** of Theorem 1: for every level
  `λ ≥ 0`, with `θ_λ = (θ − λ)₊`,
  `∫ θ_λ(t₂)² + c ∫_{t₁}^{t₂} [θ_λ(s)]²_{Ḣ^{1/2}} ds ≤ ∫ θ_λ(t₁)²`
  for `t₁ = 0` and **almost every** `t₁ > 0`, and every `t₂ > t₁`.

The paper states the inequalities for `λ > 0` and all `t₁ > 0`. Its proof uses the level `λ = 0` and
the initial time (`U₀ ≤ ‖θ₀‖²`), so we include them; and the solutions built in Appendix C (weak
limits) satisfy them only for almost every `t₁`, like Leray's strong energy inequality, which is all
the proofs use.
-/

open MeasureTheory

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The `Ḣ^{1/2}` energy in Gagliardo form, `∫∫ |f(x) − f(y)|² |x − y|^{−N−1}`. -/
def halfEnergy (f : E → ℝ) : ENNReal :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f y) ^ 2 * ‖x - y‖ ^ (-((N : ℝ) + 1)))

/-- The level-set energy inequality at level `λ` between the times `t₁ < t₂`. -/
def LevelSetEnergyAt (c : ℝ) (θ : ℝ → E → ℝ) (lam t₁ t₂ : ℝ) : Prop :=
  (∫⁻ x, ENNReal.ofReal (max (θ t₂ x - lam) 0 ^ 2)) +
      ENNReal.ofReal c * ∫⁻ s in Set.Ioc t₁ t₂, halfEnergy (fun x => max (θ s x - lam) 0) ≤
    ∫⁻ x, ENNReal.ofReal (max (θ t₁ x - lam) 0 ^ 2)

/-- The **level-set energy inequalities** with dissipation constant `c`: from `t₁ = 0` and from
almost every `t₁ > 0`, to every later `t₂`. -/
def LevelSetEnergy (c : ℝ) (θ : ℝ → E → ℝ) : Prop :=
  ∀ lam : ℝ, 0 ≤ lam →
    (∀ t₂ : ℝ, 0 < t₂ → LevelSetEnergyAt c θ lam 0 t₂) ∧
      ∀ᵐ t₁ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ t₂ : ℝ, t₁ < t₂ → LevelSetEnergyAt c θ lam t₁ t₂

end CaffarelliVasseur2010
