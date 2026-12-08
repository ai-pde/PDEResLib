import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak solutions of divergence-form equations: function-level definitions

Function-level (as opposed to `Lp`-class-level) definitions on `EuclideanSpace ℝ (Fin d)`:

* `Elliptic.Fn.IsTestFunction Ω φ` — `φ ∈ C_c^∞(Ω)`;
* `Elliptic.Fn.pderiv i φ x = Dφ(x) eᵢ` — the partial derivative `∂ᵢφ`;
* `Elliptic.Fn.IsH1 Ω u p` — `u ∈ H¹(Ω)` with weak gradient `p`: `u, pᵢ ∈ L²(Ω)` and
  `∫_Ω u ∂ᵢφ = −∫_Ω pᵢ φ` for every `φ ∈ C_c^∞(Ω)`;
* `Elliptic.Fn.IsWeakSolution Ω a f u p` — `u ∈ H¹(Ω)` (weak gradient `p`) is a weak solution of
  `−Σᵢⱼ ∂ᵢ(aᵢⱼ ∂ⱼu) = f` in `Ω`: `∫_Ω Σᵢⱼ aᵢⱼ ∂ⱼu ∂ᵢφ = ∫_Ω f φ` for every `φ ∈ C_c^∞(Ω)`.

Together with two bookkeeping facts about `pderiv` (continuity for `C¹` functions; vanishing
outside the topological support).
-/

open MeasureTheory
open scoped ContDiff

namespace Elliptic.Fn

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `φ ∈ C_c^∞(Ω)`: smooth, compactly supported, with support inside `Ω`. -/
def IsTestFunction (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The partial derivative `∂ᵢφ(x) = Dφ(x) eᵢ`. -/
noncomputable def pderiv (i : Fin d) (φ : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `u ∈ H¹(Ω)` with weak gradient `p = (p₁, …, p_d)`: `u ∈ L²(Ω)`, `pᵢ ∈ L²(Ω)`, and
`∫_Ω u ∂ᵢφ = −∫_Ω pᵢ φ` for all `φ ∈ C_c^∞(Ω)`. -/
structure IsH1 (Ω : Set E) (u : E → ℝ) (p : E → Fin d → ℝ) : Prop where
  /-- `u` belongs to $L^2$ with respect to `volume.restrict Ω`. -/
  memLp : MemLp u 2 (volume.restrict Ω)
  /-- For every `i`, the map `fun x => p x i` belongs to $L^2$ with respect to `volume.restrict
  Ω`. -/
  grad_memLp : ∀ i, MemLp (fun x => p x i) 2 (volume.restrict Ω)
  /-- For every `(i : Fin d) (φ : E → ℝ)`, if `IsTestFunction Ω φ`, then `∫ x in Ω, u x * pderiv i
  φ x` equals `-∫ x in Ω, p x i * φ x`. -/
  weak_deriv : ∀ (i : Fin d) (φ : E → ℝ), IsTestFunction Ω φ →
    ∫ x in Ω, u x * pderiv i φ x = -∫ x in Ω, p x i * φ x

/-- `∂ᵢφ` vanishes outside the topological support of `φ`. -/
theorem pderiv_eq_zero_of_notMem_tsupport {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) (i : Fin d) :
    pderiv i φ x = 0 := by
  have h : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  unfold pderiv
  rw [h.fderiv_eq, fderiv_fun_const]
  rfl

end Elliptic.Fn
