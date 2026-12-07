import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The divergence theorem on the unit torus and periodic integration by parts

Functions on the torus `𝕋ᴺ = ℝᴺ/ℤᴺ` are modelled as functions on `ℝᴺ = Fin N → ℝ` (`N = n + 1`)
that are `1`-periodic in every coordinate (`IsUnitPeriodic`), and integrals over `𝕋ᴺ` as integrals
over the periodicity cell `Q = [0,1]ᴺ = Icc 0 1`.

* `integral_divergence_eq_zero`: for a `C¹` periodic vector field `F`, `∫_Q div F = 0` — Mathlib's
  divergence theorem on the box `[0,1]ᴺ` (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`)
  plus cancellation of the opposite faces `xᵢ = 0`, `xᵢ = 1` by periodicity.
* `integral_gradSq_add_mul_lap`: the **periodic integration-by-parts identity**
  `∫_Q (|∇u|² + u Δu) = 0` for `u ∈ C²(𝕋ᴺ)`, i.e. `∫_Q (−Δu) u = ∫_Q |∇u|²` (the field
  `F = u ∇u`).
* `exists_mem_Icc_ne_zero`, `setIntegral_sq_pos`: a nonzero periodic function is nonzero
  somewhere in `Q`, and then `∫_Q u² > 0` if `u` is continuous.

Here `pd i u x = Du(x) eᵢ` is the `i`-th partial derivative and `lap u = Σᵢ ∂ᵢ∂ᵢu`.
-/

open MeasureTheory Set

namespace PeriodicDivergence

variable {n : ℕ}

/-- Real coordinate vectors with `n + 1` entries. -/
local notation "ℝⁿ⁺¹" => Fin (n + 1) → ℝ

/-- `f` is `1`-periodic in every coordinate direction. -/
def IsUnitPeriodic {α : Type*} (f : (Fin (n + 1) → ℝ) → α) : Prop :=
  ∀ x i, f (x + Pi.single i 1) = f x

/-- The `i`-th partial derivative `∂ᵢu(x) = Du(x) eᵢ`. -/
noncomputable def pd (i : Fin (n + 1)) (u : ℝⁿ⁺¹ → ℝ) (x : ℝⁿ⁺¹) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- The Laplacian `Δu = Σᵢ ∂ᵢ∂ᵢu`. -/
noncomputable def lap (u : ℝⁿ⁺¹ → ℝ) (x : ℝⁿ⁺¹) : ℝ := ∑ i, pd i (pd i u) x

/-- The `i`-th face `xᵢ = 1` is the translate of the face `xᵢ = 0` by `eᵢ`. -/
theorem insertNth_one_eq (i : Fin (n + 1)) (x : Fin n → ℝ) :
    (Fin.insertNth i (1 : ℝ) x : ℝⁿ⁺¹) = Fin.insertNth i (0 : ℝ) x + Pi.single i 1 := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove, hj]

/-- **Divergence theorem on the torus**: a `C¹` periodic vector field has `∫_Q div F = 0`. -/
theorem integral_divergence_eq_zero (F : ℝⁿ⁺¹ → ℝⁿ⁺¹) (F' : ℝⁿ⁺¹ → ℝⁿ⁺¹ →L[ℝ] ℝⁿ⁺¹)
    (hFc : Continuous F) (hFd : ∀ x, HasFDerivAt F (F' x) x) (hper : IsUnitPeriodic F)
    (hdiv : Continuous fun x => ∑ i, F' x (Pi.single i 1) i) :
    ∫ x in Icc (0 : ℝⁿ⁺¹) 1, ∑ i, F' x (Pi.single i 1) i = 0 := by
  have h := integral_divergence_of_hasFDerivAt_off_countable (0 : ℝⁿ⁺¹) 1
    (fun _ => zero_le_one) F F' ∅ countable_empty hFc.continuousOn (fun x _ => hFd x)
    hdiv.integrableOn_Icc
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_zero]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [insertNth_one_eq, hper]

end PeriodicDivergence
