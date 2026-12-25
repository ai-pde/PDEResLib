import PDE.Background.MeasureTheory.MollifiersAndConvolution
import PDE.FunctionSpaces.SobolevSpace.SobolevSpaces

/-!
# Sobolev functions with vanishing weak gradient are constant (Evans §5.10, Problem 10)

On a connected open set `U ⊆ ℝᵈ`, `u ∈ W^{1,p}(U)` with `∂ᵢu = 0` a.e. for all `i` is a.e. equal
to a constant (`Sobolev.WkpU.exists_ae_eq_const_of_weakDeriv_zero`). This is the `W^{1,p}` form of
`Mollifier.ae_eq_const_of_weakDeriv_zero` (proved by mollification, without the Poincaré
inequality); it holds for every exponent `p`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-- **Zero weak gradient on a connected open set ⇒ a.e. constant**, for `u ∈ W^{1,p}(U)`. -/
theorem WkpU.exists_ae_eq_const_of_weakDeriv_zero {p : ℝ≥0∞} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hUc : IsConnected U) (u : WkpU d 1 p U hU)
    (h : ∀ i : Fin d, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] 0) :
    ∃ C : ℝ, ∀ᵐ x ∂(μU d U), (u : (Fin d → ℝ) → ℝ) x = C := by
  apply Mollifier.ae_eq_const_of_weakDeriv_zero hU hUc u.val
  intro i
  have hspec := WeakmultiderivU_spec U u.val (fun _ : Fin 1 => i) (WkpU.hasWeakDeriv u 1 le_rfl _)
  intro ψ hψ
  rw [hspec ψ hψ]
  congr 1
  apply integral_congr_ae
  filter_upwards [h i, (AEEqFun.coeFn_zero :
    ((0 : Lp_locU d 1 U) : (Fin d → ℝ) →ₘ[μU d U] ℝ) =ᵐ[μU d U] 0)] with x hx hx0
  change ψ x • (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x
    = ψ x • ((0 : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x
  rw [hx]
  exact congrArg _ hx0.symm

end Sobolev
