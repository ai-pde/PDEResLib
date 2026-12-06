import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeakDerivatives
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Density

/-! # Derivative orders and velocity weights in AMUXY JFA (2012) -/

open PDEResLib TopologicalSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The order of the velocity part of a phase multi-index. -/
def velocityOrder (a : PhaseMultiIndex 3 3) : ℕ := ∑ j : Fin 3, a (.inr j)

/-- Velocity order is monotone in the coordinate multiplicities. -/
theorem velocityOrder_mono : Monotone velocityOrder := by
  intro a b hab
  exact Finset.sum_le_sum fun j _ => hab (.inr j)

/-- The derivative family with total order at most `N` and velocity order at most `M`. -/
def derivativeOrders (N M : ℕ) : PhaseDerivativeSet 3 3 where
  indices := {a | (∑ i, a i) ≤ N ∧ velocityOrder a ≤ M}
  finite := by
    apply Set.finite_coe_iff.mp
    let encode (a : {a : PhaseMultiIndex 3 3 | (∑ i, a i) ≤ N ∧ velocityOrder a ≤ M})
        (i : Fin 3 ⊕ Fin 3) : Fin (N + 1) :=
      ⟨a.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans a.property.1)⟩
    exact Finite.of_injective encode fun a b hab =>
      Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))
  zero_mem := by simp [velocityOrder]
  downward_closed h ha :=
    ⟨(Finset.sum_le_sum fun i _ => h i).trans ha.1, (velocityOrder_mono h).trans ha.2⟩

/-- Component exponent in the ordinary mixed-derivative space. -/
def polynomialWeightExponent (ℓ : ℝ) (a : PhaseMultiIndex 3 3) : ℝ :=
  ℓ - (velocityOrder a : ℝ)

/-- Component exponent obtained using the modified base velocity weight of Theorem 1.5. -/
def modifiedWeightExponent (s γ ℓ : ℝ) (a : PhaseMultiIndex 3 3) : ℝ :=
  |2 * s + γ| * polynomialWeightExponent ℓ a

end KineticTheory.Boltzmann.AMUXY.JFA
