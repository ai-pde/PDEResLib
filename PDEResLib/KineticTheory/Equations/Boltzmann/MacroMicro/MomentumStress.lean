import PDEResLib.KineticTheory.Equations.Boltzmann.MacroMicro.TransportExpansion

/-! # Elimination of the time derivative from the spatial momentum stress -/

namespace KineticTheory.Boltzmann

/-- The quadratic coefficient for a diagonal entry of the velocity polynomial. -/
def macroDiagonalIdx (i : Fin 3) : MacroMomentIdx := .inr (.inl i)

/-- The quadratic coefficient of the product of successive velocity coordinates. -/
def macroCyclicIdx (i : Fin 3) : MacroMomentIdx := .inr (.inr (.inl i))

/-- The combinations of the quadratic equations used to estimate the
spatial momentum gradients. The common time derivative cancels on the diagonal. -/
def macroMomentumStress (r : MacroMomentIdx → ℝ) (i j : Fin 3) : ℝ :=
  if j = i then 3 * r (macroDiagonalIdx i) - ∑ k, r (macroDiagonalIdx k)
  else if j = i + 1 then r (macroCyclicIdx i) else r (macroCyclicIdx j)

/-- The momentum stress is the sum of the symmetric gradient and the
diagonal correction in the equation for the macroscopic momentum. -/
theorem macroMomentumStress_transport (dt : MacroCoefficients) (dx : Fin 3 → MacroCoefficients)
    (i j : Fin 3) :
    macroMomentumStress (macroTransportMomentCoefficients dt dx) i j =
      (dx j).momentum i + (dx i).momentum j +
        if j = i then (dx i).momentum i - ∑ k, (dx k).momentum k else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [macroMomentumStress, macroDiagonalIdx, macroCyclicIdx, macroTransportMomentCoefficients,
      Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 by rfl, show (1 : Fin 3) + 1 = 2 by rfl,
      show (2 : Fin 3) + 1 = 0 by rfl] <;> ring

/-- Once mixed spatial partial derivatives commute, the divergence of
the stress equals the Laplacian plus the diagonal second derivative.
This is the elliptic identity for momentum in the interaction estimate. -/
theorem macroMomentumStress_divergence
    (dt : Fin 3 → MacroCoefficients) (dxx : Fin 3 → Fin 3 → MacroCoefficients)
    (hsym : ∀ i j k, (dxx i j).momentum k = (dxx j i).momentum k) (i : Fin 3) :
    (∑ j, macroMomentumStress (macroTransportMomentCoefficients (dt j) (dxx j)) i j) =
      (∑ j, (dxx j j).momentum i) + (dxx i i).momentum i := by
  simp only [macroMomentumStress_transport, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hsym _ i]
  abel

end KineticTheory.Boltzmann
