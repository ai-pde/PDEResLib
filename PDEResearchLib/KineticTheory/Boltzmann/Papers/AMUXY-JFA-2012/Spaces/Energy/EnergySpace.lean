import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives

/-! # The real phase energy spaces of AMUXY JFA (2012)

The existence theorems of [AMUXY12] use three families of weighted Sobolev spaces on
`ℝ³_x × ℝ³_v`, each a space of functions `g` with weighted weak derivatives `∂^α_β g` in `L²`:

* `H^N(ℝ³_x; L²(ℝ³_v))`, spatial derivatives only (Theorem 1.4, Section 5.2);
* `H^N_ℓ(ℝ⁶)`, all derivatives with `|α| + |β| ≤ N`, weighted by `W^{ℓ-|β|} = ⟨v⟩^{ℓ-|β|}`
  (Theorem 1.3, Section 5.1);
* `H̃^N_ℓ(ℝ⁶)`, the same derivatives with the modified weight `W̃^{ℓ-|β|}` of Theorem 1.5.

They are specializations of the generic phase Sobolev space `PhaseSobolevSpace I w` (a derivative
family `I` and a weight for each multi-index).

## Main definitions

* `SpatialSobolevSpace N`, `PolynomialSobolevSpace N ℓ`, `ModifiedSobolevSpace N s γ ℓ`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The spatial derivative energy space, with no velocity weights or derivatives. -/
abbrev SpatialSobolevSpace (N : ℕ) :=
  PhaseSobolevSpace (derivativeOrders N 0) (fun _ => ContinuousWeight.one ⊤)

/-- The ordinary mixed-derivative energy space with velocity weight loss: `H^N_ℓ(ℝ⁶)`, with weight
`⟨v⟩^{ℓ-|β|}` on `∂^α_β g`. -/
abbrev PolynomialSobolevSpace (N : ℕ) (ℓ : ℝ) :=
  PhaseSobolevSpace (derivativeOrders N N)
    (ContinuousWeight.bracketRpow (Vel 3) ∘ polynomialWeightExponent ℓ)

/-- The mixed-derivative energy space of Theorem 1.5, with the modified weight exponent
`modifiedWeightExponent s γ ℓ` on `∂^α_β g`. -/
abbrev ModifiedSobolevSpace (N : ℕ) (s γ ℓ : ℝ) :=
  PhaseSobolevSpace (derivativeOrders N N)
    (ContinuousWeight.bracketRpow (Vel 3) ∘ modifiedWeightExponent s γ ℓ)

end KineticTheory.Boltzmann.AMUXY.JFA
