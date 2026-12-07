import Mathlib.Analysis.InnerProductSpace.Adjoint
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B46.Ref.Background.HarmonicAnalysis.FourierMultiplierL2

namespace GraduateBatchB46

/-! Ported from `PDE.Background.HarmonicAnalysis.FourierMultiplierAdjoint` (reference snapshot `PDE/Background/HarmonicAnalysis/FourierMultiplierAdjoint.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library

open MeasureTheory
open scoped FourierTransform ENNReal ComplexConjugate ComplexInnerProductSpace

noncomputable section

namespace FourierMultiplierL2

namespace BoundedSymbol

variable {V : Type*} [MeasurableSpace V]

/-- The product of two symbols. -/
def mul (s₁ s₂ : BoundedSymbol V) : BoundedSymbol V where
  m := fun x => s₁.m x * s₂.m x
  measurable := s₁.measurable.mul s₂.measurable
  bound := s₁.bound * s₂.bound
  norm_le := fun x => by
    rw [norm_mul]
    exact mul_le_mul (s₁.norm_le x) (s₂.norm_le x) (norm_nonneg _)
      ((norm_nonneg _).trans (s₁.norm_le x))

/-- `(s₁.mul s₂).m x` equals `s₁.m x * s₂.m x`. -/
@[simp] lemma mul_m (s₁ s₂ : BoundedSymbol V) (x : V) : (s₁.mul s₂).m x = s₁.m x * s₂.m x := rfl

end BoundedSymbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierMultiplierL2

end

end Library

end GraduateBatchB46
