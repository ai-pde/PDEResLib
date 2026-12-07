import PDEResearchLib.Toolkit.HarmonicAnalysis.Pseudodifferential.CordesLocalization
import Mathlib.Data.Set.Finite.List

/-! # Mixed directional derivatives for localized symbols -/

open MeasureTheory SchwartzMap
open scoped ContDiff ENNReal LineDeriv

noncomputable section

namespace PDEResLib

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Successively apply directional derivatives in the order given. -/
def directionalDerivatives (l : List V) (f : V → ℂ) : V → ℂ :=
  l.foldl (fun g v x => fderiv ℝ g x v) f

/-- `directionalDerivatives [] f` equals `f`. -/
@[simp] theorem directionalDerivatives_nil (f : V → ℂ) :
    directionalDerivatives [] f = f := rfl

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Local notation for `WithLp 2 (E × E)`. -/
local notation "P" => WithLp 2 (E × E)
/-- Indices for the coordinates of the finite-dimensional real space `E`. -/
local notation "I" => Fin (Module.finrank ℝ E)

/-- A basis direction in either block of the product. -/
def blockDirection : I ⊕ I → P
  | .inl i => WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, 0)
  | .inr i => WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i)

/-- A word containing at most two derivatives in each block. -/
def IsMixedDerivativeWord (l : List (I ⊕ I)) : Prop :=
  l.countP Sum.isLeft ≤ 2 ∧ l.countP Sum.isRight ≤ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `IsMixedDerivativeWord l`, then `l.length` is bounded above by `4`. -/
theorem IsMixedDerivativeWord.length_le {l : List (I ⊕ I)}
    (hl : IsMixedDerivativeWord l) : l.length ≤ 4 := by
  have he : (fun x : I ⊕ I => decide (¬ x.isLeft = true)) = Sum.isRight := by
    funext x
    cases x <;> rfl
  rw [List.length_eq_countP_add_countP Sum.isLeft, he]
  exact Nat.add_le_add hl.1 hl.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `FourierSchwartz.listDeriv (l₁ ++ l₂) f` equals `FourierSchwartz.listDeriv l₁
(FourierSchwartz.listDeriv l₂ f)`. -/
private theorem listDeriv_append (l₁ l₂ : List P) (f : 𝓢(P, ℂ)) :
    FourierSchwartz.listDeriv (l₁ ++ l₂) f =
      FourierSchwartz.listDeriv l₁ (FourierSchwartz.listDeriv l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append, FourierSchwartz.listDeriv_cons, ih]

/-- The two-letter derivative word differentiating twice in the same first-block direction. -/
private abbrev firstWord (i : I) : List P :=
  [blockDirection (Sum.inl i), blockDirection (Sum.inl i)]

/-- The two-letter derivative word differentiating twice in the same second-block direction. -/
private abbrev secondWord (i : I) : List P :=
  [blockDirection (Sum.inr i), blockDirection (Sum.inr i)]

end Blocks

end PDEResLib
