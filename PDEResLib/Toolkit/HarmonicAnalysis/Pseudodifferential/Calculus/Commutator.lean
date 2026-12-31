import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Composition
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.Examples

/-!
# Commutators of pseudodifferential operators

Let `a ∈ S^{m₁}_{1,0}` be a scalar symbol and `b ∈ S^{m₂}_{1,0}` a symbol with operator values. The
commutator `[Op(a), Op(b)]` is a pseudodifferential operator of order `m₁ + m₂ − 1`, and its leading
term is `(2πi)⁻¹ {a, b}` with the Poisson bracket

`{a, b} = ∑ᵢ (∂_{ξᵢ} a ∂_{xᵢ} b − ∂_{xᵢ} a ∂_{ξᵢ} b)`.

## Main definitions

* `poissonBracket a b`: the Poisson bracket of a scalar function `a` and a vector-valued function
  `b` on `E × E`.
* `commutatorSymbol a b`: the symbol `a # b − b # a` of the commutator.

## Main results

* `pseudodiffOp_commutator`: `Op(a) Op(b) − Op(b) Op(a) = Op(a # b − b # a)`.
* `IsSymbol.commutatorSymbol`: **the commutator has order `m₁ + m₂ − 1`**.
* `IsSymbol.commutatorSymbol_sub`: the difference of the symbol of the commutator and
  `(2πi)⁻¹ {a, b}` has order `m₁ + m₂ − 2`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open scoped ContDiff SchwartzMap Real

noncomputable section

namespace PDEResLib

variable {E F G V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {m₁ m₂ : ℝ} {a : E × E → ℂ}

/-- **The Poisson bracket** `{a, b} = ∑ᵢ (∂_{ξᵢ} a ∂_{xᵢ} b − ∂_{xᵢ} a ∂_{ξᵢ} b)` of a scalar
function `a(x, ξ)` and a function `b(x, ξ)` with values in a vector space. -/
def poissonBracket (a : E × E → ℂ) (b : E × E → V) (z : E × E) : V :=
  ∑ i, (fderiv ℝ a z (0, stdOrthonormalBasis ℝ E i) • fderiv ℝ b z (stdOrthonormalBasis ℝ E i, 0)
    - fderiv ℝ a z (stdOrthonormalBasis ℝ E i, 0) • fderiv ℝ b z (0, stdOrthonormalBasis ℝ E i))

/-- The Poisson bracket of symbols of the orders `m₁` and `m₂` has order `m₁ + m₂ − 1`. -/
theorem IsSymbol.poissonBracket {b : E × E → V} (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    IsSymbol 1 0 (m₁ + m₂ - 1) (poissonBracket a b) := by
  have h1 (i) := (ha.fderiv_snd (stdOrthonormalBasis ℝ E i)).bilinear
    (ContinuousLinearMap.lsmul ℝ ℂ (E := V)) (hb.fderiv_fst (stdOrthonormalBasis ℝ E i))
  have h2 (i) := (ha.fderiv_fst (stdOrthonormalBasis ℝ E i)).bilinear
    (ContinuousLinearMap.lsmul ℝ ℂ (E := V)) (hb.fderiv_snd (stdOrthonormalBasis ℝ E i))
  refine IsSymbol.sum fun i _ ↦ IsSymbol.sub ?_ ?_
  · have h := h1 i
    rw [show m₁ - 1 + (m₂ + 0) = m₁ + m₂ - 1 by ring] at h
    exact h
  · have h := h2 i
    rw [show m₁ + 0 + (m₂ - 1) = m₁ + m₂ - 1 by ring] at h
    exact h

omit [FiniteDimensional ℝ E] in
/-- The derivatives of a scalar symbol times the identity. -/
private theorem fderiv_scalarSymbol (ha : ContDiff ℝ ∞ a) (z v : E × E) :
    fderiv ℝ (scalarSymbol F a) z v = fderiv ℝ a z v • ContinuousLinearMap.id ℂ F := by
  let L : ℂ →L[ℝ] F →L[ℂ] F :=
    (ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] F)).flip (ContinuousLinearMap.id ℂ F)
  have h : HasFDerivAt (scalarSymbol F a) (L ∘L fderiv ℝ a z) z :=
    L.hasFDerivAt.comp z (ha.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun T ↦ T v) h.fderiv

variable [MeasurableSpace E] [BorelSpace E] {b : E × E → F →L[ℂ] G}

/-- The symbol `a # b − b # a` of the commutator of `Op(a)` and `Op(b)`, for a scalar symbol `a`. -/
def commutatorSymbol (a : E × E → ℂ) (b : E × E → F →L[ℂ] G) (z : E × E) : F →L[ℂ] G :=
  symbolComp (scalarSymbol G a) b z - symbolComp b (scalarSymbol F a) z

variable [CompleteSpace G]

/-- The difference of the symbol of the commutator and `(2πi)⁻¹ {a, b}` has order `m₁ + m₂ − 2`. -/
theorem IsSymbol.commutatorSymbol_sub (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    IsSymbol 1 0 (m₁ + m₂ - 2) fun z ↦ PDEResLib.commutatorSymbol a b z
      - (2 * π * Complex.I)⁻¹ • PDEResLib.poissonBracket a b z := by
  have h1 := (ha.scalarSymbol (F := G)).symbolComp_sub_sum hb 2
  have h2 := hb.symbolComp_sub_sum (ha.scalarSymbol (F := F)) 2
  rw [add_comm m₂ m₁] at h2
  have h3 := h1.sub h2
  rw [Nat.cast_ofNat] at h3
  convert h3 using 2 with z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, symbolCompTerm_zero,
    symbolCompTerm_one, PDEResLib.commutatorSymbol, PDEResLib.poissonBracket,
    fderiv_scalarSymbol ha.contDiff, Finset.sum_sub_distrib, smul_sub, PDEResLib.scalarSymbol,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]
  abel

/-- **The commutator** of a scalar pseudodifferential operator of order `m₁` and a
pseudodifferential operator of order `m₂` has order `m₁ + m₂ − 1`. -/
theorem IsSymbol.commutatorSymbol (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) :
    IsSymbol 1 0 (m₁ + m₂ - 1) (commutatorSymbol a b) := by
  have h1 := (ha.commutatorSymbol_sub hb).mono (show m₁ + m₂ - 2 ≤ m₁ + m₂ - 1 by linarith)
  have h2 := (ha.poissonBracket hb).clm_comp
    ((2 * π * Complex.I)⁻¹ • ContinuousLinearMap.id ℝ (F →L[ℂ] G))
  convert h1.add h2 using 2 with z
  exact (sub_add_cancel _ _).symm

/-- **The commutator formula**: `Op(a) Op(b) − Op(b) Op(a) = Op(a # b − b # a)`. -/
theorem pseudodiffOp_commutator [CompleteSpace F] (ha : IsSymbol 1 0 m₁ a)
    (hb : IsSymbol 1 0 m₂ b) :
    pseudodiffOp (scalarSymbol G a) ∘L pseudodiffOp b
      - pseudodiffOp b ∘L pseudodiffOp (scalarSymbol F a)
      = pseudodiffOp (commutatorSymbol a b) := by
  have h1 := (ha.scalarSymbol (F := G)).symbolComp hb
  have h2 := hb.symbolComp (ha.scalarSymbol (F := F))
  rw [add_comm m₂ m₁] at h2
  exact (congrArg₂ (· - ·) (pseudodiffOp_comp ha.scalarSymbol hb)
    (pseudodiffOp_comp hb ha.scalarSymbol)).trans (pseudodiffOp_sub h1 h2).symm

end PDEResLib
