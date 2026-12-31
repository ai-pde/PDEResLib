import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Adjoint
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.AsymptoticSum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The symbol is determined by the operator

A pseudodifferential operator has only one symbol. It follows that the product `a # b` of symbols
has the algebraic properties of the composition of operators.

## Main results

* `IsSymbol.eq_of_pseudodiffOp_eq`: **uniqueness of the symbol**: if `Op(a) = Op(b)`, then `a = b`.
* `symbolComp_assoc`: `(a # b) # c = a # (b # c)`.
* `symbolComp_id`, `id_symbolComp`: the symbol `1` is the unit.
* `IsSmoothingSymbol.symbolComp_left`, `IsSmoothingSymbol.symbolComp_right`: the smoothing symbols
  are an ideal.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E F G H K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-! ### Uniqueness of the symbol -/

section Unique

variable [CompleteSpace F] [CompleteSpace G]

/-- A symbol vanishes if its operator is `0`. -/
private theorem IsSymbol.eq_zero_of_pseudodiffOp_eq_zero {ρ δ m : ℝ} {a : E × E → F →L[ℂ] G}
    (ha : IsSymbol ρ δ m a) (h : pseudodiffOp a = 0) : a = 0 := by
  ext ⟨x, ξ₀⟩ v
  let g : E → G := fun ξ ↦ (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) v
  have hg : Continuous g := by
    refine (contDiff_fourierChar.continuous.comp (continuous_const.inner continuous_id)).smul ?_
    exact (ha.contDiff.continuous.comp (Continuous.prodMk_right x)).clm_apply continuous_const
  have h1 : ∀ᵐ ξ, g ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable fun φ hφ hφc ↦ ?_
    have hc : HasCompactSupport fun ξ ↦ φ ξ • v := hφc.smul_right
    let f : 𝓢(E, F) := hc.toSchwartzMap (hφ.smul contDiff_const)
    have h2 : pseudodiffOp a (𝓕⁻ f : 𝓢(E, F)) x = 0 := by rw [h]; rfl
    rw [pseudodiffOp_apply ha, FourierTransform.fourier_fourierInv_eq] at h2
    refine Eq.trans (integral_congr_ae (.of_forall fun ξ ↦ ?_)) h2
    change φ ξ • (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) v = (𝐞 ⟪x, ξ⟫ : ℂ) • a (x, ξ) (φ ξ • v)
    rw [(a (x, ξ)).map_smul_of_tower, smul_comm]
  have h2 : g = 0 := (Continuous.ae_eq_iff_eq volume hg continuous_const).1 h1
  have h3 := congrFun h2 ξ₀
  exact (smul_eq_zero.1 h3).resolve_left (Circle.coe_ne_zero _)

/-- **Uniqueness of the symbol**: symbols with the same operator are equal. -/
theorem IsSymbol.eq_of_pseudodiffOp_eq {m m' : ℝ} {a b : E × E → F →L[ℂ] G}
    (ha : IsSymbol 1 0 m a) (hb : IsSymbol 1 0 m' b) (h : pseudodiffOp a = pseudodiffOp b) :
    a = b := by
  have ha' := ha.mono (le_max_left m m')
  have hb' := hb.mono (le_max_right m m')
  have h1 := (ha'.sub hb').eq_zero_of_pseudodiffOp_eq_zero
    (by rw [pseudodiffOp_sub ha' hb', h, sub_self])
  ext z : 1
  exact sub_eq_zero.1 (congrFun h1 z)

end Unique

/-! ### Algebraic properties of the product of symbols -/

section Algebra

variable [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] [CompleteSpace K] {m₁ m₂ m₃ : ℝ}

/-- The product of symbols is associative. -/
theorem symbolComp_assoc {a : E × E → H →L[ℂ] K} {b : E × E → G →L[ℂ] H} {c : E × E → F →L[ℂ] G}
    (ha : IsSymbol 1 0 m₁ a) (hb : IsSymbol 1 0 m₂ b) (hc : IsSymbol 1 0 m₃ c) :
    symbolComp (symbolComp a b) c = symbolComp a (symbolComp b c) := by
  refine ((ha.symbolComp hb).symbolComp hc).eq_of_pseudodiffOp_eq
    (ha.symbolComp (hb.symbolComp hc)) ?_
  rw [← pseudodiffOp_comp (ha.symbolComp hb) hc, ← pseudodiffOp_comp ha hb,
    ← pseudodiffOp_comp ha (hb.symbolComp hc), ← pseudodiffOp_comp hb hc]
  rfl

omit [CompleteSpace H] [CompleteSpace K] in
/-- The symbol `1` is a right unit. -/
theorem symbolComp_id {a : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 m₁ a) :
    symbolComp a (fun _ ↦ ContinuousLinearMap.id ℂ F) = a := by
  refine (ha.symbolComp (isSymbol_const _)).eq_of_pseudodiffOp_eq ha ?_
  rw [← pseudodiffOp_comp ha (isSymbol_const _), pseudodiffOp_id]
  rfl

omit [CompleteSpace H] [CompleteSpace K] in
/-- The symbol `1` is a left unit. -/
theorem id_symbolComp {a : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 m₁ a) :
    symbolComp (fun _ ↦ ContinuousLinearMap.id ℂ G) a = a := by
  refine ((isSymbol_const _).symbolComp ha).eq_of_pseudodiffOp_eq ha ?_
  rw [← pseudodiffOp_comp (isSymbol_const _) ha, pseudodiffOp_id]
  rfl

omit [CompleteSpace F] [CompleteSpace G] [CompleteSpace K] in
/-- The product of a smoothing symbol and a symbol is smoothing. -/
theorem IsSmoothingSymbol.symbolComp_right {a : E × E → G →L[ℂ] H} {b : E × E → F →L[ℂ] G}
    (ha : IsSmoothingSymbol a) (hb : IsSymbol 1 0 m₂ b) :
    IsSmoothingSymbol (symbolComp a b) := fun r ↦ by
  simpa using (ha (r - m₂)).symbolComp hb

omit [CompleteSpace F] [CompleteSpace G] [CompleteSpace K] in
/-- The product of a symbol and a smoothing symbol is smoothing. -/
theorem IsSmoothingSymbol.symbolComp_left {a : E × E → G →L[ℂ] H} {b : E × E → F →L[ℂ] G}
    (ha : IsSymbol 1 0 m₁ a) (hb : IsSmoothingSymbol b) :
    IsSmoothingSymbol (symbolComp a b) := fun r ↦ by
  simpa using ha.symbolComp (hb (r - m₁))

end Algebra

end PDEResLib
