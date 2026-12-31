import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Inclusion
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Boundedness.L2
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.Examples

/-!
# Boundedness of pseudodifferential operators on Sobolev spaces

A pseudodifferential operator with a symbol `a ∈ S^m_{1,0}` maps the Sobolev space `H^s` to
`H^{s−m}` for every real `s`. Here `H^s` is the Bessel potential space with exponent `2`.

## Main definitions

* `sobolevSymbol t s a`: the symbol `⟨ξ⟩^t # a # ⟨ξ⟩^{−s}`.
* `IsSymbol.sobolevCLM`: the operator `Op(a)` as a bounded operator `H^s → H^{s−m}`.

## Main results

* `IsSymbol.pseudodiffOpDistrib_toL2`: on `L²` the extension of `Op(a)` by continuity agrees with
  the operator on tempered distributions.
* `IsSymbol.memSobolev`: **the Sobolev mapping property**: `Op(a) u ∈ H^{s−m}` if `u ∈ H^s`.
* `IsSymbol.toDistribution_sobolevCLM`: the bounded operator `H^s → H^{s−m}` agrees with the
  operator on tempered distributions.
* `IsSymbol.exists_norm_pseudodiffOpDistrib_le`: the estimate `‖Op(a) u‖_{H^t} ≤ C ‖u‖_{H^s}` for
  `t ≤ s − m`.

## Implementation notes

With the Bessel potentials `J^s` the operator `J^{s−m} Op(a) J^{−s}` has a symbol of order `0`, and
the theorem follows from the `L²` bound.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.13.
-/

open MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap ENNReal

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
  {m : ℝ} {a : E × E → F →L[ℂ] G}

/-- On `L²` the extension of `Op(a)` by continuity agrees with the operator on tempered
distributions. -/
theorem IsSymbol.pseudodiffOpDistrib_toL2 (ha : IsSymbol 1 0 m a)
    (hT : IsL2Bounded (pseudodiffOp a)) (f : Lp F 2 (volume : Measure E)) :
    pseudodiffOpDistrib a (f : 𝓢'(E, F)) = (hT.toL2 f : 𝓢'(E, G)) := by
  have h : Continuous fun f : Lp F 2 (volume : Measure E) ↦ pseudodiffOpDistrib a (f : 𝓢'(E, F)) :=
    (pseudodiffOpDistrib a).continuous.comp (Lp.toTemperedDistributionCLM F volume 2).continuous
  have h' : Continuous fun f : Lp F 2 (volume : Measure E) ↦ (hT.toL2 f : 𝓢'(E, G)) :=
    (Lp.toTemperedDistributionCLM G volume 2).continuous.comp hT.toL2.continuous
  have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := (volume : Measure E))
    ENNReal.ofNat_ne_top
  refine congrFun (hd.equalizer h h' (funext fun g ↦ ?_)) f
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  rw [hT.toL2_toLp, Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    pseudodiffOpDistrib_coe ha]

/-- The symbol `⟨ξ⟩^t # a # ⟨ξ⟩^{−s}` of the operator `J^t Op(a) J^{−s}`. -/
def sobolevSymbol (t s : ℝ) (a : E × E → F →L[ℂ] G) : E × E → F →L[ℂ] G :=
  symbolComp (symbolComp (scalarSymbol G fun z ↦ ((bracket z.2 ^ t : ℝ) : ℂ)) a)
    (scalarSymbol F fun z ↦ ((bracket z.2 ^ (-s) : ℝ) : ℂ))

omit [CompleteSpace F] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
/-- The symbol `⟨ξ⟩^{s−m} # a # ⟨ξ⟩^{−s}` has order `0`. -/
theorem IsSymbol.sobolevSymbol (ha : IsSymbol 1 0 m a) (s : ℝ) :
    IsSymbol 1 0 0 (sobolevSymbol (s - m) s a) := by
  have h := ((isSymbol_ofReal_bracket_rpow (E := E) (s - m)).scalarSymbol (F := G)
    |>.symbolComp ha).symbolComp (isSymbol_ofReal_bracket_rpow (-s)).scalarSymbol
  have h1 : s - m + m + -s = 0 := by ring
  rwa [h1] at h

/-- `J^{s−m} Op(a) = Op(⟨ξ⟩^{s−m} # a # ⟨ξ⟩^{−s}) J^s` on tempered distributions. -/
theorem IsSymbol.besselPotential_pseudodiffOpDistrib (ha : IsSymbol 1 0 m a) (s : ℝ)
    (u : 𝓢'(E, F)) :
    besselPotential E G (s - m) (pseudodiffOpDistrib a u)
      = pseudodiffOpDistrib (PDEResLib.sobolevSymbol (s - m) s a) (besselPotential E F s u) := by
  have h1 := (isSymbol_ofReal_bracket_rpow (E := E) (s - m)).scalarSymbol (F := G)
  have h2 := (isSymbol_ofReal_bracket_rpow (E := E) (-s)).scalarSymbol (F := F)
  rw [PDEResLib.sobolevSymbol, ← pseudodiffOpDistrib_comp (h1.symbolComp ha) h2,
    ← pseudodiffOpDistrib_comp h1 ha, pseudodiffOpDistrib_bracket_rpow,
    pseudodiffOpDistrib_bracket_rpow, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, besselPotential_besselPotential_apply, add_neg_cancel,
    besselPotential_zero, ContinuousLinearMap.id_apply]

/-- **The Sobolev mapping property** of pseudodifferential operators: if `a` has order `m` and
`u ∈ H^s`, then `Op(a) u ∈ H^{s−m}`. -/
theorem IsSymbol.memSobolev (ha : IsSymbol 1 0 m a) {s : ℝ} {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) : MemSobolev (s - m) 2 (pseudodiffOpDistrib a u) := by
  obtain ⟨f, hf⟩ := hu
  have hb := ha.sobolevSymbol s
  refine ⟨hb.isL2Bounded.toL2 f, ?_⟩
  rw [ha.besselPotential_pseudodiffOpDistrib, hf, hb.pseudodiffOpDistrib_toL2 hb.isL2Bounded]

/-- **The bounded operator** `Op(a) : H^s → H^{s−m}` for a symbol `a` of order `m`. -/
def IsSymbol.sobolevCLM (ha : IsSymbol 1 0 m a) (s : ℝ) :
    BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E G (s - m) 2 :=
  (BesselPotentialSpace.besselLpₗᵢ E G (s - m) 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L (ha.sobolevSymbol s).isL2Bounded.toL2
    ∘L (BesselPotentialSpace.besselLpₗᵢ E F s 2).toContinuousLinearEquiv.toContinuousLinearMap

/-- The bounded operator `H^s → H^{s−m}` agrees with the operator on tempered distributions. -/
theorem IsSymbol.toDistribution_sobolevCLM (ha : IsSymbol 1 0 m a) (s : ℝ)
    (u : BesselPotentialSpace E F s 2) :
    (ha.sobolevCLM s u).toDistribution = pseudodiffOpDistrib a u.toDistribution := by
  have hb := ha.sobolevSymbol s
  have h1 := ha.besselPotential_pseudodiffOpDistrib s u.toDistribution
  rw [BesselPotentialSpace.besselPotential_toDistribution,
    hb.pseudodiffOpDistrib_toL2 hb.isL2Bounded] at h1
  have h2 := congrArg (besselPotential E G (-(s - m))) h1
  rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply] at h2
  exact h2.symm

/-- **The Sobolev estimate** `‖Op(a) u‖_{H^t} ≤ C ‖u‖_{H^s}` for a symbol `a` of order `m` and
`t ≤ s − m`. -/
theorem IsSymbol.exists_norm_pseudodiffOpDistrib_le (ha : IsSymbol 1 0 m a) {s t : ℝ}
    (hst : t ≤ s - m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢'(E, F)) (hu : MemSobolev s 2 u),
      ∃ h : MemSobolev t 2 (pseudodiffOpDistrib a u),
        ‖BesselPotentialSpace.ofMemSobolev h‖ ≤ C * ‖BesselPotentialSpace.ofMemSobolev hu‖ := by
  let T := ha.sobolevCLM s
  refine ⟨‖T‖, norm_nonneg T, fun u hu ↦ ?_⟩
  let v := BesselPotentialSpace.ofMemSobolev hu
  have hv : (T v).toDistribution = pseudodiffOpDistrib a u := ha.toDistribution_sobolevCLM s v
  have h : MemSobolev t 2 (pseudodiffOpDistrib a u) := (ha.memSobolev hu).mono hst
  refine ⟨h, le_trans ?_ (T.le_opNorm v)⟩
  have h1 : BesselPotentialSpace.ofMemSobolev h = BesselPotentialSpace.inclusion G hst (T v) := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_inclusion, hv]
  rw [h1]
  exact BesselPotentialSpace.norm_inclusion_apply_le hst _

end PDEResLib
