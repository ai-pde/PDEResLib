import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Boundedness.Sobolev
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Pseudolocality

/-!
# Local Sobolev regularity

The Sobolev regularity of `Op(a) u` near a point depends only on the regularity of `u` near this
point. This follows from pseudolocality: `φ Op(a) ψ` has a smoothing symbol, if `ψ` vanishes near
the support of `φ`.

## Main results

* `pseudodiffOpDistrib_fst`: the operator with the symbol `χ(x)` is the multiplication by `χ`.
* `IsSymbol.memSobolev_localized`: **the local Sobolev mapping property**: if `u ∈ H^t` for some `t`
  and `χ u ∈ H^s`, where `χ = 1` near the support of `φ`, then `φ Op(a) u ∈ H^{s−m}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.16 and Section 18.1.
-/

open TemperedDistribution Filter
open scoped ContDiff SchwartzMap Topology

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Tempered distributions -/

section Distrib

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace G] [FiniteDimensional ℂ G] {m : ℝ} {a : E × E → F →L[ℂ] G}

/-- The operator with the symbol `φ(x) a(x, ξ)` on tempered distributions is `φ Op(a)`. -/
theorem pseudodiffOpDistrib_fst_smul (ha : IsSymbol 1 0 m a) {φ : E → ℂ}
    (hφ : HasBoundedDerivatives φ) :
    pseudodiffOpDistrib (fun z : E × E ↦ φ z.1 • a z)
      = smulLeftCLM G φ ∘L pseudodiffOpDistrib a := by
  have h : IsSymbol 1 0 (0 + m) fun z : E × E ↦ φ z.1 • a z :=
    hφ.isSymbol.bilinear (ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] G)) ha
  refine temperedDistribution_clm_ext fun f ↦ ?_
  rw [pseudodiffOpDistrib_coe h, ContinuousLinearMap.comp_apply, pseudodiffOpDistrib_coe ha]
  ext ψ
  rw [smulLeftCLM_apply_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [pseudodiffOp_fst_smul_apply ha hφ,
    SchwartzMap.smulLeftCLM_apply_apply hφ.hasTemperateGrowth, smul_eq_mul, smul_smul,
    mul_comm (φ x)]

/-- The operator with the symbol `χ(x)` is the multiplication by `χ`. -/
theorem pseudodiffOpDistrib_fst {χ : E → ℂ} (hχ : HasBoundedDerivatives χ) :
    pseudodiffOpDistrib (scalarSymbol F fun z : E × E ↦ χ z.1) = smulLeftCLM F χ :=
  (pseudodiffOpDistrib_fst_smul (isSymbol_const (ContinuousLinearMap.id ℂ F)) hχ).trans
    (by rw [pseudodiffOpDistrib_id, ContinuousLinearMap.comp_id])

end Distrib

section Local

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [FiniteDimensional ℂ G] {m s t : ℝ} {a : E × E → F →L[ℂ] G}

/-- Multiplication by a smooth function with bounded derivatives preserves the Sobolev spaces. -/
theorem HasBoundedDerivatives.memSobolev_smulLeftCLM {χ : E → ℂ} (hχ : HasBoundedDerivatives χ)
    {u : 𝓢'(E, F)} (hu : MemSobolev s 2 u) : MemSobolev s 2 (smulLeftCLM F χ u) := by
  rw [← pseudodiffOpDistrib_fst hχ]
  simpa using hχ.isSymbol.scalarSymbol.memSobolev hu

/-- **The local Sobolev mapping property**: let `u ∈ H^t` for some `t`, and let `χ = 1` near every
point where `φ ≠ 0`. If `χ u ∈ H^s`, then `φ Op(a) u ∈ H^{s−m}`. -/
theorem IsSymbol.memSobolev_localized (ha : IsSymbol 1 0 m a) {φ χ : E → ℂ}
    (hφ : HasBoundedDerivatives φ) (hχ : HasBoundedDerivatives χ)
    (h : ∀ x, φ x = 0 ∨ χ =ᶠ[𝓝 x] fun _ ↦ 1) {u : 𝓢'(E, F)} (hu : MemSobolev t 2 u)
    (hχu : MemSobolev s 2 (smulLeftCLM F χ u)) :
    MemSobolev (s - m) 2 (smulLeftCLM G φ (pseudodiffOpDistrib a u)) := by
  let ψ : E → ℂ := fun x ↦ 1 - χ x
  have hψ : HasBoundedDerivatives ψ := hχ.one_sub
  have h1 := ha.isSmoothingSymbol_localized hφ hψ fun x ↦ (h x).imp_right fun hx ↦ by
    filter_upwards [hx] with y hy
    simp only [ψ, hy, sub_self]
  have hc := ha.symbolComp (hψ.isSymbol.scalarSymbol (F := F))
  -- The decomposition `u = χ u + (1 − χ) u`.
  have h2 : u = smulLeftCLM F χ u + smulLeftCLM F ψ u := by
    have h3 := congrArg (fun T ↦ T u) (smulLeftCLM_add (F := F) hχ.hasTemperateGrowth
      hψ.hasTemperateGrowth)
    refine Eq.trans ?_ h3
    have h4 : χ + ψ = fun _ ↦ 1 := by
      ext x
      simp [ψ]
    rw [h4]
    exact (one_smul ℂ u).symm.trans (smulLeftCLM_const 1 u).symm
  have h3 : smulLeftCLM G φ (pseudodiffOpDistrib a (smulLeftCLM F ψ u))
      = pseudodiffOpDistrib
        (fun z ↦ φ z.1 • PDEResLib.symbolComp a (PDEResLib.scalarSymbol F fun z ↦ ψ z.1) z) u := by
    rw [pseudodiffOpDistrib_fst_smul hc hφ, ← pseudodiffOpDistrib_comp ha hψ.isSymbol.scalarSymbol,
      pseudodiffOpDistrib_fst hψ]
    rfl
  rw [h2, map_add, map_add, h3]
  refine (hφ.memSobolev_smulLeftCLM (ha.memSobolev hχu)).add ?_
  simpa using (h1 (t - (s - m))).memSobolev hu

end Local

end PDEResLib
