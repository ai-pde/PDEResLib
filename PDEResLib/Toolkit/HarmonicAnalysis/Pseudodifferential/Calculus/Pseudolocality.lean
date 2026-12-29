import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Composition
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.AsymptoticSum

/-!
# Pseudolocality

Let `φ` and `ψ` be smooth functions with bounded derivatives. If `ψ` vanishes near the support of
`φ`, then the operator `φ Op(a) ψ` has a smoothing symbol: every term of the asymptotic expansion of
the symbol `φ (a # ψ)` vanishes.

## Main definitions

* `HasBoundedDerivatives χ`: `χ` is smooth and all its derivatives are bounded.

## Main results

* `IsSymbol.isSmoothingSymbol_localized`: **pseudolocality**: the symbol of `φ Op(a) ψ` is
  smoothing.
* `pseudodiffOp_fst_smul_apply`: the operator with the symbol `φ(x) a(x, ξ)` is `φ Op(a)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open Filter
open scoped ContDiff SchwartzMap Topology

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth function whose derivatives of every order are bounded. -/
structure HasBoundedDerivatives (χ : E → ℂ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The derivatives are bounded. -/
  bound : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ C

namespace HasBoundedDerivatives

variable {χ : E → ℂ}

/-- A function of `x` with bounded derivatives is a symbol of order `0`. -/
theorem isSymbol (h : HasBoundedDerivatives χ) : IsSymbol 1 0 0 fun z : E × E ↦ χ z.1 :=
  isSymbol_of_bounded_iteratedFDeriv h.contDiff h.bound

/-- A function with bounded derivatives has temperate growth. -/
theorem hasTemperateGrowth (h : HasBoundedDerivatives χ) : χ.HasTemperateGrowth :=
  ⟨h.contDiff, fun n ↦ (h.bound n).elim fun C hC ↦ ⟨0, C, fun x ↦ by simpa using hC x⟩⟩

/-- Smooth functions with compact support have bounded derivatives. -/
theorem of_hasCompactSupport (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    HasBoundedDerivatives χ :=
  ⟨h, fun n ↦ (hc.iteratedFDeriv n).exists_bound_of_continuous
    (h.continuous_iteratedFDeriv (by exact_mod_cast le_top))⟩

/-- The function `1 − χ` has bounded derivatives. -/
theorem one_sub (h : HasBoundedDerivatives χ) : HasBoundedDerivatives fun x ↦ 1 - χ x := by
  refine ⟨contDiff_const.sub h.contDiff, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.bound n
  refine ⟨1 + C, fun x ↦ ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun x ↦ 1 - χ x) x
      = iteratedFDeriv ℝ n (fun _ ↦ (1 : ℂ)) x - iteratedFDeriv ℝ n χ x :=
    iteratedFDeriv_sub_apply contDiffAt_const (h.contDiff.contDiffAt.of_le
      (by exact_mod_cast le_top))
  have h2 : ‖iteratedFDeriv ℝ n (fun _ : E ↦ (1 : ℂ)) x‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [iteratedFDeriv_const_of_ne hn.ne']
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add h2 (hC x))

end HasBoundedDerivatives

variable [FiniteDimensional ℝ E]

section Symbol

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {m : ℝ} {a : E × E → F →L[ℂ] G}

/-- The terms of the expansion of `a # b` vanish where `b` vanishes. -/
private theorem symbolCompTerm_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (k : ℕ)
    (a : E × E → G →L[ℂ] H) {b : E × E → F →L[ℂ] G} {z : E × E} (hb : b =ᶠ[𝓝 z] fun _ ↦ 0) :
    symbolCompTerm k a b z = 0 := by
  induction k generalizing a b with
  | zero => simp [symbolCompTerm_zero, hb.self_of_nhds]
  | succ k ih =>
    have h (i) : (fun y ↦ fderiv ℝ b y (stdOrthonormalBasis ℝ E i, 0)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hb.fderiv (𝕜 := ℝ)] with y hy
      rw [hy]
      simp
    simp only [symbolCompTerm, ih _ (h _), Finset.sum_const_zero, smul_zero]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace G]

/-- **Pseudolocality**: if `ψ` vanishes near every point where `φ ≠ 0`, then the symbol
`φ (a # ψ)` of the operator `φ Op(a) ψ` is smoothing. -/
theorem IsSymbol.isSmoothingSymbol_localized (ha : IsSymbol 1 0 m a) {φ ψ : E → ℂ}
    (hφ : HasBoundedDerivatives φ) (hψ : HasBoundedDerivatives ψ)
    (h : ∀ x, φ x = 0 ∨ ψ =ᶠ[𝓝 x] fun _ ↦ 0) :
    IsSmoothingSymbol fun z : E × E ↦
      φ z.1 • PDEResLib.symbolComp a (PDEResLib.scalarSymbol F fun z ↦ ψ z.1) z := by
  intro t
  obtain ⟨N, hN⟩ := exists_nat_ge (m - t)
  have h1 := ha.symbolComp_sub_sum (hψ.isSymbol.scalarSymbol (F := F)) N
  have h2 := (hφ.isSymbol.bilinear (ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] G)) h1).mono
    (show 0 + (m + 0 - N) ≤ t by linarith)
  convert h2 using 2 with z
  change φ z.1 • PDEResLib.symbolComp a (PDEResLib.scalarSymbol F fun z ↦ ψ z.1) z
    = φ z.1 • (PDEResLib.symbolComp a (PDEResLib.scalarSymbol F fun z ↦ ψ z.1) z - _)
  rcases h z.1 with h3 | h3
  · rw [h3, zero_smul, zero_smul]
  · have h4 : (PDEResLib.scalarSymbol F fun z : E × E ↦ ψ z.1) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually h3] with y hy
      rw [PDEResLib.scalarSymbol, hy, zero_smul]
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [symbolCompTerm_eq_zero k a h4, smul_zero], sub_zero]

/-- The operator with the symbol `φ(x) a(x, ξ)` is `φ Op(a)`. -/
theorem pseudodiffOp_fst_smul_apply (ha : IsSymbol 1 0 m a) {φ : E → ℂ}
    (hφ : HasBoundedDerivatives φ) (f : 𝓢(E, F)) (x : E) :
    pseudodiffOp (fun z : E × E ↦ φ z.1 • a z) f x = φ x • pseudodiffOp a f x := by
  have h := hφ.isSymbol.bilinear (ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] G)) ha
  refine (pseudodiffOp_apply h f x).trans ?_
  rw [pseudodiffOp_apply ha, ← MeasureTheory.integral_smul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun ξ ↦ ?_)
  exact smul_comm _ _ _

end Symbol

end PDEResLib
