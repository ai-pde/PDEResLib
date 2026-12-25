import PDE.FunctionSpaces.SobolevSpace.ClassicalWeakDerivatives
import PDE.FunctionSpaces.SobolevSpace.ChainRuleLipschitz

/-!
# Higher weak derivatives are weak derivatives of lower ones

If `g = ∂_{s 0} u` weakly on `U` and `h = ∂^s u` weakly on `U` for a multi-index
`s : Fin (n+1) → Fin d`, then `h = ∂^{tail s} g` weakly on `U`
(`Sobolev.isWeakMultiDerivU_tail`). The proof only uses the left peeling
`∂^s ψ = ∂_{s 0}(∂^{tail s} ψ)` of the classical derivative of a test function
(`Sobolev.iterDerivAlong_succ_left`), applied with the test function `∂^{tail s} ψ`.

In particular, for `u ∈ W^{k,p}(U)` with `k ≥ 2` the second weak derivative `∂_{ij} u` is the
weak `∂_j`-derivative of the first weak derivative `∂_i u`
(`Sobolev.WkpU.isWeakMultiDerivU_weakDerivClass_tail`). This is the step
"if `u ∈ W^{2,p}` then `u'` has an `Lᵖ` weak derivative" used to show that functions such as
`|x|` are not in `W^{2,p}`.
-/

open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- **Peeling one weak derivative**: if `g` is the weak `∂_{s 0}`-derivative of `u` and `h` is the
weak `∂^s`-derivative of `u`, then `h` is the weak `∂^{tail s}`-derivative of `g`. -/
theorem isWeakMultiDerivU_tail {n : ℕ} (s : Fin (n + 1) → Fin d) {u g h : Lp_locU d 1 U}
    (hg : IsWeakMultiDerivU U (fun _ : Fin 1 => s 0) u g)
    (hh : IsWeakMultiDerivU U s u h) :
    IsWeakMultiDerivU U (Fin.tail s) g h := by
  intro ψ hψ
  have hψn : ContDiff ℝ (n + 1) ψ := hψ.2.2.of_le (by exact_mod_cast le_top)
  have hθ : iterDerivAlong ψ (Fin.tail s) ∈ Cc_inftyU d U := iterDerivAlong_mem_Cc_inftyU hψ _
  have e1 := hg (iterDerivAlong ψ (Fin.tail s)) hθ
  have e2 := hh ψ hψ
  -- `∂_{s 0} (∂^{tail s} ψ) = ∂^s ψ`
  have hpt : ∀ x, iteratedFDeriv ℝ 1 (iterDerivAlong ψ (Fin.tail s)) x
      (unitSeq (fun _ : Fin 1 => s 0)) = iteratedFDeriv ℝ (n + 1) ψ x (unitSeq s) := by
    intro x
    change iterDerivAlong (iterDerivAlong ψ (Fin.tail s)) (fun _ : Fin 1 => s 0) x
      = iterDerivAlong ψ s x
    rw [iterDerivAlong_one, iterDerivAlong_succ_left hψn s x]
  simp only [hpt] at e1
  have e3 : ∫ x, iterDerivAlong ψ (Fin.tail s) x • (g : (Fin d → ℝ) → ℝ) x ∂μU d U
      = (-1 : ℝ) ^ n • ∫ x, ψ x • (h : (Fin d → ℝ) → ℝ) x ∂μU d U := by
    have h12 := e1.symm.trans e2
    simp only [smul_eq_mul] at h12 ⊢
    linear_combination (-1 : ℝ) * h12
  change ∫ x, (g : (Fin d → ℝ) → ℝ) x • iterDerivAlong ψ (Fin.tail s) x ∂μU d U = _
  rw [← e3]
  congr 1
  funext x
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Second weak derivatives of Sobolev functions**: for `u ∈ W^{k,p}(U)`, `k ≥ 2`, and a
multi-index `s` of length `2`, the weak derivative `∂^s u` is the weak `∂_{s 1}`-derivative of
the first weak derivative `∂_{s 0} u`. -/
theorem WkpU.isWeakMultiDerivU_weakDerivClass_tail {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}
    (u : WkpU d k p U hU) (hk : ((2 : ℕ+) : ℕ) ≤ k) (s : Fin 2 → Fin d) :
    IsWeakMultiDerivU U (Fin.tail s)
      (WkpU.weakDerivClass u 1 (le_trans (by norm_num) hk) (fun _ : Fin 1 => s 0))
      (WkpU.weakDerivClass u 2 hk s) :=
  isWeakMultiDerivU_tail s (WeakmultiderivU_spec _ _ _ _) (WeakmultiderivU_spec _ _ _ _)

end Sobolev
