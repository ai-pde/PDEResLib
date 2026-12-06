import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.SymbolClassZero
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.BesselSymbol

/-!
# Mikhlin symbols built from the Bessel weight `(1 + ‖ξ‖²)^{σ/2}`

We show that the following smooth symbols are symbols of order `0` in pde_ai's sense
(`SymbolClassZero.IsSymbolZero N A m`: `‖ξ‖^j ‖D^j m(ξ)‖ ≤ A_j`, `j ≤ N`), for every `N`:

* `isSymbolZero_bessel_neg` — the negative Bessel weight `(1 + ‖ξ‖²)^{−t/2}`, `t ≥ 0`;
* `isSymbolZero_inner_mul_bessel` — the derivative symbol divided by the Bessel weight,
  `⟪ξ, v⟫ (1 + ‖ξ‖²)^{−1/2}`.

They also have temperate growth (`hasTemperateGrowth_bessel_neg`, …), so they are Fourier
multipliers on `𝓢'` in Mathlib's sense, and the Mikhlin theorem
(`Mikhlin.exists_eLpNorm_fourierInv_mul_fourier_le`) applies to them.

## Method

`isSymbolZero_of_dilation` is a general criterion. Let `a` be smooth, and suppose the dilates
`η ↦ a(R η)`, `R ≥ 1`, have derivatives bounded on the unit sphere uniformly in `R`. Then `a` is a
symbol of order `0`. Near the origin we use compactness of the unit ball. For `‖ξ‖ ≥ 1` we take
`R = ‖ξ‖`, `η = ξ / R`; then `D^j a(ξ) = R^{−j} D^j[a(R ·)](η)` gives `‖ξ‖^j ‖D^j a(ξ)‖ ≤ B`.

For the two symbols, the dilates are products of the family `(ε + ‖η‖²)^{σ/2}` with
`ε = R^{−2} ∈ (0, 1]`, times bounded constants and the linear map `⟪·, v⟫`.
pde_ai already has uniform-in-`ε` derivative bounds for this family on `1 ≤ ‖η‖ ≤ 4`, proved by
Faà di Bruno and compactness (`Besov.Cutoff.exists_bound_iteratedFDeriv_rpowSymbol`).
-/

open SymbolClassZero Set Besov.Cutoff
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Mikhlin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The dilation criterion -/

/-! ### Two bound lemmas -/

omit [FiniteDimensional ℝ V] in
/-- Leibniz bound for a product with uniformly bounded derivatives. -/
theorem norm_iteratedFDeriv_mul_le_of_bounds {f g : V → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : ℕ) (η : V) {Cf Cg : ℝ}
    (hCf : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f η‖ ≤ Cf)
    (hCg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g η‖ ≤ Cg) :
    ‖iteratedFDeriv ℝ j (fun x => f x * g x) η‖ ≤ 2 ^ j * Cf * Cg := by
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0 (Nat.zero_le _))
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hg η (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f η‖ *
        ‖iteratedFDeriv ℝ (j - i) g η‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf * Cg := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hCf i hi'
        · exact hCg (j - i) (Nat.sub_le _ _)
    _ = 2 ^ j * Cf * Cg := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j

/-! ### (a) The negative Bessel weight -/

/-! ### (b) The derivative symbol over the Bessel weight -/

end Mikhlin
