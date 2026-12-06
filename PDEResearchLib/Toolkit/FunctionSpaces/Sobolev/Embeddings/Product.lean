import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Product.Sobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.HigherOrder

/-!
# Products of `H¹` functions on the whole space

Let `E` be a real normed space of dimension `n ≥ 3` with an additive Haar measure `μ` and `F` a
finite-dimensional real normed space. By the Gagliardo–Nirenberg–Sobolev inequality
`H¹(E) ⊆ L^{2*}(E)`, `2* = 2n/(n - 2)`, and by Hölder's inequality with `1/2* + 1/2 = 1/n'`,
`n' = n/(n - 1)`, the product of two `H¹` functions lies in `W^{1,n'}(E)`: both `u • v` and
`D(u • v) = u • Dv + Du ⊗ v` are in `L^{n'}`.

## Main results

* `PDEResLib.MemWkp.smul_of_memWkp_two`: `u ∈ H¹(E)`, `v ∈ H¹(E; F)` give
  `u • v ∈ W^{1,n/(n-1)}(E; F)` (`n/(n-1) = 1*`, `PDEResLib.sobolevConjugate n 1`).
-/

open MeasureTheory TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- `H¹(E; G) ⊆ L^{2*}(E; G)` for `n = dim E ≥ 3` and finite-dimensional `G`. -/
private theorem MemWkp.memLp_sobolevConjugate_two {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {f : E → G} (hn : 3 ≤ finrank ℝ E)
    (hf : MemWkp μ ⊤ 2 1 f) : MemLp f (sobolevConjugate (finrank ℝ E) 2) μ := by
  have h2 : (2 : ℝ≥0) < finrank ℝ E := by exact_mod_cast (by omega : 2 < finrank ℝ E)
  have hf' : MemWkp μ ⊤ ((2 : ℝ≥0) : ℝ≥0∞) (0 + 1) f := by simpa using hf
  have h := memWkp_zero_iff.1 (hf'.memWkp_sobolevConjugate one_le_two h2)
  simpa using h

/-- **`H¹ · H¹ ⊆ W^{1,n/(n-1)}`**: for `n = dim E ≥ 3`, `u ∈ H¹(E)` and `v ∈ H¹(E; F)`, the product
`u • v` lies in `W^{1,n/(n-1)}(E; F)` (`n/(n-1) = sobolevConjugate n 1`), with weak differential
`u • Dv + Du ⊗ v` (`PDEResLib.MemWkp.weakFDeriv_smul`). -/
theorem MemWkp.smul_of_memWkp_two (hn : 3 ≤ finrank ℝ E) {u : E → ℝ} {v : E → F}
    (hu : MemWkp μ ⊤ 2 1 u) (hv : MemWkp μ ⊤ 2 1 v) :
    MemWkp μ ⊤ (sobolevConjugate (finrank ℝ E) 1) 1 (fun x => u x • v x) := by
  set n := finrank ℝ E
  have hn1 : (1 : ℝ≥0) < n := by exact_mod_cast (by omega : 1 < n)
  have hn2 : (2 : ℝ≥0) < n := by exact_mod_cast (by omega : 2 < n)
  have ha := sobolevConjugate_pos (n := n) two_pos hn2
  have hr := sobolevConjugate_pos (n := n) one_pos hn1
  have hT := holderTriple_ofReal (NNReal.coe_pos.2 ha) two_pos (NNReal.coe_pos.2 hr) (by
    rw [inv_sobolevConjugate two_pos hn2, inv_sobolevConjugate one_pos hn1]
    push_cast
    ring)
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat] at hT
  have hu2 := MemWkp.memLp_sobolevConjugate_two hn hu
  have hv2 := MemWkp.memLp_sobolevConjugate_two hn hv
  exact hu.smul_of_holderTriple (p := 2) (q := 2) hv (by simpa using hu2) (by simpa using hv2)

end PDEResLib
