import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.HigherOrder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.ContDiff

/-!
# The general Sobolev embedding `W^{k,p}(E; F) ⊆ C^{i,α}(E; F)`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a finite-dimensional real normed space, `1 ≤ p` and `m ∈ ℕ` with `m p < n < (m + 1) p`.
Every `f ∈ W^{i+1+m,p}(E; F)` has a representative `g ∈ Cⁱ(E; F)` whose classical derivatives
`Dʲg`, `j ≤ i`, are bounded and agree a.e. with the weak derivatives `Dʲf`, and whose top
derivative `Dⁱg` is Hölder continuous with exponent `α = m + 1 - n/p` (Evans §5.6.3, Theorem 6,
for `n/p ∉ ℕ`; with `k = i + 1 + m`, `i = k - ⌊n/p⌋ - 1` and `α = ⌊n/p⌋ + 1 - n/p`).

## Main results

* `PDEResLib.MemWkp.exists_contDiff_holder`: the embedding `W^{i+1+m,p}(E; F) ⊆ C^{i,α}(E; F)`.

## Implementation notes

The continuous representatives of the weak differentials `Dʲf`, `j ≤ i`, come from Morrey's
inequality for `Dʲf ∈ W^{1,q}`, `1/q = 1/p - m/n`
(`PDEResLib.MemWkp.exists_holderWith_weakIteratedFDeriv`),
and they are the classical derivatives of the representative of `f`
(`PDEResLib.HasWeakFTaylorSeriesUpTo.exists_contDiffOn_ae_eq`).
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F}

/-- **The general Sobolev embedding on `E`**: for `F` finite-dimensional, `1 ≤ p` and
`m p < n < (m + 1) p`, every `f ∈ W^{i+1+m,p}(E; F)` has a representative `g ∈ Cⁱ(E; F)` with
`Dʲg = Dʲf` a.e. and `Dʲg` bounded for `j ≤ i`, and `Dⁱg` Hölder continuous with exponent
`m + 1 - n/p`. -/
theorem MemWkp.exists_contDiff_holder {i m : ℕ} {p : ℝ≥0} (hf : MemWkp μ ⊤ p (i + 1 + m) f)
    (hp : 1 ≤ p) (hmp : (m : ℝ) * p < finrank ℝ E)
    (hnp : (finrank ℝ E : ℝ) < (m + 1) * p) :
    ∃ g : E → F, ContDiff ℝ i g ∧ g =ᵐ[μ] f ∧
      (∀ j ≤ i, iteratedFDeriv ℝ j g =ᵐ[μ] weakIteratedFDeriv μ ⊤ j f) ∧
      (∀ j ≤ i, ∃ M : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ j g x‖₊ ≤ M) ∧
      MemHolder (m + 1 - finrank ℝ E / (p : ℝ)).toNNReal (iteratedFDeriv ℝ i g) := by
  have hex (j) (hj : j ≤ i) := (hf.of_le (by omega : j + 1 + m ≤ i + 1 + m))
    |>.exists_holderWith_weakIteratedFDeriv hp hmp hnp
  choose! G hGc hGf hGh hGb using hex
  obtain ⟨g, hgf, hg, hder⟩ := (hf.of_le (by omega : i ≤ i + 1 + m)).hasWeakFTaylorSeriesUpTo
    |>.exists_contDiffOn_ae_eq (G := G) (fun j hj ↦ by rw [restrict_top_eq]; exact hGf j hj)
      fun j hj ↦ (hGc j hj).continuousOn
  have hiter (j) (hj : j ≤ i) : iteratedFDeriv ℝ j g = G j := funext fun x ↦ hder j hj x trivial
  rw [restrict_top_eq] at hgf
  refine ⟨g, contDiffOn_univ.1 hg, hgf, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · exact hiter j hj ▸ hGf j hj
  · exact hiter j hj ▸ hGb j hj
  · exact hiter i le_rfl ▸ hGh i le_rfl

end PDEResLib
