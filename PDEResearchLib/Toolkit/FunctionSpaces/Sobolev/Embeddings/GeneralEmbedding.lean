import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.HigherOrder
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.ContDiff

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
(`PDEResLib.HasWeakFTaylorSeriesUpTo.contDiffOn_of_ae_eq`).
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
  have hex : ∀ j : ℕ, ∃ G : E → E [×j]→L[ℝ] F, j ≤ i → Continuous G ∧
      G =ᵐ[μ] weakIteratedFDeriv μ ⊤ j f ∧
      MemHolder (m + 1 - finrank ℝ E / (p : ℝ)).toNNReal G ∧ ∃ M : ℝ≥0, ∀ x, ‖G x‖₊ ≤ M := by
    intro j
    by_cases hj : j ≤ i
    · obtain ⟨G, hG⟩ := (hf.of_le (by omega : j + 1 + m ≤ i + 1 + m))
        |>.exists_holderWith_weakIteratedFDeriv hp hmp hnp
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose G hG using hex
  set g : E → F := fun x => continuousMultilinearCurryFin0 ℝ E F (G 0 x)
  have hG0 : ∀ x, G 0 x = (continuousMultilinearCurryFin0 ℝ E F).symm (g x) := fun x => by
    simp [g]
  have hgf : g =ᵐ[μ] f := ((hG 0 (Nat.zero_le _)).2.1).mono fun x hx => by
    simp only [g, hx, weakIteratedFDeriv_zero_apply, LinearIsometryEquiv.apply_symm_apply]
  have hgc : Continuous g :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (hG 0 (Nat.zero_le _)).1
  have hD := (hf.of_le (by omega : i ≤ i + 1 + m)).hasWeakFTaylorSeriesUpTo
  obtain ⟨hcd, hder⟩ := hD.contDiffOn_of_ae_eq (by rwa [restrict_top_eq]) hgc.continuousOn
    (G := G) (fun j _ hj => by rw [restrict_top_eq]; exact (hG j hj).2.1)
    (fun j _ hj => (hG j hj).1.continuousOn)
  have hiter : ∀ j ≤ i, ∀ x, iteratedFDeriv ℝ j g x = G j x := by
    intro j hj x
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hG0]; ext m; simp
    · exact hder j hpos hj x (mem_univ x)
  refine ⟨g, contDiffOn_univ.1 hcd, hgf, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · exact EventuallyEq.trans (Eventually.of_forall fun x => hiter j hj x) (hG j hj).2.1
  · obtain ⟨M, hM⟩ := (hG j hj).2.2.2
    exact ⟨M, fun x => (hiter j hj x).symm ▸ hM x⟩
  · have : iteratedFDeriv ℝ i g = G i := funext (hiter i le_rfl)
    rw [this]; exact (hG i le_rfl).2.2.1

end PDEResLib
