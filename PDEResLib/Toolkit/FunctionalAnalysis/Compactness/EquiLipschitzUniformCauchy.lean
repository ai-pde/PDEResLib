import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Arzelà–Ascoli for equi-Lipschitz, uniformly bounded sequences

A sequence of real functions on a metric space which is uniformly bounded and uniformly Lipschitz
has a subsequence which is uniformly Cauchy on every compact set
(`EquiLipschitz.exists_subseq_uniformCauchyOn_compact`). This is the form of the Arzelà–Ascoli
theorem used for mollified families (Rellich–Kondrachov) and for Lipschitz representatives of
`W^{1,∞}` functions (the `L^∞` Poincaré–Wirtinger inequality).

Proof: restrict to the compact set `K` and view the functions as elements of `K →ᵇ ℝ`; the range
is equicontinuous (uniform Lipschitz constant) with values in a compact interval, so its closure is
compact (`BoundedContinuousFunction.arzela_ascoli`); a convergent subsequence
(`IsCompact.tendsto_subseq`) is Cauchy in the sup norm.
-/

open Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace EquiLipschitz

variable {X : Type*} [PseudoMetricSpace X]

/-- **Arzelà–Ascoli for equi-Lipschitz, uniformly bounded sequences**: a subsequence is uniformly
Cauchy on the compact set `K`. -/
theorem exists_subseq_uniformCauchyOn_compact {K : Set X} (hK : IsCompact K)
    (F : ℕ → X → ℝ) {L : ℝ≥0} {M : ℝ} (hF : ∀ j, LipschitzWith L (F j))
    (hM : ∀ j x, |F j x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ K, |F (φ i) x - F (φ j) x| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- the family as bounded continuous functions on `K`
  let Fb (j : ℕ) : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K ↦ F j x, (hF j).continuous.comp continuous_subtypeVal⟩
  have hcpt : IsCompact (closure (Set.range Fb)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨j, rfl⟩
      simpa [Fb] using hM j x
    · refine (LipschitzWith.uniformEquicontinuous _ L ?_).equicontinuous
      rintro ⟨_, j, rfl⟩
      change LipschitzWith L (F j ∘ Subtype.val)
      simpa only [mul_one] using (hF j).comp (LipschitzWith.subtypeVal K)
  obtain ⟨g, -, φ, hφ, hg⟩ := hcpt.tendsto_subseq fun j ↦ subset_closure ⟨j, rfl⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  exact ⟨N, fun i hi j hj x hx ↦ (BoundedContinuousFunction.dist_coe_le_dist
    (f := Fb (φ i)) (g := Fb (φ j)) ⟨x, hx⟩).trans (hN i hi j hj).le⟩

end EquiLipschitz
