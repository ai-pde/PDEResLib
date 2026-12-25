import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences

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
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- the family as bounded continuous functions on `K`
  set Fb : ℕ → (K →ᵇ ℝ) := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => F j x, (hF j).continuous.comp continuous_subtype_val⟩ with hFbdef
  have hFb_apply : ∀ j (x : K), Fb j x = F j x := fun j x => rfl
  set A : Set (K →ᵇ ℝ) := Set.range Fb with hAdef
  have hA_in : ∀ (f : K →ᵇ ℝ) (x : K), f ∈ A → f x ∈ Metric.closedBall (0 : ℝ) M := by
    rintro f x ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hFb_apply]
    exact hM j x
  have hA_equi : Equicontinuous ((↑) : A → K → ℝ) := by
    refine (LipschitzWith.uniformEquicontinuous (fun f : A => (f : K → ℝ)) L ?_).equicontinuous
    rintro ⟨f, j, hj⟩
    show LipschitzWith L (f : K → ℝ)
    rw [← hj]
    have h := (hF j).comp (LipschitzWith.subtype_val K)
    rw [mul_one] at h
    exact h
  have hA_cpt : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall _ _) A hA_in hA_equi
  obtain ⟨g, -, φ, hφ, hg⟩ := hA_cpt.tendsto_subseq (x := Fb) fun j => subset_closure ⟨j, rfl⟩
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  refine ⟨N, fun i hi j hj x hx => ?_⟩
  have h1 := hN i hi j hj
  have h2 := BoundedContinuousFunction.dist_coe_le_dist (f := Fb (φ i)) (g := Fb (φ j)) ⟨x, hx⟩
  rw [hFb_apply, hFb_apply, Real.dist_eq] at h2
  exact h2.trans (le_of_lt h1)

end EquiLipschitz
