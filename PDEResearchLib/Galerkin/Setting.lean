import PDEResearchLib.Toolkit.FunctionalAnalysis.Duality.GelfandTriple
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Abstract Galerkin theory, I: the setting

Everything is abstract — no function spaces, no domains:

* the Gelfand triple `V ⊂ H ⊂ V'` is the Toolkit's `PDEResLib.GelfandTriple V H`
  (`Toolkit/FunctionalAnalysis/Duality/GelfandTriple.lean`: a continuous, injective embedding
  `ι : V →L[ℝ] H` with dense range, and `j : H →L[ℝ] V'`), here with `V` a real Hilbert space;
* `Basis G`: a Galerkin basis `w : ℕ → V` with `(ι wₖ)` orthonormal in `H` and span dense in `V`;
  `approx d = Σₖ dₖ wₖ` and the `H`-projection coefficients `coeffH m h = (⟪h, ι wₖ⟫)ₖ<m`;
* `IsTimeTest T φ`: `C¹` test functions in time vanishing on `[T, ∞)`. The forms and weak
  formulations of the two problem classes live in `Parabolic/Form.lean` and `Hyperbolic/Form.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A Galerkin basis: `(ι wₖ)` orthonormal in `H`, `span (wₖ)` dense in `V`. -/
structure Basis (G : GelfandTriple V H) where
  /-- The sequence of trial vectors in the energy space. -/
  w : ℕ → V
  /-- The images of the trial vectors in the pivot space are orthonormal. -/
  orthonormal : Orthonormal ℝ (fun k => G.ι (w k))
  /-- The linear span of the trial vectors is dense in the energy space. -/
  dense : (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤

namespace Basis

variable {G : GelfandTriple V H} (B : Basis G)

/-- The Galerkin approximation `Σₖ dₖ wₖ`. -/
noncomputable def approx {m : ℕ} (d : Fin m → ℝ) : V := ∑ k, d k • B.w k

/-- The coefficients of the `H`-orthogonal projection onto `span (wₖ)ₖ<m`. -/
def coeffH (m : ℕ) (h : H) : Fin m → ℝ := fun k => ⟪h, G.ι (B.w k)⟫

/-- `ι (Σₖ dₖ wₖ) = Σₖ dₖ ι wₖ`. -/
theorem ι_approx {m : ℕ} (d : Fin m → ℝ) :
    G.ι (B.approx d) = ∑ k, d k • G.ι (B.w k) := by
  simp [approx, map_sum, map_smul]

/-- The first `m` vectors `ι wₖ` are orthonormal. -/
theorem orthonormal_fin (m : ℕ) : Orthonormal ℝ (fun k : Fin m => G.ι (B.w k)) :=
  B.orthonormal.comp _ Fin.val_injective

/-- The pivot-space inner product of two Galerkin sums equals the Euclidean inner product of their
coefficient vectors. -/
theorem inner_approx {m : ℕ} (d e : Fin m → ℝ) :
    ⟪G.ι (B.approx d), G.ι (B.approx e)⟫ = ∑ k, d k * e k := by
  rw [B.ι_approx, B.ι_approx, (B.orthonormal_fin m).inner_sum]
  simp

/-- The squared pivot-space norm of a Galerkin sum equals the sum of the squared coefficients. -/
theorem norm_approx_sq {m : ℕ} (d : Fin m → ℝ) : ‖G.ι (B.approx d)‖ ^ 2 = ∑ k, d k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, B.inner_approx]
  simp [sq]

/-- Orthogonal projection onto the first `m` Galerkin modes is contractive in the pivot norm. -/
theorem norm_projH_le (m : ℕ) (h : H) : ‖G.ι (B.approx (B.coeffH m h))‖ ≤ ‖h‖ := by
  have hB := (B.orthonormal_fin m).sum_inner_products_le h (s := Finset.univ)
  have hsq : ‖G.ι (B.approx (B.coeffH m h))‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [B.norm_approx_sq]
    refine le_trans (le_of_eq ?_) hB
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [coeffH, real_inner_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- The span of `(ι wₖ)` is dense in `H`. -/
theorem dense_span_H :
    ⊤ ≤ (Submodule.span ℝ (Set.range fun k => G.ι (B.w k))).topologicalClosure := by
  set S := Submodule.span ℝ (Set.range fun k => G.ι (B.w k))
  have hmap : (Submodule.span ℝ (Set.range B.w)).map (G.ι : V →ₗ[ℝ] H) = S := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  -- `range ι ⊆ closure S`
  have hrange : Set.range G.ι ⊆ (S.topologicalClosure : Set H) := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ closure (Submodule.span ℝ (Set.range B.w) : Set V) := by
      rw [← Submodule.topologicalClosure_coe, B.dense]; trivial
    have := map_mem_closure G.ι.continuous hv (t := (S : Set H)) (fun x hx => by
      rw [← hmap]; exact ⟨x, hx, rfl⟩)
    rwa [← Submodule.topologicalClosure_coe] at this
  intro x _
  have hcl : closure (Set.range G.ι) ⊆ (S.topologicalClosure : Set H) :=
    closure_minimal hrange S.isClosed_topologicalClosure
  exact hcl (G.denseRange x)

/-- The Hilbert basis `(ι wₖ)` of `H`. -/
noncomputable def hilbertBasisH : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mk B.orthonormal B.dense_span_H

/-- The `k`th vector of the induced Hilbert basis is the image of the `k`th Galerkin vector. -/
theorem hilbertBasisH_apply (k : ℕ) : B.hilbertBasisH k = G.ι (B.w k) := by
  unfold hilbertBasisH; rw [HilbertBasis.coe_mk]

/-- The `H`-projections converge: `Pₘ h → h` in `H`. -/
theorem tendsto_projH (h : H) :
    Tendsto (fun m => G.ι (B.approx (B.coeffH m h))) atTop (𝓝 h) := by
  have hs := (B.hilbertBasisH.hasSum_repr h).tendsto_sum_nat
  refine hs.congr fun m => ?_
  rw [B.ι_approx]
  refine (Fin.sum_univ_eq_sum_range (fun k => B.hilbertBasisH.repr h k • B.hilbertBasisH k)
    m).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [HilbertBasis.repr_apply_apply, B.hilbertBasisH_apply, coeffH, real_inner_comm]

include B in
/-- `V` is separable when it has a Galerkin basis. -/
theorem separableSpace : TopologicalSpace.SeparableSpace V := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h1 : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range B.w) : Set V) :=
    (Set.countable_range B.w).isSeparable.span
  have h2 := h1.closure
  rwa [← Submodule.topologicalClosure_coe, B.dense, Submodule.top_coe] at h2

end Basis

/-- Time test functions: `C¹`, vanishing on `[T, ∞)`. -/
def IsTimeTest (T : ℝ) (φ : ℝ → ℝ) : Prop := ContDiff ℝ 1 φ ∧ ∀ t, T ≤ t → φ t = 0

end AbstractGalerkin
