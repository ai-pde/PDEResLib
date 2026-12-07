import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Contraction.ContractionSemigroup
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.ClosedOperatorIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.ContractionSemigroups

/-!
# The infinitesimal generator of a contraction semigroup (Evans §7.4.1)

Let `S : ℝ → (X →L[ℝ] X)` be a contraction semigroup (`ContractionSemigroup.IsContractionSemigroup`)
on a normed space `X`. Its **generator** `A` is the (unbounded) operator

* `D(A) = { u ∈ X : lim_{h ↓ 0} (S(h) u − u) / h exists }` (`generatorDomain`, a subspace),
* `A u = lim_{h ↓ 0} (S(h) u − u) / h` for `u ∈ D(A)` (`generator`, a linear map `D(A) →ₗ[ℝ] X`).

The limit relation `(S(h) u − u) / h → v` (`h ↓ 0`) is `HasGeneratorAt S u v`; limits are unique,
so `generator` is characterised by `hasGeneratorAt_generator` / `generator_eq_of_hasGeneratorAt`.

Main results (Evans §7.4.1, Theorem 1):

* `IsContractionSemigroup.hasGeneratorAt_apply`: `S(t) D(A) ⊆ D(A)` and `A S(t) u = S(t) A u`
  (`generator_apply_semigroup`);
* `IsContractionSemigroup.hasDerivWithinAt_Ioi`: `t ↦ S(t) u` has right derivative `S(t) A u`;
* `IsContractionSemigroup.sub_eq_integral`: `S(t) u − u = ∫₀ᵗ S(s) A u ds` for `u ∈ D(A)`;
* `IsContractionSemigroup.isClosedOperator_generator`: **`A` is a closed operator** (its graph is
  closed; the proof passes the identity `S(t) u − u = ∫₀ᵗ S(s) A u ds` to the closure of the graph
  and divides by `t ↓ 0`).
-/

open Filter Topology Set MeasureTheory intervalIntegral

namespace ContractionSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `(S(h) u − u) / h → v` as `h ↓ 0`: `u ∈ D(A)` with `A u = v`. -/
def HasGeneratorAt (S : ℝ → X →L[ℝ] X) (u v : X) : Prop :=
  toolkit_unfold% (_root_.Library.ContractionSemigroup.HasGeneratorAt S u v)

namespace HasGeneratorAt

variable {S : ℝ → X →L[ℝ] X}

/-- The generator of `S` takes `0` to `0`. -/
theorem zero : HasGeneratorAt S 0 0 := by
  have : (fun h : ℝ => h⁻¹ • (S h 0 - 0)) = fun _ => 0 := by
    funext h; simp
  unfold HasGeneratorAt; rw [this]; exact tendsto_const_nhds

/-- If the generator of `S` takes `u` to `v` and the generator of `S` takes `u'` to `v'`, then the
generator of `S` takes `u + u'` to `v + v'`. -/
theorem add {u v u' v' : X} (h : HasGeneratorAt S u v) (h' : HasGeneratorAt S u' v') :
    HasGeneratorAt S (u + u') (v + v') := by
  have := Filter.Tendsto.add h h'
  refine this.congr fun r => ?_
  simp only [map_add, smul_sub, smul_add]
  abel

/-- If the generator of `S` takes `u` to `v`, then the generator of `S` takes `c • u` to `c • v`.
-/
theorem smul {u v : X} (c : ℝ) (h : HasGeneratorAt S u v) : HasGeneratorAt S (c • u) (c • v) := by
  have := Filter.Tendsto.const_smul h c
  refine this.congr fun r => ?_
  simp only [map_smul, smul_sub, smul_comm r⁻¹ c]

end HasGeneratorAt

/-- The domain `D(A)` of the generator: those `u` for which `(S(h) u − u)/h` converges as `h ↓ 0`. -/
def generatorDomain (S : ℝ → X →L[ℝ] X) : Submodule ℝ X :=
  toolkit_formula% (_root_.Library.ContractionSemigroup.generatorDomain S) presenting (
    {
        carrier := {u | ∃ v, HasGeneratorAt S u v}
        zero_mem' := ⟨0, HasGeneratorAt.zero⟩
        add_mem' := fun ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', hv.add hv'⟩
        smul_mem' := fun c _ ⟨v, hv⟩ => ⟨c • v, hv.smul c⟩ })

namespace IsContractionSemigroup

variable {S : ℝ → X →L[ℝ] X}

/-- `s ↦ S(s) w` is interval integrable on `[0, t]` (`t ≥ 0`). -/
theorem intervalIntegrable (hS : IsContractionSemigroup S) {t : ℝ} (ht : 0 ≤ t) (w : X) :
    IntervalIntegrable (fun s => S s w) volume 0 t :=
  ((hS.continuousOn w).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

section Complete

variable [CompleteSpace X]

end Complete

end IsContractionSemigroup

end ContractionSemigroup
