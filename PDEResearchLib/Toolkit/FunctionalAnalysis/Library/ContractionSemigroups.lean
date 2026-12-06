import Mathlib

/-!
# Contraction semigroups and their generators (Evans §7.4.1)

Vocabulary (all in `Library.ContractionSemigroup`, for a real normed space `X`):

* `IsContractionSemigroup S` — `S : ℝ → X →L[ℝ] X` is a contraction semigroup: `S 0 = I`,
  `S (t + s) = S t ∘ S s` and `‖S t‖ ≤ 1` for `t, s ≥ 0`, and `t ↦ S t x` is continuous on
  `[0, ∞)`;
* `HasGeneratorAt S u v` — `(S h u − u)/h → v` as `h ↓ 0`, i.e. `u ∈ D(A)` and `A u = v`;
* `generatorDomain S` — the domain `D(A)` (a submodule), `generatorFun S` — `A` as a total
  function (junk value off `D(A)`);
* `generatorFunIter S k` and `generatorDomainIter S k` — the iterates `Aᵏ` and the iterated
  domains `D(Aᵏ)` (`D(A⁰) = X`, `D(Aᵏ⁺¹) = {u ∈ D(Aᵏ) | Aᵏ u ∈ D(A)}`).

Encodings. A semigroup is a plain function `ℝ → (X →L[ℝ] X)`; only `t ≥ 0` matters, so concrete
families (Fourier multipliers, convolution operators) can be passed without restricting the time
domain. The generator is phrased by the limit relation `HasGeneratorAt` (ambient `Tendsto`), so
callers identify a generator by computing a limit; `generatorFun` is the `limUnder` value, used
only to iterate. The graph of the generator is the relation `{(u, v) | HasGeneratorAt S u v}`
(limits are unique), so closedness of `A` is stated as closedness of that set in `X × X` without a
separate closed-operator vocabulary.

Adapted from the reference snapshot `PDE/Background/FunctionalAnalysis/`
(`ContractionSemigroup.lean`, `SemigroupGenerator.lean`, `SemigroupIteratedDomain.lean`).
-/

namespace Library

/-! ## L90: Contraction semigroups: generators, invariance of the iterated domains, closedness -/

namespace ContractionSemigroup

open Filter Topology Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Contraction semigroup** (Evans §7.4.1) of bounded operators on `X`, indexed by `t ≥ 0`:
identity at `0`, semigroup law, contraction bound and strong continuity on `[0, ∞)`. A `Prop`-valued
bundle of ambient facts, built field by field. Reference:
`ContractionSemigroup.IsContractionSemigroup`
(`PDE/Background/FunctionalAnalysis/ContractionSemigroup.lean`). -/
structure IsContractionSemigroup (S : ℝ → X →L[ℝ] X) : Prop where
  /-- `S(0) = I`. -/
  map_zero : S 0 = ContinuousLinearMap.id ℝ X
  /-- Semigroup law `S(t + s) = S(t) S(s)` for `t, s ≥ 0`. -/
  map_add : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)
  /-- Contraction: `‖S(t)‖ ≤ 1` for `t ≥ 0`. -/
  norm_le : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ 1
  /-- Strong continuity: `t ↦ S(t) x` is continuous on `[0, ∞)`. -/
  continuousOn : ∀ x : X, ContinuousOn (fun t => S t x) (Ici 0)

/-- `u ∈ D(A)` with `A u = v`: the difference quotients `(S(h) u − u)/h` tend to `v` as `h ↓ 0`.
Reference: `ContractionSemigroup.HasGeneratorAt`
(`PDE/Background/FunctionalAnalysis/SemigroupGenerator.lean`). -/
def HasGeneratorAt (S : ℝ → X →L[ℝ] X) (u v : X) : Prop :=
  Tendsto (fun h : ℝ => h⁻¹ • (S h u - u)) (𝓝[>] 0) (𝓝 v)

/-- The domain `D(A)` of the generator: those `u` whose difference quotients `(S(h) u − u)/h`
converge as `h ↓ 0`; a submodule since limits add and scale.
Reference: `ContractionSemigroup.generatorDomain`. -/
def generatorDomain (S : ℝ → X →L[ℝ] X) : Submodule ℝ X where
  carrier := {u | ∃ v, HasGeneratorAt S u v}
  zero_mem' := ⟨0, by
    have : (fun h : ℝ => h⁻¹ • (S h 0 - 0)) = fun _ => 0 := by
      funext h; simp
    unfold HasGeneratorAt; rw [this]; exact tendsto_const_nhds⟩
  add_mem' := fun {u u'} ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', by
    refine (Filter.Tendsto.add hv hv').congr fun r => ?_
    simp only [map_add, smul_sub, smul_add]
    abel⟩
  smul_mem' := fun c u ⟨v, hv⟩ => ⟨c • v, by
    refine (Filter.Tendsto.const_smul hv c).congr fun r => ?_
    simp only [map_smul, smul_sub, smul_comm r⁻¹ c]⟩

namespace IsContractionSemigroup

variable {S : ℝ → X →L[ℝ] X}

end IsContractionSemigroup

end ContractionSemigroup

end Library

namespace Library

namespace ContractionSemigroup

open MeasureTheory Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace IsContractionSemigroup

variable {S : ℝ → X →L[ℝ] X}

end IsContractionSemigroup

end ContractionSemigroup

end Library
