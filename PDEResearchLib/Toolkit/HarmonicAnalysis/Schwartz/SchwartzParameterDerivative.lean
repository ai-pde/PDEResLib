import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Distribution.TemperedDistribution
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies

/-!
# Differentiating a tempered functional along a Schwartz-valued family

Source: the "Schwartz-space parameter lemma" used in the heat-kernel representation
`u(x,t) = ⟨f, G(x − ·, t)⟩` of solutions with tempered-distribution data (UT Austin prelims,
Problem 1): if a family `Φ : P → 𝓢(E, F)` of Schwartz functions depends differentiably on the
parameter **in the Schwartz topology**, then `x ↦ ⟨T, Φ x⟩` is differentiable for every continuous
linear functional `T` on `𝓢(E, F)`, with derivative `⟨T, Φ'(x) h⟩`.

Since `𝓢(E, F)` is a Fréchet space (not normed), Mathlib's `HasFDerivAt` does not apply to
`Φ` itself; we encode differentiability in the Schwartz topology by the little-o condition in
**every** Schwartz seminorm (`HasSchwartzFDerivAt`).

## Main declarations

* `SchwartzMap.exists_finset_seminorm_bound`: a continuous linear map `T : 𝓢(E, F) →L[ℝ] G` is
  bounded by a constant times a finite sum of Schwartz seminorms.
* `SchwartzMap.HasSchwartzFDerivAt Φ Φ' x₀`: `p_{k,n}(Φ(x₀ + h) − Φ x₀ − Φ' h) = o(‖h‖)` for all
  `k n`.
* `SchwartzMap.HasSchwartzFDerivAt.hasFDerivAt_clm_apply`: `HasFDerivAt (fun x => T (Φ x))
  (T.comp Φ') x₀`.
* `SchwartzMap.HasSchwartzFDerivAt.comp_clm`: stability under continuous linear maps
  `A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')` of the Schwartz space (e.g. derivatives, multiplication by
  polynomials, Fourier transform).
-/

open Filter Asymptotics Topology
open scoped SchwartzMap

namespace SchwartzMap

variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A continuous linear map out of the Schwartz space is controlled by finitely many Schwartz
seminorms: `‖T φ‖ ≤ C ∑_{(k,n) ∈ s} p_{k,n}(φ)`. -/
theorem exists_finset_seminorm_bound (T : 𝓢(E, F) →L[ℝ] G) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(E, F), ‖T φ‖ ≤ C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ :=
  _root_.Library.SchwartzRef.exists_finset_seminorm_bound T

/-- `Φ : P → 𝓢(E, F)` is differentiable at `x₀` **in the Schwartz topology**, with derivative
`Φ'`: the remainder `Φ(x₀ + h) − Φ x₀ − Φ' h` is `o(‖h‖)` in every Schwartz seminorm. -/
def HasSchwartzFDerivAt (Φ : P → 𝓢(E, F)) (Φ' : P →L[ℝ] 𝓢(E, F)) (x₀ : P) : Prop :=
  toolkit_unfold% (_root_.Library.SchwartzRef.HasSchwartzFDerivAt Φ Φ' x₀)

/-- **Differentiating a tempered functional along a Schwartz-differentiable family.** -/
theorem HasSchwartzFDerivAt.hasFDerivAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    HasFDerivAt (fun x => T (Φ x)) (T.comp Φ') x₀ :=
  _root_.Library.SchwartzRef.HasSchwartzFDerivAt.hasFDerivAt_clm_apply hΦ T

/-- The scalar function `x ↦ ⟨T, Φ x⟩` is continuous at `x₀`. -/
theorem HasSchwartzFDerivAt.continuousAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    ContinuousAt (fun x => T (Φ x)) x₀ :=
  (hΦ.hasFDerivAt_clm_apply T).continuousAt

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **Stability under continuous linear maps of Schwartz space**: if `Φ` is Schwartz-differentiable
with derivative `Φ'` and `A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')` (a derivative, a multiplication by a
polynomial, the Fourier transform, …), then `A ∘ Φ` is Schwartz-differentiable with derivative
`A ∘ Φ'`. -/
theorem HasSchwartzFDerivAt.comp_clm {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)} {x₀ : P}
    (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')) :
    HasSchwartzFDerivAt (fun x => A (Φ x)) (A.comp Φ') x₀ :=
  _root_.Library.SchwartzRef.HasSchwartzFDerivAt.comp_clm hΦ A

end SchwartzMap
