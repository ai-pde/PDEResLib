import PDEResLib.Toolkit.FunctionSpaces.Holder.LocalHolder

/-!
# Lipschitz, `C^k` and graph boundaries

A set `Ω` in a real normed space `E` has a *graph boundary of class `R`* if near every frontier
point it is the region above the graph of a function of class `R` over a hyperplane. The
hyperplane is the kernel of a continuous linear functional `ℓ`, and the graph is taken along a
transversal direction `v` with `ℓ v = 1` (an oblique graph; no inner product is needed).

The local condition is a sandwich: on an open neighbourhood `U` of the frontier point, `Ω` contains
the strict supergraph `{g (π x) < ℓ x}` and is contained in the closed supergraph
`{g (π x) ≤ ℓ x}`, where `π = kerProjAlong ℓ hv` is the projection onto `ker ℓ` along `v`. For an
open `Ω` this is equivalent to `Ω ∩ U = {x ∈ U | g (π x) < ℓ x}`.

## Main definitions

* `PDEResLib.kerProjAlong ℓ hv`: the projection `x ↦ x - ℓ x • v` onto `ker ℓ` along `v`.
* `PDEResLib.IsLocalSupergraph R Ω x₀`: near `x₀`, `Ω` is the region above a graph of class `R`.
* `PDEResLib.HasGraphBoundary R Ω`: this holds at every frontier point.
* `PDEResLib.HasLipschitzBoundary Ω`: graphs of Lipschitz functions.
* `PDEResLib.HasCkBoundary k Ω`: graphs of `C^k` functions. Here `k : ℕ∞`, so smooth
  boundaries are `HasCkBoundary ⊤`; there is no analytic class.
* `PDEResLib.HasHolderBoundary k α Ω`: graphs of functions in `C^{k,α}_loc`.

A *Lipschitz domain* is an open set (`Ω : Opens E`) together with `HasLipschitzBoundary Ω`.
Boundedness, uniform constants and connectedness are not part of the definitions; they are
hypotheses, or data (charts, atlases) with existence theorems.

## Implementation notes

* Design: `Sobolev/Domains/DESIGN.md` §2.1, with the user's decisions of 24 Nov 2026 (normed
  ambient space with oblique graphs; the name `HasLipschitzBoundary` on sets, openness separate;
  `Ω` lies above the graph, `v` points into `Ω`).
* The old layer uses "below the graph" on a model space `EN m`; on that space the old notions are
  equivalent to these.
-/

open Set

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection `x ↦ x - ℓ x • v` onto `ker ℓ` along `v` (where `ℓ v = 1`). -/
noncomputable def kerProjAlong (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) :
    E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight v).codRestrict _ (fun x ↦ by simp [hv])

/-- Near `x₀`, `Ω` is the region above the graph of a function `g` of class `R` over the
hyperplane `ker ℓ`, along the transversal direction `v` (`ℓ v = 1`): on an open neighbourhood `U`
of `x₀`, `Ω` contains the strict supergraph and lies in the closed supergraph. -/
def IsLocalSupergraph (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) (x₀ : E) : Prop :=
  ∃ (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ) (U : Set E),
    Continuous g ∧ R _ g ∧ IsOpen U ∧ x₀ ∈ U ∧
    {x ∈ U | g (kerProjAlong ℓ hv x) < ℓ x} ⊆ Ω ∧
    Ω ∩ U ⊆ {x | g (kerProjAlong ℓ hv x) ≤ ℓ x}

/-- `Ω` has a graph boundary of class `R`: it is a local supergraph of class `R` at every frontier
point. -/
def HasGraphBoundary (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) : Prop :=
  ∀ x₀ ∈ frontier Ω, IsLocalSupergraph R Ω x₀

/-- `Ω` has Lipschitz boundary: locally the region above the graph of a Lipschitz function. -/
def HasLipschitzBoundary (Ω : Set E) : Prop :=
  HasGraphBoundary (fun _ g ↦ ∃ L, LipschitzWith L g) Ω

/-- `Ω` has `C^k` boundary: locally the region above the graph of a `C^k` function. Here `k : ℕ∞`
(finite or `⊤ = C^∞`). The analytic case is excluded on purpose: a graph function analytic on the
whole hyperplane cannot describe even a ball. -/
def HasCkBoundary (k : ℕ∞) (Ω : Set E) : Prop :=
  HasGraphBoundary (fun _ g ↦ ContDiff ℝ k g) Ω

/-- The set `Ω` has a boundary of class `C^{k,α}`: locally it is the region above the graph of a
function in `C^{k,α}_loc`. -/
def HasHolderBoundary (k : ℕ) (α : ℝ) (Ω : Set E) : Prop :=
  HasGraphBoundary (fun _ g ↦ ContDiffHolderOn k α g univ) Ω

end PDEResLib
