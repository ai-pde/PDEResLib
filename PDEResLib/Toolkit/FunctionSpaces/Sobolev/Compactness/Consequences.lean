import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.PoincareWirtinger
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Consequences of compactness: Poincaré inequalities for classes and weak convergence

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded convex open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. The
Rellich–Kondrachov theorem on `Ω` (`Sobolev/Compactness/Convex.lean`) gives the following.

## Main results

* `PDEResLib.exists_eLpNorm_le_of_convex_of_forall_tendsto_const`: **Poincaré inequality for a
  class by compactness**. If `S ⊆ W^{1,p}(Ω; F)` is invariant under multiplication by positive
  scalars and no `W^{1,p}(Ω)`-limit of elements of `S` is a nonzero constant, then
  `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for all `f ∈ S`.
* `PDEResLib.exists_eLpNorm_le_of_convex_of_measure_le`: **Poincaré inequality for functions
  with a large zero set**: for `m > 0` there is `C` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every
  `f ∈ W^{1,p}(Ω; F)` vanishing on a measurable subset of `Ω` of measure at least `m`.
* `PDEResLib.exists_norm_le_of_forall_tendsto_dual`: a sequence of a real normed space along
  which every continuous linear functional converges is bounded (uniform boundedness).
* `PDEResLib.WkpSpace.tendsto_toLp_of_convex_of_weak`: **weak convergence in `W^{1,p}(Ω)`
  implies strong convergence in `Lᵖ(Ω)`** (inner-product space `E`, bundled spaces), an instance of
  the domain-independent `PDEResLib.WkpSpace.tendsto_toLp_of_weak_of_totallyBounded` (any Banach
  space `F`).

## Implementation notes

The Poincaré inequalities are instances of the compactness argument of
`Sobolev/Poincare/Compactness/Abstract.lean`, with
`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_convex`.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Uniform boundedness of weakly convergent sequences -/

/-- **Weakly convergent sequences are bounded**: if `ℓ (x n)` converges for every continuous
linear functional `ℓ` on a real normed space `X`, then `(‖x n‖)` is bounded. -/
theorem exists_norm_le_of_forall_tendsto_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X}
    (h : ∀ ℓ : StrongDual ℝ X, ∃ a : ℝ, Tendsto (fun n => ℓ (x n)) atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C := by
  set g : ℕ → StrongDual ℝ (StrongDual ℝ X) := fun n =>
    NormedSpace.inclusionInDoubleDual ℝ X (x n) with hg_def
  have hg : ∀ ℓ : StrongDual ℝ X, ∃ C, ∀ n, ‖g n ℓ‖ ≤ C := fun ℓ => by
    obtain ⟨a, ha⟩ := h ℓ
    obtain ⟨C, hC⟩ := ha.norm.bddAbove_range
    exact ⟨C, fun n => by simpa [g, NormedSpace.dual_def] using hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hg
  exact ⟨C, fun n => by
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (x n)]
    exact hC n⟩

/-! ### Poincaré inequalities by compactness -/

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré inequality for a class, by compactness**: let `Ω` be bounded, convex and open,
`1 ≤ p < ∞`, `F` finite-dimensional, and `S ⊆ W^{1,p}(Ω; F)` a class which is invariant under
multiplication by positive scalars and such that no `W^{1,p}(Ω)`-limit of elements of `S` is a
nonzero constant: if `fₙ ∈ S`, `fₙ → c` in `Lᵖ(Ω)` and `Dfₙ → 0` in `Lᵖ(Ω)`, then `c = 0`. Then
there is `C ≥ 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ S`. -/
theorem exists_eLpNorm_le_of_convex_of_forall_tendsto_const (hp : p ≠ ∞)
    (hΩc : Convex ℝ (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) {S : Set (E → F)}
    (hS : ∀ f ∈ S, MemWkp μ Ω p 1 f) (hscale : ∀ f ∈ S, ∀ c : ℝ, 0 < c → c • f ∈ S)
    (hlim : ∀ f : ℕ → E → F, (∀ n, f n ∈ S) → ∀ c : F,
      Tendsto (fun n => eLpNorm (f n - fun _ => c) p (μ.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω)) atTop
        (𝓝 0) → c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ S, eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_le_of_forall_tendsto_const_of_compact hΩc.isPreconnected
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_convex hp hΩc hΩb hf hfM hDfM)
    hS hscale hlim

/-- **Poincaré inequality for functions with a large zero set**: let `Ω` be bounded, convex and
open, `1 ≤ p < ∞`, `F` finite-dimensional and `m > 0`. There is `C ≥ 0` with
`‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)` which vanishes on a measurable set
`Z ⊆ Ω` of measure `μ Z ≥ m`. -/
theorem exists_eLpNorm_le_of_convex_of_measure_le (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f → ∀ Z ⊆ (Ω : Set E), MeasurableSet Z →
      m ≤ μ Z → (∀ x ∈ Z, f x = 0) →
        eLpNorm f p (μ.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_le_of_measure_le_of_compact (μ := μ) (F := F)
    hΩc.isPreconnected (fun _ hf _ hfM hDfM =>
      MemWkp.exists_subseq_tendsto_eLpNorm_of_convex hp hΩc hΩb hf hfM hDfM) hm
  exact ⟨C, hC0, fun f hf Z hZΩ hZm hmZ hZ0 =>
    hC f hf Z hZΩ hmZ ((ae_restrict_iff' hZm).2 (Eventually.of_forall hZ0))⟩

end Poincare

/-! ### Weak convergence in `W^{1,p}` -/

section WeakReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Weak convergence in `W^{1,p}(Ω)` implies strong convergence in `Lᵖ(Ω)`** under the total
boundedness hypothesis of `PDEResLib.WkpSpace.isCompactOperator_toLpCLM_of_totallyBounded`: if
`ℓ (uₙ) → ℓ (v)` for every continuous linear functional `ℓ` on `W^{1,p}(Ω; F)`, then `uₙ → v` in
`Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_weak_of_totallyBounded
    (hT : ∀ R : ℝ, TotallyBounded {v : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f})
    (u : ℕ → WkpSpace μ Ω p 1 F) (v : WkpSpace μ Ω p 1 F)
    (hweak : ∀ ℓ : StrongDual ℝ (WkpSpace μ Ω p 1 F),
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 v.toLp) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_forall_tendsto_dual fun ℓ => ⟨ℓ v, hweak ℓ⟩
  exact WkpSpace.tendsto_toLp_of_forall_dual_of_totallyBounded hT u hC v.toLp
    fun ℓ => hweak (ℓ.comp (WkpSpace.toLpCLM ℝ μ Ω p 1 F))

end WeakReduction

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Weak convergence in `W^{1,p}(Ω)` implies strong convergence in `Lᵖ(Ω)`** on bounded convex
sets: for `1 ≤ p < ∞` and `F` finite-dimensional, if `ℓ (uₙ) → ℓ (v)` for every continuous linear
functional `ℓ` on `W^{1,p}(Ω; F)`, then `uₙ → v` in `Lᵖ(Ω; F)`. -/
theorem WkpSpace.tendsto_toLp_of_convex_of_weak (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : ℕ → WkpSpace μ Ω p 1 F) (v : WkpSpace μ Ω p 1 F)
    (hweak : ∀ ℓ : StrongDual ℝ (WkpSpace μ Ω p 1 F),
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n => (u n).toLp) atTop (𝓝 v.toLp) :=
  WkpSpace.tendsto_toLp_of_weak_of_totallyBounded
    (totallyBounded_setOf_memWkp_of_convex hp hΩc hΩb) u v hweak

end Weak

end PDEResLib
