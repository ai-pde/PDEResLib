import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Compactness.Abstract

/-!
# Poincaré inequalities on bounded Lipschitz domains, `1 ≤ p ≤ ∞`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded **connected** open set with Lipschitz boundary, `F` a finite-dimensional real normed
space and `1 ≤ p ≤ ∞`. The Poincaré inequalities of Evans §5.8.1 hold on `Ω`, with constants
depending on `Ω`, `p` and the class of functions considered.

## Main results

* `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_forall_tendsto_const`: **Poincaré
  inequality for a class** invariant under positive scalars, no `W^{1,p}`-limit of which is a
  nonzero constant.
* `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed`: on a class closed under
  scalars and under limits in `W^{1,p}(Ω; F)`, containing no nonzero constant;
  `PDEResLib.WkpSpace.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed`: the bundled form
  for a closed subspace of `W^{1,p}(Ω; F)` (inner-product space `E`).
* `PDEResLib.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`: **the
  Poincaré–Wirtinger inequality** `‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}`, and
  `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_setIntegral_eq_zero`: its mean-zero
  form.
* `PDEResLib.exists_eLpNorm_le_of_hasLipschitzBoundary_of_measure_le`: for functions vanishing
  on a subset of `Ω` of measure at least `m > 0`.

## Implementation notes

All statements follow from the Rellich–Kondrachov theorem on bounded Lipschitz domains for every
`1 ≤ p ≤ ∞` (`PDEResLib.MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary`) by the
compactness argument of `Sobolev/Poincare/Compactness/Abstract.lean`. For `p < ∞` they are
also the cone-condition statements (`Sobolev/Compactness/Cone/Poincare.lean`), which apply
to bounded Lipschitz domains through `PDEResLib.HasLipschitzBoundary.hasConeCondition` when `E`
is nontrivial; the point of this file is the uniform statement including `p = ∞`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré inequality for a class** on bounded connected Lipschitz domains: let
`1 ≤ p ≤ ∞`, `F` finite-dimensional and `S ⊆ W^{1,p}(Ω; F)` a class invariant under
multiplication by positive scalars such that no `W^{1,p}(Ω)`-limit of elements of `S` is a
nonzero constant: if `fₙ ∈ S`, `fₙ → c` in `Lᵖ(Ω)` and `Dfₙ → 0` in `Lᵖ(Ω)`, then `c = 0`. Then
there is `C ≥ 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ S`. -/
theorem exists_eLpNorm_le_of_hasLipschitzBoundary_of_forall_tendsto_const
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) {S : Set (E → F)} (hS : ∀ f ∈ S, MemWkp μ Ω p 1 f)
    (hscale : ∀ f ∈ S, ∀ c : ℝ, 0 < c → c • f ∈ S)
    (hlim : ∀ f : ℕ → E → F, (∀ n, f n ∈ S) → ∀ c : F,
      Tendsto (fun n => eLpNorm (f n - fun _ => c) p (μ.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω)) atTop
        (𝓝 0) → c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ S, eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_le_of_forall_tendsto_const_of_compact hΩc
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary hL hΩb
      hf hfM hDfM) hS hscale hlim

/-- **Poincaré inequality on a closed class** on bounded connected Lipschitz domains: let
`1 ≤ p ≤ ∞`, `F` finite-dimensional and `S ⊆ W^{1,p}(Ω; F)` closed under multiplication by
scalars and under limits in `W^{1,p}(Ω; F)`, containing no nonzero constant function. Then there
is `C ≥ 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ S`. -/
theorem exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) {S : Set (E → F)} (hS : ∀ f ∈ S, MemWkp μ Ω p 1 f)
    (hsmul : ∀ f ∈ S, ∀ c : ℝ, c • f ∈ S)
    (hclosed : ∀ (f : ℕ → E → F) (g : E → F), (∀ n, f n ∈ S) → MemWkp μ Ω p 1 g →
      Tendsto (fun n => eLpNorm (f n - g) p (μ.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (weakIteratedFDeriv μ Ω 1 (f n) - weakIteratedFDeriv μ Ω 1 g) p
        (μ.restrict Ω)) atTop (𝓝 0) → g ∈ S)
    (hconst : ∀ c : F, (fun _ => c) ∈ S → c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ S, eLpNorm f p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_le_of_isClosed_of_compact hΩc
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary hL hΩb
      hf hfM hDfM) hS hsmul hclosed hconst

/-- **The Poincaré–Wirtinger inequality** on bounded connected Lipschitz domains: for
`1 ≤ p ≤ ∞` and `F` finite-dimensional there is `C ≥ 0` with
`‖f - ⨍_Ω f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)` (operator norm of `Df`). -/
theorem exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f →
      eLpNorm (fun x => f x - ⨍ y in Ω, f y ∂μ) p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_sub_setAverage_le_of_compact hΩc hΩb.measure_lt_top.ne
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary hL hΩb
      hf hfM hDfM)

/-- **The mean-zero Poincaré inequality** on bounded connected Lipschitz domains: for
`1 ≤ p ≤ ∞` and `F` finite-dimensional there is `C ≥ 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for
every `f ∈ W^{1,p}(Ω; F)` with `∫_Ω f = 0`. -/
theorem exists_eLpNorm_le_of_hasLipschitzBoundary_of_setIntegral_eq_zero
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f → ∫ x in Ω, f x ∂μ = 0 →
      eLpNorm f p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_le_of_setIntegral_eq_zero_of_compact hΩc hΩb.measure_lt_top.ne
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary hL hΩb
      hf hfM hDfM)

/-- **Poincaré inequality for functions vanishing on a set of positive measure** on bounded
connected Lipschitz domains: for `1 ≤ p ≤ ∞`, `F` finite-dimensional and `m > 0` there is
`C ≥ 0` with `‖f‖_{Lᵖ(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W^{1,p}(Ω; F)` which vanishes a.e. on
some set `Z ⊆ Ω` of measure `μ Z ≥ m`. -/
theorem exists_eLpNorm_le_of_hasLipschitzBoundary_of_measure_le
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, MemWkp μ Ω p 1 f → ∀ Z ⊆ (Ω : Set E), m ≤ μ Z →
      f =ᵐ[μ.restrict Z] 0 →
        eLpNorm f p (μ.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  exists_eLpNorm_le_of_measure_le_of_compact hΩc
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary hL hΩb
      hf hfM hDfM) hm

end Unbundled

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré inequality on a closed subspace of `W^{1,p}(Ω; F)`** on bounded connected
Lipschitz domains: for `1 ≤ p ≤ ∞`, `F` finite-dimensional and a closed subspace `V` of
`W^{1,p}(Ω; F)` containing no nonzero constant function, there is `C ≥ 0` with
`‖u‖_{Lᵖ(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` for every `u ∈ V`. -/
theorem WkpSpace.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsPreconnected (Ω : Set E)) (V : Submodule ℝ (WkpSpace μ Ω p 1 F))
    (hV : IsClosed (V : Set (WkpSpace μ Ω p 1 F)))
    (hconst : ∀ u ∈ V, ∀ c : F, (u : E → F) =ᵐ[μ.restrict Ω] (fun _ => c) → u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ V, eLpNorm u p (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) :=
  WkpSpace.exists_eLpNorm_le_of_isClosed_of_compact hΩc
    (fun _ hf _ hfM hDfM => MemWkp.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary hL hΩb
      hf hfM hDfM) V hV hconst

end Bundled

end PDEResLib
