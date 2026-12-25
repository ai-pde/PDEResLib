import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.LipschitzDomain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.CkDomainSpace

/-!
# The bounded extension operator `W^{1,p}(Ω) → W^{1,p}(E)` on bounded Lipschitz domains

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`, `F` a
real Banach space and `1 ≤ p ≤ ∞`. For a bounded open set `Ω` with Lipschitz boundary and an open
`V ⊇ closure Ω`, there is a continuous linear map `T : W^{1,p}(Ω; F) →L[ℝ] W^{1,p}(E; F)` with
`(T u)|_Ω = u` and `T u = 0` a.e. off a compact `K ⊆ V`. This bundles
`HasLipschitzBoundary.exists_extension_memWkp_one` (`Sobolev/Extension/LipschitzDomain.lean`)
with the closed graph theorem (`WkpSpace.exists_continuousLinearMap_of_extension`).

## Main results

* `PDEResLib.WkpSpace.exists_extension_of_hasLipschitzBoundary`: the bundled extension operator.
  The `C¹` version `WkpSpace.exists_extension_of_hasCkBoundary` is a special case
  (`HasCkBoundary.hasLipschitzBoundary`).
* `PDEResLib.WkpSpace.exists_extension_box`: the case of a box `e⁻¹' Π (a i, b i)` in linear
  coordinates `e : E ≃L[ℝ] (ι → ℝ)`; for `E = EuclideanSpace ℝ ι` and `e = EuclideanSpace.equiv`
  this is the extension from the cube `{x | ∀ i, |x i| < 1}`
  (`PDEResLib.WkpSpace.exists_extension_cube`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace Bornology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Extension of `W^{1,p}` from bounded Lipschitz domains**, bundled form: for a bounded open
`Ω` with Lipschitz boundary, an open `V ⊇ closure Ω` and `1 ≤ p ≤ ∞`, there are a continuous
linear operator `T : W^{1,p}(Ω; F) →L[ℝ] W^{1,p}(E; F)` and a compact `K ⊆ V` such that `T u`
restricts to `u` on `Ω` and vanishes a.e. outside `K`. -/
theorem WkpSpace.exists_extension_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {V : Set E}
    (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : WkpSpace μ Ω p 1 F →L[ℝ] WkpSpace μ ⊤ p 1 F) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      ∀ u, WkpSpace.restrict p 1 F le_top (T u) = u ∧ ∀ᵐ x ∂μ, x ∉ K → T u x = 0 := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨T, K, hK, hKV, hTΩ, hTK, hTae, ⟨C, hTb⟩, hTW⟩ :=
    hL.exists_extension_memWkp_one μ F hb hV hΩV
  obtain ⟨T', hT'⟩ := WkpSpace.exists_continuousLinearMap_of_extension (μ := μ) (p := p)
    (n := 1) T hTΩ hTae (hTb p hp) (hTW p hp)
  refine ⟨T', K, hK, hKV, fun u => ⟨(hT' u).1, ?_⟩⟩
  filter_upwards [(hT' u).2] with x hx hxK
  rw [hx, hTK _ x hxK]

/-- The `C¹` bundled extension theorem `WkpSpace.exists_extension_of_hasCkBoundary` is a special
case of the Lipschitz one. -/
example (hC : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {V : Set E}
    (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : WkpSpace μ Ω p 1 F →L[ℝ] WkpSpace μ ⊤ p 1 F) (K : Set E), IsCompact K ∧ K ⊆ V ∧
      ∀ u, WkpSpace.restrict p 1 F le_top (T u) = u ∧ ∀ᵐ x ∂μ, x ∉ K → T u x = 0 :=
  WkpSpace.exists_extension_of_hasLipschitzBoundary (hC.hasLipschitzBoundary le_rfl) hb hV hΩV

section Box

variable {ι : Type*} [Fintype ι]

/-- **Extension of `W^{1,p}` from a box**, bundled form: for a box `Q = e⁻¹' Π (a i, b i)` in
linear coordinates `e : E ≃L[ℝ] (ι → ℝ)`, an open `V ⊇ closure Q` and `1 ≤ p ≤ ∞`, there are a
continuous linear `T : W^{1,p}(Q; F) →L[ℝ] W^{1,p}(E; F)` and a compact `K ⊆ V` with
`(T u)|_Q = u` and `T u = 0` a.e. off `K`; in particular `‖T u‖ ≤ ‖T‖ ‖u‖`. -/
theorem WkpSpace.exists_extension_box (e : E ≃L[ℝ] (ι → ℝ)) (a b : ι → ℝ) {V : Set E}
    (hV : IsOpen V) (hQV : closure (boxOpens e a b : Set E) ⊆ V) :
    ∃ (T : WkpSpace μ (boxOpens e a b) p 1 F →L[ℝ] WkpSpace μ ⊤ p 1 F) (K : Set E),
      IsCompact K ∧ K ⊆ V ∧ ∀ u, WkpSpace.restrict p 1 F le_top (T u) = u ∧
        ∀ᵐ x ∂μ, x ∉ K → T u x = 0 :=
  WkpSpace.exists_extension_of_hasLipschitzBoundary
    (hasLipschitzBoundary_preimage_pi_Ioo (e : E →L[ℝ] (ι → ℝ)) a b) (isBounded_boxOpens e a b)
    hV hQV

/-- **Extension of `W^{1,p}` from the cube** `Q = {x | ∀ i, |x i| < 1}` of `EuclideanSpace ℝ ι`
(cf. the old `exists_ext_cubeK`): for an open `V ⊇ closure Q` and `1 ≤ p ≤ ∞`, there are a
continuous linear `T : W^{1,p}(Q; F) →L[ℝ] W^{1,p}(F)` and a compact `K ⊆ V` with
`(T u)|_Q = u` and `T u = 0` a.e. off `K`. -/
theorem WkpSpace.exists_extension_cube {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {V : Set (EuclideanSpace ℝ ι)} (hV : IsOpen V)
    (hQV : closure (boxOpens (EuclideanSpace.equiv ι ℝ) (-1) 1 : Set (EuclideanSpace ℝ ι)) ⊆ V) :
    ∃ (T : WkpSpace μ (boxOpens (EuclideanSpace.equiv ι ℝ) (-1) 1) p 1 F →L[ℝ]
      WkpSpace μ ⊤ p 1 F) (K : Set (EuclideanSpace ℝ ι)),
      IsCompact K ∧ K ⊆ V ∧ ∀ u, WkpSpace.restrict p 1 F le_top (T u) = u ∧
        ∀ᵐ x ∂μ, x ∉ K → T u x = 0 :=
  WkpSpace.exists_extension_box _ _ _ hV hQV

/-- The cube of `EuclideanSpace ℝ ι` is `{x | ∀ i, |x i| < 1}`. -/
theorem mem_boxOpens_cube_iff (x : EuclideanSpace ℝ ι) :
    x ∈ boxOpens (EuclideanSpace.equiv ι ℝ) (-1) 1 ↔ ∀ i, |x i| < 1 := by
  change (∀ i ∈ univ, _) ↔ _
  simp only [mem_univ, true_implies, Pi.neg_apply, Pi.one_apply, mem_Ioo, abs_lt]
  rfl

end Box

end PDEResLib
