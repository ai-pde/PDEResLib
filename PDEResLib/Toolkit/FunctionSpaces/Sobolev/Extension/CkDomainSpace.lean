import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.CkDomain

/-!
# Bounded extension operators `W^{n,p}(Ω) → W^{n,p}(E)` on bounded `C^k` domains

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`, `F` a
real Banach space, `1 ≤ p ≤ ∞` and `k : ℕ`. For a bounded open set `Ω` with `C^k` boundary and
an open `V ⊇ closure Ω`, this file bundles the operator of `Sobolev/Extension/CkDomain.lean`
as continuous linear maps `Tₙ : W^{n,p}(Ω; F) →L[ℝ] W^{n,p}(E; F)`, one for each `n ≤ k`, all
induced by the same operator on functions (so they are compatible with the inclusions
`W^{n,p} ⊆ W^{n',p}`).

## Main results

* `PDEResLib.WkpSpace.exists_continuousLinearMap_of_extension`: a linear operator on functions
  that restricts to the identity on `Ω`, respects equality a.e. on `Ω`, is bounded
  `Lᵖ(Ω) → Lᵖ(E)` and maps `W^{n,p}(Ω)` to `W^{n,p}(E)` induces a continuous linear map
  `W^{n,p}(Ω; F) →L[ℝ] W^{n,p}(E; F)` (closed graph theorem).
* `PDEResLib.WkpSpace.exists_extensions_of_hasCkBoundary`: the compatible family `Tₙ`, `n ≤ k`,
  with supports in a fixed compact `K ⊆ V`.

## Implementation notes

The operator norms of `Tₙ` are finite by the closed graph theorem; no explicit constant for the
`W^{n,p}` norm is stated (the `Lᵖ` part has the explicit constant of
`HasCkBoundary.exists_extension_memWkp`).
-/

open MeasureTheory Set Filter Topology TopologicalSpace Bornology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Lifting through an injective continuous map**: let `X`, `Y` be Banach spaces, `j : Y → B`
an injective continuous linear map and `i : X → B` a continuous linear map with
`range i ⊆ range j`. Then `i = j ∘ T` for a continuous linear map `T : X → Y` (closed graph
theorem). -/
theorem exists_continuousLinearMap_comp_eq_of_injective {X Y B : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (i : X →L[ℝ] B) (j : Y →L[ℝ] B)
    (hj : Function.Injective j) (h : ∀ x, i x ∈ range j) : ∃ T : X →L[ℝ] Y, ∀ x, j (T x) = i x := by
  choose T hT using h
  let L : X →ₗ[ℝ] Y := ⟨⟨T, fun x y ↦ hj (by simp [hT])⟩, fun c x ↦ hj (by simp [hT])⟩
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun u x y hu hy ↦ hj ?_⟩, hT⟩
  exact (tendsto_nhds_unique ((j.continuous.tendsto y).comp hy)
    (((i.continuous.tendsto x).comp hu).congr fun n ↦ (hT (u n)).symm)).trans (hT x).symm

omit [CompleteSpace F] in
/-- A linear operator `T` on functions which respects equality a.e. and satisfies
`‖T f‖_{Lᵖ(ν')} ≤ C ‖f‖_{Lᵖ(ν)}` induces a continuous linear map `Lᵖ(ν) → Lᵖ(ν')`. -/
theorem exists_continuousLinearMap_Lp_coeFn_ae_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {ν' : Measure β} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T : (α → F) →ₗ[ℝ] (β → G))
    (hTae : ∀ f g, f =ᵐ[ν] g → T f =ᵐ[ν'] T g) {C : ℝ≥0}
    (hTb : ∀ f, AEStronglyMeasurable f ν →
      AEStronglyMeasurable (T f) ν' ∧ eLpNorm (T f) p ν' ≤ C * eLpNorm f p ν) :
    ∃ S : Lp F p ν →L[ℝ] Lp G p ν', ∀ f, S f =ᵐ[ν'] T f := by
  have hb := fun f : Lp F p ν ↦ hTb f (Lp.aestronglyMeasurable f)
  have hfin := fun f : Lp F p ν ↦ ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C))
    (Lp.eLpNorm_ne_top f)
  have hm : ∀ f : Lp F p ν, MemLp (T f) p ν' := fun f ↦
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((hb f).2.trans_lt (hfin f).lt_top)
  refine ⟨LinearMap.mkContinuous ⟨⟨fun f ↦ (hm f).toLp, fun f g ↦ ?_⟩, fun c f ↦ ?_⟩ C fun f ↦ ?_,
    fun f ↦ (hm f).coeFn_toLp⟩
  · rw [← MemLp.toLp_add (hm f) (hm g), MemLp.toLp_eq_toLp_iff, ← map_add]
    exact hTae _ _ (Lp.coeFn_add f g)
  · change _ = c • (hm f).toLp
    rw [← MemLp.toLp_const_smul c (hm f), MemLp.toLp_eq_toLp_iff, ← map_smul]
    exact hTae _ _ (Lp.coeFn_smul c f)
  · change ‖(hm f).toLp‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hfin f) (hb f).2

omit [μ.IsAddHaarMeasure] in
/-- **Bundling an extension operator.** A linear operator `T` on functions `E → F` that is the
identity on `Ω`, respects equality a.e. on `Ω`, satisfies `‖T f‖_{Lᵖ(E)} ≤ C ‖f‖_{Lᵖ(Ω)}` and maps
`W^{n,p}(Ω; F)` to `W^{n,p}(E; F)` induces a continuous linear map
`T' : W^{n,p}(Ω; F) →L[ℝ] W^{n,p}(E; F)` with `(T' u)|_Ω = u` and `T' u = T u` a.e. -/
theorem WkpSpace.exists_continuousLinearMap_of_extension [IsFiniteMeasureOnCompacts μ]
    {n : ℕ} (T : (E → F) →ₗ[ℝ] (E → F))
    (hTΩ : ∀ f, ∀ x ∈ Ω, T f x = f x) (hTae : ∀ f g, f =ᵐ[μ.restrict Ω] g → T f =ᵐ[μ] T g)
    {C : ℝ≥0} (hTb : ∀ f, AEStronglyMeasurable f (μ.restrict Ω) →
      AEStronglyMeasurable (T f) μ ∧ eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict Ω))
    (hTW : ∀ f, MemWkp μ Ω p n f → MemWkp μ ⊤ p n (T f)) :
    ∃ T' : WkpSpace μ Ω p n F →L[ℝ] WkpSpace μ ⊤ p n F, ∀ u,
      WkpSpace.restrict p n F le_top (T' u) = u ∧ (T' u : E → F) =ᵐ[μ] T u := by
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := restrict_top_eq μ
  obtain ⟨S, hS⟩ := exists_continuousLinearMap_Lp_coeFn_ae_eq (p := p)
    (ν' := μ.restrict ((⊤ : Opens E) : Set E)) T (by rwa [hμ]) (by rwa [hμ])
  obtain ⟨T', hT'⟩ := exists_continuousLinearMap_comp_eq_of_injective
    (S.comp (WkpSpace.toLpCLM ℝ μ Ω p n F)) (WkpSpace.toLpCLM ℝ μ ⊤ p n F)
    WkpSpace.toLp_injective fun u ↦ ⟨WkpSpace.ofMemWkp (hTW _ u.memWkp),
      Lp.ext ((WkpSpace.coeFn_ofMemWkp (hTW _ u.memWkp)).trans (hS u.toLp).symm)⟩
  have h : ∀ u, (T' u : E → F) =ᵐ[μ] T u := fun u ↦
    ((Lp.ext_iff.1 (hT' u)).trans (hS u.toLp)).filter_mono (congrArg ae hμ).ge
  refine ⟨T', fun u ↦ ⟨WkpSpace.ext (Lp.ext ?_), h u⟩⟩
  exact (WkpSpace.coeFn_restrict le_top (T' u)).trans (EventuallyEq.trans (ae_restrict_of_ae (h u))
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet (hTΩ u)))

/-- **Extension of `W^{n,p}` from bounded `C^k` domains** (Evans §5.4), bundled form: for `k : ℕ`,
a bounded open `Ω` with `C^k` boundary, an open `V ⊇ closure Ω` and `1 ≤ p ≤ ∞`, there are
continuous linear operators `Tₙ : W^{n,p}(Ω; F) →L[ℝ] W^{n,p}(E; F)`, `n ≤ k`, and a compact
`K ⊆ V` such that `Tₙ u` restricts to `u` on `Ω` and vanishes a.e. outside `K`; the `Tₙ` are
compatible: `Tₙ u = T_{n'} u'` a.e. whenever `u = u'` a.e. on `Ω`. -/
theorem WkpSpace.exists_extensions_of_hasCkBoundary {k : ℕ} (hC : HasCkBoundary k (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {V : Set E} (hV : IsOpen V) (hΩV : closure (Ω : Set E) ⊆ V) :
    ∃ (T : ∀ n ≤ k, WkpSpace μ Ω p n F →L[ℝ] WkpSpace μ ⊤ p n F) (K : Set E), IsCompact K ∧
      K ⊆ V ∧ (∀ n (hn : n ≤ k) u, WkpSpace.restrict p n F le_top (T n hn u) = u ∧
        ∀ᵐ x ∂μ, x ∉ K → T n hn u x = 0) ∧
      ∀ n (hn : n ≤ k) n' (hn' : n' ≤ k) (u : WkpSpace μ Ω p n F) (u' : WkpSpace μ Ω p n' F),
        (u : E → F) =ᵐ[μ.restrict Ω] u' → (T n hn u : E → F) =ᵐ[μ] T n' hn' u' := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨T, K, hK, hKV, hTΩ, hTK, hTae, ⟨C, hTb⟩, hTW⟩ :=
    hC.exists_extension_memWkp μ F hb hV hΩV
  have h := fun n (hn : n ≤ k) ↦ WkpSpace.exists_continuousLinearMap_of_extension (μ := μ)
    (p := p) (n := n) T hTΩ hTae (hTb p hp) (hTW p hp n hn)
  choose T' hT' using h
  refine ⟨T', K, hK, hKV, fun n hn u ↦ ⟨(hT' n hn u).1, ?_⟩, fun n hn n' hn' u u' huu' ↦ ?_⟩
  · filter_upwards [(hT' n hn u).2] with x hx hxK
    rw [hx, hTK _ x hxK]
  · filter_upwards [(hT' n hn u).2, (hT' n' hn' u').2, hTae _ _ huu'] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]

end PDEResLib
