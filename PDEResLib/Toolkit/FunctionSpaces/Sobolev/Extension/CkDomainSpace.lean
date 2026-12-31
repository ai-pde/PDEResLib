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
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hmem : ∀ u : WkpSpace μ Ω p n F, MemWkp μ ⊤ p n (T u) := fun u ↦ hTW _ u.memWkp
  have hcoe : ∀ u : WkpSpace μ Ω p n F,
      (WkpSpace.ofMemWkp (hmem u) : E → F) =ᵐ[μ] T u := fun u ↦ by
    simpa only [restrict_top_eq] using WkpSpace.coeFn_ofMemWkp (hmem u)
  have htopae : ∀ f g : E → F, f =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] g ↔ f =ᵐ[μ] g :=
    fun f g ↦ by rw [restrict_top_eq]
  have hT₀ : ∀ u v : WkpSpace μ Ω p n F, (T (u + v : WkpSpace μ Ω p n F) : E → F) =ᵐ[μ]
      T u + T v := fun u v ↦ by
    rw [← map_add]
    exact hTae _ _ (Lp.coeFn_add u.toLp v.toLp)
  have hT₁ : ∀ (a : ℝ) (u : WkpSpace μ Ω p n F),
      (T (a • u : WkpSpace μ Ω p n F) : E → F) =ᵐ[μ] a • T u := fun a u ↦ by
    rw [← map_smul]
    exact hTae _ _ (Lp.coeFn_smul a u.toLp)
  let T₀ : WkpSpace μ Ω p n F →ₗ[ℝ] WkpSpace μ ⊤ p n F :=
    { toFun := fun u ↦ WkpSpace.ofMemWkp (hmem u)
      map_add' := fun u v ↦ by
        refine WkpSpace.ext (Lp.ext ?_)
        change _ =ᵐ[_] ⇑((WkpSpace.ofMemWkp (hmem u)).toLp + (WkpSpace.ofMemWkp (hmem v)).toLp)
        have h₅ := (htopae _ _).1 (Lp.coeFn_add (WkpSpace.ofMemWkp (hmem u)).toLp
          (WkpSpace.ofMemWkp (hmem v)).toLp)
        refine (htopae _ _).2 ?_
        filter_upwards [hcoe (u + v), hcoe u, hcoe v, hT₀ u v, h₅] with x h₁ h₂ h₃ h₄ h₅
        rw [h₅, Pi.add_apply, ← WkpSpace.coeFn_def, ← WkpSpace.coeFn_def, h₂, h₃,
          ← Pi.add_apply, ← h₄, ← h₁, WkpSpace.coeFn_def]
      map_smul' := fun a u ↦ by
        refine WkpSpace.ext (Lp.ext ?_)
        change _ =ᵐ[_] ⇑(a • (WkpSpace.ofMemWkp (hmem u)).toLp)
        have h₄ := (htopae _ _).1 (Lp.coeFn_smul a (WkpSpace.ofMemWkp (hmem u)).toLp)
        refine (htopae _ _).2 ?_
        filter_upwards [hcoe (a • u), hcoe u, hT₁ a u, h₄] with x h₁ h₂ h₃ h₄
        rw [h₄, Pi.smul_apply, ← WkpSpace.coeFn_def, h₂, ← Pi.smul_apply, ← h₃, ← h₁,
          WkpSpace.coeFn_def] }
  have hT₀u : ∀ u, (T₀ u : E → F) =ᵐ[μ] T u := hcoe
  -- the `Lᵖ` bound of `T₀`
  have hLp : ∀ u, ‖(T₀ u).toLp‖ ≤ C * ‖u‖ := fun u ↦ by
    have h₁ := (hTb _ (u.memWkp.memLp.aestronglyMeasurable)).2
    have e : eLpNorm ((T₀ u).toLp : E → F) p (μ.restrict ((⊤ : Opens E) : Set E)) =
        eLpNorm (T u) p μ := by
      rw [eLpNorm_congr_ae ((htopae _ _).2 (hT₀u u)), restrict_top_eq]
    rw [Lp.norm_def, e]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Lp.eLpNorm_ne_top u.toLp)) h₁).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def]
    exact mul_le_mul_of_nonneg_left (WkpSpace.norm_toLp_le u) C.coe_nonneg
  have hcont : Continuous T₀ := by
    refine T₀.continuous_of_seq_closed_graph fun u x y hu hy ↦ WkpSpace.ext ?_
    have h₁ : Tendsto (fun n ↦ (T₀ (u n)).toLp) atTop (𝓝 y.toLp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hy
      rw [← WkpSpace.toLp_sub]
      exact WkpSpace.norm_toLp_le _
    have h₂ : Tendsto (fun n ↦ (T₀ (u n)).toLp) atTop (𝓝 (T₀ x).toLp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hu.const_mul (C : ℝ))
      rw [← WkpSpace.toLp_sub, ← map_sub]
      exact hLp _
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨⟨T₀, hcont⟩, fun u ↦ ⟨?_, hT₀u u⟩⟩
  refine WkpSpace.ext (Lp.ext ?_)
  filter_upwards [WkpSpace.coeFn_restrict (p := p) (k := n) (F := F) le_top (T₀ u),
    ae_restrict_of_ae (s := (Ω : Set E)) (hT₀u u),
    (ae_restrict_iff' hΩm).2 (Eventually.of_forall fun x hx ↦ hTΩ (u : E → F) x hx)]
    with x h₁ h₂ h₃
  change (WkpSpace.restrict p n F le_top (T₀ u) : E → F) x = (u : E → F) x
  rw [h₁, h₂, h₃]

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
