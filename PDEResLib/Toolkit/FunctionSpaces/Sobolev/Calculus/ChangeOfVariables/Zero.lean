import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoHigher
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# `W₀^{k,p}` under changes of variables

Let `E`, `E'` be finite-dimensional real normed spaces with additive Haar measures `μ`, `μ'`,
`U ⊆ E`, `V ⊆ E'` open and `F` a real Banach space. The composition `u ↦ u ∘ Φ` maps
`W₀^{k,p}(V; F)` into `W₀^{k,p}(U; F)` whenever it maps `W^{k,p}(V)` into `W^{k,p}(U)`
continuously and test functions on `V` into `W₀^{k,p}(U)`. This applies to:

* `C^k` maps `Φ` with bounded derivatives on `U`, `Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'`
  and **proper** as maps `U → V` (preimages of compact subsets of `V` lie in compact subsets of
  `U`), for `1 ≤ p < ∞` (`MemWkpZero.comp_contDiffOn`); e.g. `C^k` diffeomorphisms `U → V`
  (`MemWkpZero.comp_contDiffOn_of_leftInvOn`);
* globally smooth maps `Φ` with `Φ⁻¹(K) ⊆ U` compact for every compact `K ⊆ V`, for all
  `1 ≤ p ≤ ∞` (`MemWkpZero.comp_contDiff_of_isCompact_preimage`), in particular **affine
  isomorphisms**
  (`MemWkpZero.comp_continuousAffineEquiv`: `u ∈ W₀^{k,p}(A(U)) → u ∘ A ∈ W₀^{k,p}(U)`);
* bi-Lipschitz homeomorphisms `U → V` for `W₀^{1,p}`, `1 ≤ p < ∞`
  (`MemWkpZero.comp_lipschitzOnWith_of_leftInvOn`).

## Main results

* `MemWkpZero.comp_of_tendsto`: the abstract principle (closure argument).
* `MemWkpZero.comp_contDiffOn`, `MemWkpZero.comp_contDiffOn_of_leftInvOn`,
  `MemWkpZero.comp_contDiff_of_isCompact_preimage`, `MemWkpZero.comp_continuousAffineEquiv`,
  `MemWkpZero.comp_lipschitzOnWith`, `MemWkpZero.comp_lipschitzOnWith_of_leftInvOn`.

## Implementation notes

* For `p = ∞`, `W₀^{k,∞}` is the closure of the test functions in the `W^{k,∞}` norm; a
  composition `φ ∘ Φ` of a test function with a map that is only `C^k` is not a test function, so
  the `C^k` and Lipschitz statements assume `p < ∞` (where compact support in `U` suffices,
  `MemWkp.memWkpZero_of_ae_eq_zero`), while globally smooth proper maps work for all `p`.
-/

open MeasureTheory TopologicalSpace Filter Set Topology Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {μ' : Measure E'} [μ'.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {U : Opens E} {V : Opens E'} {p : ℝ≥0∞} {k : ℕ} {u : E' → F} {Φ : E → E'}

/-! ### The abstract principle -/

omit [μ.IsAddHaarMeasure] in
/-- **Changes of variables preserve `W₀^{k,p}`** (abstract form, `1 ≤ p`): if `g ↦ g ∘ Φ` maps
`W^{k,p}(V)` into `W^{k,p}(U)`, is sequentially continuous at `0` for the convergence of all weak
differentials up to order `k` in `Lᵖ`, and maps test functions on `V` into `W₀^{k,p}(U)`, then it
maps `W₀^{k,p}(V)` into `W₀^{k,p}(U)`. -/
theorem MemWkpZero.comp_of_tendsto (hp : 1 ≤ p) (h : MemWkpZero μ' V p k u)
    (hmem : ∀ g : E' → F, MemWkp μ' V p k g → MemWkp μ U p k (g ∘ Φ))
    (htest : ∀ φ : 𝓓(V, F), MemWkpZero μ U p k (φ ∘ Φ))
    (hcont : ∀ g : ℕ → E' → F, (∀ n, MemWkp μ' V p k (g n)) →
      (∀ i ≤ k, Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ' V i (g n)) p (μ'.restrict V))
        atTop (𝓝 0)) →
      ∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ U j (g n ∘ Φ)) p (μ.restrict U))
        atTop (𝓝 0)) :
    MemWkpZero μ U p k (u ∘ Φ) := by
  obtain ⟨hu, φ, hφ⟩ := h
  have hg : ∀ n, MemWkp μ' V p k ((φ n : E' → F) - u) := fun n ↦
    (memWkp_testFunction (φ n)).sub hu
  have hgi : ∀ i ≤ k, Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ' V i ((φ n : E' → F) - u))
      p (μ'.restrict V)) atTop (𝓝 0) := fun i hi ↦ by
    refine (hφ i hi).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(memWkp_testFunction (μ := μ') (p := p) (k := k) (φ n)).weakIteratedFDeriv_sub
      hu hi, weakIteratedFDeriv_testFunction_ae_eq (μ := μ') (φ n) i] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  refine memWkpZero_of_forall_tendsto hp (fun n ↦ htest (φ n)) (hmem u hu) fun j hj ↦ ?_
  refine (hcont _ hg hgi j hj).congr fun n ↦ eLpNorm_congr_ae ?_
  have hφn := hmem _ (memWkp_testFunction (μ := μ') (p := p) (k := k) (φ n))
  filter_upwards [hφn.weakIteratedFDeriv_sub (hmem u hu) hj] with x hx
  exact hx

/-! ### `C^k` maps -/

section ContDiff

variable {C : ℝ≥0∞} {M : ℝ}

/-- Under the hypotheses of `MemWkp.comp_contDiffOn`, `g ↦ g ∘ Φ` is sequentially continuous at
`0` for the convergence of the weak differentials up to order `k` in `Lᵖ` (`1 ≤ p`). -/
private theorem tendsto_comp_contDiffOn (hp : 1 ≤ p) (hΦ : ContDiffOn ℝ k Φ U)
    (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    (g : ℕ → E' → F) (hg : ∀ n, MemWkp μ' V p k (g n))
    (hgi : ∀ i ≤ k, Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ' V i (g n)) p (μ'.restrict V))
      atTop (𝓝 0)) (j : ℕ) (hj : j ≤ k) :
    Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ U j (g n ∘ Φ)) p (μ.restrict U))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ ENNReal.ofReal (max M 1 ^ j) * (C ^ (1 / p).toReal *
      ∑ c : OrderedFinpartition j, eLpNorm (weakIteratedFDeriv μ' V c.length (g n)) p
        (μ'.restrict V))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ∑ c : OrderedFinpartition j,
        eLpNorm (weakIteratedFDeriv μ' V c.length (g n)) p (μ'.restrict V)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (c : OrderedFinpartition j) _ ↦
        hgi c.length (c.length_le.trans hj)
    have h1 := ENNReal.Tendsto.const_mul h0
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (y := (1 / p).toReal) ENNReal.toReal_nonneg hC))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := max M 1 ^ j)))
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun n ↦ (hg n).eLpNorm_weakIteratedFDeriv_comp_le hΦ hmaps hC hdom hM hp hj

/-- **`W₀^{k,p}` under proper `C^k` maps** (`1 ≤ p < ∞`): let `Φ` be of class `C^k` on `U` with
`Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`), `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`), and
proper as a map `U → V`: for every compact `K ⊆ V`, `U ∩ Φ⁻¹(K)` lies in a compact subset of `U`.
Then `u ∘ Φ ∈ W₀^{k,p}(U)` for every `u ∈ W₀^{k,p}(V)`. -/
theorem MemWkpZero.comp_contDiffOn (hp : 1 ≤ p) (hp' : p ≠ ⊤) (h : MemWkpZero μ' V p k u)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    (hproper : ∀ K : Set E', IsCompact K → K ⊆ V →
      ∃ K' : Set E, IsCompact K' ∧ K' ⊆ U ∧ ∀ x ∈ U, Φ x ∈ K → x ∈ K') :
    MemWkpZero μ U p k (u ∘ Φ) := by
  refine h.comp_of_tendsto hp (fun g hg ↦ hg.comp_contDiffOn hΦ hmaps hC hdom hM)
    (fun φ ↦ ?_) (tendsto_comp_contDiffOn hp hΦ hmaps hC hdom hM)
  obtain ⟨K', hK'c, hK'U, hK'⟩ := hproper _ φ.hasCompactSupport φ.tsupport_subset
  refine ((memWkp_testFunction (μ := μ') (p := p) (k := k) φ).comp_contDiffOn hΦ hmaps hC hdom
    hM).memWkpZero_of_ae_eq_zero hp hp' hK'c hK'U ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU hxK
  exact image_eq_zero_of_notMem_tsupport (f := φ) fun hx ↦ hxK (hK' x hxU hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- A map with a left inverse `Ψ : V → U` that is continuous on `V` is proper as a map `U → V`. -/
theorem exists_isCompact_of_leftInvOn {Ψ : E' → E} (hΨ : ContinuousOn Ψ V)
    (hΨmaps : MapsTo Ψ V U) (hleft : LeftInvOn Ψ Φ U) (K : Set E') (hK : IsCompact K)
    (hKV : K ⊆ V) : ∃ K' : Set E, IsCompact K' ∧ K' ⊆ U ∧ ∀ x ∈ U, Φ x ∈ K → x ∈ K' :=
  ⟨Ψ '' K, hK.image_of_continuousOn (hΨ.mono hKV), (image_mono hKV).trans hΨmaps.image_subset,
    fun x hx hxK ↦ ⟨Φ x, hxK, hleft hx⟩⟩

/-- **`W₀^{k,p}` under `C^k` diffeomorphisms** (`1 ≤ p < ∞`): let `Φ` be of class `C^k`
(`k ≥ 1`) on `U` with `Φ(U) ⊆ V` and `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`), and let `Ψ` be
differentiable on `V` with `Ψ(V) ⊆ U`, `Ψ ∘ Φ = id` on `U` and `‖DΨ‖ ≤ M'` on `V` (e.g. `Φ` a `C^k`
diffeomorphism `U → V` with inverse `Ψ`). Then `u ∘ Φ ∈ W₀^{k,p}(U)` for every
`u ∈ W₀^{k,p}(V)`. -/
theorem MemWkpZero.comp_contDiffOn_of_leftInvOn {Φ : E → E} {V : Opens E} {u : E → F}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (h : MemWkpZero μ V p k u) (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) {Ψ : E → E}
    (hΨ : DifferentiableOn ℝ Ψ V) (hΨmaps : MapsTo Ψ V U) (hleft : LeftInvOn Ψ Φ U) {M' : ℝ}
    (hM' : ∀ y ∈ V, ‖fderiv ℝ Ψ y‖ ≤ M')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    MemWkpZero μ U p k (u ∘ Φ) := by
  have hdom : (μ.restrict U).map Φ ≤ ENNReal.ofReal (max M' 1 ^ Module.finrank ℝ E) • μ :=
    (map_restrict_le_of_leftInvOn (μ := μ) U.isOpen (fun x hx ↦
      (hΦ.differentiableOn (by exact_mod_cast (by omega : k ≠ 0))).differentiableAt
        (U.isOpen.mem_nhds hx)) hmaps (fun y hy ↦ hΨ.differentiableAt (V.isOpen.mem_nhds hy))
      hleft hM').trans (by gcongr; exact Measure.restrict_le_self)
  exact h.comp_contDiffOn hp hp' hΦ hmaps ENNReal.ofReal_ne_top hdom hM
    (exists_isCompact_of_leftInvOn hΨ.continuousOn hΨmaps hleft)

/-- **`W₀^{k,p}` under smooth proper maps** (all `1 ≤ p ≤ ∞`): let `Φ` be smooth on `E`, with
`Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`), `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`), and
such that `Φ⁻¹(K)` is a compact subset of `U` for every compact `K ⊆ V`. Then `u ∘ Φ ∈ W₀^{k,p}(U)`
for every `u ∈ W₀^{k,p}(V)`. -/
theorem MemWkpZero.comp_contDiff_of_isCompact_preimage (hp : 1 ≤ p) (h : MemWkpZero μ' V p k u)
    (hΦ : ContDiff ℝ ∞ Φ) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)
    (hproper : ∀ K : Set E', IsCompact K → K ⊆ V → IsCompact (Φ ⁻¹' K) ∧ Φ ⁻¹' K ⊆ U) :
    MemWkpZero μ U p k (u ∘ Φ) := by
  have hΦk : ContDiffOn ℝ k Φ U := (hΦ.of_le (by exact_mod_cast le_top)).contDiffOn
  refine h.comp_of_tendsto hp (fun g hg ↦ hg.comp_contDiffOn hΦk hmaps hC hdom hM)
    (fun φ ↦ ?_) (tendsto_comp_contDiffOn hp hΦk hmaps hC hdom hM)
  obtain ⟨hK, hKU⟩ := hproper _ φ.hasCompactSupport φ.tsupport_subset
  have hts : tsupport (φ ∘ Φ) ⊆ Φ ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hΦ.continuous
  let ψ : 𝓓(U, F) :=
    { toFun := φ ∘ Φ
      contDiff' := φ.contDiff.comp hΦ
      hasCompactSupport' := hK.of_isClosed_subset (isClosed_tsupport _) hts
      tsupport_subset' := hts.trans hKU }
  exact memWkpZero_testFunction (μ := μ) (p := p) (k := k) ψ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The derivatives of order `1 ≤ m` of a continuous affine map `A` are bounded by the norm of its
linear part. -/
theorem norm_iteratedFDeriv_continuousAffineMap_le (A : E →ᴬ[ℝ] E) {m : ℕ} (hm : 1 ≤ m)
    (x : E) : ‖iteratedFDeriv ℝ m A x‖ ≤ ‖A.contLinear‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ A = fun _ ↦ A.contLinear from
    funext fun _ ↦ A.fderiv]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [iteratedFDeriv_const_of_ne hm0, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- **`W₀^{k,p}` is invariant under affine isomorphisms** (all `1 ≤ p ≤ ∞`): for a continuous
affine isomorphism `A` of `E` with `A(U) ⊆ V` and `A⁻¹(V) ⊆ U` (i.e. `U = A⁻¹(V)`),
`u ∘ A ∈ W₀^{k,p}(U)` for every `u ∈ W₀^{k,p}(V)`. -/
theorem MemWkpZero.comp_continuousAffineEquiv {V : Opens E} {u : E → F} (hp : 1 ≤ p)
    (h : MemWkpZero μ V p k u) (A : E ≃ᴬ[ℝ] E) (hmaps : MapsTo A U V)
    (hpre : A ⁻¹' V ⊆ U) : MemWkpZero μ U p k (u ∘ A) := by
  set B : E →ᴬ[ℝ] E := A.symm.toContinuousAffineMap
  have hleft : ∀ x ∈ U, B (A x) = x := fun x _ ↦ A.symm_apply_apply x
  have hdom : (μ.restrict U).map A ≤
      ENNReal.ofReal (max ‖B.contLinear‖ 1 ^ Module.finrank ℝ E) • μ :=
    (map_restrict_le_of_leftInvOn (μ := μ) U.isOpen
      (fun x _ ↦ A.toContinuousAffineMap.differentiableAt) hmaps
      (fun y _ ↦ B.differentiableAt) hleft fun y _ ↦ by rw [B.fderiv]).trans
      (by gcongr; exact Measure.restrict_le_self)
  have hA : ((A.toContinuousAffineMap : E →ᴬ[ℝ] E) : E → E) = A := A.coe_toContinuousAffineMap
  have hsmooth : ContDiff ℝ ∞ (A : E → E) := hA ▸ A.toContinuousAffineMap.contDiff
  have hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (A : E → E) x‖ ≤ ‖A.toContinuousAffineMap.contLinear‖ :=
    fun m hm _ x _ ↦ hA ▸ norm_iteratedFDeriv_continuousAffineMap_le _ hm x
  refine h.comp_contDiff_of_isCompact_preimage (Φ := (A : E → E)) hp hsmooth hmaps
    ENNReal.ofReal_ne_top hdom hM
    fun K hK hKV ↦ ?_
  have himg : A ⁻¹' K = B '' K := by
    ext x
    exact ⟨fun hx ↦ ⟨A x, hx, A.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx]; simpa [B] using hy⟩
  exact ⟨himg ▸ hK.image B.continuous, (preimage_mono hKV).trans hpre⟩

end ContDiff

/-! ### Bi-Lipschitz maps and `W₀^{1,p}` -/

section Lipschitz

variable {C : ℝ≥0∞} {L : ℝ≥0}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E']
  [BorelSpace E'] [μ'.IsAddHaarMeasure] in
/-- The zeroth weak derivative has the same `L^p` norm as the function. -/
private theorem eLpNorm_weakIteratedFDeriv_zero' {Ω : Opens E} (f : E → F) (ν : Measure E) :
    eLpNorm (weakIteratedFDeriv μ Ω 0 f) p ν = eLpNorm f p ν := by
  rw [weakIteratedFDeriv_zero]
  exact eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E F).symm f

/-- **`W₀^{1,p}` under proper Lipschitz maps** (`1 ≤ p < ∞`): let `Φ` be `L`-Lipschitz on `U`
with `Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`), and proper as a map `U → V`. Then
`u ∘ Φ ∈ W₀^{1,p}(U)` for every `u ∈ W₀^{1,p}(V)`. -/
theorem MemWkpZero.comp_lipschitzOnWith (hp : 1 ≤ p) (hp' : p ≠ ⊤) (h : MemWkpZero μ' V p 1 u)
    (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hproper : ∀ K : Set E', IsCompact K → K ⊆ V →
      ∃ K' : Set E, IsCompact K' ∧ K' ⊆ U ∧ ∀ x ∈ U, Φ x ∈ K → x ∈ K') :
    MemWkpZero μ U p 1 (u ∘ Φ) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdomV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  refine h.comp_of_tendsto hp (fun g hg ↦ hg.comp_lipschitzOnWith hΦ hmaps hC hdom)
    (fun φ ↦ ?_) (fun g hg hgi j hj ↦ ?_)
  · obtain ⟨K', hK'c, hK'U, hK'⟩ := hproper _ φ.hasCompactSupport φ.tsupport_subset
    refine ((memWkp_testFunction (μ := μ') (p := p) (k := 1) φ).comp_lipschitzOnWith hΦ hmaps hC
      hdom).memWkpZero_of_ae_eq_zero hp hp' hK'c hK'U ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU hxK
    exact image_eq_zero_of_notMem_tsupport (f := φ) fun hx ↦ hxK (hK' x hxU hx)
  have hCp : C ^ (1 / p).toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · have h0 := ENNReal.Tendsto.const_mul (hgi 0 zero_le_one) (Or.inr hCp)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [eLpNorm_weakIteratedFDeriv_zero', eLpNorm_weakIteratedFDeriv_zero']
    exact eLpNorm_comp_le_of_map_le (hg n).memLp.aestronglyMeasurable hΦm hdomV p
  · have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hgi 1 le_rfl) (Or.inr hCp))
      (Or.inr (ENNReal.coe_ne_top (r := L)))
    rw [mul_zero, mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [← eLpNorm_weakFDeriv, ← eLpNorm_weakFDeriv]
    exact (hg n).eLpNorm_weakFDeriv_comp_lipschitzOnWith_le hΦ hmaps hC hdom

/-- **`W₀^{1,p}` is invariant under bi-Lipschitz homeomorphisms** (`1 ≤ p < ∞`): if `T` is
`L`-Lipschitz on `U` with `T(U) ⊆ V`, and `S` is `L'`-Lipschitz on `V` with `S(V) ⊆ U` and
`S ∘ T = id` on `U`, then `u ∘ T ∈ W₀^{1,p}(U)` for every `u ∈ W₀^{1,p}(V)`. -/
theorem MemWkpZero.comp_lipschitzOnWith_of_leftInvOn {U V : Opens E} {T S : E → E} {u : E → F}
    {L' : ℝ≥0} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (h : MemWkpZero μ V p 1 u)
    (hT : LipschitzOnWith L T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
    (hSmaps : MapsTo S V U) (hleft : LeftInvOn S T U) : MemWkpZero μ U p 1 (u ∘ T) :=
  h.comp_lipschitzOnWith hp hp' hT hmaps ENNReal.ofReal_ne_top
    ((map_restrict_le_of_leftInvOn_of_lipschitzOnWith U.isOpen.measurableSet V.isOpen
    hT.continuousOn hS hmaps
      hleft).trans (by gcongr; exact Measure.restrict_le_self))
    (exists_isCompact_of_leftInvOn hS.continuousOn hSmaps hleft)

end Lipschitz

end PDEResLib
