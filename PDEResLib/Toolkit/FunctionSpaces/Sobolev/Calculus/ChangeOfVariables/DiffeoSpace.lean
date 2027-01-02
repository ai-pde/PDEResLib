import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoHigher
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# The composition operator `u ↦ u ∘ Φ` on the Sobolev spaces `W^{k,p}`

Let `E`, `E'` be finite-dimensional real inner-product spaces with additive Haar measures `μ`, `μ'`,
`U ⊆ E`, `V ⊆ E'` open, `F` a real Banach space and `1 ≤ p`. For `Φ` of class `C^k` on `U` with
`Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`) and `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`), the
composition `u ↦ u ∘ Φ` (`PDEResLib.MemWkp.comp_contDiffOn`) is a bounded linear operator
`W^{k,p}(V; F) → W^{k,p}(U; F)` between the bundled Sobolev spaces of `Sobolev/Basic/Space.lean`
(whose comparison `WkpSpace.norm_le_sum_eLpNorm` of the bundled norm with the `Lᵖ` norms of the
operator norms of the weak differentials gives the bound).

## Main definitions

* `PDEResLib.WkpSpace.compContDiffOnₗ`, `PDEResLib.WkpSpace.compContDiffOn`: the composition
  operator, as a linear and as a continuous linear map.

## Main results

* `PDEResLib.ae_eq_comp_of_map_le`: a.e. equalities on `V` transfer along `Φ` to `U`.
* `PDEResLib.WkpSpace.coeFn_compContDiffOn`: `compContDiffOn u = u ∘ Φ` a.e. on `U`;
  `PDEResLib.WkpSpace.norm_compContDiffOnₗ_le`: `‖u ∘ Φ‖ ≤ K ‖u‖` with the explicit constant
  `K = Σ_{j ≤ k} √(n^j) max M 1 ^ j C^{1/p} #{ordered partitions of j}`.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-- **Transfer of a.e. equalities along `Φ`**: if `(μ.restrict K).map Φ ≤ C • μ'.restrict S`, then
`f = g` a.e. on `S` implies `f ∘ Φ = g ∘ Φ` a.e. on `K`. -/
theorem ae_eq_comp_of_map_le {E E' X : Type*} [MeasurableSpace E] [MeasurableSpace E']
    {μ : Measure E} {μ' : Measure E'} {Φ : E → E'} {K : Set E} {S : Set E'} {C : ℝ≥0∞}
    (hΦ : AEMeasurable Φ (μ.restrict K)) (hdom : (μ.restrict K).map Φ ≤ C • μ'.restrict S)
    {f g : E' → X} (h : f =ᵐ[μ'.restrict S] g) : f ∘ Φ =ᵐ[μ.restrict K] g ∘ Φ :=
  ae_eq_comp' hΦ h (absolutelyContinuous_map_of_map_le hdom)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {μ' : Measure E'} [μ'.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Opens E} {V : Opens E'} {Φ : E → E'} {C : ℝ≥0∞}
  {M : ℝ}

namespace WkpSpace

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E'] [μ'.IsAddHaarMeasure]
  [Fact (1 ≤ p)] in
/-- **Composition is additive on `W^{k,p}`**: if `u ∘ Φ ∈ W^{k,p}(U)` for all `u ∈ W^{k,p}(V)`,
where `Φ` is continuous on `U` with `Φ(U) ⊆ V` and `(μ.restrict U).map Φ ≤ C • μ'`, then
`(u + v) ∘ Φ = u ∘ Φ + v ∘ Φ` in `W^{k,p}(U)`. -/
theorem ofMemWkp_comp_add (h : ∀ u : WkpSpace μ' V p k F, MemWkp μ U p k (u ∘ Φ))
    (hΦ : ContinuousOn Φ U) (hmaps : MapsTo Φ U V) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (u v : WkpSpace μ' V p k F) : ofMemWkp (h (u + v)) = ofMemWkp (h u) + ofMemWkp (h v) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.aemeasurable U.isOpen.measurableSet
  exact ofMemWkp_eq_add _ _ _ (ae_eq_comp_of_map_le hΦm (map_restrict_le_smul_restrict_of_mapsTo
    U.isOpen.measurableSet V.isOpen.measurableSet hΦm hmaps hdom) (Lp.coeFn_add u.toLp v.toLp))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E'] [μ'.IsAddHaarMeasure]
  [Fact (1 ≤ p)] in
/-- **Composition is homogeneous on `W^{k,p}`**: if `u ∘ Φ ∈ W^{k,p}(U)` for all `u ∈ W^{k,p}(V)`,
where `Φ` is continuous on `U` with `Φ(U) ⊆ V` and `(μ.restrict U).map Φ ≤ C • μ'`, then
`(c • u) ∘ Φ = c • (u ∘ Φ)` in `W^{k,p}(U)`. -/
theorem ofMemWkp_comp_smul (h : ∀ u : WkpSpace μ' V p k F, MemWkp μ U p k (u ∘ Φ))
    (hΦ : ContinuousOn Φ U) (hmaps : MapsTo Φ U V) (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (c : ℝ) (u : WkpSpace μ' V p k F) : ofMemWkp (h (c • u)) = c • ofMemWkp (h u) := by
  have hΦm : AEMeasurable Φ (μ.restrict U) := hΦ.aemeasurable U.isOpen.measurableSet
  exact ofMemWkp_eq_smul _ _ (ae_eq_comp_of_map_le hΦm (map_restrict_le_smul_restrict_of_mapsTo
    U.isOpen.measurableSet V.isOpen.measurableSet hΦm hmaps hdom) (Lp.coeFn_smul c u.toLp))

variable (μ μ' F p k) in
/-- The **composition operator** `u ↦ u ∘ Φ` from `W^{k,p}(V; F)` to `W^{k,p}(U; F)`, as a linear
map, for `Φ` of class `C^k` on `U` with `Φ(U) ⊆ V`, `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`) and
`‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`). -/
def compContDiffOnₗ (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ')
    (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M) :
    WkpSpace μ' V p k F →ₗ[ℝ] WkpSpace μ U p k F where
  toFun u := ofMemWkp (u.memWkp.comp_contDiffOn hΦ hmaps hC hdom hM)
  map_add' := ofMemWkp_comp_add _ hΦ.continuousOn hmaps hdom
  map_smul' := ofMemWkp_comp_smul _ hΦ.continuousOn hmaps hdom

variable (hΦ : ContDiffOn ℝ k Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
  (hdom : (μ.restrict U).map Φ ≤ C • μ')
  (hM : ∀ m, 1 ≤ m → m ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ m Φ x‖ ≤ M)

omit [Fact (1 ≤ p)] in
/-- The composition operator is `u ↦ u ∘ Φ`, a.e. on `U`. -/
theorem coeFn_compContDiffOnₗ (u : WkpSpace μ' V p k F) :
    (compContDiffOnₗ μ μ' F p k hΦ hmaps hC hdom hM u : E → F) =ᵐ[μ.restrict U] u ∘ Φ :=
  coeFn_ofMemWkp (u.memWkp.comp_contDiffOn hΦ hmaps hC hdom hM)

/-- **Boundedness of the composition operator**: `‖u ∘ Φ‖_{W^{k,p}(U)} ≤ K ‖u‖_{W^{k,p}(V)}` with
`K = Σ_{j ≤ k} √(n^j) max M 1 ^ j C^{1/p} #{ordered partitions of j}`, `n = dim E`. -/
theorem norm_compContDiffOnₗ_le (u : WkpSpace μ' V p k F) :
    ‖compContDiffOnₗ μ μ' F p k hΦ hmaps hC hdom hM u‖ ≤
      (∑ j : Fin (k + 1), √((finrank ℝ E : ℝ) ^ (j : ℕ)) * (max M 1 ^ (j : ℕ) *
        ((C ^ (1 / p).toReal).toReal * Fintype.card (OrderedFinpartition j)))) * ‖u‖ := by
  rw [Finset.sum_mul]
  refine (norm_le_sum_eLpNorm _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [mul_assoc]
  gcongr
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  rw [eLpNorm_congr_ae (weakIteratedFDeriv_congr_ae (j := j)
    (coeFn_compContDiffOnₗ hΦ hmaps hC hdom hM u))]
  have hb := u.memWkp.eLpNorm_weakIteratedFDeriv_comp_le hΦ hmaps hC hdom hM Fact.out hj
  have hfin : ∀ π : OrderedFinpartition j,
      eLpNorm (weakIteratedFDeriv μ' V π.length u) p (μ'.restrict V) ≠ ⊤ := fun π ↦
    (u.memWkp.memLp_weakIteratedFDeriv (π.length_le.trans hj)).eLpNorm_ne_top
  have hC' : C ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hC' (ENNReal.sum_ne_top.2 fun π _ ↦ hfin π))) hb).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_sum fun π _ ↦ hfin π, mul_assoc, mul_assoc (C ^ (1 / p).toReal).toReal]
  gcongr
  calc ∑ π : OrderedFinpartition j,
        (eLpNorm (weakIteratedFDeriv μ' V π.length u) p (μ'.restrict V)).toReal
      ≤ ∑ _π : OrderedFinpartition j, ‖u‖ := Finset.sum_le_sum fun π _ ↦
        toReal_eLpNorm_le_norm u (π.length_le.trans hj)
    _ = _ := by simp

variable (μ μ' F p k) in
/-- The **composition operator** `u ↦ u ∘ Φ` as a continuous linear map
`W^{k,p}(V; F) → W^{k,p}(U; F)`, for `Φ` of class `C^k` on `U` with `Φ(U) ⊆ V`,
`(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`) and `‖D^m Φ‖ ≤ M` on `U` (`1 ≤ m ≤ k`). -/
def compContDiffOn : WkpSpace μ' V p k F →L[ℝ] WkpSpace μ U p k F :=
  (compContDiffOnₗ μ μ' F p k hΦ hmaps hC hdom hM).mkContinuous _
    (norm_compContDiffOnₗ_le hΦ hmaps hC hdom hM)

/-- The composition operator is `u ↦ u ∘ Φ`, a.e. on `U`. -/
theorem coeFn_compContDiffOn (u : WkpSpace μ' V p k F) :
    (compContDiffOn μ μ' F p k hΦ hmaps hC hdom hM u : E → F) =ᵐ[μ.restrict U] u ∘ Φ :=
  coeFn_compContDiffOnₗ hΦ hmaps hC hdom hM u

end WkpSpace

end PDEResLib
