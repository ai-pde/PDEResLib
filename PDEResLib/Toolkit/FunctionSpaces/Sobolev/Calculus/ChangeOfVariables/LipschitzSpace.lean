import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.DiffeoSpace

/-!
# The composition operator `u ↦ u ∘ Φ` on `W^{1,p}` for Lipschitz and bi-Lipschitz `Φ`

Let `E`, `E'` be finite-dimensional real inner-product spaces with additive Haar measures `μ`, `μ'`,
`U ⊆ E`, `V ⊆ E'` open, `F` a real Banach space and `1 ≤ p ≤ ∞`. For `Φ` that is `L`-Lipschitz on
`U` with `Φ(U) ⊆ V` and `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`), the composition
`u ↦ u ∘ Φ` (`PDEResLib.MemWkp.comp_lipschitzOnWith`) is a bounded linear operator
`W^{1,p}(V; F) → W^{1,p}(U; F)` between the bundled Sobolev spaces, with
`‖u ∘ Φ‖ ≤ C^{1/p} (1 + √n L) ‖u‖`, `n = dim E`. For a bi-Lipschitz map (`E' = E`, a left inverse
of `Φ` is `L'`-Lipschitz on `V`) one can take `C = L' ^ n`.

## Main definitions

* `PDEResLib.WkpSpace.compLipschitzOnₗ`, `PDEResLib.WkpSpace.compLipschitzOn`: the composition
  operator, as a linear and as a continuous linear map.
* `PDEResLib.WkpSpace.compBiLipschitz`: the composition operator of a bi-Lipschitz map.

## Main results

* `PDEResLib.WkpSpace.coeFn_compLipschitzOn`: `compLipschitzOn u = u ∘ Φ` a.e. on `U`;
  `PDEResLib.WkpSpace.norm_compLipschitzOnₗ_le`: `‖u ∘ Φ‖ ≤ C^{1/p} (1 + √n L) ‖u‖`.
* `PDEResLib.WkpSpace.coeFn_compBiLipschitz`, `PDEResLib.WkpSpace.norm_compBiLipschitz_le`:
  `‖u ∘ T‖_{W^{1,p}(U)} ≤ (L' ^ n)^{1/p} (1 + √n L) ‖u‖_{W^{1,p}(V)}`.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {μ' : Measure E'} [μ'.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens E'} {Φ : E → E'} {C : ℝ≥0∞} {L : ℝ≥0}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
omit [InnerProductSpace ℝ E] in
/-- The weak differential of order `0` has the `Lᵖ` norm of the function. -/
private theorem eLpNorm_weakIteratedFDeriv_zero [NormedSpace ℝ E]
    {Ω : Opens E} (f : E → F) (ν : Measure E) :
    eLpNorm (weakIteratedFDeriv μ Ω 0 f) p ν = eLpNorm f p ν := by
  rw [weakIteratedFDeriv_zero]
  exact eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E F).symm f

namespace WkpSpace

variable (μ μ' F p) in
/-- The **composition operator** `u ↦ u ∘ Φ` from `W^{1,p}(V; F)` to `W^{1,p}(U; F)`, as a linear
map, for `Φ` Lipschitz on `U` with `Φ(U) ⊆ V` and `(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`). -/
def compLipschitzOnₗ (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ') : WkpSpace μ' V p 1 F →ₗ[ℝ] WkpSpace μ U p 1 F where
  toFun u := ofMemWkp (u.memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom)
  map_add' u v := by
    have hΦm : AEMeasurable Φ (μ.restrict U) :=
      hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
    have hdV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
      V.isOpen.measurableSet hΦm hmaps hdom
    refine ext (Lp.ext ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)))
    filter_upwards [coeFn_ofMemWkp ((u + v).memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom),
      coeFn_ofMemWkp (u.memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom),
      coeFn_ofMemWkp (v.memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom),
      ae_eq_comp_of_map_le hΦm hdV (Lp.coeFn_add u.toLp v.toLp)] with x h1 h3 h4 h5
    refine h1.trans (h5.trans ?_)
    exact congrArg₂ (· + ·) h3.symm h4.symm
  map_smul' c u := by
    have hΦm : AEMeasurable Φ (μ.restrict U) :=
      hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
    have hdV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
      V.isOpen.measurableSet hΦm hmaps hdom
    refine ext (Lp.ext ((EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)))
    filter_upwards [coeFn_ofMemWkp ((c • u).memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom),
      coeFn_ofMemWkp (u.memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom),
      ae_eq_comp_of_map_le hΦm hdV (Lp.coeFn_smul c u.toLp)] with x h1 h3 h4
    refine h1.trans (h4.trans ?_)
    exact congrArg (c • ·) h3.symm

section Bound

variable (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
  (hdom : (μ.restrict U).map Φ ≤ C • μ')
include hΦ hmaps hC hdom

omit [Fact (1 ≤ p)] in
/-- The composition operator is `u ↦ u ∘ Φ`, a.e. on `U`. -/
theorem coeFn_compLipschitzOnₗ (u : WkpSpace μ' V p 1 F) :
    (compLipschitzOnₗ μ μ' F p hΦ hmaps hC hdom u : E → F) =ᵐ[μ.restrict U] u ∘ Φ :=
  coeFn_ofMemWkp (u.memWkp.comp_lipschitzOnWith hΦ hmaps hC hdom)

/-- **Boundedness of the composition operator**:
`‖u ∘ Φ‖_{W^{1,p}(U)} ≤ C^{1/p} (1 + √n L) ‖u‖_{W^{1,p}(V)}`, `n = dim E`. -/
theorem norm_compLipschitzOnₗ_le (u : WkpSpace μ' V p 1 F) :
    ‖compLipschitzOnₗ μ μ' F p hΦ hmaps hC hdom u‖ ≤
      (C ^ (1 / p).toReal).toReal * (1 + √(finrank ℝ E : ℝ) * L) * ‖u‖ := by
  set w := compLipschitzOnₗ μ μ' F p hΦ hmaps hC hdom u
  have hw : (w : E → F) =ᵐ[μ.restrict U] u ∘ Φ := coeFn_compLipschitzOnₗ hΦ hmaps hC hdom u
  have hΦm : AEMeasurable Φ (μ.restrict U) :=
    hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hdomV := map_restrict_le_smul_restrict_of_mapsTo U.isOpen.measurableSet
    V.isOpen.measurableSet hΦm hmaps hdom
  have hC' : C ^ (1 / p).toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  have h0 : (eLpNorm (weakIteratedFDeriv μ U 0 w) p (μ.restrict U)).toReal ≤
      (C ^ (1 / p).toReal).toReal * ‖u‖ := by
    rw [eLpNorm_weakIteratedFDeriv_zero, eLpNorm_congr_ae hw]
    have hu0 := toReal_eLpNorm_le_norm u (j := 0) (Nat.zero_le 1)
    rw [eLpNorm_weakIteratedFDeriv_zero] at hu0
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hC' u.memWkp.memLp.eLpNorm_ne_top)
      (eLpNorm_comp_le_of_map_le u.memWkp.memLp.aestronglyMeasurable hΦm hdomV p)).trans ?_
    rw [ENNReal.toReal_mul]
    gcongr
  have h1 : (eLpNorm (weakIteratedFDeriv μ U 1 w) p (μ.restrict U)).toReal ≤
      L * ((C ^ (1 / p).toReal).toReal * ‖u‖) := by
    rw [← eLpNorm_weakFDeriv, eLpNorm_congr_ae (weakFDeriv_congr_ae hw)]
    have hb := u.memWkp.eLpNorm_weakFDeriv_comp_lipschitzOnWith_le hΦ hmaps hC hdom
    have hu1 := toReal_eLpNorm_le_norm u (j := 1) le_rfl
    rw [← eLpNorm_weakFDeriv] at hu1
    have hfin : eLpNorm (weakFDeriv μ' V u) p (μ'.restrict V) ≠ ⊤ :=
      (u.memWkp.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top hC' hfin)) hb).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    gcongr
  refine (norm_le_sum_eLpNorm w).trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Real.sqrt_one, one_mul]
  have h1' := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (finrank ℝ E : ℝ))
  calc _ ≤ (C ^ (1 / p).toReal).toReal * ‖u‖ +
        √(finrank ℝ E : ℝ) * (L * ((C ^ (1 / p).toReal).toReal * ‖u‖)) := add_le_add h0 h1'
    _ = _ := by ring

end Bound

variable (μ μ' F p) in
/-- The **composition operator** `u ↦ u ∘ Φ` as a continuous linear map
`W^{1,p}(V; F) → W^{1,p}(U; F)`, for `Φ` `L`-Lipschitz on `U` with `Φ(U) ⊆ V` and
`(μ.restrict U).map Φ ≤ C • μ'` (`C < ∞`); its norm is at most `C^{1/p} (1 + √n L)`. -/
def compLipschitzOn (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
    (hdom : (μ.restrict U).map Φ ≤ C • μ') : WkpSpace μ' V p 1 F →L[ℝ] WkpSpace μ U p 1 F :=
  (compLipschitzOnₗ μ μ' F p hΦ hmaps hC hdom).mkContinuous _
    (norm_compLipschitzOnₗ_le hΦ hmaps hC hdom)

variable (hΦ : LipschitzOnWith L Φ U) (hmaps : MapsTo Φ U V) (hC : C ≠ ⊤)
  (hdom : (μ.restrict U).map Φ ≤ C • μ')

/-- The composition operator is `u ↦ u ∘ Φ`, a.e. on `U`. -/
theorem coeFn_compLipschitzOn (u : WkpSpace μ' V p 1 F) :
    (compLipschitzOn μ μ' F p hΦ hmaps hC hdom u : E → F) =ᵐ[μ.restrict U] u ∘ Φ :=
  coeFn_compLipschitzOnₗ hΦ hmaps hC hdom u

/-- `‖u ∘ Φ‖_{W^{1,p}(U)} ≤ C^{1/p} (1 + √n L) ‖u‖_{W^{1,p}(V)}`. -/
theorem norm_compLipschitzOn_le (u : WkpSpace μ' V p 1 F) :
    ‖compLipschitzOn μ μ' F p hΦ hmaps hC hdom u‖ ≤
      (C ^ (1 / p).toReal).toReal * (1 + √(finrank ℝ E : ℝ) * L) * ‖u‖ :=
  norm_compLipschitzOnₗ_le hΦ hmaps hC hdom u

/-! ### Bi-Lipschitz maps -/

section BiLipschitz

variable {U V : Opens E} {T S : E → E} {L' : ℝ≥0}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The domination of a bi-Lipschitz map, with constant `L' ^ dim E`. -/
theorem map_restrict_le_of_biLipschitz [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hT : LipschitzOnWith L T U)
    (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V) (hleft : LeftInvOn S T U) :
    (μ.restrict U).map T ≤ ENNReal.ofReal ((L' : ℝ) ^ finrank ℝ E) • μ :=
  (map_restrict_le_of_leftInvOn_of_lipschitzOnWith U.isOpen.measurableSet V.isOpen
    hT.continuousOn hS hmaps
    hleft).trans (by gcongr; exact Measure.restrict_le_self)

variable (μ F p) in
/-- The **composition operator of a bi-Lipschitz map** `u ↦ u ∘ T`,
`W^{1,p}(V; F) →L[ℝ] W^{1,p}(U; F)`, for `T` `L`-Lipschitz on `U` with `T(U) ⊆ V` and a left
inverse `S` that is `L'`-Lipschitz on `V`. -/
def compBiLipschitz (hT : LipschitzOnWith L T U) (hS : LipschitzOnWith L' S V)
    (hmaps : MapsTo T U V) (hleft : LeftInvOn S T U) :
    WkpSpace μ V p 1 F →L[ℝ] WkpSpace μ U p 1 F :=
  compLipschitzOn μ μ F p hT hmaps ENNReal.ofReal_ne_top
    (map_restrict_le_of_biLipschitz hT hS hmaps hleft)

variable (hT : LipschitzOnWith L T U) (hS : LipschitzOnWith L' S V) (hmaps : MapsTo T U V)
  (hleft : LeftInvOn S T U)

/-- The bi-Lipschitz composition operator is `u ↦ u ∘ T`, a.e. on `U`. -/
theorem coeFn_compBiLipschitz (u : WkpSpace μ V p 1 F) :
    (compBiLipschitz μ F p hT hS hmaps hleft u : E → F) =ᵐ[μ.restrict U] u ∘ T :=
  coeFn_compLipschitzOn _ _ _ _ u

/-- **`W^{1,p}` norm bound for bi-Lipschitz maps**:
`‖u ∘ T‖_{W^{1,p}(U)} ≤ (L' ^ n)^{1/p} (1 + √n L) ‖u‖_{W^{1,p}(V)}`, `n = dim E`. -/
theorem norm_compBiLipschitz_le (u : WkpSpace μ V p 1 F) :
    ‖compBiLipschitz μ F p hT hS hmaps hleft u‖ ≤
      ((L' : ℝ) ^ finrank ℝ E) ^ (1 / p).toReal * (1 + √(finrank ℝ E : ℝ) * L) * ‖u‖ := by
  refine (norm_compLipschitzOn_le _ _ _ _ u).trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]

end BiLipschitz

end WkpSpace

end PDEResLib
