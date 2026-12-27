import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Space

/-!
# Linear isometries of the values, and `W^{s,2}(E; ℝ)` versus `H^s(E; ℂ)`

Postcomposition `u ↦ L ∘ u` with a linear isometry `L : F →ₗᵢ[ℝ] G` of the values preserves the
weak differentials (`D^j (L ∘ u) = L ∘ D^j u`), their pointwise Frobenius norms and the Gagliardo
seminorm, hence it is a linear isometry `W^{s,p}(Ω; F) → W^{s,p}(Ω; G)` of the bundled spaces of
`Sobolev/Fractional/Space.lean` (and `W^{k,p}(Ω; F) → W^{k,p}(Ω; G)`). For the
complexification `Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ` this gives
`‖ofReal ∘ u‖_{W^{s,2}(E; ℂ)} = ‖u‖_{W^{s,2}(E; ℝ)}`, and the norm comparison of
`W^{s,2}(E; ℂ)` with the Bessel potential space `H^s(E; ℂ)`
(`WspSpace.equivBesselPotentialSpace`, `Sobolev/Fractional/Fourier/Space.lean`) transfers to
real-valued functions.

## Main definitions

* `PDEResLib.WspSpace.compLinearIsometry L`: `u ↦ L ∘ u`, `W^{s,p}(Ω; F) →ₗᵢ[ℝ] W^{s,p}(Ω; G)`;
  `PDEResLib.WspSpace.ofRealₗᵢ` for `L = Complex.ofRealLI`.
* `PDEResLib.WspSpace.toBesselPotentialSpaceOfReal hs`: the composite
  `W^{s,2}(E; ℝ) → H^s(E; ℂ)`, `u ↦ ofReal ∘ u`, a continuous `ℝ`-linear map.

## Main results

* `FrobeniusMultilinear.norm_toFrobenius_linearIsometry_comp`: the Frobenius norm is preserved by
  a linear isometry of the values.
* `PDEResLib.MemWkp.linearIsometry_comp`, `PDEResLib.MemWsp.linearIsometry_comp`,
  `PDEResLib.homogeneousWspENorm_linearIsometry_comp`, `PDEResLib.WkpSpace.norm_eq_of_ae_eq_comp`,
  `PDEResLib.WspSpace.norm_eq_of_ae_eq_comp`: membership, the seminorm and the bundled norms.
* `PDEResLib.WspSpace.norm_ofMemWsp_ofReal`, `PDEResLib.WspSpace.norm_ofRealₗᵢ`:
  `‖ofReal ∘ u‖_{W^{s,p}(Ω; ℂ)} = ‖u‖_{W^{s,p}(Ω; ℝ)}`.
* `PDEResLib.WspSpace.norm_toBesselPotentialSpaceOfReal_le`,
  `PDEResLib.WspSpace.norm_le_norm_toBesselPotentialSpaceOfReal`: the constants of
  `WspSpace.norm_equivBesselPotentialSpace_le` and `WspSpace.norm_le_norm_equivBesselPotentialSpace`
  hold for real-valued `u` and `ofReal ∘ u ∈ H^s(E; ℂ)`.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Real SchwartzMap

noncomputable section

/-! ### The Frobenius norm under a linear isometry of the values -/

namespace PDEResLib.FrobeniusMultilinear

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {j : ℕ}

/-- A linear isometry of the values preserves the Frobenius norm. -/
theorem norm_toFrobenius_linearIsometry_comp (L : F₁ →ₗᵢ[ℝ] F₂)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => E₂) F₁) :
    ‖toFrobenius (L.toContinuousLinearMap.compContinuousMultilinearMap A)‖ =
      ‖toFrobenius A‖ := by
  rw [norm_eq_sqrt_sum_std, norm_eq_sqrt_sum_std]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

end PDEResLib.FrobeniusMultilinear

namespace PDEResLib

/-! ### Membership and seminorms -/

section Membership

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {f : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  [CompleteSpace G] in
/-- `‖L ∘ A - L ∘ B‖ = ‖A - B‖` for a linear isometry `L` (operator norm). -/
private theorem norm_compContinuousMultilinearMap_sub {j : ℕ} (L : F →ₗᵢ[ℝ] G)
    (A B : E [×j]→L[ℝ] F) :
    ‖L.toContinuousLinearMap.compContinuousMultilinearMap A -
      L.toContinuousLinearMap.compContinuousMultilinearMap B‖ = ‖A - B‖ := by
  have e : L.toContinuousLinearMap.compContinuousMultilinearMap A -
      L.toContinuousLinearMap.compContinuousMultilinearMap B =
        L.toContinuousLinearMap.compContinuousMultilinearMap (A - B) := by
    ext m
    simp
  rw [e]
  exact L.norm_compContinuousMultilinearMap _

omit [FiniteDimensional ℝ E] in
/-- `L ∘ f ∈ W^{k,p}` for `f ∈ W^{k,p}` and a linear isometry `L` of the values. -/
theorem MemWkp.linearIsometry_comp {k : ℕ} (L : F →ₗᵢ[ℝ] G) (hf : MemWkp μ Ω p k f) :
    MemWkp μ Ω p k (fun x => L (f x)) :=
  hf.continuousLinearMap_comp L.toContinuousLinearMap

/-- The weak differentials of `L ∘ f` are `L ∘ D^j f`, a.e. on `Ω`. -/
theorem MemWkp.weakIteratedFDeriv_linearIsometry_comp {k j : ℕ} (L : F →ₗᵢ[ℝ] G)
    (hf : MemWkp μ Ω p k f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (fun x => L (f x)) =ᵐ[μ.restrict Ω]
      fun x =>
        L.toContinuousLinearMap.compContinuousMultilinearMap (weakIteratedFDeriv μ Ω j f x) :=
  hf.weakIteratedFDeriv_continuousLinearMap_comp L.toContinuousLinearMap hj

/-- The Gagliardo seminorm of `D^k (L ∘ f)` is that of `D^k f`, for `f ∈ W^{k,p}`. -/
private theorem fracDiffENorm_weakIteratedFDeriv_linearIsometry_comp (L : F →ₗᵢ[ℝ] G)
    {k : ℕ} (hf : MemWkp μ Ω p k f) (σ : ℝ) :
    fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k fun x => L (f x)) =
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) :=
  (fracDiffENorm_congr_ae (hf.weakIteratedFDeriv_linearIsometry_comp L le_rfl)).trans
    (fracDiffENorm_congr_norm
      (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F G
        L.toContinuousLinearMap).continuous.comp_aestronglyMeasurable
        (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).fracDiffQuot _ _)
      ((hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.fracDiffQuot _ _) fun _ _ => norm_compContinuousMultilinearMap_sub L _ _)

/-- `W^{s,p}` is stable under postcomposition with a linear isometry of the values. -/
theorem MemWsp.linearIsometry_comp (L : F →ₗᵢ[ℝ] G) (h : MemWsp μ Ω p s f) :
    MemWsp μ Ω p s (fun x => L (f x)) :=
  ⟨h.1.linearIsometry_comp L, fun hσ =>
    (fracDiffENorm_weakIteratedFDeriv_linearIsometry_comp L h.1 _).symm ▸ h.2 hσ⟩

end Membership

/-! ### Seminorms and bundled norms -/

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {f : E → F}

/-- Pointwise Frobenius norms of `D^j (L ∘ f)` and `D^j f` agree a.e. on `Ω`, for `f ∈ W^{k,p}`
and `j ≤ k`. -/
theorem MemWkp.ae_norm_toFrobenius_weakIteratedFDeriv_linearIsometry_comp {k j : ℕ}
    (L : F →ₗᵢ[ℝ] G) (hf : MemWkp μ Ω p k f) (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω,
      ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j (fun x => L (f x)) x)‖ =
        ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j f x)‖ := by
  filter_upwards [hf.weakIteratedFDeriv_linearIsometry_comp L hj] with x hx
  rw [hx, FrobeniusMultilinear.norm_toFrobenius_linearIsometry_comp]

/-- The homogeneous seminorm of `L ∘ f` is that of `f`, for `f ∈ W^{s,p}` and a linear isometry
`L` of the values. -/
theorem homogeneousWspENorm_linearIsometry_comp (L : F →ₗᵢ[ℝ] G) (h : MemWsp μ Ω p s f) :
    homogeneousWspENorm μ Ω p s (fun x => L (f x)) = homogeneousWspENorm μ Ω p s f := by
  have hL := h.1.linearIsometry_comp L
  by_cases hσ : Int.fract s = 0
  · rw [homogeneousWspENorm_of_fract_eq_zero hσ, homogeneousWspENorm_of_fract_eq_zero hσ,
      homogeneousWkpENorm_of_exists ⟨_, hL.hasWeakFTaylorSeriesUpTo⟩,
      homogeneousWkpENorm_of_exists ⟨_, h.1.hasWeakFTaylorSeriesUpTo⟩]
    exact eLpNorm_congr_norm_ae
      (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        (hL.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable)
      (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        (h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable)
      (h.1.ae_norm_toFrobenius_weakIteratedFDeriv_linearIsometry_comp L le_rfl)
  · rw [homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, hL.hasWeakFTaylorSeriesUpTo⟩,
      homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, h.1.hasWeakFTaylorSeriesUpTo⟩]
    refine (fracDiffENorm_congr_ae ((h.1.weakIteratedFDeriv_linearIsometry_comp
      L le_rfl).mono fun x hx => by rw [hx]; rfl)).trans
      (fracDiffENorm_congr_norm
        ((FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
          ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin ⌊s⌋₊ => E) F G
            L.toContinuousLinearMap).continuous.comp_aestronglyMeasurable
            (h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable)).fracDiffQuot _ _)
        ((FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
          (h.1.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).fracDiffQuot _ _)
        fun x y => ?_)
    rw [← FrobeniusMultilinear.toFrobenius_sub, ← FrobeniusMultilinear.toFrobenius_sub,
      ← FrobeniusMultilinear.norm_toFrobenius_linearIsometry_comp L]
    congr 2
    ext m
    simp

variable [Fact (1 ≤ p)]

/-- `‖v‖_{W^{k,p}(Ω; G)} = ‖u‖_{W^{k,p}(Ω; F)}` if `v = L ∘ u` a.e. on `Ω`, for a linear isometry
`L : F →ₗᵢ[ℝ] G`. -/
theorem WkpSpace.norm_eq_of_ae_eq_comp {k : ℕ} (L : F →ₗᵢ[ℝ] G) (u : WkpSpace μ Ω p k F)
    (v : WkpSpace μ Ω p k G) (huv : (v : E → G) =ᵐ[μ.restrict Ω] fun x => L (u x)) :
    ‖v‖ = ‖u‖ := by
  have hj : ∀ j : Fin (k + 1), ‖WkpSpace.derivLp j (Nat.lt_succ_iff.1 j.2) v‖ =
      ‖WkpSpace.derivLp j (Nat.lt_succ_iff.1 j.2) u‖ := fun j => by
    have hjk := Nat.lt_succ_iff.1 j.2
    refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [ofReal_norm, ofReal_norm, WkpSpace.enorm_derivLp, WkpSpace.enorm_derivLp]
    refine eLpNorm_congr_norm_ae
      (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        (v.memWkp.memLp_weakIteratedFDeriv hjk).aestronglyMeasurable)
      (FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable
        (u.memWkp.memLp_weakIteratedFDeriv hjk).aestronglyMeasurable) ?_
    filter_upwards [weakIteratedFDeriv_congr_ae (j := j) huv,
      u.memWkp.ae_norm_toFrobenius_weakIteratedFDeriv_linearIsometry_comp L hjk] with x h1 h2
    rw [h1, h2]
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp only [WkpSpace.norm_eq_iSup, hj]
  · simp only [WkpSpace.norm_eq_sum hp, hj]

/-- `‖v‖_{W^{s,p}(Ω; G)} = ‖u‖_{W^{s,p}(Ω; F)}` if `v = L ∘ u` a.e. on `Ω`, for a linear isometry
`L : F →ₗᵢ[ℝ] G`. -/
theorem WspSpace.norm_eq_of_ae_eq_comp (L : F →ₗᵢ[ℝ] G) (u : WspSpace μ Ω p s F)
    (v : WspSpace μ Ω p s G) (huv : (v : E → G) =ᵐ[μ.restrict Ω] fun x => L (u x)) :
    ‖v‖ = ‖u‖ := by
  have h1 : ‖v.toWkpSpace‖ = ‖u.toWkpSpace‖ :=
    WkpSpace.norm_eq_of_ae_eq_comp L u.toWkpSpace v.toWkpSpace huv
  have h2 : ‖v.fracDiffQuotLp‖ = ‖u.fracDiffQuotLp‖ := by
    by_cases hσ : Int.fract s = 0
    · rw [WspSpace.fracDiffQuotLp_of_fract_eq_zero hσ, WspSpace.fracDiffQuotLp_of_fract_eq_zero hσ,
        norm_zero, norm_zero]
    · refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [ofReal_norm, ofReal_norm, WspSpace.enorm_fracDiffQuotLp hσ,
        WspSpace.enorm_fracDiffQuotLp hσ, homogeneousWspENorm_congr_ae huv,
        homogeneousWspENorm_linearIsometry_comp L u.memWsp]
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [WspSpace.norm_eq_max, WspSpace.norm_eq_max, h1, h2]
  · rw [WspSpace.norm_eq_add hp, WspSpace.norm_eq_add hp, h1, h2]

/-! ### The bundled linear isometry -/

namespace WspSpace

variable (μ Ω p s) in
/-- Postcomposition with a linear isometry `L : F →ₗᵢ[ℝ] G` of the values, `u ↦ L ∘ u`, as a
linear isometry `W^{s,p}(Ω; F) →ₗᵢ[ℝ] W^{s,p}(Ω; G)`. -/
def compLinearIsometry (L : F →ₗᵢ[ℝ] G) : WspSpace μ Ω p s F →ₗᵢ[ℝ] WspSpace μ Ω p s G where
  toFun u := ofMemWsp (u.memWsp.linearIsometry_comp L)
  map_add' u v := by
    refine ext (Lp.ext ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)))
    filter_upwards [coeFn_ofMemWsp ((u + v).memWsp.linearIsometry_comp L),
      coeFn_ofMemWsp (u.memWsp.linearIsometry_comp L),
      coeFn_ofMemWsp (v.memWsp.linearIsometry_comp L), Lp.coeFn_add u.toLp v.toLp]
      with x h1 h2 h3 h4
    refine h1.trans ((congrArg L h4).trans ?_)
    rw [Pi.add_apply, map_add]
    exact congrArg₂ (· + ·) h2.symm h3.symm
  map_smul' c u := by
    refine ext (Lp.ext ((EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)))
    filter_upwards [coeFn_ofMemWsp ((c • u).memWsp.linearIsometry_comp L),
      coeFn_ofMemWsp (u.memWsp.linearIsometry_comp L), Lp.coeFn_smul c u.toLp] with x h1 h2 h3
    refine h1.trans ((congrArg L h3).trans ?_)
    rw [Pi.smul_apply, map_smul]
    exact congrArg (c • ·) h2.symm
  norm_map' u := norm_eq_of_ae_eq_comp L u (ofMemWsp (u.memWsp.linearIsometry_comp L))
    (coeFn_ofMemWsp (u.memWsp.linearIsometry_comp L))

/-- `compLinearIsometry μ Ω p s L u = L ∘ u`, a.e. on `Ω`. -/
theorem coeFn_compLinearIsometry (L : F →ₗᵢ[ℝ] G) (u : WspSpace μ Ω p s F) :
    (compLinearIsometry μ Ω p s L u : E → G) =ᵐ[μ.restrict Ω] fun x => L (u x) :=
  coeFn_ofMemWsp (u.memWsp.linearIsometry_comp L)

variable (μ Ω p s) in
/-- The **complexification** `u ↦ ofReal ∘ u`, `W^{s,p}(Ω; ℝ) →ₗᵢ[ℝ] W^{s,p}(Ω; ℂ)`. -/
def ofRealₗᵢ : WspSpace μ Ω p s ℝ →ₗᵢ[ℝ] WspSpace μ Ω p s ℂ :=
  compLinearIsometry μ Ω p s Complex.ofRealLI

/-- `ofRealₗᵢ μ Ω p s u = ofReal ∘ u`, a.e. on `Ω`. -/
theorem coeFn_ofRealₗᵢ (u : WspSpace μ Ω p s ℝ) :
    (ofRealₗᵢ μ Ω p s u : E → ℂ) =ᵐ[μ.restrict Ω] fun x => (u x : ℂ) :=
  coeFn_compLinearIsometry _ u

/-- `‖ofReal ∘ u‖_{W^{s,p}(Ω; ℂ)} = ‖u‖_{W^{s,p}(Ω; ℝ)}`. -/
theorem norm_ofRealₗᵢ (u : WspSpace μ Ω p s ℝ) : ‖ofRealₗᵢ μ Ω p s u‖ = ‖u‖ :=
  (ofRealₗᵢ μ Ω p s).norm_map u

/-- **The complexification is isometric**: for `u ∈ W^{s,p}(Ω; ℝ)`, the element
`ofReal ∘ u ∈ W^{s,p}(Ω; ℂ)` has the same norm, `‖ofReal ∘ u‖_{W^{s,p}(Ω; ℂ)} = ‖u‖`. -/
theorem norm_ofMemWsp_ofReal (u : WspSpace μ Ω p s ℝ) :
    ‖ofMemWsp (memWsp_ofReal_iff.2 u.memWsp : MemWsp μ Ω p s fun x => (u x : ℂ))‖ = ‖u‖ :=
  norm_eq_of_ae_eq_comp Complex.ofRealLI u _ (coeFn_ofMemWsp _)

end WspSpace

end Norms

/-! ### `W^{s,2}(E; ℝ)` and `H^s(E; ℂ)` -/

section Bessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

namespace WspSpace

/-- The complexification `u ↦ ofReal ∘ u` as a continuous `ℝ`-linear map
`W^{s,2}(E; ℝ) → H^s(E; ℂ)`, `s ≥ 0`: `ofRealₗᵢ` followed by `equivBesselPotentialSpace`. -/
def toBesselPotentialSpaceOfReal (hs : 0 ≤ s) :
    WspSpace (volume : Measure E) ⊤ 2 s ℝ →L[ℝ] BesselPotentialSpace E ℂ s 2 :=
  (equivBesselPotentialSpace (E := E) ℂ hs).toContinuousLinearMap.comp
    (ofRealₗᵢ volume ⊤ 2 s).toContinuousLinearMap

/-- `toBesselPotentialSpaceOfReal hs u` is the tempered distribution of `ofReal ∘ u`. -/
theorem toDistribution_toBesselPotentialSpaceOfReal (hs : 0 ≤ s)
    (u : WspSpace (volume : Measure E) ⊤ 2 s ℝ) :
    (toBesselPotentialSpaceOfReal hs u).toDistribution =
      (u.memWsp.memWkp.memLp_top.ofReal.toLp (fun x => (u x : ℂ)) : 𝓢'(E, ℂ)) := by
  refine (toDistribution_equivBesselPotentialSpace hs (ofRealₗᵢ volume ⊤ 2 s u)).trans ?_
  congr 1
  exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top (coeFn_ofRealₗᵢ u))

/-- **`‖ofReal ∘ u‖_{H^s(E; ℂ)} ≤ C ‖u‖_{W^{s,2}(E; ℝ)}`**, with the constant
`C = (2^s max(1, (c (2π)^{2k})⁻¹))^{1/2}` of `WspSpace.norm_equivBesselPotentialSpace_le`. -/
theorem norm_toBesselPotentialSpaceOfReal_le (hs : 0 ≤ s)
    (u : WspSpace (volume : Measure E) ⊤ 2 s ℝ) :
    ‖toBesselPotentialSpaceOfReal hs u‖ ≤ √(2 ^ s * max 1
      ((fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal * (2 * π) ^ (2 * ⌊s⌋₊))⁻¹) *
        ‖u‖ := by
  have h := norm_equivBesselPotentialSpace_le hs (ofRealₗᵢ volume ⊤ 2 s u)
  rw [norm_ofRealₗᵢ] at h
  exact h

/-- **`‖u‖_{W^{s,2}(E; ℝ)} ≤ (2π)^k (1 + c)^{1/2} ‖ofReal ∘ u‖_{H^s(E; ℂ)}`**, the constant of
`WspSpace.norm_le_norm_equivBesselPotentialSpace`. -/
theorem norm_le_norm_toBesselPotentialSpaceOfReal (hs : 0 ≤ s)
    (u : WspSpace (volume : Measure E) ⊤ 2 s ℝ) :
    ‖u‖ ≤ (2 * π) ^ ⌊s⌋₊ *
      √(1 + (fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal) *
        ‖toBesselPotentialSpaceOfReal hs u‖ := by
  have h := norm_le_norm_equivBesselPotentialSpace hs (ofRealₗᵢ volume ⊤ 2 s u)
  rw [norm_ofRealₗᵢ] at h
  exact h

end WspSpace

end Bessel

end PDEResLib
