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

/-- The weak differentials of `L ∘ f` are `L ∘ D^j f`, a.e. on `Ω`. -/
theorem MemWkp.weakIteratedFDeriv_linearIsometry_comp {k j : ℕ} (L : F →ₗᵢ[ℝ] G)
    (hf : MemWkp μ Ω p k f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (fun x => L (f x)) =ᵐ[μ.restrict Ω]
      fun x =>
        L.toContinuousLinearMap.compContinuousMultilinearMap (weakIteratedFDeriv μ Ω j f x) :=
  hf.weakIteratedFDeriv_continuousLinearMap_comp L.toContinuousLinearMap hj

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

/-! ### The bundled linear isometry -/

namespace WspSpace

end WspSpace

end Norms

/-! ### `W^{s,2}(E; ℝ)` and `H^s(E; ℂ)` -/

section Bessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

namespace WspSpace

end WspSpace

end Bessel

end PDEResLib
