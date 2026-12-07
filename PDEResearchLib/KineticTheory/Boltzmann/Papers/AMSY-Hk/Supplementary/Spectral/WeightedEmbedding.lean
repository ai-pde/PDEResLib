import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding

/-!
# The weighted space `L²(⟨v⟩^k)`, the embedding `i`, and `A_{δ,ε}` on it

AMSY §4.2 enlarges the Gaussian space `E = L²(µ^{-1/2})` to `𝓔 = L²(⟨v⟩^k, 𝕋³ × ℝ³)`. In the
library, `L²(⟨v⟩^k)` is the weighted Bessel potential space of order zero
`H⁰_k = WeightedBesselPotentialSpace (Vel d) ℂ 0 k 2` (the space of the local line, whose phase
space `PhaseL2 0 k` is `WeightedPhaseSpace 3 k`). The Gaussian space is written in the
conjugated variable `h` (`GaussianVelocitySpace`), so the inclusion `E ⊂ 𝓔` is

  `i h = µ^{1/2} h`, `i : L²(dv) → H⁰_k` (`gaussianEmbedding`),

bounded for every `k`, injective and with dense range. Together with `A_{δ,ε}` this gives the
two maps of the one-step enlargement (G4, `Spectral.IsExtensionAlong … i`):

* `weightedBoundedPart K χ ε k : H⁰_k → E`, `A_{δ,ε}` on `L²(⟨v⟩^k)` (**Proposition 4.8**);
* `gaussianBoundedPart K χ ε = A_{δ,ε} ∘ i`: AMSY's `K_{δ,ε}` of (4.3) on the Gaussian space.

Both maps act pointwise in `x`, so they lift to `L²(𝕋ᵈ; ·)` (`ContinuousLinearMap.compLpL`),
keeping injectivity, density of the range (`denseRange_compLpL`) and the norm bound.

## Main definitions

* `WeightedVelocitySpace d k`, `WeightedPhaseSpace d k`: `L²(⟨v⟩^k)` and `L²(𝕋ᵈ; L²(⟨v⟩^k))`;
* `weightedL2Equiv d k`: `u ↦ ⟨v⟩^k u`, the isometry `H⁰_k ≃ L²(dv)`;
* `gaussianEmbedding d k`, `gaussianPhaseEmbedding d k`: `i h = µ^{1/2} h`;
* `weightedToL2 d k`: the inclusion `L²(⟨v⟩^k) ⊂ L²(dv)` for `k ≥ 0`;
* `weightedBoundedPart`, `weightedPhaseBoundedPart`: `A_{δ,ε}`; `gaussianBoundedPart`: `K_{δ,ε}`.

## Main results

* `norm_weightedBoundedPart_le`, `norm_weightedPhaseBoundedPart_le`: **AMSY Proposition 4.8**,
  for every `k ≥ 0` (AMSY: `k > 3/2`);
* `gaussianEmbedding_injective`, `denseRange_gaussianEmbedding` and their phase-space versions;
* `weightedBoundedPart_comp_gaussianEmbedding`: `A_{δ,ε} ∘ i = K_{δ,ε}`.
-/

open MeasureTheory Set PDEResLib FourierMultiplierL2
open scoped ENNReal NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-! ### Lifting bounded maps to `L²(α; ·)` -/

section CompLp

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A pointwise injective operator is injective on `L²(α; ·)`. -/
theorem compLpL_injective {L : E →L[ℂ] F} (hL : Function.Injective L) :
    Function.Injective (L.compLpL 2 μ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  rw [Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  filter_upwards [hf, L.coeFn_compLpL (p := 2) (μ := μ) f] with a h₁ h₂
  rw [h₂] at h₁
  exact hL (h₁.trans L.map_zero.symm)

/-- A pointwise operator with dense range has dense range on `L²(α; ·)`: by density of simple
functions it suffices to approximate `1_s c`, and `1_s (L e) = L ∘ (1_s e)`. -/
theorem denseRange_compLpL {L : E →L[ℂ] F} (hL : DenseRange L) :
    DenseRange (L.compLpL 2 μ) := by
  set T := LinearMap.range (L.compLpL 2 μ : Lp E 2 μ →ₗ[ℂ] Lp F 2 μ)
  set S := T.topologicalClosure
  have hind (c : F) {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) :
      indicatorConstLp 2 hs hμs.ne c ∈ S := by
    have hcont : Continuous fun c : F => indicatorConstLp 2 hs hμs.ne c := by
      refine (LipschitzWith.of_dist_le' (K := μ.real s ^ (1 / (2 : ℝ≥0∞).toReal))
        fun a b => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, indicatorConstLp_sub,
        norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
    have hmaps : MapsTo (fun c : F => indicatorConstLp 2 hs hμs.ne c) (range L) (S : Set _) := by
      rintro _ ⟨e, rfl⟩
      refine T.le_topologicalClosure (LinearMap.mem_range.2 ⟨indicatorConstLp 2 hs hμs.ne e, ?_⟩)
      refine Lp.ext ?_
      filter_upwards [L.coeFn_compLpL (p := 2) (μ := μ) (indicatorConstLp 2 hs hμs.ne e),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := e),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := L e)] with a h₁ h₂ h₃
      change (L.compLpL 2 μ) (indicatorConstLp 2 hs hμs.ne e) a = _
      rw [h₁, h₂, h₃]
      by_cases ha : a ∈ s <;> simp [ha]
    exact T.isClosed_topologicalClosure.closure_subset (map_mem_closure hcont (hL c) hmaps)
  have hall : ∀ f : Lp F 2 μ, f ∈ S := by
    refine Lp.induction ENNReal.ofNat_ne_top (fun f => f ∈ S) (fun c s hs hμs => ?_)
      (fun f g _ _ _ h₁ h₂ => S.add_mem h₁ h₂) T.isClosed_topologicalClosure
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact hind c hs hμs
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.2 (eq_top_iff.2 fun f _ => hall f)
  rwa [LinearMap.coe_range] at hd

/-- `(L.compLpL 2 μ).comp (M.compLpL 2 μ)` equals `(L.comp M).compLpL 2 μ`. -/
theorem compLpL_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (L : F →L[ℂ] G)
    (M : E →L[ℂ] F) : (L.compLpL 2 μ).comp (M.compLpL 2 μ) = (L.comp M).compLpL 2 μ := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := 2) (μ := μ) (M.compLpL 2 μ f),
    M.coeFn_compLpL (p := 2) (μ := μ) f, (L.comp M).coeFn_compLpL (p := 2) (μ := μ) f]
    with a h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, ContinuousLinearMap.comp_apply]

end CompLp

/-! ### Multiplication symbols -/

/-- If `0 ≤ s.bound`, then the norm of `mulL2CLM s` is bounded above by `s.bound`. -/
theorem norm_mulL2CLM_le (s : BoundedSymbol (Vel d)) (hs : 0 ≤ s.bound) :
    ‖mulL2CLM s‖ ≤ s.bound :=
  ContinuousLinearMap.opNorm_le_bound _ hs fun g => norm_mulL2_le s g

/-- If `∀ v, s.m v ≠ 0`, then `mulL2CLM s` is injective. -/
theorem mulL2_injective {s : BoundedSymbol (Vel d)} (hs : ∀ v, s.m v ≠ 0) :
    Function.Injective (mulL2CLM s) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  rw [mulL2CLM_apply, Lp.eq_zero_iff_ae_eq_zero] at hg
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hg, coeFn_mulL2 s g] with v h₁ h₂
  rw [h₂] at h₁
  exact (mul_eq_zero.1 h₁).resolve_left (hs v)

/-- Multiplication by a positive bounded symbol has dense range: a vector `g` orthogonal to the
range is orthogonal to `m g`, so `∫ m |g|² = 0`. -/
theorem denseRange_mulL2 {s : BoundedSymbol (Vel d)} {r : Vel d → ℝ} (hr : ∀ v, 0 < r v)
    (hs : ∀ v, s.m v = r v) : DenseRange (mulL2CLM s) := by
  set S := LinearMap.range (mulL2CLM s).toLinearMap
  have hrm : Measurable r := by
    have h := Complex.measurable_re.comp s.measurable
    simpa [Function.comp_def, hs] using h
  have hS : Sᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have h0 : ⟪g, mulL2CLM s g⟫_ℂ = 0 := (Submodule.mem_orthogonal' S g).1 hg _ ⟨g, rfl⟩
    have hint : (fun v => ⟪g v, (mulL2CLM s g) v⟫_ℂ) =ᵐ[volume]
        fun v => ((r v * ‖g v‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [coeFn_mulL2 s g] with v hv
      rw [mulL2CLM_apply, hv, hs, RCLike.inner_apply]
      push_cast
      rw [← Complex.conj_mul']
      ring
    rw [MeasureTheory.L2.inner_def, integral_congr_ae hint, integral_complex_ofReal] at h0
    have h1 : ∫ v, r v * ‖g v‖ ^ 2 = 0 := by exact_mod_cast h0
    have hi : Integrable (fun v => r v * ‖g v‖ ^ 2) volume := by
      refine Integrable.mono' (((Lp.memLp g).integrable_norm_pow two_ne_zero).const_mul s.bound)
        (hrm.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable g).norm.pow 2)) (ae_of_all _ fun v => ?_)
      have hb : r v ≤ s.bound := by
        have := s.norm_le v
        rwa [hs, Complex.norm_real, Real.norm_of_nonneg (hr v).le] at this
      rw [norm_mul, Real.norm_of_nonneg (hr v).le, norm_pow, norm_norm]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    rw [integral_eq_zero_iff_of_nonneg (fun v => mul_nonneg (hr v).le (by positivity)) hi] at h1
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [h1] with v hv
    have h2 := (mul_eq_zero.1 hv).resolve_left (hr v).ne'
    simpa using h2
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 hS)
  rwa [LinearMap.coe_range] at hd

/-! ### The weighted spaces and the embedding `i h = µ^{1/2} h` -/

/-- `Real.sqrt (stdMaxwellian d v) * bracket v ^ k` is positive. -/
theorem gaussianWeightSymbol_pos (k : ℝ) (v : Vel d) :
    0 < Real.sqrt (stdMaxwellian d v) * bracket v ^ k :=
  mul_pos (Real.sqrt_pos.2 (stdMaxwellian_pos v)) (Real.rpow_pos_of_pos (bracket_pos v) k)

/-- `gaussianEmbedding d k` is injective. -/
theorem gaussianEmbedding_injective (k : ℝ) : Function.Injective (gaussianEmbedding d k) :=
  (weightedL2Equiv d k).symm.injective.comp
    (mulL2_injective fun v => Complex.ofReal_ne_zero.2 (gaussianWeightSymbol_pos k v).ne')

/-- `gaussianEmbedding d k` has dense range. -/
theorem denseRange_gaussianEmbedding (k : ℝ) : DenseRange (gaussianEmbedding d k) :=
  (weightedL2Equiv d k).symm.surjective.denseRange.comp
    (denseRange_mulL2 (gaussianWeightSymbol_pos k) fun _ => rfl)
    (weightedL2Equiv d k).symm.continuous

/-- The norm of `weightedToL2 d k` is bounded above by `1`. -/
theorem norm_weightedToL2_le (k : ℝ≥0) : ‖weightedToL2 d k‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖mulL2CLM (invBracketSymbol d k)‖ *
        ‖(weightedL2Equiv d k).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 * 1 :=
      mul_le_mul (norm_mulL2CLM_le _ zero_le_one) (LinearIsometry.norm_toContinuousLinearMap_le _)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On the image of `i`, the inclusion into `L²(dv)` is multiplication by `µ^{1/2}`. -/
theorem weightedToL2_comp_gaussianEmbedding (k : ℝ≥0) :
    weightedToL2 d k ∘L gaussianEmbedding d k = mulL2CLM (sqrtMaxwellianSymbol d) := by
  ext1 h
  simp only [ContinuousLinearMap.comp_apply, weightedToL2, gaussianEmbedding]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, mulL2CLM_apply, mulL2_mulL2]
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2 ((invBracketSymbol d k).mul (gaussianWeightSymbol d k)) h,
    coeFn_mulL2 (sqrtMaxwellianSymbol d) h] with v h₁ h₂
  rw [h₁, h₂, BoundedSymbol.mul_m]
  congr 1
  simp only [invBracketSymbol, gaussianWeightSymbol, sqrtMaxwellianSymbol]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero, mul_one]

/-! ### `A_{δ,ε}` on `L²(⟨v⟩^k)` and `K_{δ,ε}` -/

/-- **AMSY's `A_{δ,ε}` on `L²(⟨v⟩^k)`**, `k ≥ 0`, with values in the Gaussian space (conjugated
variable `h = µ^{-1/2} A_{δ,ε} f`). -/
def weightedBoundedPart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    WeightedVelocitySpace d k →L[ℂ] GaussianVelocitySpace d :=
  boundedPart K χ ε ∘L weightedToL2 d k

/-- `A_{δ,ε} ∘ i = K_{δ,ε}` for every `k ≥ 0`. -/
theorem weightedBoundedPart_comp_gaussianEmbedding (K : CollisionKernel d) (χ : SpeedCutoff)
    (ε : ℝ) (k : ℝ≥0) :
    weightedBoundedPart K χ ε k ∘L gaussianEmbedding d k = gaussianBoundedPart K χ ε := by
  rw [weightedBoundedPart, ContinuousLinearMap.comp_assoc,
    weightedToL2_comp_gaussianEmbedding, gaussianBoundedPart]

section Proposition48

variable {K : CollisionKernel d} {χ : SpeedCutoff} {ε s γ R : ℝ} {C : ℝ≥0}

/-- **AMSY Proposition 4.8**: `A_{δ,ε} : L²(⟨v⟩^k) → L²(µ^{-1/2})` is bounded, for every
`k ≥ 0` (AMSY: `k > 3/2`), with `‖A_{δ,ε}‖ ≤ 3 e^{R²/2} |B_R| R^γ |S^{d-2}| C ε^{-2s}` when the
speed cutoff vanishes beyond `R`. -/
theorem norm_weightedBoundedPart_le (hkm : Measurable K.kin)
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hγ : 0 ≤ γ)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε) (hR0 : 0 ≤ R) (hR : ∀ r, R < r → χ r = 0)
    (k : ℝ≥0) :
    ‖weightedBoundedPart K χ ε k‖ ≤ 3 * Real.exp (R ^ 2 / 2) *
      ((volume (Metric.closedBall (0 : Vel d) R)).toReal *
        (R ^ γ * (C * (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s))))) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖boundedPart K χ ε‖ * ‖weightedToL2 d k‖ ≤ ‖boundedPart K χ ε‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_weightedToL2_le k) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact norm_boundedPart_le hkm h hd hγ hk hε hR0 hR

end Proposition48

/-! ### The phase space -/

/-- `gaussianPhaseEmbedding d k` is injective. -/
theorem gaussianPhaseEmbedding_injective (k : ℝ) :
    Function.Injective (gaussianPhaseEmbedding d k) :=
  compLpL_injective (gaussianEmbedding_injective k)

/-- `gaussianPhaseEmbedding d k` has dense range. -/
theorem denseRange_gaussianPhaseEmbedding (k : ℝ) : DenseRange (gaussianPhaseEmbedding d k) :=
  denseRange_compLpL (denseRange_gaussianEmbedding k)

/-- `A_{δ,ε}` on the phase space, pointwise in `x`. -/
def weightedPhaseBoundedPart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    WeightedPhaseSpace d k →L[ℂ] GaussianPhaseSpace d :=
  (weightedBoundedPart K χ ε k).compLpL 2 volume

/-- `K_{δ,ε}` on the phase space, pointwise in `x`. -/
def gaussianPhaseBoundedPart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    GaussianPhaseSpace d →L[ℂ] GaussianPhaseSpace d :=
  (gaussianBoundedPart K χ ε).compLpL 2 volume

/-- `weightedPhaseBoundedPart K χ ε k ∘L gaussianPhaseEmbedding d k` equals
`gaussianPhaseBoundedPart K χ ε`. -/
theorem weightedPhaseBoundedPart_comp_gaussianPhaseEmbedding (K : CollisionKernel d)
    (χ : SpeedCutoff) (ε : ℝ) (k : ℝ≥0) :
    weightedPhaseBoundedPart K χ ε k ∘L gaussianPhaseEmbedding d k =
      gaussianPhaseBoundedPart K χ ε := by
  have h := compLpL_comp (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (weightedBoundedPart K χ ε k) (gaussianEmbedding d k)
  rw [weightedBoundedPart_comp_gaussianEmbedding] at h
  exact h

/-- **AMSY Proposition 4.8**, second statement: `A_{δ,ε}` is bounded from
`L²(⟨v⟩^k, 𝕋ᵈ × ℝᵈ)` into `L²(µ^{-1/2}, 𝕋ᵈ × ℝᵈ)` with the same norm bound. -/
theorem norm_weightedPhaseBoundedPart_le (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ)
    (k : ℝ≥0) : ‖weightedPhaseBoundedPart K χ ε k‖ ≤ ‖weightedBoundedPart K χ ε k‖ :=
  ContinuousLinearMap.norm_compLpL_le _

end KineticTheory.Boltzmann.AMSY
