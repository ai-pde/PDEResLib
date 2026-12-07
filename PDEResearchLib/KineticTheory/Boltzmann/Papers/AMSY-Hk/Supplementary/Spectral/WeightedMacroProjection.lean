import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding

/-!
# The macroscopic projection on `L²(⟨v⟩^k, 𝕋ᵈ × ℝᵈ)`

AMSY Cor 4.2 and Thm 4.4 state the decay of `e^{𝓛t}` on `𝓔 = L²(⟨v⟩^k, 𝕋³ × ℝ³)` away from the
projection `π` onto the null space. In the perturbation variable `f = µ^{1/2} h` of `𝓔`, with
the normalized collision invariants `pᵢ = 1, vⱼ, (|v|² - d)/√(2d)` (`hydroPoly 0 1`, issue I3),

  `P f = Σᵢ (∫∫ pᵢ f dv dx) pᵢ µ`.

This is `P = i ∘ R`, where `i h = µ^{1/2} h` is the embedding of the Gaussian space
(`gaussianPhaseEmbedding`) and `R f = Σᵢ (∫∫ pᵢ f) Eᵢ` (`weightedMacroPart`) takes the
`R ∘ i = p` (the Gaussian projection `phaseMacroProj`), so `P ∘ i = i ∘ p`: this is G4's
hypothesis `hP` in `C0Semigroup.norm_comp_sub_projection_le_of_enlargement`.

**Weight threshold.** The functional `f ↦ ∫ pᵢ f = ⟪pᵢ ⟨v⟩^{-k}, ⟨v⟩^k f⟫_{L²}` is bounded on
`L²(⟨v⟩^k)` iff `pᵢ ⟨v⟩^{-k} ∈ L²(ℝᵈ)`. The energy polynomial has degree two, so this holds for
all `i` iff `⟨v⟩^{2-k} ∈ L²`, i.e. `k > d/2 + 2` (`k > 7/2` for `d = 3`). This is the hypothesis
`hk : (d : ℝ) / 2 + 2 < k` below. AMSY's `k` in Cor 4.2 and Thm 4.4 is larger, so the
hypothesis is weaker than the paper's. `P` is a projection but not an orthogonal one in
`L²(⟨v⟩^k)`.

Given G4's compatibility `IsExtensionAlong L.generator l.generator i` and a Gaussian generator
`l` with null space `phaseMacroSubspace d` and range in its orthogonal complement, `P` commutes
with the large-space semigroup: `L(t) P = P L(t) = P`, and `P 𝓛 = 𝓛 P = 0` on `D(𝓛)`. Then
G4's bound on `(1 - P) L(t)` gives AMSY's form `‖L(t) f - P f‖ ≤ C e^{at} ‖f - P f‖`
(`norm_semigroup_sub_weightedPhaseMacroProj_le_of_enlargement`).

## Main definitions

* `macroDualL2 hk i`: `pᵢ ⟨v⟩^{-k}` as an element of `L²(ℝᵈ)`;
* `weightedMacroCoeff hk i`, `weightedPhaseMacroCoeff hk i`: `f ↦ ∫ pᵢ f` on `L²(⟨v⟩^k)`
  and `f ↦ ∫∫ pᵢ f` on `𝓔`;
* `weightedMacroPart hk`: `R : 𝓔 → E`; `weightedPhaseMacroProj hk`: `P = i ∘ R`.

## Main results

* `weightedPhaseMacroProj_comp_gaussianPhaseEmbedding`: `P ∘ i = i ∘ p`;
* `weightedPhaseMacroProj_comp_self`: `P² = P`; `norm_weightedMacroPart_le`: the bound;
* `semigroup_comp_weightedPhaseMacroProj`, `weightedPhaseMacroProj_comp_semigroup`,
  `isExtensionAlong_weightedPhaseMacroProj`: commutation with `L(t)` and `𝓛`;
* `norm_semigroup_sub_weightedPhaseMacroProj_le_of_enlargement`: AMSY Cor 4.2 from G4.
-/

open MeasureTheory Filter Topology PDEResLib FourierMultiplierL2
open scoped InnerProductSpace ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Fourier coefficients of pointwise operators -/

section Modes

variable {ι : Type*} [Fintype ι]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

end Modes

variable {d : ℕ} {k : ℝ}

/-! ### The weight threshold -/

/-! ### The macroscopic coefficients on `L²(⟨v⟩^k)` -/

/-- If `(d : ℝ) / 2 + 2 < k`, then `weightedMacroCoeff hk i f` is the integral `∫ v, ((hydroPoly 0
1 i v * bracket v ^ (-k) : ℝ) : ℂ) * weightedL2Equiv d k f v`. -/
theorem weightedMacroCoeff_apply (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d)
    (f : WeightedVelocitySpace d k) :
    weightedMacroCoeff hk i f =
      ∫ v, ((hydroPoly 0 1 i v * bracket v ^ (-k) : ℝ) : ℂ) * weightedL2Equiv d k f v := by
  change ⟪macroDualL2 hk i, weightedL2Equiv d k f⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_macroDualL2 hk i] with v hv
  rw [hv, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-! ### The projection `P = i ∘ R` -/

/-- **The macroscopic projection on `𝓔`**: `P f = Σᵢ (∫∫ pᵢ f) pᵢ µ = i(R f)` (AMSY's `π`
in Cor 4.2 and Thm 4.4, with the normalized collision invariants, issue I3). -/
def weightedPhaseMacroProj (hk : (d : ℝ) / 2 + 2 < k) :
    WeightedPhaseSpace d k →L[ℂ] WeightedPhaseSpace d k :=
  gaussianPhaseEmbedding d k ∘L weightedMacroPart hk

/-- If `(d : ℝ) / 2 + 2 < k`, then `weightedPhaseMacroProj hk f` expands as the sum `∑ i,
weightedPhaseMacroCoeff hk i f • gaussianPhaseEmbedding d k (phaseMacroBasis i)`. -/
theorem weightedPhaseMacroProj_apply (hk : (d : ℝ) / 2 + 2 < k) (f : WeightedPhaseSpace d k) :
    weightedPhaseMacroProj hk f =
      ∑ i, weightedPhaseMacroCoeff hk i f • gaussianPhaseEmbedding d k (phaseMacroBasis i) := by
  simp [weightedPhaseMacroProj, weightedMacroPart_apply]

/-- If `(d : ℝ) / 2 + 2 < k`, then `weightedMacroPart hk f` belongs to `phaseMacroSubspace d`. -/
theorem weightedMacroPart_mem (hk : (d : ℝ) / 2 + 2 < k) (f : WeightedPhaseSpace d k) :
    weightedMacroPart hk f ∈ phaseMacroSubspace d := by
  rw [weightedMacroPart_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `p ∘ R = R`: the macroscopic part lies in the null space. -/
theorem phaseMacroProj_comp_weightedMacroPart (hd : 0 < d) (hk : (d : ℝ) / 2 + 2 < k) :
    phaseMacroProj d ∘L weightedMacroPart hk = weightedMacroPart hk := by
  ext1 f
  exact (phaseMacroProj_eq_self_iff hd).2 (weightedMacroPart_mem hk f)

/-- **`P ∘ i = i ∘ p`** (G4's hypothesis `hP`). -/
theorem weightedPhaseMacroProj_comp_gaussianPhaseEmbedding (hk : (d : ℝ) / 2 + 2 < k) :
    weightedPhaseMacroProj hk ∘L gaussianPhaseEmbedding d k =
      gaussianPhaseEmbedding d k ∘L phaseMacroProj d := by
  rw [weightedPhaseMacroProj, ContinuousLinearMap.comp_assoc,
    weightedMacroPart_comp_gaussianPhaseEmbedding]

/-- **`P` is a projection**: `P² = P`. -/
theorem weightedPhaseMacroProj_comp_self (hd : 0 < d) (hk : (d : ℝ) / 2 + 2 < k) :
    weightedPhaseMacroProj hk ∘L weightedPhaseMacroProj hk = weightedPhaseMacroProj hk := by
  rw [weightedPhaseMacroProj, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
    (weightedMacroPart hk), weightedMacroPart_comp_gaussianPhaseEmbedding,
    phaseMacroProj_comp_weightedMacroPart hd]

/-- **`P` is bounded**: `‖R‖ ≤ Σᵢ ‖pᵢ ⟨v⟩^{-k}‖_{L²}`, hence `‖P‖ ≤ ‖i‖ Σᵢ ‖pᵢ ⟨v⟩^{-k}‖`. -/
theorem norm_weightedMacroPart_le (hd : 0 < d) (hk : (d : ℝ) / 2 + 2 < k) :
    ‖weightedMacroPart hk‖ ≤ ∑ i, ‖macroDualL2 hk i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, (orthonormal_phaseMacroBasis hd).1 i, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖⟪macroDualL2 hk i, weightedL2Equiv d k (torusModeCoeff _ 0 f)⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]
  exact norm_torusModeCoeff_apply_le 0 f

/-- If `0 < d` and `(d : ℝ) / 2 + 2 < k`, then the norm of `weightedPhaseMacroProj hk` is bounded
above by `‖gaussianPhaseEmbedding d k‖ * ∑ i, ‖macroDualL2 hk i‖`. -/
theorem norm_weightedPhaseMacroProj_le (hd : 0 < d) (hk : (d : ℝ) / 2 + 2 < k) :
    ‖weightedPhaseMacroProj hk‖ ≤ ‖gaussianPhaseEmbedding d k‖ * ∑ i, ‖macroDualL2 hk i‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_weightedMacroPart_le hd hk) (norm_nonneg _))

/-! ### Commutation with the large-space semigroup -/

section Semigroup

variable (hd : 0 < d) (hk : (d : ℝ) / 2 + 2 < k)
  (L : C0Semigroup ℂ (WeightedPhaseSpace d k)) (l : C0Semigroup ℂ (GaussianPhaseSpace d))
  (hi : Spectral.IsExtensionAlong L.generator l.generator (gaussianPhaseEmbedding d k))
  (hN : ∀ g ∈ phaseMacroSubspace d, ∃ hg : g ∈ l.generator.domain, l.generator ⟨g, hg⟩ = 0)
  (hC : ∀ g : l.generator.domain, phaseMacroProj d (l.generator g) = 0)

include hd hi hN

/-- `L(t) P = P`: the large-space semigroup fixes the range of `P`. -/
theorem semigroup_comp_weightedPhaseMacroProj {t : ℝ} (ht : 0 ≤ t) :
    (L t).comp (weightedPhaseMacroProj hk) = weightedPhaseMacroProj hk := by
  have hLi := C0Semigroup.comp_eq_of_generator_intertwines L l (gaussianPhaseEmbedding d k) hi ht
  have hlp := semigroup_comp_phaseMacroProj l hN ht
  ext1 f
  have h1 : L t (gaussianPhaseEmbedding d k (weightedMacroPart hk f)) =
      gaussianPhaseEmbedding d k (l t (weightedMacroPart hk f)) :=
    DFunLike.congr_fun hLi _
  have h3 : phaseMacroProj d (weightedMacroPart hk f) = weightedMacroPart hk f :=
    (phaseMacroProj_eq_self_iff hd).2 (weightedMacroPart_mem hk f)
  have h2 : l t (weightedMacroPart hk f) = weightedMacroPart hk f :=
    (congrArg (l t) h3.symm).trans ((DFunLike.congr_fun hlp _).trans h3)
  exact h1.trans (congrArg _ h2)

omit hd in
include hC in
/-- `P L(t) = P`: the macroscopic part is conserved by the large-space semigroup. The two
sides agree on the dense range of `i`, where `P i = i p` and `p l(t) = p`. -/
theorem weightedPhaseMacroProj_comp_semigroup {t : ℝ} (ht : 0 ≤ t) :
    (weightedPhaseMacroProj hk).comp (L t) = weightedPhaseMacroProj hk := by
  have hLi := C0Semigroup.comp_eq_of_generator_intertwines L l (gaussianPhaseEmbedding d k) hi ht
  have hpl := phaseMacroProj_comp_semigroup l hN hC ht
  have hP := weightedPhaseMacroProj_comp_gaussianPhaseEmbedding hk
  refine DFunLike.coe_injective ((denseRange_gaussianPhaseEmbedding k).equalizer
    ((weightedPhaseMacroProj hk).comp (L t)).continuous (weightedPhaseMacroProj hk).continuous
    (funext fun g => ?_))
  have h1 : L t (gaussianPhaseEmbedding d k g) = gaussianPhaseEmbedding d k (l t g) :=
    DFunLike.congr_fun hLi g
  have h2 (y : GaussianPhaseSpace d) : weightedPhaseMacroProj hk (gaussianPhaseEmbedding d k y) =
      gaussianPhaseEmbedding d k (phaseMacroProj d y) := DFunLike.congr_fun hP y
  have h3 : phaseMacroProj d (l t g) = phaseMacroProj d g := DFunLike.congr_fun hpl g
  exact (congrArg (weightedPhaseMacroProj hk) h1).trans
    ((h2 _).trans ((congrArg _ h3).trans (h2 g).symm))

omit hd in
/-- `𝓛 P = 0`: the range of `P` lies in the null space of the large-space generator. -/
theorem exists_generator_weightedPhaseMacroProj_eq_zero (f : WeightedPhaseSpace d k) :
    ∃ hf : weightedPhaseMacroProj hk f ∈ L.generator.domain,
      L.generator ⟨weightedPhaseMacroProj hk f, hf⟩ = 0 := by
  have hu := hN _ (weightedMacroPart_mem hk f)
  obtain ⟨hg, h0⟩ := hu
  have hv := hi ⟨_, hg⟩
  obtain ⟨hx, he⟩ := hv
  refine ⟨hx, he.trans ?_⟩
  rw [h0, map_zero]

omit hd in
include hC in
/-- `P 𝓛 = 0`: the generator's range is annihilated by `P` (conservation laws on `𝓔`). -/
theorem weightedPhaseMacroProj_generator (x : L.generator.domain) :
    weightedPhaseMacroProj hk (L.generator x) = 0 := by
  have hT := ((weightedPhaseMacroProj hk).continuous.tendsto _).comp (L.hasGenAt_generator x)
  refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hP := DFunLike.congr_fun (weightedPhaseMacroProj_comp_semigroup hk L l hi hN hC hh.le)
    (x : WeightedPhaseSpace d k)
  change weightedPhaseMacroProj hk (L h x) = weightedPhaseMacroProj hk x at hP
  change 0 = weightedPhaseMacroProj hk (h⁻¹ • (L h x - x))
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, hP, sub_self, smul_zero]

omit hd in
include hC in
/-- `P` commutes with the large-space generator `𝓛`: `P D(𝓛) ⊆ D(𝓛)` and `𝓛 P = P 𝓛 = 0`. -/
theorem isExtensionAlong_weightedPhaseMacroProj :
    Spectral.IsExtensionAlong L.generator L.generator (weightedPhaseMacroProj hk) := by
  intro x
  have h := exists_generator_weightedPhaseMacroProj_eq_zero hk L l hi hN
    (x : WeightedPhaseSpace d k)
  obtain ⟨hx, h0⟩ := h
  exact ⟨hx, h0.trans (weightedPhaseMacroProj_generator hk L l hi hN hC x).symm⟩

include hC in
/-- `L(t) f - P f = (1 - P) L(t) (f - P f)`, hence
`‖L(t) f - P f‖ ≤ ‖(1 - P) L(t)‖ ‖f - P f‖`. -/
theorem norm_semigroup_sub_weightedPhaseMacroProj_le {t : ℝ} (ht : 0 ≤ t)
    (f : WeightedPhaseSpace d k) :
    ‖L t f - weightedPhaseMacroProj hk f‖ ≤
      ‖((1 : WeightedPhaseSpace d k →L[ℂ] _) - weightedPhaseMacroProj hk).comp (L t)‖ *
        ‖f - weightedPhaseMacroProj hk f‖ := by
  have h1 (y) : L t (weightedPhaseMacroProj hk y) = weightedPhaseMacroProj hk y :=
    DFunLike.congr_fun (semigroup_comp_weightedPhaseMacroProj hd hk L l hi hN ht) y
  have h2 (y) : weightedPhaseMacroProj hk (L t y) = weightedPhaseMacroProj hk y :=
    DFunLike.congr_fun (weightedPhaseMacroProj_comp_semigroup hk L l hi hN hC ht) y
  have h3 : weightedPhaseMacroProj hk (weightedPhaseMacroProj hk f) =
      weightedPhaseMacroProj hk f :=
    DFunLike.congr_fun (weightedPhaseMacroProj_comp_self hd hk) f
  have he : ((1 : WeightedPhaseSpace d k →L[ℂ] _) - weightedPhaseMacroProj hk).comp (L t)
      (f - weightedPhaseMacroProj hk f) = L t f - weightedPhaseMacroProj hk f := by
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      one_apply_eq_self, map_sub, h1, h2, h3, sub_self, sub_zero]
  rw [← he]
  exact ContinuousLinearMap.le_opNorm _ _

include hC in
/-- **AMSY Corollary 4.2** from G4: if `𝓛 = B + i A` with `B` generating a semigroup bounded by
`MB e^{ωt}`, and `‖(1 - p) l(t)‖ ≤ Ml e^{at}` on the Gaussian space with `ω < a`, then
`‖L(t) f - P f‖ ≤ C e^{at} ‖f - P f‖`. -/
theorem norm_semigroup_sub_weightedPhaseMacroProj_le_of_enlargement
    (B : C0Semigroup ℂ (WeightedPhaseSpace d k))
    (A : WeightedPhaseSpace d k →L[ℂ] GaussianPhaseSpace d)
    (hL : L.generator = C0Semigroup.addBounded B.generator ((gaussianPhaseEmbedding d k).comp A))
    {MB Ml ω a : ℝ} (hB : B.IsBound MB ω) (hMl : 0 ≤ Ml) (hω : ω < a)
    (hl : ∀ t ≥ 0, ‖((1 : GaussianPhaseSpace d →L[ℂ] _) - phaseMacroProj d).comp (l t)‖ ≤
      Ml * Real.exp (a * t)) {t : ℝ} (ht : 0 ≤ t) (f : WeightedPhaseSpace d k) :
    ‖L t f - weightedPhaseMacroProj hk f‖ ≤
      (‖(1 : WeightedPhaseSpace d k →L[ℂ] _) - weightedPhaseMacroProj hk‖ * MB +
        ‖gaussianPhaseEmbedding d k‖ * Ml * ‖A‖ * MB / (a - ω)) * Real.exp (a * t) *
          ‖f - weightedPhaseMacroProj hk f‖ :=
  (norm_semigroup_sub_weightedPhaseMacroProj_le hd hk L l hi hN hC ht f).trans
    (mul_le_mul_of_nonneg_right (C0Semigroup.norm_comp_sub_projection_le_of_enlargement B L l
      (gaussianPhaseEmbedding d k) A hL hi _ _
      (weightedPhaseMacroProj_comp_gaussianPhaseEmbedding hk) hB hMl hω hl ht) (norm_nonneg _))

end Semigroup

end KineticTheory.Boltzmann.AMSY
