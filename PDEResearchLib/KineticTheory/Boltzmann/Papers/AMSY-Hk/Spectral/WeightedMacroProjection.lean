import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Stability.Enlargement

/-!
# The macroscopic projection on `L²(⟨v⟩^k, 𝕋ᵈ × ℝᵈ)`

AMSY Cor 4.2 and Thm 4.4 state the decay of `e^{𝓛t}` on `𝓔 = L²(⟨v⟩^k, 𝕋³ × ℝ³)` away from the
projection `π` onto the null space. In the perturbation variable `f = µ^{1/2} h` of `𝓔`, with
the normalized collision invariants `pᵢ = 1, vⱼ, (|v|² - d)/√(2d)` (`hydroPoly 0 1`, issue I3),

  `P f = Σᵢ (∫∫ pᵢ f dv dx) pᵢ µ`.

This is `P = i ∘ R`, where `i h = µ^{1/2} h` is the embedding of the Gaussian space
(`gaussianPhaseEmbedding`) and `R f = Σᵢ (∫∫ pᵢ f) Eᵢ` (`weightedMacroPart`) takes the
macroscopic coefficients of `f` into the Gaussian space. Since `∫ pᵢ µ^{1/2} h = ⟪Φᵢ, h⟫`,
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

/-- Fourier coefficients commute with operators acting pointwise in `x`. -/
theorem torusModeCoeff_compLpL (T : H →L[ℂ] H') (n : ι → ℤ)
    (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) :
    torusModeCoeff H' n (T.compLpL 2 volume f) = T (torusModeCoeff H n f) := by
  have hint : Integrable (fun x => UnitAddTorus.mFourier (-n) x • f x) := by
    refine ((Lp.memLp f).integrable one_le_two).norm.mono'
      ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f)) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (((UnitAddTorus.mFourier (-n)).norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  rw [torusModeCoeff_apply, torusModeCoeff_apply, UnitAddTorus.mFourierCoeff,
    UnitAddTorus.mFourierCoeff, ← T.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_compLpL (p := 2) (μ := volume) f] with x hx
  rw [hx, map_smul]

/-- The norm of `torusModeCoeff H n f` is bounded above by the norm of `f`. -/
theorem norm_torusModeCoeff_apply_le (n : ι → ℤ)
    (f : Lp H 2 (volume : Measure (UnitAddTorus ι))) : ‖torusModeCoeff H n f‖ ≤ ‖f‖ := by
  have h := le_hasSum (hasSum_sq_norm_torusModeCoeff f) n fun _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end Modes

variable {d : ℕ} {k : ℝ}

/-! ### The weight threshold -/

/-- `pᵢ ⟨v⟩^{-k} ∈ L²(ℝᵈ)` for `k > d/2 + 2`: `|pᵢ| ≲ ⟨v⟩²` and `⟨v⟩^{2-k} ∈ L²` iff
`2(k - 2) > d`. -/
theorem memLp_hydroPoly_mul_bracket_rpow (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d) :
    MemLp (fun v : Vel d => hydroPoly 0 1 i v * bracket v ^ (-k)) 2 volume := by
  obtain ⟨C, hC⟩ := exists_abs_hydroPoly_le (u := (0 : Vel d)) (θ := 1) i
  have hg : MemLp (fun v : Vel d => bracket v ^ (2 - k)) 2 volume := by
    have hm : AEStronglyMeasurable (fun v : Vel d => bracket v ^ (2 - k)) volume :=
      (continuous_bracket_rpow _).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    have hr : (Module.finrank ℝ (Vel d) : ℝ) < 2 * (k - 2) := by
      rw [finrank_euclideanSpace_fin]; linarith
    refine (integrable_rpow_neg_one_add_norm_sq hr).congr (ae_of_all _ fun v => ?_)
    simp only
    rw [← rpow_bracket_two_mul, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    congr 1
    push_cast
    ring
  refine hg.of_le_mul (c := C) ((continuous_hydroPoly i).mul
    (continuous_bracket_rpow _)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hb := bracket_pos v
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hb.le _), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hb _), show 2 - k = 2 + -k by ring,
    Real.rpow_add hb, Real.rpow_two, ← mul_assoc, bracket_sq]
  exact mul_le_mul_of_nonneg_right (hC v) (Real.rpow_nonneg hb.le _)

/-! ### The macroscopic coefficients on `L²(⟨v⟩^k)` -/

/-- `ψᵢ = pᵢ ⟨v⟩^{-k}` in `L²(ℝᵈ; ℂ)`, `k > d/2 + 2`. -/
def macroDualL2 (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d) : Lp ℂ 2 (volume : Measure (Vel d)) :=
  ((memLp_hydroPoly_mul_bracket_rpow hk i).ofReal (K := ℂ)).toLp _

/-- If `(d : ℝ) / 2 + 2 < k`, then the underlying function of `macroDualL2 hk i` agrees with the
map `fun v => ((hydroPoly 0 1 i v * bracket v ^ (-k) : ℝ) : ℂ)` almost everywhere with respect to
`volume`. -/
theorem coeFn_macroDualL2 (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d) :
    ⇑(macroDualL2 hk i) =ᵐ[volume] fun v => ((hydroPoly 0 1 i v * bracket v ^ (-k) : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

/-- The coefficient `f ↦ ∫ pᵢ f = ⟪ψᵢ, ⟨v⟩^k f⟫` on `L²(⟨v⟩^k)`. -/
def weightedMacroCoeff (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d) :
    WeightedVelocitySpace d k →L[ℂ] ℂ :=
  innerSL ℂ (macroDualL2 hk i) ∘L (weightedL2Equiv d k).toLinearIsometry.toContinuousLinearMap

/-- On the image of `i`, the coefficients are the Gaussian ones: `∫ pᵢ µ^{1/2} h = ⟪Φᵢ, h⟫`. -/
theorem weightedMacroCoeff_gaussianEmbedding (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d)
    (h : GaussianVelocitySpace d) :
    weightedMacroCoeff hk i (gaussianEmbedding d k h) = ⟪macroBasisL2 i, h⟫_ℂ := by
  change ⟪macroDualL2 hk i, weightedL2Equiv d k (gaussianEmbedding d k h)⟫_ℂ = _
  rw [weightedL2Equiv_gaussianEmbedding, L2.inner_def, inner_macroBasisL2_left]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_macroDualL2 hk i, coeFn_mulL2 (gaussianWeightSymbol d k) h] with v h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
  simp only [gaussianWeightSymbol, macroBasis]
  have hb := bracket_pos v
  have he : bracket v ^ (-k) * bracket v ^ k = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have hr : (Real.sqrt (stdMaxwellian d v) * bracket v ^ k) *
      (hydroPoly 0 1 i v * bracket v ^ (-k)) =
        hydroPoly 0 1 i v * Real.sqrt (maxwellian 1 0 1 v) := by
    calc _ = hydroPoly 0 1 i v * Real.sqrt (stdMaxwellian d v) *
          (bracket v ^ (-k) * bracket v ^ k) := by ring
      _ = _ := by rw [he, mul_one]; rfl
  rw [mul_right_comm, ← Complex.ofReal_mul, hr]

/-- The coefficient `f ↦ ∫∫ pᵢ f` on `𝓔 = L²(𝕋ᵈ; L²(⟨v⟩^k))`. -/
def weightedPhaseMacroCoeff (hk : (d : ℝ) / 2 + 2 < k) (i : HydroIdx d) :
    WeightedPhaseSpace d k →L[ℂ] ℂ :=
  weightedMacroCoeff hk i ∘L torusModeCoeff (WeightedVelocitySpace d k) 0

/-- If `(d : ℝ) / 2 + 2 < k`, then `weightedPhaseMacroCoeff hk i (gaussianPhaseEmbedding d k g)`
equals `⟪phaseMacroBasis i, g⟫_ℂ`. -/
theorem weightedPhaseMacroCoeff_gaussianPhaseEmbedding (hk : (d : ℝ) / 2 + 2 < k)
    (i : HydroIdx d) (g : GaussianPhaseSpace d) :
    weightedPhaseMacroCoeff hk i (gaussianPhaseEmbedding d k g) = ⟪phaseMacroBasis i, g⟫_ℂ := by
  rw [inner_phaseMacroBasis_left, ← weightedMacroCoeff_gaussianEmbedding hk]
  exact congrArg (weightedMacroCoeff hk i) (torusModeCoeff_compLpL (gaussianEmbedding d k) 0 g)

/-! ### The projection `P = i ∘ R` -/

/-- The macroscopic part `R f = Σᵢ (∫∫ pᵢ f) Eᵢ` of `f ∈ 𝓔`, in the Gaussian space. -/
def weightedMacroPart (hk : (d : ℝ) / 2 + 2 < k) :
    WeightedPhaseSpace d k →L[ℂ] GaussianPhaseSpace d :=
  ∑ i : HydroIdx d, (weightedPhaseMacroCoeff hk i).smulRight (phaseMacroBasis i)

/-- If `(d : ℝ) / 2 + 2 < k`, then `weightedMacroPart hk f` expands as the sum `∑ i,
weightedPhaseMacroCoeff hk i f • phaseMacroBasis i`. -/
theorem weightedMacroPart_apply (hk : (d : ℝ) / 2 + 2 < k) (f : WeightedPhaseSpace d k) :
    weightedMacroPart hk f = ∑ i, weightedPhaseMacroCoeff hk i f • phaseMacroBasis i := by
  simp [weightedMacroPart]

/-- `R ∘ i = p`. -/
theorem weightedMacroPart_comp_gaussianPhaseEmbedding (hk : (d : ℝ) / 2 + 2 < k) :
    weightedMacroPart hk ∘L gaussianPhaseEmbedding d k = phaseMacroProj d := by
  ext1 g
  simp only [ContinuousLinearMap.comp_apply, weightedMacroPart_apply,
    weightedPhaseMacroCoeff_gaussianPhaseEmbedding, phaseMacroProj_apply]

/-! ### Commutation with the large-space semigroup -/

section Semigroup

variable (hd : 0 < d) (hk : (d : ℝ) / 2 + 2 < k)
  (L : C0Semigroup ℂ (WeightedPhaseSpace d k)) (l : C0Semigroup ℂ (GaussianPhaseSpace d))
  (hi : Spectral.IsExtensionAlong L.generator l.generator (gaussianPhaseEmbedding d k))
  (hN : ∀ g ∈ phaseMacroSubspace d, ∃ hg : g ∈ l.generator.domain, l.generator ⟨g, hg⟩ = 0)
  (hC : ∀ g : l.generator.domain, phaseMacroProj d (l.generator g) = 0)

include hd hi hN

end Semigroup

end KineticTheory.Boltzmann.AMSY
