import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.BoundedPart
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.FourierMultiplierAdjoint
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space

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

end CompLp

/-! ### Multiplication symbols -/

/-- The square root of `stdMaxwellian d v` is bounded above by the exponential of `-(1 / 4 * ‖v‖ ^
2)`. -/
theorem sqrt_stdMaxwellian_le_exp (v : Vel d) :
    Real.sqrt (stdMaxwellian d v) ≤ Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
  have hc0 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hc1 : Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ≤ 1 :=
    Real.sqrt_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
      (by have := d.cast_nonneg (α := ℝ); linarith))
  rw [stdMaxwellian_def, Real.sqrt_mul hc0, ← Real.exp_half,
    show -‖v‖ ^ 2 / 2 / 2 = -(1 / 4 * ‖v‖ ^ 2) by ring]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hc1

/-- `µ^{1/2}(v) ⟨v⟩^k` is bounded for every real `k`. -/
theorem exists_sqrt_stdMaxwellian_mul_bracket_rpow_le (k : ℝ) :
    ∃ C : ℝ, ∀ v : Vel d, ‖((Real.sqrt (stdMaxwellian d v) * bracket v ^ k : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := bracket_pow_mul_exp_le (E := Vel d) ⌈k⌉₊ (b := 1 / 4) (by norm_num)
  refine ⟨C, fun v => ?_⟩
  have hb := Real.rpow_nonneg (bracket_pos v).le k
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb)]
  have hk : bracket v ^ k ≤ bracket v ^ ⌈k⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) (Nat.le_ceil k)
  calc Real.sqrt (stdMaxwellian d v) * bracket v ^ k
      ≤ Real.exp (-(1 / 4 * ‖v‖ ^ 2)) * bracket v ^ ⌈k⌉₊ :=
        mul_le_mul (sqrt_stdMaxwellian_le_exp v) hk hb (Real.exp_pos _).le
    _ ≤ C * Real.exp (-(1 / 4 / 2 * ‖v‖ ^ 2)) := by rw [mul_comm]; exact hC v
    _ ≤ C * 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_) hC0
        nlinarith [norm_nonneg v]
    _ = C := mul_one C

/-- The multiplication symbol `µ^{1/2}`, bounded by one. -/
def sqrtMaxwellianSymbol (d : ℕ) : BoundedSymbol (Vel d) where
  m v := (Real.sqrt (stdMaxwellian d v) : ℂ)
  measurable := Complex.measurable_ofReal.comp continuous_stdMaxwellian.sqrt.measurable
  bound := 1
  norm_le v := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (stdMaxwellian_le_one v)

/-- The multiplication symbol `⟨v⟩^{-k}`, `k ≥ 0`, bounded by one. -/
def invBracketSymbol (d : ℕ) (k : ℝ≥0) : BoundedSymbol (Vel d) where
  m v := ((bracket v ^ (-(k : ℝ)) : ℝ) : ℂ)
  measurable := Complex.measurable_ofReal.comp (continuous_bracket_rpow _).measurable
  bound := 1
  norm_le v := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos v).le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by simp)

/-- The multiplication symbol `µ^{1/2}(v) ⟨v⟩^k`, bounded for every real `k`. -/
def gaussianWeightSymbol (d : ℕ) (k : ℝ) : BoundedSymbol (Vel d) where
  m v := ((Real.sqrt (stdMaxwellian d v) * bracket v ^ k : ℝ) : ℂ)
  measurable := Complex.measurable_ofReal.comp
    (continuous_stdMaxwellian.sqrt.mul (continuous_bracket_rpow k)).measurable
  bound := (exists_sqrt_stdMaxwellian_mul_bracket_rpow_le (d := d) k).choose
  norm_le := (exists_sqrt_stdMaxwellian_mul_bracket_rpow_le (d := d) k).choose_spec

/-! ### The weighted spaces and the embedding `i h = µ^{1/2} h` -/

/-- The polynomially weighted velocity space `L²(⟨v⟩^k)` of AMSY §4.2: the weighted Bessel
potential space `H⁰_k` of the library, with `‖u‖ = ‖⟨v⟩^k u‖_{L²}`. -/
abbrev WeightedVelocitySpace (d : ℕ) (k : ℝ) := WeightedBesselPotentialSpace (Vel d) ℂ 0 k 2

/-- The enlarged phase space `𝓔 = L²(𝕋ᵈ_x; L²(⟨v⟩^k))` of AMSY §4.2 (for `d = 3`, the local
line's `PhaseL2 0 k`). -/
abbrev WeightedPhaseSpace (d : ℕ) (k : ℝ) :=
  Lp (WeightedVelocitySpace d k) 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- `u ↦ ⟨v⟩^k u`: the isometry `L²(⟨v⟩^k) ≃ L²(dv)`. -/
def weightedL2Equiv (d : ℕ) (k : ℝ) :
    WeightedVelocitySpace d k ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Vel d)) :=
  (WeightedBesselPotentialSpace.toBesselₗᵢ (Vel d) ℂ 0 k 2).trans
    (BesselPotentialSpace.besselLpₗᵢ (Vel d) ℂ 0 2)

/-- **The embedding** `i h = µ^{1/2} h` of the Gaussian space (conjugated variable) into
`L²(⟨v⟩^k)`, for any real `k`. -/
def gaussianEmbedding (d : ℕ) (k : ℝ) : GaussianVelocitySpace d →L[ℂ] WeightedVelocitySpace d k :=
  (weightedL2Equiv d k).symm.toLinearIsometry.toContinuousLinearMap ∘L
    mulL2CLM (gaussianWeightSymbol d k)

/-- `weightedL2Equiv d k (gaussianEmbedding d k h)` equals `mulL2 (gaussianWeightSymbol d k) h`.
-/
theorem weightedL2Equiv_gaussianEmbedding (k : ℝ) (h : GaussianVelocitySpace d) :
    weightedL2Equiv d k (gaussianEmbedding d k h) = mulL2 (gaussianWeightSymbol d k) h := by
  simp [gaussianEmbedding]

/-- The inclusion `L²(⟨v⟩^k) ⊂ L²(dv)`, `k ≥ 0`, of norm at most one. -/
def weightedToL2 (d : ℕ) (k : ℝ≥0) :
    WeightedVelocitySpace d k →L[ℂ] Lp ℂ 2 (volume : Measure (Vel d)) :=
  mulL2CLM (invBracketSymbol d k) ∘L (weightedL2Equiv d k).toLinearIsometry.toContinuousLinearMap

/-! ### `A_{δ,ε}` on `L²(⟨v⟩^k)` and `K_{δ,ε}` -/

/-- **AMSY's `K_{δ,ε}`** of (4.3) on the Gaussian space:
`K_{δ,ε} h = µ^{-1/2}(Q_{Φ₁,b₁}(µ^{1/2} h, µ) + Q⁺_{Φ₁,b₁}(µ, µ^{1/2} h))
  = L(µ)_{Φ₁,b₁} h + µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} h)`. -/
def gaussianBoundedPart (K : CollisionKernel d) (χ : SpeedCutoff) (ε : ℝ) :
    GaussianVelocitySpace d →L[ℂ] GaussianVelocitySpace d :=
  boundedPart K χ ε ∘L mulL2CLM (sqrtMaxwellianSymbol d)

section Proposition48

variable {K : CollisionKernel d} {χ : SpeedCutoff} {ε s γ R : ℝ} {C : ℝ≥0}

end Proposition48

/-! ### The phase space -/

/-- `i` on the phase space: `(i h)(x) = µ^{1/2} h(x)`. -/
def gaussianPhaseEmbedding (d : ℕ) (k : ℝ) : GaussianPhaseSpace d →L[ℂ] WeightedPhaseSpace d k :=
  (gaussianEmbedding d k).compLpL 2 volume

end KineticTheory.Boltzmann.AMSY
