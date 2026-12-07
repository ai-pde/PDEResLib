import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap
import Mathlib.Analysis.Complex.OperatorNorm
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.RelativeCompact
import PDEResearchLib.Toolkit.FunctionalAnalysis.Compactness.SequentialCompactOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Perturbation.Bounded
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeGeneration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.Enlargement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedMacroProjection
import PDEResearchLib.KineticTheory.AveragingLemma.FrequencyShift
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import PDEResearchLib.KineticTheory.AveragingLemma.DerivativeSource
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.TemperedReal
import Mathlib.Algebra.Order.Chebyshev

/-!
# The transport source of AMSY Lemma 4.1 in divergence form

The repair of AMSY Lemma 4.1. The paper applies Bouchut's Proposition 1.1 to
`v·∇ₓ hₙ = -L(µ)_D hₙ - Λ hₙ` with the source `L(µ)_D hₙ` only; but `Λ hₙ` is not in `L²`. Bouchut's
Theorem 1.3 (`m = 1`) accepts sources `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` with `g₀, gⱼ ∈ L²`. This file writes
the cut-off transport source in that form, mode by mode.

On the `n`-th Fourier mode, `f ∈ D(Lₙ - K)` with `y = (Lₙ - K) f` satisfies, for test functions
`φ`, `⟪Aₙ φ, f⟫ = -⟪φ, y + K f⟫ - ⟪T φ, T f⟫` (`Aₙ = -2πi v·n`). Testing with `φ = χ_R ψ̄` for a
Schwartz `ψ` and the smooth cutoff `χ_R` (`Landau.cutoff R`):

  `2πi ∫ (v·n) χ_R f ψ = -∫ χ_R (y + K f) ψ - conj ⟪T f, T (χ_R ψ̄)⟫`.

The functional `ζ ↦ ⟪T f, T (χ_R ζ)⟫` is bounded by `‖T f‖ ‖ζ‖_{H¹}` up to a constant depending on
`R` (`exists_complexDirichletForm_le_of_support`: `χ_R ζ` vanishes outside a ball), so the Riesz
representation in the dual of `H¹` (`exists_eq_inner_add_sum_inner_lineDeriv`) gives
`u₀, uⱼ ∈ L²` with `⟪T f, T (χ_R ζ)⟫ = ⟪u₀, ζ⟫ + ∑ⱼ ⟪uⱼ, ∂ⱼζ⟫`. Hence `χ_R f` solves the stationary
transport equation at the wave vector `n` with source `g₀ + ∑ⱼ ∂ⱼ gⱼ`, `g₀ = -χ_R (y + K f) - u₀`,
`gⱼ = uⱼ` (`exists_isStationaryDivSourceTransportMode_cutoffL2`).

Why the cutoff: the form of `Λ` grows like `⟨v⟩^{γ+2s}`, so without it the representatives are
only in a weighted `L²`. The tails `(1 - χ_R) f` are controlled separately by the weighted spectral
gap (`SpatialRegularity`).

## Main definitions

* `sobolevData`: `φ ↦ (φ, ∂₁φ, …, ∂_dφ)` from Schwartz functions to `L²(ℝᵈ)^{1+d}`.

## Main results

* `exists_eq_inner_add_sum_inner_lineDeriv`: the Riesz representation in the dual of `H¹`.
* `exists_isStationaryDivSourceTransportMode_cutoffL2`: the cut-off mode equation in Bouchut's
  divergence form, with `‖g₀‖² + ∑ⱼ ‖gⱼ‖² ≤ B_R (‖f‖² + ‖T f‖² + ‖y‖²)`.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal InnerProductSpace SchwartzMap LineDeriv ComplexConjugate

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### The Riesz representation in the dual of `H¹` -/

section Riesz

variable {d : ℕ}

end Riesz

/-! ### The cutoffs on Schwartz functions -/

section Cutoff

/-- `χ_R = 1` on `|v| ≤ R + 1`. -/
theorem cutoff_eq_one_of_le {R : ℕ} {v : Vel 3} (hv : ‖v‖ ≤ (R : ℝ) + 1) :
    Landau.cutoff R v = 1 := by
  have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  refine (Landau.cutoffBump 3).one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
    inv_mul_le_iff₀ hpos]
  change ‖v‖ ≤ ((R : ℝ) + 1) * 1
  linarith

variable {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}

end Cutoff

/-! ### The cut-off mode equation in divergence form -/

section ModeSource

/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩

section Criterion

variable {d : ℕ}

/-- Testing an `L²` function against a Schwartz function is the `L²` pairing with `ψ̄`. -/
private theorem toTemperedDistribution_apply_eq_inner (w : GaussianVelocitySpace d)
    (ψ : 𝓢(Vel d, ℂ)) :
    Lp.toTemperedDistribution w ψ = ⟪(SchwartzMap.conjCLM ψ).toLp 2 volume, w⟫_ℂ := by
  rw [Lp.toTemperedDistribution_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(SchwartzMap.conjCLM ψ).coeFn_toLp 2 volume] with x hx
  rw [hx, SchwartzMap.conjCLM_apply, RCLike.inner_apply, RCLike.conj_conj, smul_eq_mul, mul_comm]

/-- Line derivatives commute with complex conjugation. -/
private theorem lineDerivOp_conjCLM (m : Vel d) (ψ : 𝓢(Vel d, ℂ)) :
    ∂_{m} (SchwartzMap.conjCLM ψ) = SchwartzMap.conjCLM (∂_{m} ψ) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.conjCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (SchwartzMap.conjCLM ψ : Vel d → ℂ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ := by
    funext v; rw [SchwartzMap.conjCLM_apply]; rfl
  rw [he, ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
    (ψ.differentiableAt (x := x)).hasFDerivAt).fderiv]
  rfl

/-- `fun v : Vel d => (⟪v, k⟫_ℝ : ℂ)` has temperate growth. -/
private theorem hasTemperateGrowth_inner (k : Vel d) :
    Function.HasTemperateGrowth fun v : Vel d => (⟪v, k⟫_ℝ : ℂ) := by
  have : (fun v : Vel d => (⟪v, k⟫_ℝ : ℂ)) = Complex.ofRealCLM.comp (innerSL ℝ k) := by
    funext v; simp [real_inner_comm]
  rw [this]; exact ContinuousLinearMap.hasTemperateGrowth _

/-- **The mode equation from `L²` pairings**: `f` solves the stationary transport equation at the
wave vector `k` with source `g₀ + ∑ⱼ ∂ⱼ gⱼ` as soon as, for every Schwartz `ζ`,
`⟪ζ, g₀⟫ - ∑ⱼ ⟪∂ⱼζ, gⱼ⟫ = 2πi ⟪⟪v, k⟫ ζ, f⟫`. -/
theorem isStationaryDivSourceTransportMode_of_forall_inner {k : Vel d}
    {f g₀ : GaussianVelocitySpace d} {g : Fin d → GaussianVelocitySpace d}
    (H : ∀ ζ : 𝓢(Vel d, ℂ), ⟪ζ.toLp 2 volume, g₀⟫_ℂ -
        ∑ j, ⟪(∂_{EuclideanSpace.basisFun (Fin d) ℝ j} ζ).toLp 2 volume, g j⟫_ℂ =
      (2 * (Real.pi : ℂ) * Complex.I) * ⟪(SchwartzMap.smulLeftCLM ℂ
        (fun v : Vel d => (⟪v, k⟫_ℝ : ℂ)) ζ).toLp 2 volume, f⟫_ℂ) :
    AveragingLemma.IsStationaryDivSourceTransportMode k f g₀ g := by
  ext ψ
  have hneg (j : Fin d) : (SchwartzMap.conjCLM (-∂_{EuclideanSpace.basisFun (Fin d) ℝ j} ψ)).toLp
      2 volume =
        -(∂_{EuclideanSpace.basisFun (Fin d) ℝ j} (SchwartzMap.conjCLM ψ)).toLp 2 volume := by
    rw [map_neg, lineDerivOp_conjCLM]
    exact map_neg (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Vel d))) _
  have hreal : SchwartzMap.conjCLM (SchwartzMap.smulLeftCLM ℂ
      (fun v : Vel d => (⟪v, k⟫_ℝ : ℂ)) ψ) =
        SchwartzMap.smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫_ℝ : ℂ)) (SchwartzMap.conjCLM ψ) := by
    ext x
    simp only [SchwartzMap.conjCLM_apply, SchwartzMap.smulLeftCLM_apply_apply
      (hasTemperateGrowth_inner k), smul_eq_mul, map_mul, Complex.conj_ofReal]
  have h := H (SchwartzMap.conjCLM ψ)
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
    TemperedDistribution.lineDerivOp_apply_apply, smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, toTemperedDistribution_apply_eq_inner, hneg,
    hreal, smul_eq_mul, inner_neg_left, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  rw [← h, Finset.sum_neg_distrib, sub_eq_add_neg]

end Criterion

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {s γ : ℝ} {C : ℝ≥0}

end ModeSource

end KineticTheory.Boltzmann.AMSY
