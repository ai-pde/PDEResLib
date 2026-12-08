import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpComplexification
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».SpatialWeight
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.FourierMultiplierAdjoint

/-! # The spatial Fourier cutoff of Proposition 4.10 -/

open MeasureTheory Filter Metric PDEResLib FourierMultiplierL2 Function
open scoped Topology ComplexInnerProductSpace ENNReal SchwartzMap LineDeriv FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "Z" => HilbertPhase
local notation "L²" => Lp ℂ 2 (volume : Measure Z)

private def cutoffProfile : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The cutoff symbol depends on spatial frequency alone, with the scale
`2^{-2N} |ξ|²` from the proof of Proposition 4.10. -/
def spatialCutoffSymbol (N : ℕ) : BoundedSymbol Z where
  m z := cutoffProfile (((1 / 4 : ℝ) ^ N) * ‖z.fst‖ ^ 2)
  measurable := Complex.continuous_ofReal.measurable.comp
    (cutoffProfile.continuous.measurable.comp
      (((WithLp.fstL 2 ℝ V V).continuous.measurable.norm.pow_const 2).const_mul _))
  bound := 1
  norm_le z := by
    rw [Complex.norm_real, Real.norm_of_nonneg cutoffProfile.nonneg]
    exact cutoffProfile.le_one

/-- The spatial regularization used on the weighted phase-space solution. -/
def spatialCutoffL2 (N : ℕ) : L² →L[ℂ] L² := multiplierCLM (spatialCutoffSymbol N)

theorem norm_spatialCutoffL2_le (N : ℕ) (u : L²) :
    ‖spatialCutoffL2 N u‖ ≤ ‖u‖ := by
  simpa only [spatialCutoffL2, multiplierCLM_apply, spatialCutoffSymbol, one_mul] using
    norm_multiplier_le (spatialCutoffSymbol N) u

theorem adjoint_spatialCutoffL2 (N : ℕ) :
    (spatialCutoffL2 N).adjoint = spatialCutoffL2 N := by
  have h : (spatialCutoffSymbol N).conjSymbol = spatialCutoffSymbol N := by
    simp [spatialCutoffSymbol, BoundedSymbol.conjSymbol, Complex.conj_ofReal]
  exact (adjoint_multiplierCLM (spatialCutoffSymbol N)).trans
    (congrArg (fun s : BoundedSymbol Z => multiplierCLM s) h)

/-- Removing the cutoff recovers the given weighted solution strongly. -/
theorem tendsto_spatialCutoffL2 (u : L²) :
    Tendsto (fun N => spatialCutoffL2 N u) atTop (𝓝 u) := by
  let idSymbol : BoundedSymbol Z := BoundedSymbol.one
  have hlim (z : Z) : Tendsto (fun N => (spatialCutoffSymbol N).m z) atTop
      (𝓝 (idSymbol.m z)) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (‖z.fst‖ ^ 2)
    rw [zero_mul] at hp
    have h₀ : cutoffProfile (0 : ℝ) = 1 :=
      cutoffProfile.one_of_mem_closedBall (by simp [cutoffProfile])
    have hc := (Complex.continuous_ofReal.comp cutoffProfile.continuous).continuousAt
      (x := (0 : ℝ)) |>.tendsto
    change Tendsto _ atTop (𝓝 (1 : ℂ))
    simpa only [Function.comp_def, spatialCutoffSymbol, idSymbol, BoundedSymbol.one, h₀,
      Complex.ofReal_one] using hc.comp hp
  have h := tendsto_multiplier spatialCutoffSymbol idSymbol
    (fun N z => (spatialCutoffSymbol N).norm_le z) hlim u
  simpa only [idSymbol, multiplier_one, spatialCutoffL2, multiplierCLM_apply] using h

/-- Real phase-space realization of the spatial cutoff. -/
def spatialCutoffRealL2 (N : ℕ) :
    Lp ℝ 2 (volume : Measure Z) →L[ℝ] Lp ℝ 2 (volume : Measure Z) :=
  LpComplexification.reLp.comp
    (((spatialCutoffL2 N).restrictScalars ℝ).comp LpComplexification.ofRealLp)

theorem tendsto_spatialCutoffRealL2 (u : Lp ℝ 2 (volume : Measure Z)) :
    Tendsto (fun N => spatialCutoffRealL2 N u) atTop (𝓝 u) := by
  have h := (LpComplexification.reLp.continuous.tendsto (LpComplexification.ofRealLp u)).comp
    (tendsto_spatialCutoffL2 (LpComplexification.ofRealLp u))
  change Tendsto (fun N => LpComplexification.reLp
    (spatialCutoffL2 N (LpComplexification.ofRealLp u))) atTop (𝓝 u)
  simpa only [LpComplexification.reLp_ofRealLp, Function.comp_def] using h

theorem norm_spatialCutoffRealL2_le (N : ℕ) (u : Lp ℝ 2 (volume : Measure Z)) :
    ‖spatialCutoffRealL2 N u‖ ≤ ‖u‖ := by
  have h := (LpComplexification.norm_reLp_le (spatialCutoffL2 N
    (LpComplexification.ofRealLp u))).trans
      (norm_spatialCutoffL2_le N (LpComplexification.ofRealLp u))
  exact h.trans_eq (LpComplexification.norm_ofRealLp u)

private theorem spatialCutoffSymbol_hasTemperateGrowth (N : ℕ) :
    (spatialCutoffSymbol N).m.HasTemperateGrowth := by
  have hp := cutoffProfile.hasCompactSupport.hasTemperateGrowth cutoffProfile.contDiff
  have hs : (fun z : Z => ‖z.fst‖ ^ 2).HasTemperateGrowth :=
    (hasTemperateGrowth_norm_sq (H := V)).comp (WithLp.fstL 2 ℝ V V).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_ofReal.comp
    (hp.comp ((HasTemperateGrowth.const ((1 / 4 : ℝ) ^ N)).mul hs))

/-- The same cutoff acts on phase-space Schwartz tests. -/
def spatialCutoffSchwartz (N : ℕ) : 𝓢(Z, ℂ) →L[ℂ] 𝓢(Z, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (spatialCutoffSymbol N).m

/-- The Schwartz and Hilbert-space realizations agree on Schwartz input. -/
theorem spatialCutoffL2_toLp (N : ℕ) (φ : 𝓢(Z, ℂ)) :
    spatialCutoffL2 N (φ.toLp 2) = (spatialCutoffSchwartz N φ).toLp 2 := by
  rw [spatialCutoffL2, multiplierCLM_apply, multiplier, SchwartzMap.toLp_fourier_eq,
    spatialCutoffSchwartz, SchwartzMap.fourierMultiplierCLM_apply,
    ← SchwartzMap.toLp_fourierInv_eq]
  congr 1
  apply Lp.ext
  filter_upwards [coeFn_mulL2 (spatialCutoffSymbol N) ((𝓕 φ : 𝓢(Z, ℂ)).toLp 2),
    (𝓕 φ : 𝓢(Z, ℂ)).coeFn_toLp 2,
    (SchwartzMap.smulLeftCLM ℂ (spatialCutoffSymbol N).m (𝓕 φ)).coeFn_toLp 2] with z h hz hz'
  rw [h, hz, hz', SchwartzMap.smulLeftCLM_apply_apply (spatialCutoffSymbol_hasTemperateGrowth N),
    smul_eq_mul]

theorem spatialCutoffSchwartz_lineDeriv (N : ℕ) (m : Z) (φ : 𝓢(Z, ℂ)) :
    spatialCutoffSchwartz N (∂_{m} φ) = ∂_{m} (spatialCutoffSchwartz N φ) := by
  rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM,
    SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, map_smul]
  let d (z : Z) : ℂ := (inner ℝ z m : ℝ)
  have hd : d.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_inner_left m)
  rw [← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (hasTemperateGrowth_inner_left m) φ,
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (hasTemperateGrowth_inner_left m)
      (spatialCutoffSchwartz N φ)]
  unfold spatialCutoffSchwartz
  change (2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.fourierMultiplierCLM ℂ (spatialCutoffSymbol N).m
        (SchwartzMap.fourierMultiplierCLM ℂ d φ) =
    (2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.fourierMultiplierCLM ℂ d
        (SchwartzMap.fourierMultiplierCLM ℂ (spatialCutoffSymbol N).m φ)
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (spatialCutoffSymbol_hasTemperateGrowth N) hd,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      hd (spatialCutoffSymbol_hasTemperateGrowth N), mul_comm (spatialCutoffSymbol N).m d]

private theorem fderiv_spatialCutoffSymbol_velocity (N : ℕ) (z m : Z) (hm : m.fst = 0) :
    fderiv ℝ (spatialCutoffSymbol N).m z m = 0 := by
  haveI : ContinuousSMul ℝ Z := IsBoundedSMul.continuousSMul
  let L := WithLp.fstL 2 ℝ V V
  let f (x : V) : ℂ := cutoffProfile (((1 / 4 : ℝ) ^ N) * ‖x‖ ^ 2)
  have hf : Differentiable ℝ f := by
    have hp : Differentiable ℝ (cutoffProfile : ℝ → ℝ) :=
      (cutoffProfile.contDiff (n := 1)).differentiable (by simp)
    have hs : Differentiable ℝ (fun x : V => ‖x‖ ^ 2) :=
      (contDiff_norm_sq ℝ : ContDiff ℝ ⊤ (fun x : V => ‖x‖ ^ 2)).differentiable (by simp)
    exact Complex.differentiable_ofReal.comp (hp.comp (hs.const_mul _))
  change fderiv ℝ (f ∘ L) z m = 0
  rw [fderiv_comp z (hf (L z)) L.differentiableAt]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
  change fderiv ℝ f (L z) m.fst = 0
  rw [hm, map_zero]

/-- The spatial cutoff commutes with multiplication by velocity coordinates. -/
theorem spatialCutoffSchwartz_smulLeft_inner_velocity (N : ℕ) (m : Z) (hm : m.fst = 0)
    (φ : 𝓢(Z, ℂ)) :
    spatialCutoffSchwartz N (SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) φ) =
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) (spatialCutoffSchwartz N φ) := by
  have hmul (ψ : 𝓢(Z, ℂ)) :
      ∂_{m} (SchwartzMap.smulLeftCLM ℂ (spatialCutoffSymbol N).m ψ) =
        SchwartzMap.smulLeftCLM ℂ (spatialCutoffSymbol N).m (∂_{m} ψ) := by
    have hg := spatialCutoffSymbol_hasTemperateGrowth N
    ext z
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.smulLeftCLM_apply_apply hg,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he : (SchwartzMap.smulLeftCLM ℂ (spatialCutoffSymbol N).m ψ : Z → ℂ) =
        (spatialCutoffSymbol N).m * (ψ : Z → ℂ) := by
      ext y
      simp [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    rw [he, fderiv_mul (hg.1.differentiable (by simp)).differentiableAt ψ.differentiableAt]
    simp [fderiv_spatialCutoffSymbol_velocity N z m hm, smul_eq_mul]
  have hFourier (ψ : 𝓢(Z, ℂ)) :
      𝓕 (spatialCutoffSchwartz N ψ) =
        SchwartzMap.smulLeftCLM ℂ (spatialCutoffSymbol N).m (𝓕 ψ) := by
    simp [spatialCutoffSchwartz, SchwartzMap.fourierMultiplierCLM_apply]
  have h₁ := SchwartzMap.lineDerivOp_fourier_eq (spatialCutoffSchwartz N φ) m
  have h₂ := SchwartzMap.lineDerivOp_fourier_eq φ m
  rw [hFourier, hmul, h₂, FourierTransform.fourier_smul, map_smul, ← hFourier,
    FourierTransform.fourier_smul] at h₁
  have hc : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have he := congrArg (fun ψ : 𝓢(Z, ℂ) => 𝓕⁻ ψ) (smul_right_injective _ hc h₁)
  simpa only [FourierTransform.fourierInv_fourier_eq] using he

end KineticTheory.Boltzmann.AMUXY.ARMA
