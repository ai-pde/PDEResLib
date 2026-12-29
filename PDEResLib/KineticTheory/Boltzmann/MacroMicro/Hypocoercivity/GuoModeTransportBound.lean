import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.GuoModeInteraction
import PDEResLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Compact.ConvolutionMultiplierCompact

/-! # Transport of the compensator against soft-potential microscopic inputs -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- Transport of the macroscopic component, multiplied by a polynomial velocity weight.
All the output basis functions are Schwartz for any weight. -/
def weightedModeMacroSpeed (ξ : Vel 3) (q : ℝ) : ModeVelocity →L[ℝ] ModeVelocity :=
  ∑ i : HydroIdx 3, (innerSL ℝ (macroBasisL2 i)).smulRight
    ((weightedSchwartzCLM q (modeSpeedSchwartz ξ (macroBasisSchwartz i))).toLp 2 volume)

/-- A nonpositive power of the bracket is bounded by `1`. -/
private theorem modeWeight_abs_le_one {p : ℝ} (hp : p ≤ 0) (v : Vel 3) :
    |bracket v ^ p| ≤ 1 := by
  rw [abs_of_nonneg (Real.rpow_nonneg (bracket_pos v).le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) hp

/-- Multiplication by the bounded polynomial weight for soft potentials. -/
def modeVelocityWeight (p : ℝ) (hp : p ≤ 0) : ModeVelocity →L[ℝ] ModeVelocity :=
  ConvolutionMultiplierCompact.MulOp (continuous_bracket_rpow p).measurable
    (modeWeight_abs_le_one hp)

/-- The velocity weight acts by multiplication with a power of the bracket. -/
theorem coeFn_modeVelocityWeight (p : ℝ) (hp : p ≤ 0) (f : ModeVelocity) :
    (modeVelocityWeight p hp f : Vel 3 → ℝ) =ᵐ[volume] fun v ↦ bracket v ^ p * f v :=
  ConvolutionMultiplierCompact.coeFn_MulOp (continuous_bracket_rpow p).measurable
    (modeWeight_abs_le_one hp) f

/-- The velocity weight is applied to each half of the mode. -/
def modePairWeight (p : ℝ) (hp : p ≤ 0) : VelocityMode →L[ℝ] VelocityMode :=
  let W := modeVelocityWeight p hp
  (WithLp.prodContinuousLinearEquiv 2 ℝ ModeVelocity ModeVelocity).symm.toContinuousLinearMap.comp
    ((W.comp (WithLp.fstL 2 ℝ ModeVelocity ModeVelocity)).prod
      (W.comp (WithLp.sndL 2 ℝ ModeVelocity ModeVelocity)))

/-- The velocity weight acts on both components of a mode. -/
theorem modePairWeight_apply (p : ℝ) (hp : p ≤ 0) (f : VelocityMode) :
    modePairWeight p hp f =
      WithLp.toLp 2 (modeVelocityWeight p hp f.fst, modeVelocityWeight p hp f.snd) := rfl

/-- The velocity moment, factored through the weighted input by transferring the inverse
weight onto the Schwartz test. -/
theorem inner_weightedSchwartz_modeWeight (p : ℝ) (hp : p ≤ 0)
    (φ : 𝓢(Vel 3, ℝ)) (f : ModeVelocity) :
    ⟪(weightedSchwartzCLM (-p) φ).toLp 2 volume, modeVelocityWeight p hp f⟫ =
      ⟪φ.toLp 2 volume, f⟫ := by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weightedSchwartzCLM (-p) φ).coeFn_toLp two_ne_zero volume,
    φ.coeFn_toLp two_ne_zero volume,
    ConvolutionMultiplierCompact.coeFn_MulOp (continuous_bracket_rpow p).measurable
      (modeWeight_abs_le_one hp) f] with v h₁ h₂ h₃
  rw [h₁, h₂, show (modeVelocityWeight p hp f : Vel 3 → ℝ) v = _ from h₃,
    weightedSchwartzCLM_apply, Real.inner_apply, Real.inner_apply]
  calc
    _ = (bracket v ^ (-p) * bracket v ^ p) * (φ v * f v) := by ring
    _ = _ := by rw [← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero, one_mul]

/-- The moment row applied to an already weighted scalar input. -/
def weightedModeMoment (p : ℝ) (φ : 𝓢(Vel 3, ℝ)) : ModeVelocity →L[ℝ] ℝ :=
  innerSL ℝ ((weightedSchwartzCLM (-p) φ).toLp 2 volume)

/-- Opposite velocity weights cancel in the pairing with the transport speed. -/
private theorem inner_weightedModeMacroSpeed (ξ : Vel 3) (p : ℝ) (hp : p ≤ 0)
    (f : (modeSpeedOp ξ).domain) (hf : (f : ModeVelocity) ∈ modeMacroVelocity)
    (g : ModeVelocity) :
    ⟪weightedModeMacroSpeed ξ (-p) f, modeVelocityWeight p hp g⟫ =
      ⟪modeSpeedOp ξ f, g⟫ := by
  let a (i : HydroIdx 3) := ⟪macroBasisL2 i, (f : ModeVelocity)⟫
  let z (i : HydroIdx 3) : (modeSpeedOp ξ).domain :=
    ⟨macroBasisL2 i, schwartz_mem_modeSpeedDomain ξ (macroBasisSchwartz i)⟩
  have he : ∑ i, a i • z i = f := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [show (∑ i, a i • (z i : ModeVelocity)) = velocityMacroProjection 3 f by
      exact (velocityMacroProjection_apply _).symm, ← modeMacroVelocity_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hf
  have hm (i : HydroIdx 3) :
      modeSpeedOp ξ (z i) = (modeSpeedSchwartz ξ (macroBasisSchwartz i)).toLp 2 volume :=
    modeSpeedOp_schwartz ξ (macroBasisSchwartz i)
  calc
    _ = ∑ i, a i * ⟪modeSpeedOp ξ (z i), g⟫ := by
      simp only [weightedModeMacroSpeed, sum_apply, ContinuousLinearMap.smulRight_apply,
        sum_inner, real_inner_smul_left, inner_weightedSchwartz_modeWeight,
        innerSL_apply_apply, a, hm]
    _ = ⟪modeSpeedOp ξ (∑ i, a i • z i), g⟫ := by
      change _ = ⟪(modeSpeedOp ξ).toFun (∑ i, a i • z i), g⟫
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
      rfl
    _ = _ := by rw [he]

/-- Weighted transport on the two macroscopic components of a mode. -/
def weightedModeMacroTransport (ξ : Vel 3) (q : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  -modeRotatePair (weightedModeMacroSpeed ξ q)

/-- Opposite velocity weights cancel in the pairing with the transport operator of a mode. -/
theorem inner_weightedModeMacroTransport (ξ : Vel 3) (p : ℝ) (hp : p ≤ 0)
    (f : (modeTransport ξ).domain) (hf : (f : VelocityMode) ∈ modeMacroSpace) (g : VelocityMode) :
    ⟪weightedModeMacroTransport ξ (-p) f, modePairWeight p hp g⟫ =
      ⟪modeTransport ξ f, g⟫ := by
  let x : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).fst, f.property.1⟩
  let y : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).snd, f.property.2⟩
  simp only [weightedModeMacroTransport, neg_apply, modeRotatePair_apply, modePairWeight_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, neg_neg]
  change ⟪-weightedModeMacroSpeed ξ (-p) y, modeVelocityWeight p hp g.fst⟫ +
      ⟪weightedModeMacroSpeed ξ (-p) x, modeVelocityWeight p hp g.snd⟫ =
    ⟪-modeSpeedOp ξ y, g.fst⟫ + ⟪modeSpeedOp ξ x, g.snd⟫
  rw [inner_neg_left, inner_neg_left, inner_weightedModeMacroSpeed ξ p hp y hf.2,
    inner_weightedModeMacroSpeed ξ p hp x hf.1]

end KineticTheory.Boltzmann.Hypocoercivity
