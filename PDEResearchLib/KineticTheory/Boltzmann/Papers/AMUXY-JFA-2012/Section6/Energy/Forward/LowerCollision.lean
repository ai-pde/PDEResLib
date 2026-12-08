import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLinearizedAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.FixedInputPhysicalForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticlePhase
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The linearized form on weighted tests of the weaker triple

Uniqueness for the linearized spatial equation is proved in a weaker Gelfand triple whose pivot is
`L²` with the decaying weight `⟨v⟩^{−1}`. This file builds the linearized collision form tested
against `⟨v⟩^{p}` times a plain graph element (`p ≤ 0`), and proves the Gårding inequality in this
weighted pivot: the particle part by the weighted coercivity (4.9) and the mixed part by the
Gaussian bound (4.6) of Proposition 4.5.

## Main results

* `lowerLinearizedForm`: the weighted linearized form.
* `exists_gaussianPhaseNorm_le_bracket`: Gaussian localization is bounded by the weaker bracket
  energy.
* `exists_lowerLinearized_garding`: the Gårding inequality.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "P" => PlainCollisionGraph
local notation "X" => smoothCollisionCore

/-- The weak linearized collision operator tested against a bracket
multiplier of the weaker test. -/
def lowerLinearizedForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (p : ℝ) (hp : p ≤ 0) : P K →L[ℝ] P K →L[ℝ] ℝ :=
  (spatialFixedInputCLM hK hγ .first + spatialFixedInputCLM hK hγ .second).bilinearComp
    (ContinuousLinearMap.id ℝ _) (plainGraphBracketMul hK p hp)

/-- The weighted linearized form is the sum of the two fixed-input forms tested against the
bracket-weighted test. -/
theorem lowerLinearizedForm_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (p : ℝ) (hp : p ≤ 0) (u v : P K) :
    lowerLinearizedForm hK hγ p hp u v =
      spatialFixedInputForm hK hγ .first u (plainGraphBracketMul hK p hp v) +
        spatialFixedInputForm hK hγ .second u (plainGraphBracketMul hK p hp v) := by
  rfl

/-- Gaussian localization is bounded by the weaker bracket energy. -/
theorem exists_gaussianPhaseNorm_le_bracket (p a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Phase → ℝ,
      eLpNorm (gaussianPhaseMul a f) 2 volume ≤ C * eLpNorm (phaseBracketMul p f) 2 volume := by
  let G := weightedSchwartzCLM (-p) (stdMaxwellianPowerRealSchwartz 3 a ha)
  let C := SchwartzMap.seminorm ℝ 0 0 G
  have hC : 0 ≤ C := apply_nonneg _ _
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun f => ?_⟩
  have hG (v : V) : G v = bracket v ^ (-p) * stdMaxwellian 3 v ^ a := by
    simp only [G, weightedSchwartzCLM_apply, stdMaxwellianPowerRealSchwartz_apply]
  have he (z : Phase) : gaussianPhaseMul a f z = G z.2 * phaseBracketMul p f z := by
    rw [hG]
    change stdMaxwellian 3 z.2 ^ a * f z =
      (bracket z.2 ^ (-p) * stdMaxwellian 3 z.2 ^ a) * (bracket z.2 ^ p * f z)
    calc
      _ = (bracket z.2 ^ (-p) * bracket z.2 ^ p) * (stdMaxwellian 3 z.2 ^ a * f z) := by
        rw [← Real.rpow_add (bracket_pos _), neg_add_cancel, Real.rpow_zero, one_mul]
      _ = _ := by ring
  have h := eLpNorm_mono_ae (p := 2) (μ := (volume : Measure Phase))
    (f := gaussianPhaseMul a f) (g := fun z => C * phaseBracketMul p f z)
    (ae_of_all _ fun z => by
      rw [he, norm_mul, norm_mul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ G z.2) (norm_nonneg _))
  exact h.trans_eq (by
    change eLpNorm (C • phaseBracketMul p f) 2 volume = _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC])

/-- On the core, the mixed linearized pairing `(L₂ f, ⟨v⟩^{2p} f)` is bounded by
`C ‖⟨v⟩^p f‖²_{L²}`, by the Gaussian decay of Lemma 2.15. -/
private theorem exists_core_mixed_lowerPairing_bound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X,
      ‖FixedCollisionInput.second.pairing K [] [] f (phaseBracketMul (2 * p) f)‖ ≤
        C * (eLpNorm (phaseBracketMul p f) 2 volume).toReal ^ 2 := by
  obtain ⟨A, hA, hB⟩ := hK.exists_weightedPhaseMixedPairing_le (2 * p) [] []
  obtain ⟨B, hB₀, h₁⟩ := exists_gaussianPhaseNorm_le_bracket p (1 / 103) (by norm_num)
  obtain ⟨D, hD, h₂⟩ := exists_gaussianPhaseNorm_le_bracket p (1 / 104) (by norm_num)
  refine ⟨(A * B * D).toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have h := hB f.property.1 f.property.1 f.property.2 f.property.2
  have hh := h.trans (mul_le_mul' (mul_le_mul' le_rfl (h₁ (f : Phase → ℝ))) (h₂ (f : Phase → ℝ)))
  let z := eLpNorm (phaseBracketMul p f) 2 volume
  have hZ : z ≠ ⊤ := ((contDiff_phaseBracketMul p
    f.property.1).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_phaseBracketMul p f.property.2) (p := 2)).eLpNorm_ne_top
  have hF : A * (B * z) * (D * z) ≠ ⊤ := by finiteness
  change ‖phaseMixedBackgroundPairing K [] [] f (phaseBracketMul (2 * p) f)‖ₑ ≤
    A * (B * z) * (D * z) at hh
  have hreal := ENNReal.toReal_mono hF hh
  simp only [toReal_enorm, ENNReal.toReal_mul] at hreal ⊢
  change ‖phaseMixedBackgroundPairing K [] [] f (phaseBracketMul (2 * p) f)‖ ≤ _
  nlinarith only [hreal]

/-- The bracket-weighted plain graph element of a smooth field is represented by `⟨v⟩^p f`. -/
private theorem plainGraph_weightedCore_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (p : ℝ) (hp : p ≤ 0) (f : X) :
    let u := hK.smoothGraphLinear 0 0 0 f
    (plainGraphBracketMul hK p hp u).toEnergy.representative =ᵐ[volume] phaseBracketMul p f := by
  intro u
  refine (plainGraphBracketMul_representative hK p hp u).trans ?_
  filter_upwards [(hK.smoothGraphLinear_spec 0 0 0 f).1] with z hz
  change bracket z.2 ^ p * u.toEnergy.representative z = bracket z.2 ^ p * (f : Phase → ℝ) z
  rw [hz]

/-- The weaker diagonal obeys a Gårding inequality in the weighted
order-zero pivot. The particle term is treated by (4.9) and the mixed
term by (4.6). -/
theorem exists_lowerLinearized_garding {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (p : ℝ) (hp : p ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : P K,
      -C * ‖plainFieldL2 K (plainGraphBracketMul hK p hp u)‖ ^ 2 ≤
        lowerLinearizedForm hK hγ p hp u (plainGraphBracketMul hK p hp u) := by
  obtain ⟨A, hA, h₁⟩ := hK.exists_phaseParticlePairing_diagonal hsoft p
  obtain ⟨B, hB, h₂⟩ := exists_core_mixed_lowerPairing_bound hK p
  refine ⟨A + B, add_nonneg hA hB, fun u => ?_⟩
  let L := hK.smoothGraphLinear 0 0 0
  let M := plainGraphBracketMul hK p hp
  let F := lowerLinearizedForm hK hγ p hp
  refine (hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0).induction_on
    (p := fun u => -(A + B) * ‖plainFieldL2 K (M u)‖ ^ 2 ≤ F u (M u)) u
    (isClosed_le ((((plainFieldL2 K).continuous.comp M.continuous).norm.pow 2).const_mul _)
      (F.continuous.clm_apply M.continuous)) ?_
  intro f
  let g := smoothCollisionCoreWeight (2 * p) f
  have he : (M (M (L f))).toEnergy.representative =ᵐ[volume] g := by
    refine (plainGraphBracketMul_representative hK p hp (M (L f))).trans ?_
    filter_upwards [plainGraph_weightedCore_representative hK p hp f] with z hz
    rw [hz]
    exact congrFun (phaseBracketMul_twice p f) z
  have hF (side : FixedCollisionInput) :
      spatialFixedInputForm hK hγ side (L f) (M (M (L f))) = -side.pairing K [] [] f g := by
    rw [spatialFixedInputForm_eq_physical hK hγ side _ _ f.property.1.continuous.measurable
      g.property.1.continuous.measurable (hK.smoothGraphLinear_spec 0 0 0 f).1 he]
    exact congrArg Neg.neg (hK.physicalFixedPairing_eq_core side f g)
  have hN : ‖plainFieldL2 K (M (L f))‖ =
      (eLpNorm (phaseBracketMul p f) 2 volume).toReal := by
    rw [Lp.norm_def, plainFieldL2_representative,
      eLpNorm_congr_ae (plainGraph_weightedCore_representative hK p hp f)]
  have hA₀ := h₁ f.property.1 f.property.2
  have hB₀ := h₂ f
  rw [Real.norm_eq_abs] at hB₀
  have hB₁ := (le_abs_self _).trans hB₀
  change -(A + B) * ‖plainFieldL2 K (M (L f))‖ ^ 2 ≤ F (L f) (M (L f))
  rw [hN, lowerLinearizedForm_apply, hF .first, hF .second]
  change _ ≤ -FixedCollisionInput.first.pairing K [] [] f (phaseBracketMul (2 * p) f) -
    FixedCollisionInput.second.pairing K [] [] f (phaseBracketMul (2 * p) f)
  linarith only [hA₀, hB₁, ENNReal.toReal_nonneg
    (a := sliceDissipation K (phaseBracketMul p f))]

end KineticTheory.Boltzmann.AMUXY.JFA
