import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Collision.DualCollisionMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedMomentMap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.FluxIntegration

/-!
# Spatial L² time sources for the differentiated moment system

The right side of a differentiated moment equation of (6.3) is `∂^α(−∇_x·F + l + h)`: the flux
divergence, which needs one more spatial derivative, the linearized term and the quadratic term.
This file defines it on the spatial graph and shows that it is square integrable in time with values
in `L²(ℝ³_x)` for locally bounded solutions.

## Main results

* `IsPowerLawNonCutoff.spatialMomentSource`: the source.
* `IsPowerLawNonCutoff.memLp_spatialMomentSource`: time integrability.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))

/-- The time derivative of the moment predicted by the Boltzmann equation.
The flux requires one spatial derivative in addition to the chosen order. -/
def NonCutoff.IsPowerLawNonCutoff.spatialMomentSource
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {a : Fin 3 → ℕ} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) (u : W K N) : Z :=
  let ψ := macroMomentDual i
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  (-(spatialFluxDivergenceCLM ψ ha u)) + hK.linearizedSpatialMomentCLM hγ ψ k u +
    hK.quadraticDualMomentCLM hsoft hγ hN k i u u

/-- A bounded bilinear map applied to the diagonal of a measurable time field is measurable. -/
private theorem AMUXY.JFA.aestronglyMeasurable_bilin_diagonal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] E →L[ℝ] F) {f : ℝ → E} {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun t => B (f t) (f t)) μ :=
  B.continuous₂.comp_aestronglyMeasurable (hf.prodMk hf)

/-- The quadratic dual source `h(u(t), u(t))` is square integrable in time when `u` is in time `L²`
of the graph and essentially bounded in energy, by (6.6). -/
private theorem NonCutoff.IsPowerLawNonCutoff.memLp_quadraticDualMomentCLM_diagonal
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (k : Ix (derivativeOrders N 0)) (i : MacroMomentIdx)
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) {M : ℝ}
    (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M) :
    MemLp (fun t => hK.quadraticDualMomentCLM hsoft hγ hN k i (u t) (u t)) 2 μ := by
  let Q := hK.quadraticDualMomentCLM hsoft hγ hN k i
  let M' := ContinuousLinearMap.id ℝ (W K N) - spatialMacroPartCLM hK N
  let d (t : ℝ) := phaseCollisionNorm (M' (u t))
  let g (t : ℝ) := (spatialMacroCoefficientGradient (u t)).toReal
  have hm := M'.comp_memLp' hu
  have hd : MemLp d 2 μ := by
    apply hm.of_le_mul
      (continuous_phaseCollisionNorm.comp_aestronglyMeasurable hm.1) (c := 1)
    exact ae_of_all _ fun t => by
      change ‖d t‖ ≤ 1 * ‖M' (u t)‖
      have h : 0 ≤ d t := norm_nonneg _
      rw [Real.norm_of_nonneg h, one_mul]
      exact WithLp.norm_snd_le _ (M' (u t)).coordinates
  have hG : MemLp (g + d) 2 μ := (memLp_spatialMacroCoefficientGradient_toReal hu).add hd
  obtain ⟨C, hC, hBound⟩ := hK.exists_enorm_quadraticDualMomentCLM_self_le hsoft hγ hN i
  have hQm : AEStronglyMeasurable (fun t => Q (u t) (u t)) μ :=
    aestronglyMeasurable_bilin_diagonal Q hu.1
  refine hG.of_le_mul hQm (c := C.toReal * M) ?_
  filter_upwards [hM] with t ht
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top enorm_ne_top
    (ENNReal.add_ne_top.mpr ⟨spatialMacroCoefficientGradient_ne_top (u t), enorm_ne_top⟩)))
      (hBound (u t) k)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add
    (spatialMacroCoefficientGradient_ne_top (u t)) enorm_ne_top, toReal_enorm] at h
  change ‖Q (u t) (u t)‖ ≤ C.toReal * (‖(u t).toEnergy‖ * (g t + d t)) at h
  have ht' : 0 ≤ g t + d t := add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  calc
    _ ≤ C.toReal * (‖(u t).toEnergy‖ * (g t + d t)) := h
    _ = (C.toReal * ‖(u t).toEnergy‖) * (g t + d t) := (mul_assoc _ _ _).symm
    _ ≤ (C.toReal * M) * (g t + d t) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht ENNReal.toReal_nonneg) ht'
    _ = _ := congrArg ((C.toReal * M) * ·) (Real.norm_of_nonneg ht').symm

/-- The differentiated source of any locally bounded spatial solution is
square-integrable in time with values in spatial L². -/
theorem NonCutoff.IsPowerLawNonCutoff.memLp_spatialMomentSource
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {a : Fin 3 → ℕ} (ha : (∑ j, a j) < N) (i : MacroMomentIdx)
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) {M : ℝ}
    (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M) :
    MemLp (fun t => hK.spatialMomentSource hsoft hγ hN ha i (u t)) 2 μ := by
  unfold IsPowerLawNonCutoff.spatialMomentSource
  dsimp only
  apply MemLp.add
  · apply MemLp.add
    · exact ((spatialFluxDivergenceCLM (macroMomentDual i) ha).comp_memLp' hu).neg
    · exact (hK.linearizedSpatialMomentCLM hγ (macroMomentDual i)
        ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩).comp_memLp' hu
  · exact hK.memLp_quadraticDualMomentCLM_diagonal hsoft hγ hN _ i hu hM

end KineticTheory.Boltzmann
