import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.SpatialInteractionFunctional
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.InteractionSquareBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.IntegratedRowSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.MicroscopicEstimate

/-!
# Integrability and source envelopes for the interaction rows

The interaction estimate is proved in integrated form on a local solution interval. This file
collects the time integrability of the terms that appear: squared moments, squared macroscopic
gradients for each of the three hydrodynamic rows, and an envelope `D_micro + M² D_N` that bounds
all quadratic sources when the energy norm is at most `M`. This envelope is the integrated form of
`A₁² + A₂² ≲ ‖g₂‖²_{X^N} + E_N D_N` in the proof of Lemma 6.3.

## Main results

* `integrableOn_spatialMacroGradientSq`: integrability of the squared macroscopic gradient.
* `interactionSourceEnvelope`, `interactionSourceEnvelope_mono_energy`: the source envelope.
* `spatialMacroGradientRowSq`, `spatialMacroMomentumGradientSq`, `spatialMacroGradientSq_eq_rows`:
  the gradient split into the density, momentum and temperature rows.
-/

open Filter MeasureTheory PDEResLib MultiIndex Set
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "I" => HydroIdx 3
local notation "J" => Fin 3 × Fin 3

/-- A finite sum of squared norms of time `L²` fields is integrable. -/
theorem integrableOn_sq_momentSum {ι : Type*} [Fintype ι] {T : ℝ}
    (f : ι → ℝ → Z) (hf : ∀ i, MemLp (f i) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => ∑ i, ‖f i t‖ ^ 2) (Ioo 0 T) :=
  integrable_finsetSum _ (fun i _ => (hf i).norm.integrable_sq)

/-- The squared macroscopic gradient is integrable on every local
solution interval. -/
theorem integrableOn_spatialMacroGradientSq {K : CollisionKernel 3} {N : ℕ}
    (hN : 0 < N) {T : ℝ} {u : ℝ → W K N}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => spatialMacroGradientSq hN (u t).toEnergy) (Ioo 0 T) := by
  unfold spatialMacroGradientSq
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro i _
  exact integrableOn_sq_momentSum _ fun j =>
    ((spatialMacroGradientCLM (interactionIndex_lt hN a) i j).comp
      PhaseDissipationSpace.toEnergy).comp_memLp' hu

/-- The summed squared gradients of one scalar coefficient are nonnegative. -/
theorem sum_scalarInteractionGradientSq {N : ℕ} (hN : 0 < N) (f : H N) (i : I) :
    0 ≤ ∑ a : InteractionIndex N, ∑ j, ‖spatialMacroPolynomialGradient (interactionIndex_lt hN a)
      f i j‖ ^ 2 := by positivity

/-- The envelope for all quadratic-source norms on an interval where
the energy norm is bounded by M. -/
def interactionSourceEnvelope {K : CollisionKernel 3} {N : ℕ} (M : ℝ) (u : W K N) : ℝ :=
  spatialMicroscopicDissipation u + M ^ 2 * spatialMacroMicroDissipation u

/-- The source envelope is nonnegative. -/
theorem nonneg_interactionSourceEnvelope {K : CollisionKernel 3} {N : ℕ} (M : ℝ) (u : W K N) :
    0 ≤ interactionSourceEnvelope M u := by
  unfold interactionSourceEnvelope spatialMacroMicroDissipation spatialMicroscopicDissipation
  positivity

/-- If `‖u‖_H ≤ M`, then `D_micro(u) + ‖u‖²_H D_N(u)` is bounded by the envelope with parameter `M`.
-/
theorem interactionSourceEnvelope_mono_energy {K : CollisionKernel 3} {N : ℕ}
    {M : ℝ} (u : W K N) (hM : ‖u.toEnergy‖ ≤ M) :
    spatialMicroscopicDissipation u + ‖u.toEnergy‖ ^ 2 * spatialMacroMicroDissipation u ≤
      interactionSourceEnvelope M u := by
  have hD : 0 ≤ spatialMacroMicroDissipation u := by
    unfold spatialMacroMicroDissipation spatialMicroscopicDissipation
    positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hM 2) hD)


/-- The source envelope is integrable in time along a time `L²` field of the dissipation graph. -/
theorem integrableOn_interactionSourceEnvelope {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} {T : ℝ} {u : ℝ → W K N}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (M : ℝ) :
    IntegrableOn (fun t => interactionSourceEnvelope M (u t)) (Ioo 0 T) :=
  (integrable_spatialMicroscopicDissipation hK hu).add
    ((integrable_spatialMacroMicroDissipation hK hu).const_mul _)

/-- Squared gradient of one physical coefficient, summed over spatial orders. -/
def spatialMacroGradientRowSq {N : ℕ} (hN : 0 < N) (i : I) (f : H N) : ℝ :=
  ∑ a : InteractionIndex N, ∑ j, ‖spatialMacroPolynomialGradient (interactionIndex_lt hN a)
    f i j‖ ^ 2

/-- The squared gradient row of one scalar coefficient is integrable in time. -/
theorem integrableOn_spatialMacroGradientRowSq {K : CollisionKernel 3} {N : ℕ} (hN : 0 < N)
    {T : ℝ} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (i : I) :
    IntegrableOn (fun t => spatialMacroGradientRowSq hN i (u t).toEnergy) (Ioo 0 T) :=
  integrable_finsetSum _ fun a _ => integrableOn_sq_momentSum _ fun j =>
    ((spatialMacroGradientCLM (interactionIndex_lt hN a) i j).comp
      PhaseDissipationSpace.toEnergy).comp_memLp' hu

/-- Momentum contributes all nine gradients. -/
def spatialMacroMomentumGradientSq {N : ℕ} (hN : 0 < N) (f : H N) : ℝ :=
  ∑ a : InteractionIndex N, ∑ j : J,
    ‖spatialMacroPolynomialGradient (interactionIndex_lt hN a) f (.mom j.1) j.2‖ ^ 2

/-- The squared momentum gradient is integrable in time. -/
theorem integrableOn_spatialMacroMomentumGradientSq {K : CollisionKernel 3} {N : ℕ} (hN : 0 < N)
    {T : ℝ} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t => spatialMacroMomentumGradientSq hN (u t).toEnergy) (Ioo 0 T) :=
  integrable_finsetSum _ fun a _ => integrableOn_sq_momentSum _ fun j =>
    ((spatialMacroGradientCLM (interactionIndex_lt hN a) (.mom j.1) j.2).comp
      PhaseDissipationSpace.toEnergy).comp_memLp' hu

/-- The squared macroscopic gradient is the sum of the density, momentum and temperature rows. -/
theorem spatialMacroGradientSq_eq_rows {N : ℕ} (hN : 0 < N) (u : H N) :
    spatialMacroGradientSq hN u = spatialMacroGradientRowSq hN .mass u +
      spatialMacroMomentumGradientSq hN u + spatialMacroGradientRowSq hN .energy u := by
  simp only [spatialMacroGradientSq, spatialMacroGradientRowSq, spatialMacroMomentumGradientSq,
    HydroIdx.sum_eq, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- The diagonal momentum gradients `∂_{xⱼ} bⱼ` are part of the full momentum gradient. -/
theorem sum_diagonal_macroMomentumGradientSq_le {N : ℕ} (hN : 0 < N) (u : H N) :
    (∑ a : InteractionIndex N, ∑ j, ‖spatialMacroPolynomialGradient (interactionIndex_lt hN a)
      u (.mom j) j‖ ^ 2) ≤ spatialMacroMomentumGradientSq hN u := by
  simp only [spatialMacroMomentumGradientSq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ =>
    Finset.single_le_sum (f := fun k => ‖spatialMacroPolynomialGradient
      (interactionIndex_lt hN a) u (.mom j) k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end KineticTheory.Boltzmann.AMUXY.JFA
