import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.InteractionIntegrals
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.MomentumInteraction

/-!
# Integrated, summed estimates for the three interaction rows

This file proves, in integrated and summed form, the three estimates (a), (b), (c) in the proof of
Lemma 6.3 (pp. 994–995): the time increment of each interaction row plus half its macroscopic
gradient is bounded by a time integral of the row bound, which contains the source envelope, the
microscopic dissipation and an `ε`-multiple of the macroscopic gradient.

## Main results

* `spatialInteractionRowBound`: the time-dependent row bound.
* `ae_summed_scalarInteraction`: the density and temperature rows.
* `ae_summed_momentumInteraction`: the momentum stress row.
-/

open Filter MeasureTheory PDEResLib MultiIndex Set
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "J" => Fin 3 × Fin 3

/-- Time-dependent terms bounding all the differentiated interaction rows. -/
def spatialInteractionRowBound {K : CollisionKernel 3} {N : ℕ} (hN : 0 < N)
    (K₀ ε M : ℝ) (L : H N → ℝ) (f : W K N) : ℝ :=
  let D := spatialMicroscopicDissipation f
  let G := spatialMacroGradientSq hN f.toEnergy
  K₀ * interactionSourceEnvelope M f + (4 * ε)⁻¹ * (2 * L f.toEnergy + K₀ * D) +
    ε * (K₀ * (D + G))

/-- The row bound is integrable in time along a local solution. -/
private theorem integrableOn_spatialInteractionRowBound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (hN : 0 < N) {T : ℝ} {u : ℝ → W K N}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (K₀ ε M : ℝ) (L : H N → ℝ)
    (hL : IntegrableOn (fun t => L (u t).toEnergy) (Ioo 0 T)) :
    IntegrableOn (fun t => spatialInteractionRowBound hN K₀ ε M L (u t)) (Ioo 0 T) := by
  let hD := integrable_spatialMicroscopicDissipation hK hu
  let hG := integrableOn_spatialMacroGradientSq hN hu
  exact (((integrableOn_interactionSourceEnvelope hK hu M).const_mul K₀).add
    (((hL.const_mul 2).add (hD.const_mul K₀)).const_mul (4 * ε)⁻¹)).add
    (((hD.add hG).const_mul K₀).const_mul ε)

section

variable {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
  (hsoft : SoftPotential s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
  {N : ℕ} (hN : 3 ≤ N) (hN' : 0 < N) {T M ε : ℝ}
  (u₀ : H N) (u : ℝ → W K N) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
  (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
  (hPrim : SpatialMomentPrimitives hK hsoft hγ hN T u₀ u)

local notation "Ix" => InteractionIndex N
local notation "ha" => interactionIndex_lt hN'
local notation "ν" => volume.restrict (Ioo 0 T)

include hu hM hPrim in
/-- The density or temperature row, summed over `|α| ≤ N − 1`: the time increment of the scalar
interaction plus half the gradient of the coefficient is bounded by the integrated row bound. The
hypotheses are the forcing bound (6.6), the moment gradient bound (6.5) and the time-derivative
bound of step (d). -/
theorem ae_summed_scalarInteraction (hε : 0 < ε) (i : HydroIdx 3) (m : Fin 3 → MacroMomentIdx)
    (hFlux : ∀ (f : W K N) (a : Ix) (j : Fin 3),
      spatialFluxDivergenceCLM (macroMomentDual (m j)) (ha a) (spatialMacroPart hK f) =
        spatialMacroPolynomialGradient (ha a) f.toEnergy i j)
    {A B K₀ : ℝ} (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀)
    (hKA : (Fintype.card Ix : ℝ) * 3 * A ≤ K₀)
    (hKB : (Fintype.card Ix : ℝ) * 3 * B ≤ K₀)
    (L₀ : Ix → Fin 3 → H N → ℝ) (L : H N → ℝ)
    (hL : IntegrableOn (fun t => L (u t).toEnergy) (Ioo 0 T))
    (hL₀ : ∀ f, (∑ a, ∑ j, L₀ a j f) ≤ L f)
    (hF : ∀ (f : W K N) (a : Ix) (j : Fin 3),
      ‖hK.macroInteractionForcing hsoft hγ hN (ha a) (m j) f‖ ^ 2 ≤
        A * interactionSourceEnvelope ‖f.toEnergy‖ f)
    (hD : ∀ (f : W K N) (a : Ix) (j : Fin 3),
      ‖spatialMomentGradientCLM (ha a) (macroMomentDual (m j)) j f.toEnergy‖ ^ 2 ≤
        2 * L₀ a j f.toEnergy + B * spatialMicroscopicDissipation f)
    (hC : ∀ (f : W K N) (a : Ix), ‖spatialMacroPolynomialSource (ha a) i f‖ ^ 2 ≤
      A * (spatialMicroscopicDissipation f + spatialMacroGradientSq hN' f.toEnergy)) :
    ∀ᵐ t ∂ν,
      (∑ a : Ix, spatialScalarInteractionBilin (ha a) i m (u t).toEnergy (u t).toEnergy) -
        (∑ a : Ix, spatialScalarInteractionBilin (ha a) i m u₀ u₀) +
        (1 / 2 : ℝ) * (∫ x in 0..t, spatialMacroGradientRowSq hN' i (u x).toEnergy) ≤
      ∫ x in 0..t, spatialInteractionRowBound hN' K₀ ε M L (u x) := by
  let P (a : Ix) (f : H N) := spatialScalarInteractionBilin (ha a) i m f f
  let g (a : Ix) (j : Fin 3) (t : ℝ) := spatialMacroGradientCLM (ha a) i j (u t).toEnergy
  let f (a : Ix) (j : Fin 3) (t : ℝ) := hK.macroInteractionForcing hsoft hγ hN (ha a) (m j) (u t)
  let d (a : Ix) (j : Fin 3) (t : ℝ) :=
    spatialMomentGradientCLM (ha a) (macroMomentDual (m j)) j (u t).toEnergy
  let c (a : Ix) (_ : Fin 3) (t : ℝ) := spatialMacroPolynomialSource (ha a) i (u t)
  refine ae_sum_integratedInteractionRow (ε := ε) (fun a t => P a (u t).toEnergy) (fun a => P a u₀)
    (fun a t => ∑ j, ‖g a j t‖ ^ 2) (fun a t => ∑ j, ‖f a j t‖ ^ 2)
    (fun a t => ∑ j, ‖d a j t‖ ^ 2) (fun a t => ∑ j, ‖c a j t‖ ^ 2)
    (fun t => spatialInteractionRowBound hN' K₀ ε M L (u t))
    (fun a => integrableOn_sq_momentSum (g a) fun j =>
      ((spatialMacroGradientCLM (ha a) i j).comp PhaseDissipationSpace.toEnergy).comp_memLp' hu)
    (fun a => integrableOn_sq_momentSum (f a) fun j =>
      hK.memLp_macroInteractionForcing hsoft hγ hN hu hM (ha a) (m j))
    (fun a => integrableOn_sq_momentSum (d a) fun j =>
      ((spatialMomentGradientCLM (ha a) (macroMomentDual (m j)) j).comp
        PhaseDissipationSpace.toEnergy).comp_memLp' hu)
    (fun a => integrableOn_sq_momentSum (c a) fun _ =>
      (spatialMacroPolynomialSource (ha a) i).comp_memLp' hu)
    (integrableOn_spatialInteractionRowBound hK hN' hu K₀ ε M L hL) ?_ ?_
  · intro a
    simpa only [P, g, f, d, c, spatialMacroGradientCLM, spatialMacroPolynomialGradient,
      spatialScalarInteractionBilin_apply] using
      ae_integrated_scalarInteraction hK hsoft hγ hN hε u₀ u hu hM hPrim (ha a) i m
        (fun v j => hFlux v a j)
  · filter_upwards [hM] with t ht
    have hG : 0 ≤ spatialMacroGradientSq hN' (u t).toEnergy := by
      unfold spatialMacroGradientSq
      positivity
    have hMicro : 0 ≤ spatialMicroscopicDissipation (u t) := by
      unfold spatialMicroscopicDissipation
      positivity
    have h := sum_interactionComponentBounds
      (fun a j => ‖f a j t‖ ^ 2) (fun a j => ‖d a j t‖ ^ 2) (fun a j => ‖c a j t‖ ^ 2)
      (fun a j => L₀ a j (u t).toEnergy) hε (nonneg_interactionSourceEnvelope M (u t))
      hMicro (add_nonneg hMicro hG)
      (fun a j => (hF (u t) a j).trans (mul_le_mul_of_nonneg_left
        (interactionSourceEnvelope_mono_energy (u t) ht) hA))
      (hD (u t)) (fun a _ => hC (u t) a)
      (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hKA)
      (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hKB) hK₀
    exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hL₀ _) (by norm_num)) le_rfl)
      (by positivity))) le_rfl)

include hu hM hPrim in
/-- The momentum row, summed over `|α| ≤ N − 1`: the time increment of the stress interaction plus
half the squared momentum gradient is bounded by the integrated row bound. This is step (b) of the
proof of Lemma 6.3. -/
theorem ae_summed_momentumInteraction (hε : 0 < ε)
    {A B K₀ : ℝ} (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀)
    (hKA : (Fintype.card Ix : ℝ) * 9 * A ≤ K₀)
    (hKB : (Fintype.card Ix : ℝ) * 9 * B ≤ K₀)
    (hF : ∀ (f : W K N) (a : Ix) (j : J),
      ‖macroMomentumStressL2 (fun k => hK.macroInteractionForcing hsoft hγ hN (ha a) k f)
        j.1 j.2‖ ^ 2 ≤ A * interactionSourceEnvelope ‖f.toEnergy‖ f)
    (hD : ∀ (f : W K N) (a : Ix) (j : J),
      ‖macroMomentumStressL2 (fun k => spatialMomentGradientCLM (ha a) (macroMomentDual k)
        j.2 f.toEnergy) j.1 j.2‖ ^ 2 ≤ B * spatialMicroscopicDissipation f)
    (hC : ∀ (f : W K N) (a : Ix) (j : J), ‖spatialMacroPolynomialSource (ha a) (.mom j.1) f‖ ^ 2 ≤
      A * (spatialMicroscopicDissipation f + spatialMacroGradientSq hN' f.toEnergy)) :
    ∀ᵐ t ∂ν,
      (∑ a : Ix, spatialMomentumInteractionBilin (ha a) (u t).toEnergy (u t).toEnergy) -
        (∑ a : Ix, spatialMomentumInteractionBilin (ha a) u₀ u₀) +
        (1 / 2 : ℝ) * (∫ x in 0..t, spatialMacroMomentumGradientSq hN' (u x).toEnergy) ≤
      ∫ x in 0..t, spatialInteractionRowBound hN' K₀ ε M (fun _ => 0) (u x) := by
  let P (a : Ix) (f : H N) := spatialMomentumInteractionBilin (ha a) f f
  let g (a : Ix) (j : J) (t : ℝ) := spatialMacroGradientCLM (ha a) (.mom j.1) j.2 (u t).toEnergy
  let f (a : Ix) (j : J) (t : ℝ) := macroMomentumStressL2
    (fun k => hK.macroInteractionForcing hsoft hγ hN (ha a) k (u t)) j.1 j.2
  let d (a : Ix) (j : J) (t : ℝ) := macroMomentumStressL2
    (fun k => spatialMomentGradientCLM (ha a) (macroMomentDual k) j.2 (u t).toEnergy) j.1 j.2
  let c (a : Ix) (j : J) (t : ℝ) := spatialMacroPolynomialSource (ha a) (.mom j.1) (u t)
  refine ae_sum_integratedInteractionRow (ε := ε) (fun a t => P a (u t).toEnergy) (fun a => P a u₀)
    (fun a t => ∑ j, ‖g a j t‖ ^ 2) (fun a t => ∑ j, ‖f a j t‖ ^ 2)
    (fun a t => ∑ j, ‖d a j t‖ ^ 2) (fun a t => ∑ j, ‖c a j t‖ ^ 2)
    (fun t => spatialInteractionRowBound hN' K₀ ε M (fun _ => 0) (u t))
    (fun a => integrableOn_sq_momentSum (g a) fun j =>
      ((spatialMacroGradientCLM (ha a) (.mom j.1) j.2).comp
        PhaseDissipationSpace.toEnergy).comp_memLp' hu)
    (fun a => integrableOn_sq_momentSum (f a) fun j => memLp_macroMomentumStressL2
      (fun k => hK.memLp_macroInteractionForcing hsoft hγ hN hu hM (ha a) k) j.1 j.2)
    (fun a => integrableOn_sq_momentSum (d a) fun j => memLp_macroMomentumStressL2
      (fun k => ((spatialMomentGradientCLM (ha a) (macroMomentDual k) j.2).comp
        PhaseDissipationSpace.toEnergy).comp_memLp' hu) j.1 j.2)
    (fun a => integrableOn_sq_momentSum (c a) fun j =>
      (spatialMacroPolynomialSource (ha a) (.mom j.1)).comp_memLp' hu)
    (integrableOn_spatialInteractionRowBound hK hN' hu K₀ ε M (fun _ => 0) (integrable_zero ℝ ℝ
      _)) ?_ ?_
  · intro a
    simpa only [P, g, f, d, c, spatialMacroGradientCLM, spatialMacroPolynomialGradient,
      spatialMomentumInteractionBilin_apply] using
      ae_integrated_momentumInteraction hK hsoft hγ hN hε u₀ u hu hM hPrim (ha a)
  · filter_upwards [hM] with t ht
    have hG : 0 ≤ spatialMacroGradientSq hN' (u t).toEnergy := by
      unfold spatialMacroGradientSq
      positivity
    have hMicro : 0 ≤ spatialMicroscopicDissipation (u t) := by
      unfold spatialMicroscopicDissipation
      positivity
    have h := sum_interactionComponentBounds
      (fun a j => ‖f a j t‖ ^ 2) (fun a j => ‖d a j t‖ ^ 2) (fun a j => ‖c a j t‖ ^ 2)
      (fun _ _ => 0) hε (nonneg_interactionSourceEnvelope M (u t)) hMicro (add_nonneg hMicro hG)
      (fun a j => (hF (u t) a j).trans (mul_le_mul_of_nonneg_left
        (interactionSourceEnvelope_mono_energy (u t) ht) hA))
      (fun a j => by simpa only [mul_zero, zero_add] using hD (u t) a j) (hC (u t))
      (by simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_mul,
        show (3 : ℝ) * 3 = 9 by norm_num] using hKA)
      (by simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_mul,
        show (3 : ℝ) * 3 = 9 by norm_num] using hKB)
      hK₀
    simpa only [spatialInteractionRowBound, Finset.sum_const_zero] using h

end

end KineticTheory.Boltzmann.AMUXY.JFA
