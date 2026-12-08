import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.ScalarInteraction

/-!
# The momentum row of the interaction estimate

Step (b) of the proof of Lemma 6.3 (p. 995) uses the rows `v_i² μ^{1/2}` and `v_i v_j μ^{1/2}` of
the macroscopic system (6.3) to express `Δ_x ∂^α b_i + ∂_i² ∂^α b_i` through `r, l, h` and the time
derivative of `c`. In the formalization the stress combination of the momentum moments is paired
with the gradient of `b`; the time derivative of the temperature cancels in this combination, and
the pairing controls all nine weak derivatives `∂_{xⱼ} bᵢ`.

## Main results

* `ae_integrated_momentumInteraction`: the integrated momentum row.
-/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "J" => Fin 3 × Fin 3
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)

/-- The time derivative of the temperature cancels before the momentum
stress is paired with the gradient. The stress pairing controls the
nine weak derivatives of the momentum. -/
theorem ae_integrated_momentumInteraction {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {T ε : ℝ} (hε : 0 < ε) (u₀ : H N) (u : ℝ → W K N)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (hPrim : SpatialMomentPrimitives hK hsoft hγ hN T u₀ u)
    {a : A} (ha : (∑ j, a j) < N) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let g (f : H N) (j : J) := spatialMacroPolynomialGradient ha f (.mom j.1) j.2
    let m (f : H N) := fun i => spatialEnergyMomentCLM (macroMomentDual i) k f
    let interaction (f : H N) := ∑ j : J, ⟪macroMomentumStressL2 (m f) j.1 j.2, g f j⟫
    let dissipation (f : H N) := ∑ j : J, ‖g f j‖ ^ 2
    let force (f : W K N) := ∑ j : J,
      ‖macroMomentumStressL2 (fun i => hK.macroInteractionForcing hsoft hγ hN ha i f) j.1 j.2‖ ^ 2
    let momentGradient (f : H N) := ∑ j : J,
      ‖macroMomentumStressL2 (fun i => spatialMomentGradientCLM ha (macroMomentDual i) j.2 f)
        j.1 j.2‖ ^ 2
    let timeMacro (f : W K N) := ∑ j : J, ‖spatialMacroPolynomialSource ha (.mom j.1) f‖ ^ 2
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      interaction (u t).toEnergy - interaction u₀ +
        (1 / 2 : ℝ) * (∫ x in 0..t, dissipation (u x).toEnergy) ≤
      ∫ x in 0..t, (1 / 2 : ℝ) * force (u x) +
        (4 * ε)⁻¹ * momentGradient (u x).toEnergy + ε * timeMacro (u x) := by
  intro k g m interaction dissipation force momentGradient timeMacro
  let ψ := macroMomentDual
  let stress (r : MacroMomentIdx → Z) (j : J) := macroMomentumStressL2 r j.1 j.2
  let P (j : J) (t : ℝ) := stress (m (u t).toEnergy) j
  let Q (j : J) (t : ℝ) := spatialMacroPolynomialCLM k (.mom j.1) (u t).toEnergy
  let p (j : J) (t : ℝ) := stress (fun i => hK.spatialMomentSource hsoft hγ hN ha i (u t)) j
  let q (j : J) (t : ℝ) := spatialMacroPolynomialSource ha (.mom j.1) (u t)
  let DP (j : J) (t : ℝ) := stress (fun i => spatialMomentGradientCLM ha (ψ i) j.2 (u t).toEnergy) j
  let DQ (j : J) (t : ℝ) := g (u t).toEnergy j
  let F (j : J) (t : ℝ) := stress (fun i => hK.macroInteractionForcing hsoft hγ hN ha i (u t)) j
  let S (j : J) (t : ℝ) := stress (fun i =>
    spatialFluxDivergenceCLM (ψ i) ha (spatialMacroPart hK (u t))) j
  let ν := volume.restrict (Ioo 0 T)
  have hp₀ (i : MacroMomentIdx) : MemLp (fun t => hK.spatialMomentSource hsoft hγ hN ha i (u t))
    2 ν :=
    hK.memLp_spatialMomentSource hsoft hγ hN ha i hu hM
  have hDP (j : J) : MemLp (DP j) 2 ν :=
    memLp_macroMomentumStressL2 (fun i =>
      ((spatialMomentGradientCLM ha (ψ i) j.2).comp PhaseDissipationSpace.toEnergy).comp_memLp' hu)
        j.1 j.2
  have hDQ (j : J) : MemLp (DQ j) 2 ν := by
    let l : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex (a + Pi.single j.2 1),
      momentSpatialIndex_mem (spatialOrder_add_single_le ha j.2)⟩
    exact ((spatialMacroPolynomialCLM l (.mom j.1)).comp
      PhaseDissipationSpace.toEnergy).comp_memLp' hu
  have hd (f : H N) (j : J) :
      HasWeakLineDeriv volume ⊤ (spatialMacroPolynomialCLM k (.mom j.1) f : V → ℝ) (e j.2)
        (g f j : V → ℝ) :=
    hasWeakLineDeriv_spatialMacroPolynomialCLM f ha.le j.2 (spatialOrder_add_single_le ha j.2)
      (.mom j.1)
  have hP (j : J) : ∀ᵐ t ∂ν, P j t = stress (m u₀) j + ∫ τ in 0..t, p j τ :=
    ae_macroMomentumStressL2_primitive j.1 j.2 hp₀ (fun i => hPrim.total a ha i)
  have he (t : ℝ) (j : J) : S j t = F j t - p j t := by
    change macroMomentumStressL2 _ j.1 j.2 = macroMomentumStressL2 _ j.1 j.2 -
      macroMomentumStressL2 _ j.1 j.2
    rw [← macroMomentumStressL2_sub]
    exact congrArg (fun r => macroMomentumStressL2 r j.1 j.2) (funext fun i =>
      (hK.macroInteractionForcing_sub_source hsoft hγ hN ha i (u t)).symm)
  have hS (t : ℝ) : (∑ j : J, ‖DQ j t‖ ^ 2) ≤ ∑ j : J, ⟪S j t, DQ j t⟫ := by
    simp only [Fintype.sum_prod_type]
    exact sum_inner_spatialFluxDivergenceCLM_macro_momentum hK (u t) ha
  exact ae_integral_momentInteraction_row_energy hε (fun j : J => e j.2) P Q p q DP DQ S F
    (stress (m u₀)) (fun j => spatialMacroPolynomialCLM k (.mom j.1) u₀) (g u₀)
    (fun j => memLp_macroMomentumStressL2 hp₀ j.1 j.2)
    (fun j => (spatialMacroPolynomialSource ha (.mom j.1)).comp_memLp' hu)
    hDP hDQ (fun j => memLp_macroMomentumStressL2
      (fun i => hK.memLp_macroInteractionForcing hsoft hγ hN hu hM ha i) j.1 j.2)
    hP (fun j => hPrim.polynomial a ha (.mom j.1))
    (fun j => ae_of_all _ fun t => ⟨hasWeakLineDeriv_macroMomentumStressL2
      (fun i => hasWeakLineDeriv_spatialEnergyMomentCLM (u t).toEnergy (ψ i) ha.le j.2
        (spatialOrder_add_single_le ha j.2)) j.1 j.2, hd (u t).toEnergy j⟩)
    (hd u₀) (ae_of_all _ he) (ae_of_all _ hS)

end KineticTheory.Boltzmann.AMUXY.JFA
