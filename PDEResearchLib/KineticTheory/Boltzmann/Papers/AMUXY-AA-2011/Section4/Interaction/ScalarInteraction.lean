import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.InteractionForcing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.ScalarInteraction
/-! # Hard-potential macroscopic interaction estimate -/
open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace SchwartzMap
noncomputable section
open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
/-- The forcing `l + h` of a macroscopic row is in time `L²` along a time `L²` field of the
dissipation graph with bounded energy. This uses the bounds (6.5) and (6.6). -/
theorem memLp_hardMacroInteractionForcing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {μ : Measure ℝ} {u : ℝ → W K N} (hu : MemLp u 2 μ) {M : ℝ}
    (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M)
    {a : A} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) :
    MemLp (fun t => hardMacroInteractionForcing hK hhard hN ha i (u t)) 2 μ := by
  let F := (spatialFluxDivergenceCLM (macroMomentDual i) ha).comp (spatialMacroPartCLM hK N)
  let p (t : ℝ) := hardSpatialMomentSource hK hhard hN ha i (u t)
  have hp : MemLp p 2 μ := memLp_hardSpatialMomentSource hK hhard hN ha i hu hM
  have hF : MemLp (fun t => F (u t)) 2 μ := F.comp_memLp' hu
  refine (hF.add hp).ae_eq (ae_of_all _ fun t => ?_)
  exact (eq_add_of_sub_eq (hardMacroInteractionForcing_sub_source hK hhard hN ha i (u t))).symm
/-- The two scalar rows use the identity stress and differ only in
the Gaussian test extracting the relevant gradient. -/
theorem ae_integrated_scalarInteraction {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    {T ε : ℝ} (hε : 0 < ε) (u₀ : H N) (u : ℝ → W K N)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (hPrim : HardSpatialMomentPrimitives hK hhard hN T u₀ u)
    {a : A} (ha : (∑ j, a j) < N) (i : HydroIdx 3) (m : Fin 3 → MacroMomentIdx)
    (hFlux : ∀ (f : W K N) (j : Fin 3),
      spatialFluxDivergenceCLM (macroMomentDual (m j)) ha (spatialMacroPart hK f) =
        spatialMacroPolynomialGradient ha f.toEnergy i j) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let J (f : H N) := ∑ j, ⟪spatialEnergyMomentCLM (macroMomentDual (m j)) k f,
      spatialMacroPolynomialGradient ha f i j⟫
    let Y (f : H N) := ∑ j, ‖spatialMacroPolynomialGradient ha f i j‖ ^ 2
    let forcingSize (f : W K N) := ∑ j, ‖hardMacroInteractionForcing hK hhard hN ha (m j) f‖ ^ 2
    let B (f : H N) := ∑ j, ‖spatialMomentGradientCLM ha (macroMomentDual (m j)) j f‖ ^ 2
    let C (f : W K N) := ∑ _ : Fin 3, ‖spatialMacroPolynomialSource ha i f‖ ^ 2
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      J (u t).toEnergy - J u₀ + (1 / 2 : ℝ) * (∫ x in 0..t, Y (u x).toEnergy) ≤
        ∫ x in 0..t, (1 / 2 : ℝ) * forcingSize (u x) + (4 * ε)⁻¹ * B (u x).toEnergy + ε * C (u x)
          := by
  intro k J Y forcingSize B C
  let ψ (j : Fin 3) := macroMomentDual (m j)
  let P (j : Fin 3) (t : ℝ) := spatialEnergyMomentCLM (ψ j) k (u t).toEnergy
  let Q (_ : Fin 3) (t : ℝ) := spatialMacroPolynomialCLM k i (u t).toEnergy
  let p (j : Fin 3) (t : ℝ) := hardSpatialMomentSource hK hhard hN ha (m j) (u t)
  let q (_ : Fin 3) (t : ℝ) := spatialMacroPolynomialSource ha i (u t)
  let DP (j : Fin 3) (t : ℝ) := spatialMomentGradientCLM ha (ψ j) j (u t).toEnergy
  let DQ (j : Fin 3) (t : ℝ) := spatialMacroPolynomialGradient ha (u t).toEnergy i j
  let F (j : Fin 3) (t : ℝ) := hardMacroInteractionForcing hK hhard hN ha (m j) (u t)
  have hDP (j : Fin 3) : MemLp (DP j) 2 (volume.restrict (Ioo 0 T)) :=
    ((spatialMomentGradientCLM ha (ψ j) j).comp PhaseDissipationSpace.toEnergy).comp_memLp' hu
  have hDQ (j : Fin 3) : MemLp (DQ j) 2 (volume.restrict (Ioo 0 T)) := by
    let l : Ix (derivativeOrders N 0) :=
      ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem (spatialOrder_add_single_le
        ha j)⟩
    exact ((spatialMacroPolynomialCLM l i).comp PhaseDissipationSpace.toEnergy).comp_memLp' hu
  have hd (f : H N) (j : Fin 3) :
      HasWeakLineDeriv volume ⊤ (spatialMacroPolynomialCLM k i f : V → ℝ) (e j)
        (spatialMacroPolynomialGradient ha f i j : V → ℝ) :=
    hasWeakLineDeriv_spatialMacroPolynomialCLM f ha.le j (spatialOrder_add_single_le ha j) i
  have h := ae_integral_momentInteraction_row_energy hε e P Q p q DP DQ DQ F
    (fun j => spatialEnergyMomentCLM (ψ j) k u₀) (fun _ => spatialMacroPolynomialCLM k i u₀)
    (fun j => spatialMacroPolynomialGradient ha u₀ i j)
    (fun j => memLp_hardSpatialMomentSource hK hhard hN ha (m j) hu hM)
    (fun _ => (spatialMacroPolynomialSource ha i).comp_memLp' hu) hDP hDQ
    (fun j => memLp_hardMacroInteractionForcing hK hhard hN hu hM ha (m j))
    (fun j => hPrim.total a ha (m j)) (fun _ => hPrim.polynomial a ha i)
    (fun j => ae_of_all _ fun t =>
      ⟨hasWeakLineDeriv_spatialEnergyMomentCLM (u t).toEnergy (ψ j) ha.le j
        (spatialOrder_add_single_le ha j), hd (u t).toEnergy j⟩)
    (hd u₀)
    (ae_of_all _ fun t j => (hFlux (u t) j).symm.trans
      (hardMacroInteractionForcing_sub_source hK hhard hN ha (m j) (u t)).symm)
    (ae_of_all _ fun t => by simp only [real_inner_self_eq_norm_sq]; exact le_rfl)
  exact h
end KineticTheory.Boltzmann.AMUXY.AA
