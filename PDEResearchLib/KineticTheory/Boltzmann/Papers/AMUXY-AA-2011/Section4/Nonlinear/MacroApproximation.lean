import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroVelocityConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroTensorCoordinates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.MacroDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.ParticleForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroApproximation
/-! # Compact tensor approximation in the fixed-weight macroscopic graph -/
open Filter MeasureTheory MultiIndex PDEResLib
open scoped Distributions ENNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => 𝓢(V, ℝ)
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => FixedDissipation
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "U" => fun K n => PhaseDissipationSpace K (derivativeOrders n 0)
  (w ∘ (fun _ => 0))
local notation "∂" => schwartzVelocityDerivative
/-- The smooth lift records the separated position and velocity derivatives with exactly the weights
in the graph: the component `a` is `∑ᵢ ∂^α cᵢ(x) ⟨v⟩^p ∂^β ψᵢ(v)`. -/
private theorem fixedCore_macroExpansion_component_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ}
    (c ψ : HydroIdx 3 → S) (hc : ∀ i, HasCompactSupport (c i))
    (hψ : ∀ i, HasCompactSupport (ψ i)) (a : Ix (derivativeOrders n n)) :
    let f := compactMacroExpansion c ψ hc hψ
    let p := ℓ
    ((fixedDissipationCore hK n ℓ f).toEnergy.components a : Phase → ℝ) =ᵐ[volume]
      fun z => ∑ i, (∂ (spatialPartIndex a.val) (c i)) z.1 *
        (weightedSchwartzCLM p (∂ (velocityPartIndex a.val) (ψ i))) z.2 := by
  intro f p
  rw [fixedDissipationCore, IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
  have h := (smoothEnergyLinear_spec (derivativeOrders n n) (fun _ => ℓ) f).2 a
  refine h.trans (ae_of_all _ fun z => ?_)
  let fᵢ (i : HydroIdx 3) := compactPhaseTensor (c i) (ψ i) (hc i) (hψ i)
  have he : smoothCollisionCoreDerivative a.val f =
      ∑ i, smoothCollisionCoreDerivative a.val (fᵢ i) :=
    map_sum (smoothCollisionCoreDerivative a.val) fᵢ Finset.univ
  have hSum := congrArg (fun q : X => q.val z) he
  change phaseBracketMul p (smoothCollisionCoreDerivative a.val f) z = _
  change bracket z.2 ^ p * (smoothCollisionCoreDerivative a.val f).val z = _
  rw [hSum]
  simp only [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change bracket z.2 ^ p * smoothPhaseDerivatives (schwartzTensor (c i) (ψ i)) a.val z = _
  rw [smoothPhaseDerivatives_schwartzTensor, schwartzTensor_apply, weightedSchwartzCLM_apply]
  ring
/-- `L²` convergence of `∂^α cᵏ` to the coefficient derivative implies convergence of the `L²`
classes to `macroProfileCoefficient`. -/
private theorem macroCoefficient_L2_tendsto {K : CollisionKernel 3}
    {n : ℕ} (r : U K n) (a : Ix (derivativeOrders n n)) (i : HydroIdx 3) (c : ℕ → S)
    (hc : Tendsto (fun k => eLpNorm (fun x =>
      (∂ (spatialPartIndex a.val) (c k)) x - spatialMacroCoefficient r i (spatialPartIndex a.val) x)
        2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => (∂ (spatialPartIndex a.val) (c k)).toLp 2 volume) atTop
      (𝓝 (macroProfileCoefficient r.toEnergy a i)) := by
  let F (k : ℕ) := ∂ (spatialPartIndex a.val) (c k)
  let q := macroProfileCoefficient r.toEnergy a i
  have hq : (q : V → ℝ) =ᵐ[volume] spatialMacroCoefficient r i (spatialPartIndex a.val) :=
    spatialMomentCLM_apply_ae r _ (spatialPart_order_le a.property)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hNorm (k : ℕ) : ‖(F k).toLp 2 volume - q‖ =
      (eLpNorm (fun x => (F k) x - spatialMacroCoefficient r i (spatialPartIndex a.val) x)
        2 volume).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      (((F k).coeFn_toLp 2 volume).sub hq)))
  have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hc
  rw [ENNReal.toReal_zero] at h
  exact h.congr fun k => (hNorm k).symm
/-- The compact spatial and velocity approximations of the projected field converge together in the
mixed weighted graph to `weightedMacroPart u`. The convergence is checked coordinatewise with
`tendsto_graph_of_coordinates`. Each coordinate is a finite sum of tensors
(`macroTensor_component_eq`), and the tensor map is jointly continuous (`continuous_macroTensorLp`).
-/
theorem tendsto_fixedCore_macroExpansion
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ℓ : ℝ} (u : W K n ℓ)
    (hp : ∀ a ∈ (derivativeOrders n 0).indices, 0 ≤ ℓ)
    (c ψ : ℕ → HydroIdx 3 → S) (hc : ∀ k i, HasCompactSupport (c k i))
    (hψ : ∀ k i, HasCompactSupport (ψ k i))
    (hψ' : ∀ i, Tendsto (fun k => ψ k i) atTop (𝓝 (macroBasisSchwartz i)))
    (hc' : ∀ i a, order a ≤ n →
      Tendsto (fun k => eLpNorm (fun x => (∂ a (c k i)) x -
        spatialMacroCoefficient (spatialDissipationRestriction hK hp u) i a x) 2 volume)
        atTop (𝓝 0)) :
    Tendsto (fun k => fixedDissipationCore hK n ℓ (compactMacroExpansion (c k) (ψ k) (hc k) (hψ k)))
      atTop (𝓝 (weightedMacroPart hK hp u)) := by
  let r := spatialDissipationRestriction hK hp u
  let Uₙ (k : ℕ) := fixedDissipationCore hK n ℓ
    (compactMacroExpansion (c k) (ψ k) (hc k) (hψ k))
  let v := weightedMacroPart hK hp u
  have hLimit (a : Ix (derivativeOrders n n)) :
      Tendsto (fun k => (Uₙ k).toEnergy.components a) atTop (𝓝 (v.toEnergy.components a)) ∧
      Tendsto (fun k => (Uₙ k).coordinates.snd a) atTop (𝓝 (v.coordinates.snd a)) := by
    let p := ℓ
    let C (k : ℕ) (i : HydroIdx 3) := (∂ (spatialPartIndex a.val) (c k i)).toLp 2 volume
    let P (k : ℕ) (i : HydroIdx 3) := weightedSchwartzCLM p (∂ (velocityPartIndex a.val) (ψ k i))
    let Q := macroProfileCoefficient r.toEnergy a
    let Ψ := weightedMacroVelocityProfile p a.val
    have hψi (i : HydroIdx 3) : Tendsto (fun k => P k i) atTop (𝓝 (Ψ i)) := by
      have ht := ((weightedSchwartzCLM p).continuous.comp
        (continuous_schwartzVelocityDerivative (velocityPartIndex a.val))).tendsto
          (macroBasisSchwartz i)
      exact ht.comp (hψ' i)
    have hCi (i : HydroIdx 3) : Tendsto (fun k => C k i) atTop (𝓝 (Q i)) :=
      macroCoefficient_L2_tendsto r a i (fun k => c k i)
        (hc' i (spatialPartIndex a.val) (spatialPart_order_le a.property))
    have he (k : ℕ) : ((Uₙ k).toEnergy.components a : Phase → ℝ) =ᵐ[volume]
        fun z => ∑ i, C k i z.1 * P k i z.2 := by
      refine (fixedCore_macroExpansion_component_ae hK (c k) (ψ k) (hc k) (hψ k) a
        (ℓ := ℓ)).trans ?_
      exact (ae_all_iff.2 (fun i => Measure.quasiMeasurePreserving_fst.ae_eq
        ((∂ (spatialPartIndex a.val) (c k i)).coeFn_toLp 2 volume))).mono fun z hz =>
        Finset.sum_congr rfl fun i _ => congrArg (· * P k i z.2) (hz i).symm
    have hv : (v.toEnergy.components a : Phase → ℝ) =ᵐ[volume]
        fun z => ∑ i, Q i z.1 * Ψ i z.2 := by
      rw [← weightedMacroEnergy_toEnergy hK hp u]
      refine (weightedMacroEnergy_component_ae hK hp u.toEnergy a).trans ?_
      rw [← spatialDissipationRestriction_toEnergy hK hp u, macroProfileDerivative_eq_sum]
      refine ae_of_all _ fun z => ?_
      change bracket z.2 ^ p * (∑ i, Q i z.1 * macroVelocityProfile a.val i z.2) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [weightedMacroVelocityProfile_apply]; ring
    have hU (k : ℕ) := hK.macroTensor_component_eq (Uₙ k) a (C k) (P k) (he k)
    have hV := hK.macroTensor_component_eq v a Q Ψ hv
    let y := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
    have hE (i : HydroIdx 3) := (continuous_macroTensorLp.tendsto (Q i, y (Ψ i))).comp
      ((hCi i).prodMk_nhds ((y.continuous.tendsto _).comp (hψi i)))
    let b (v : S) := (hK.schwartzToVelocityDissipation v).val.snd
    have hB (i : HydroIdx 3) := (continuous_macroTensorLp.tendsto (Q i, b (Ψ i))).comp
      ((hCi i).prodMk_nhds ((hK.continuous_schwartzVelocityCollisionCoordinate.tendsto _).comp
        (hψi i)))
    rw [hV.1, hV.2]
    exact ⟨(tendsto_finsetSum Finset.univ fun i _ => hE i).congr (fun k => (hU k).1.symm),
      (tendsto_finsetSum Finset.univ fun i _ => hB i).congr (fun k => (hU k).2.symm)⟩
  exact tendsto_graph_of_coordinates (fun a => (hLimit a).1) (fun a => (hLimit a).2)
end KineticTheory.Boltzmann.AMUXY.AA
