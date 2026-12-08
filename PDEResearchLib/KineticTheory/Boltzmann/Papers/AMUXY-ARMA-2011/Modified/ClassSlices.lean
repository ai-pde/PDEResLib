import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Extension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.SobolevUpper

/-! # Collision-form domains of the paper's Gaussian solution slices -/

open Filter MeasureTheory PDEResLib Set TemperedDistribution
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- The velocity test representing a real L² function in a weighted
space has the weighted L² representative needed for the collision norm. -/
theorem weightedSobolevToL2_ae_of_real_repr {a w : ℝ} (ha : 0 ≤ a)
    {u : L²} {U : Hᵣ a w}
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume)
      : 𝓢'(V, ℂ))) :
    (JFA.weightedSobolevToL2 (ℓ := w) ha U.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ w * u v : ℝ) : ℂ) := by
  have he : smulLeftCLM ℂ (bracketWeight w)
      ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) =
      ((JFA.weightedSobolevToL2 (ℓ := w) ha U.1 : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
    rw [← hU]
    unfold JFA.weightedSobolevToL2
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, WeightedBesselPotentialSpace.toBesselₗᵢ_apply,
      BesselPotentialSpace.coe_toL2, WeightedBesselPotentialSpace.toDistribution_toBessel]
  filter_upwards [ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq
    (hasTemperateGrowth_bracketWeight w) he, LpComplexification.coeFn_ofRealLp u] with v hv hu
  simp only [hv, hu, bracketWeight_eq, smul_eq_mul, Complex.ofReal_mul]

/-- A Gaussian-conjugated velocity slice with Sobolev order at least s
has finite difference energy against every measurable L² background. -/
theorem exists_gaussianSlice_collisionDomain
    {K : CollisionKernel 3} {s γ ρ κ T ρ₀ a : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hδ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (hρ : ρ < ρ₀) (ha : s ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ (f : PhaseSpace 3 3 → ℝ) (x : V)
      (N : ℝ),
      Measurable f → VelocitySobolevBound a (gaussianWeightedSlice ρ₀ f x) N →
      let h := gaussianWeightedSlice (ρ - κ * t) f x
      MemLp h 2 (volume : Measure V) ∧ nonIsotropicEnergy K h ≠ ⊤ ∧
      ∀ {g : V → ℝ}, MemLp g 2 (volume : Measure V) →
        collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |g v|) h ≤
          C * eLpNorm g 2 volume * nonIsotropicEnergy K h := by
  obtain ⟨C, hC, hD⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hδ hκ hT
  obtain ⟨B, hB, hnorm⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  refine ⟨C, hC, ?_⟩
  intro t ht f x N hf hN h
  have hr : ρ - κ * t < ρ₀ := (sub_le_self _ (mul_nonneg hκ ht.1)).trans_lt hρ
  obtain ⟨A, hA, hlift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice (ρ := ρ - κ * t)
    ha hr (s + γ / 2)
  obtain ⟨u, U, hu, hU, _⟩ := hlift hN
  have hh : Measurable h := by unfold h gaussianWeightedSlice bracket; fun_prop
  have h₂ : MemLp h 2 (volume : Measure V) := (Lp.memLp u).ae_eq hu
  have hre := weightedSobolevToL2_ae_of_real_repr hK.s_pos.le hU
  have hU' : (JFA.weightedSobolevToL2 hK.s_pos.le U.1 : V → ℂ) =ᵐ[volume]
      fun v => ((bracket v ^ (s + γ / 2) * h v : ℝ) : ℂ) :=
    hre.trans (hu.mono fun v hv => congrArg
      (fun z : ℝ => ((bracket v ^ (s + γ / 2) * z : ℝ) : ℂ)) hv)
  have hE : nonIsotropicEnergy K h ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hnorm hh U hU')
  exact ⟨h₂, hE, fun {g} hg => hD t ht.2 hg hh hE⟩

/-- The slice bounds of either paper class give finite collision energy
and an angular limit for every compact smooth velocity test. -/
theorem ae_gaussianSlice_collisionDomain_and_cutoff
    {K : CollisionKernel 3} {s γ ρ κ T ρ₀ a : ℝ} {F : ℝ → PhaseSpace 3 3 → ℝ}
    {N : ℝ → ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hδ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (hρ : ρ < ρ₀) (ha : s ≤ a)
    (hF : Measurable (fun y : ℝ × PhaseSpace 3 3 => F y.1 y.2))
    (hN : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound a (gaussianWeightedSlice ρ₀ (F t) x) (N t)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      let f := gaussianWeightedSlice (ρ - κ * t) (F t) x
      MemLp f 2 (volume : Measure V) ∧ nonIsotropicEnergy K f ≠ ⊤ ∧
      (∀ {g : V → ℝ}, MemLp g 2 (volume : Measure V) →
        collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |g v|) f ≤
          C * eLpNorm g 2 volume * nonIsotropicEnergy K f) ∧
      ∀ (h : S), HasCompactSupport (h : V → ℝ) → ∃ q : ℝ,
        Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f f h)
          (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨C, hC, hD⟩ := exists_gaussianSlice_collisionDomain hK hδ hκ hT hρ ha
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  filter_upwards [ht] with x hx
  have ht₀ : t ∈ Icc 0 T := ⟨ht'.1.le, ht'.2.le⟩
  let f := gaussianWeightedSlice (ρ - κ * t) (F t) x
  have hF' : Measurable (F t) :=
    hF.comp (measurable_const.prodMk (measurable_id : Measurable (id : PhaseSpace 3 3 → _)))
  have hf : Measurable f := by unfold f gaussianWeightedSlice bracket; fun_prop
  obtain ⟨hf₂, hE, hd⟩ := hD t ht₀ (F t) x (N t) hF' hx
  have ht₁ : 0 < ρ - κ * t :=
    hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht₀.2 hκ) ρ)
  exact ⟨hf₂, hE, hd, fun h hc =>
    exists_tendsto_modifiedCutoffWeakCollision_of_memLp_compact hK ht₁ hf hf hf₂ hf₂ h hc⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
