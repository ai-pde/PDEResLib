import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».FunctionClasses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Gaussian
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication

/-! # Real weighted Sobolev representatives of Gaussian velocity slices -/

open MeasureTheory PDEResLib Set TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- The multiplier bound on velocity slices with the Fourier integral constant displayed. -/
theorem weightedVelocitySobolev_of_schwartz_mul (ψ : S) (a w : ℝ) :
    let χ := (weightedSchwartzCLM w ψ).postcompCLM Complex.ofRealCLM
    let C := 2 ^ (|a| / 2) * ∫ ζ : V, (1 + ‖ζ‖ ^ 2) ^ (|a| / 2) * ‖𝓕 (χ : V → ℂ) ζ‖
    ∀ {f : V → ℝ} {N : ℝ}, VelocitySobolevBound a f N →
      ∃ u : L², ∃ U : Hᵣ a w,
        (u : V → ℝ) =ᵐ[volume] (fun v => ψ v * f v) ∧
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
        ‖U‖ ≤ C * N := by
  intro χ C
  have hC : 0 ≤ C :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  intro f N hf
  obtain ⟨u, hu, hs, hn⟩ := hf
  let p : Lp ℂ 2 (volume : Measure V) := LpComplexification.ofRealLp u
  let φ := ψ.postcompCLM Complex.ofRealCLM
  have hφ (v : V) : φ v = (ψ v : ℂ) := rfl
  have hχ : (bracketWeight w : V → ℂ) * (φ : V → ℂ) = χ := by
    funext v
    simp only [Pi.mul_apply, hφ, bracketWeight_eq, χ, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, weightedSchwartzCLM_apply, Complex.ofReal_mul]
  have hm : MemLp (fun v => ψ v * u v) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun v => ψ v * u v) :=
      ψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
    refine ((Lp.memLp u).const_smul (SchwartzMap.seminorm ℝ 0 0 ψ)).of_le hmeas ?_
    exact ae_of_all _ fun v => by
      change ‖ψ v * u v‖ ≤ ‖(SchwartzMap.seminorm ℝ 0 0 ψ) * u v‖
      have hS : 0 ≤ SchwartzMap.seminorm ℝ 0 0 ψ := apply_nonneg _ _
      simp only [norm_mul, Real.norm_of_nonneg hS]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ ψ v) (norm_nonneg _)
  let u' := hm.toLp _
  let p' : Lp ℂ 2 (volume : Measure V) := LpComplexification.ofRealLp u'
  have hu' : (u' : V → ℝ) =ᵐ[volume] fun v => ψ v * f v :=
    hm.coeFn_toLp.trans (hu.mono fun v hv => congrArg (fun y => ψ v * y) hv)
  have he : smulLeftCLM ℂ (φ : V → ℂ) (p : 𝓢'(V, ℂ)) = (p' : 𝓢'(V, ℂ)) := by
    apply smulLeftCLM_toTemperedDistribution_eq_of_ae_eq φ.hasTemperateGrowth
    filter_upwards [LpComplexification.coeFn_ofRealLp u',
      LpComplexification.coeFn_ofRealLp u, hm.coeFn_toLp] with v hv' hv hv₀
    have hv₁ : u' v = ψ v * u v := hv₀
    simp only [p', p, hv', hv, hφ, hv₁, smul_eq_mul, Complex.ofReal_mul]
  have hWeighted : smulLeftCLM ℂ (bracketWeight w) (p' : 𝓢'(V, ℂ)) =
      smulLeftCLM ℂ (χ : V → ℂ) (p : 𝓢'(V, ℂ)) := by
    rw [← he, smulLeftCLM_smulLeftCLM_apply φ.hasTemperateGrowth
      (hasTemperateGrowth_bracketWeight _), mul_comm (φ : V → ℂ), hχ]
  have hmem : MemWeightedSobolev a w 2 (p' : 𝓢'(V, ℂ)) := by
    rw [memWeightedSobolev_iff, hWeighted]
    exact BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz χ hs
  let B := WeightedBesselPotentialSpace.ofMemWeightedSobolev hmem
  have hreal : B.toDistribution.IsReal := by
    rw [WeightedBesselPotentialSpace.toDistribution_ofMemWeightedSobolev,
      TemperedDistribution.isReal_lp_iff]
    filter_upwards [LpComplexification.coeFn_ofRealLp u'] with v hv
    simp [p', hv]
  refine ⟨u', ⟨B, hreal⟩, hu', rfl, ?_⟩
  have hB : WeightedBesselPotentialSpace.toBessel B =
      BesselPotentialSpace.ofMemSobolev
        (BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz χ hs) :=
    BesselPotentialSpace.ext (by
      rw [WeightedBesselPotentialSpace.toDistribution_toBessel,
        WeightedBesselPotentialSpace.toDistribution_ofMemWeightedSobolev,
        BesselPotentialSpace.toDistribution_ofMemSobolev, hWeighted])
  change ‖B‖ ≤ C * N
  rw [WeightedBesselPotentialSpace.norm_def, hB]
  exact (BesselPotentialSpace.norm_ofMemSobolev_smulLeftCLM_schwartz_le χ hs).trans
    (mul_le_mul_of_nonneg_left hn hC)

/-- A real Schwartz coefficient sends each velocity slice to a real
weighted Sobolev representative, with the same velocity order. -/
theorem exists_weightedVelocitySobolev_of_schwartz_mul (ψ : S) (a w : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : V → ℝ} {N : ℝ}, VelocitySobolevBound a f N →
      ∃ u : L², ∃ U : Hᵣ a w,
        (u : V → ℝ) =ᵐ[volume] (fun v => ψ v * f v) ∧
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
        ‖U‖ ≤ C * N := by
  refine ⟨_, ?_, @weightedVelocitySobolev_of_schwartz_mul ψ a w⟩
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- Lowering the velocity order keeps the same uniform slice bound. -/
theorem VelocitySobolevBound.mono_order {a b N : ℝ} {f : V → ℝ}
    (hf : VelocitySobolevBound b f N) (hab : a ≤ b) : VelocitySobolevBound a f N := by
  obtain ⟨u, hu, hb, hN⟩ := hf
  let ha := MemSobolev.mono hab hb
  refine ⟨u, hu, ha, ?_⟩
  refine le_trans ?_ hN
  apply BesselPotentialSpace.norm_le_norm_of_le hab
  simp only [BesselPotentialSpace.toDistribution_ofMemSobolev]

/-- Reducing the Gaussian exponent by a positive margin supplies every
polynomial velocity weight required by the collision form. -/
theorem exists_weightedVelocitySobolev_of_gaussianSlice
    {a b ρ ρ₀ : ℝ} (hab : a ≤ b) (hρ : ρ < ρ₀) (w : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : PhaseSpace 3 3 → ℝ} {x : V} {N : ℝ},
      VelocitySobolevBound b (gaussianWeightedSlice ρ₀ f x) N →
      ∃ u : L², ∃ U : Hᵣ a w,
        (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice ρ f x ∧
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
        ‖U‖ ≤ C * N := by
  let c := ρ₀ - ρ
  let k := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * c)
  have hc : 0 < 2 * c := by
    dsimp only [c]
    linarith
  let ψ := (Real.exp (-c) / k) • stdMaxwellianPowerRealSchwartz 3 (2 * c) hc
  have hψ (v : V) : ψ v = muKappa c 0 0 v := by
    simp only [ψ, SchwartzMap.smul_apply, smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply]
    simpa only [zero_mul, sub_zero, k] using (muKappa_eq_maxwellianPower c 0 0 v).symm
  obtain ⟨C, hC, h⟩ := exists_weightedVelocitySobolev_of_schwartz_mul ψ a w
  refine ⟨C, hC, fun {f x N} hf => ?_⟩
  obtain ⟨u, U, hu, hU, hn⟩ := h (hf.mono_order hab)
  refine ⟨u, U, hu.trans (ae_of_all _ fun v => ?_), hU, hn⟩
  dsimp only
  rw [hψ, gaussianWeightedSlice, gaussianWeightedSlice, muKappa,
    zero_mul, sub_zero, ← mul_assoc, ← Real.exp_add, ← bracket_sq]
  congr 2
  dsimp only [c]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA
