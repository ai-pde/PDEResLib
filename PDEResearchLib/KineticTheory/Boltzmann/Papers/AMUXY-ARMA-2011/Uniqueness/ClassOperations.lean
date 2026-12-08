import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.ClassSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianSliceUniform

/-! # Common Gaussian margins and differences in the velocity slice classes -/

open Filter MeasureTheory PDEResLib TemperedDistribution Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3

theorem VelocitySobolevBound.sub {s : ℝ} {f g : V → ℝ} {A B : ℝ}
    (hf : VelocitySobolevBound s f A) (hg : VelocitySobolevBound s g B) :
    VelocitySobolevBound s (f - g) (A + B) := by
  obtain ⟨u, hu, hU, hA⟩ := hf
  obtain ⟨v, hv, hV, hB⟩ := hg
  have he : ((LpComplexification.ofRealLp (u - v) : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) =
      ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) -
      ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) := by
    rw [map_sub, coe_lp_sub]
  have hD := he ▸ (hU.sub hV)
  refine ⟨u - v, (Lp.coeFn_sub u v).trans (hu.sub hv), hD, ?_⟩
  have hh : BesselPotentialSpace.ofMemSobolev hD =
      BesselPotentialSpace.ofMemSobolev hU - BesselPotentialSpace.ofMemSobolev hV := by
    apply eq_sub_iff_add_eq.mpr
    apply BesselPotentialSpace.ext
    simp only [BesselPotentialSpace.toDistribution_add,
      BesselPotentialSpace.toDistribution_ofMemSobolev, he, sub_add_cancel]
  rw [hh]
  exact (norm_sub_le _ _).trans (add_le_add hA hB)

/-- A lower velocity order retains the common Gaussian exponent and time majorant. -/
theorem HasGaussianVelocitySlices.mono_order {T a b ρ : ℝ} {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T b ρ F) (hab : a ≤ b) :
    HasGaussianVelocitySlices T a ρ F := by
  obtain ⟨hm, M, B, hB, hS⟩ := hF
  exact ⟨hm, M, B, hB, hS.mono fun _ ht => ht.mono fun _ hx => ⟨hx.1, hx.2.mono_order hab⟩⟩

/-- Differences keep the common Gaussian exponent and add the corresponding time bounds. -/
theorem HasGaussianVelocitySlices.sub {T s ρ : ℝ} {F G : ℝ → Phase → ℝ}
    (hf : HasGaussianVelocitySlices T s ρ F) (hg : HasGaussianVelocitySlices T s ρ G) :
    HasGaussianVelocitySlices T s ρ (F - G) := by
  obtain ⟨hmF, M, A, hA, hF⟩ := hf
  obtain ⟨hmG, N, B, hB, hG⟩ := hg
  refine ⟨hmF.sub hmG, M + N, A + B, hA.add hB, ?_⟩
  filter_upwards [hF, hG] with t hf hg
  filter_upwards [hf, hg] with x hf hg
  have he : gaussianWeightedSlice ρ ((F - G) t) x =
      gaussianWeightedSlice ρ (F t) x - gaussianWeightedSlice ρ (G t) x := by
    ext v
    simp [gaussianWeightedSlice, mul_sub]
  rw [he]
  exact ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem velocitySobolevBound_of_repr_zero {s B : ℝ} {f : V → ℝ}
    {u : Lp ℝ 2 (volume : Measure V)} (hu : (u : V → ℝ) =ᵐ[volume] f)
    (U : WeightedBesselPotentialSpace.realSubmodule V s 0)
    (hU : U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)))
    (hB : ‖U‖ ≤ B) : VelocitySobolevBound s f B := by
  have hD : U.1.toBessel.toDistribution = U.1.toDistribution := by
    rw [WeightedBesselPotentialSpace.toDistribution_toBessel, bracketWeight_zero]
    ext φ
    simp
  have hS := (hD.trans hU) ▸ U.1.toBessel.memSobolev
  refine ⟨u, hu, hS, ?_⟩
  have he : BesselPotentialSpace.ofMemSobolev hS = U.1.toBessel :=
    BesselPotentialSpace.ext (hD.trans hU).symm
  rwa [he]

/-- An unweighted real Sobolev representative gives the velocity-slice bound. -/
theorem velocitySobolevBound_of_toL2_zero {s B : ℝ} (hs : 0 ≤ s) {f : V → ℝ}
    (U : WeightedBesselPotentialSpace.realSubmodule V s 0)
    (hU : (JFA.weightedSobolevToL2 hs U.1 : V → ℂ) =ᵐ[volume]
      (fun v => (f v : ℂ))) (hB : ‖U‖ ≤ B) : VelocitySobolevBound s f B := by
  let L := JFA.weightedSobolevToL2 hs U.1
  let u := LpComplexification.reLp L
  have hu : (u : V → ℝ) =ᵐ[volume] f := by
    filter_upwards [LpComplexification.coeFn_reLp L, hU] with v hv hv'
    change L v = (f v : ℂ) at hv'
    simp [u, hv, hv']
  have he : LpComplexification.ofRealLp u = L := by
    apply Lp.ext
    filter_upwards [LpComplexification.coeFn_ofRealLp u, hu, hU] with v hv hfu hL
    rw [hv, hfu]
    exact hL.symm
  have hTo : U.1.toDistribution = (L : 𝓢'(V, ℂ)) := by
    rw [← WeightedBesselPotentialSpace.toDistribution_toBessel_of_zero U.1]
    exact (BesselPotentialSpace.coe_toL2 hs U.1.toBessel).symm
  exact velocitySobolevBound_of_repr_zero hu U (hTo.trans (congrArg _ he).symm) hB

/-- Velocity L² belongs to the Sobolev class of order zero with its L² norm. -/
theorem velocitySobolevBound_zero_of_memLp {f : V → ℝ} (hf : MemLp f 2 volume) :
    VelocitySobolevBound 0 f (eLpNorm f 2 volume).toReal := by
  let u := hf.toLp f
  let L := LpComplexification.ofRealLp u
  let U := BesselPotentialSpace.ofLp (s := 0) L
  have hU : U.toDistribution = (L : 𝓢'(V, ℂ)) :=
    BesselPotentialSpace.toDistribution_ofLp_zero L
  have hS := hU ▸ U.memSobolev
  refine ⟨u, hf.coeFn_toLp, hS, ?_⟩
  have he : BesselPotentialSpace.ofMemSobolev hS = U :=
    BesselPotentialSpace.ext ((BesselPotentialSpace.toDistribution_ofMemSobolev _).trans hU.symm)
  rw [he, BesselPotentialSpace.norm_ofLp, LpComplexification.norm_ofRealLp, Lp.norm_toLp]

/-- A smaller positive Gaussian weight gives common slice classes for two solutions,
while preserving their time integrability. -/
theorem HasGaussianVelocitySlices.lower_gaussian {T s ρ ρ₀ : ℝ} {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T s ρ₀ F) (hρ : ρ < ρ₀) :
    HasGaussianVelocitySlices T s ρ F := by
  obtain ⟨hm, M, b, hb, hF⟩ := hF
  obtain ⟨C, hC, h₀⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ) (b := 0) le_rfl hρ 0
  obtain ⟨D, hD, h₁⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ) (b := s) le_rfl hρ 0
  refine ⟨hm, C * M, D • b, hb.const_smul D, ?_⟩
  filter_upwards [hF] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨u, U, hu, hU, hMu⟩ := h₀ hx.1
  obtain ⟨v, V', hv, hV, hMb⟩ := h₁ hx.2
  exact ⟨velocitySobolevBound_of_repr_zero hu U hU hMu,
    velocitySobolevBound_of_repr_zero hv V' hV hMb⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
