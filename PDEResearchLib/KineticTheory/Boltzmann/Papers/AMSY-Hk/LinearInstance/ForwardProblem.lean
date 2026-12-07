import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.FrameworkInstance
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.PhysicalCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SolutionProfiles

/-! # The forward evolution data on a finite horizon -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardFormInstances

set_option synthInstance.maxHeartbeats 150000

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)

/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "E[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Select the physical collision form and the cutoff for the forward Gårding estimate. -/
theorem exists_framework_forwardGarding {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₁ : 1 < (m₀ : ℝ)) (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hk₀ : 0 ≤ k - 2 * m₀) :
    ∃ (Q : ForwardPolynomialCollision K s γ k m₀ hs.le hγ.le)
      (δ α β A D : ℝ) (R : ℕ) (M b : ℝ),
      0 < δ ∧ 0 < M ∧ 0 < b ∧ 0 ≤ A ∧
      ForwardCollisionDiagonalBound hs.le hs₁.le hγ.le hm Q α β δ A D ∧
      ForwardGardingBound hs.le hs₁.le hγ.le hm R hk₀ (α / 4) β D M b := by
  have hw₀ : 5 ≤ k - 2 * (m₀ : ℝ) := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨Q⟩ := exists_forwardPolynomialCollision hK hfwd hk hs hs₁ hγ hγ₁ hkin hm₁ hm₀ hw₀
  obtain ⟨δ, α, β, A, hδ, hα, hβ, hA, hD⟩ :=
    exists_framework_collision_diagonal hK hfwd hk hkin hs hs₁ hγ hγ₁ ha hc hC hang hm₀
      hw hweight hm
  obtain ⟨D, hDiag⟩ := hD Q
  obtain ⟨R, M, hM, b, hb, hG⟩ :=
    @exists_forwardGarding_of_collision_diagonal s γ k (α / 4) β D m₀
      hs.le hs₁.le hγ hm hk₀ (by positivity) hβ
  exact ⟨Q, δ, α, β, A, D, R, M, b, hδ, hM, hb, hA, hDiag, hG⟩

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A local solution supplies the background and the time-dependent physical diagonal. -/
theorem ForwardCollisionDiagonalBound.in_time_of_localSolution {K : CollisionKernel 3}
    {s γ k α β δ A D T ρ : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hs₁ : s ≤ 1} {hγ : 0 ≤ γ} {hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)}
    {Q : ForwardPolynomialCollision K s γ k m₀ hs hγ}
    (hQ : ForwardCollisionDiagonalBound hs hs₁ hγ hγ₁ Q α β δ A D)
    (hρ : 0 ≤ ρ) (hρδ : ρ ≤ δ) {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hloc : IsLocalSolution K s γ T ρ f₀ f) :
    let L := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ G : ℝ → W[s, γ, m₀, k], (fun t => (L (G t)).val) =ᵐ[ν] f ∧
      (∫ t, ‖G t‖ ^ 2 ∂ν) < ρ ^ 2 ∧ MemLp G 2 ν ∧
      @ForwardCollisionDiagonalInTime s γ k (α / 4) β D T m₀ hs hs₁ hγ hγ₁
        (fun t => Q.background (G t) + Q.maxwellian) (fun t => 2 * A * ‖(G t).val‖ ^ 2) := by
  intro L ν
  have hBG := @IsLocalSolution.exists_forwardBackground K s γ k T ρ ρ m₀
    hs hγ hρ le_rfl f f₀ hloc
  obtain ⟨G, hG, hEq, hB, hD⟩ := hBG
  have hB' : ∀ᵐ t ∂ν, (L (G t)).val.HasNonnegativeDensity ∧ ‖(L (G t)).val‖ ≤ δ :=
    hB.mono fun _ ht => ⟨ht.1, ht.2.trans hρδ⟩
  exact ⟨G, hEq, hD, hG, @ForwardCollisionDiagonalBound.in_time K s γ k α β δ A D T m₀
    hs hs₁ hγ hγ₁ Q hQ G hB'⟩

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The local solution supplies the physical diagonal and all time-integrability
conditions of the forward collision part of (E1). -/
theorem ForwardCollisionDiagonalBound.exists_time_data {K : CollisionKernel 3}
    {s γ k α β δ A D T ρ : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hs₁ : s ≤ 1} {hγ : 0 ≤ γ} {hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)}
    {Q : ForwardPolynomialCollision K s γ k m₀ hs hγ}
    (hQ : ForwardCollisionDiagonalBound hs hs₁ hγ hγ₁ Q α β δ A D)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρδ : ρ ≤ δ)
    {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hloc : IsLocalSolution K s γ T ρ f₀ f) :
    let L := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ G : ℝ → W[s, γ, m₀, k],
      let C (t : ℝ) := 2 * A * ‖(G t).val‖ ^ 2
      let P (t : ℝ) := Q.background (G t) + Q.maxwellian
      (fun t => (L (G t)).val) =ᵐ[ν] f ∧
      (∫ t, ‖G t‖ ^ 2 ∂ν) < ρ ^ 2 ∧ MemLp G 2 ν ∧ MemLp P 2 ν ∧
      IntegrableOn C (Ioo 0 T) ∧ (∀ᵐ t ∂ν, 0 ≤ C t) ∧
      @ForwardCollisionDiagonalInTime s γ k (α / 4) β D T m₀ hs hs₁ hγ hγ₁ P C := by
  intro L ν
  have h := @ForwardCollisionDiagonalBound.in_time_of_localSolution K s γ k α β δ A D T ρ m₀
    hs hs₁ hγ hγ₁ Q hQ hρ hρδ f f₀ hloc
  obtain ⟨G, he, hD, hG, hDiag⟩ := h
  have hLp := @memLp_forwardCollisionInTime K s γ k T m₀ hs hγ Q G hG
  have hInt := @integrable_forwardCollisionCoeff s γ k T A m₀ G hG
  have hC₀ : ∀ᵐ t ∂ν, 0 ≤ 2 * A * ‖(G t).val‖ ^ 2 :=
    ae_of_all _ fun t => mul_nonneg (mul_nonneg zero_le_two hA) (sq_nonneg _)
  exact ⟨G, he, hD, hG, hLp, hInt, hC₀, hDiag⟩

set_option maxHeartbeats 980000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- Convert the Gårding inequality into data for the abstract forward solver. -/
theorem exists_forwardEvolutionData {s γ k a β D M c T rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (hT : 0 < T) (hc : 0 < c) (hRate : rate ≤ 1)
    (hG : ForwardGardingBound hs hs₁ hγ hγ₁ R hk a β D M c)
    (Q : ℝ → W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ) (C : ℝ → ℝ)
    (hQ : MemLp Q 2 (volume.restrict (Ioo 0 T)))
    (hC : IntegrableOn C (Ioo 0 T)) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t)
    (hDiag : @ForwardCollisionDiagonalInTime s γ k a β D T m₀ hs hs₁ hγ hγ₁ Q C) :
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let S := forwardTransportForm (k := k) hm
    let A := forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate
    let F : ℝ → W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ := fun t => -Q t + A
    ∃ P : ForwardEvolutionData s γ k m₀,
      @ForwardDataMatches V[m₀, k] W[s, γ, m₀, k] E[m₀, k]
        (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
        (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
        (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
        (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
        P T c I L S F C := by
  intro I L S A F
  let hLp := @memLp_forward_gardingForm (W[s, γ, m₀, k] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (ForwardFormInstances.forwardCollisionFormNorm s (k + γ / 2) k m₀) T Q hQ A
  let hD := @forward_gardingForm_diagonal s γ k a β D M c T rate m₀
    hs hs₁ hγ hγ₁ R hk hG hRate Q C hDiag
  let f := @exists_forwardDataWithGardingForm s γ k c T m₀ hs hs₁ hγ hγ₁ hm hT hc
  let f₁ := f F C hLp hC hC₀
  obtain ⟨P, hP⟩ := f₁ hD
  exact ⟨P, hP⟩

set_option maxHeartbeats 990000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the forward record for the actual local background. -/
theorem ForwardCollisionDiagonalBound.exists_local_forward_data {K : CollisionKernel 3}
    {s γ k α β δ A D T ρ M b rate : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hs₁ : s ≤ 1} {hγ : 0 ≤ γ} {hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)}
    {Q : ForwardPolynomialCollision K s γ k m₀ hs hγ}
    (hQ : ForwardCollisionDiagonalBound hs hs₁ hγ hγ₁ Q α β δ A D)
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (hG : ForwardGardingBound hs hs₁ hγ hγ₁ R hk (α / 4) β D M b)
    (hT : 0 < T) (hb : 0 < b) (hRate : rate ≤ 1)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρδ : ρ ≤ δ)
    {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hloc : IsLocalSolution K s γ T ρ f₀ f) :
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let S := forwardTransportForm (k := k) hm
    let E := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let F := forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate
    let ν := volume.restrict (Ioo 0 T)
    ∃ (G : ℝ → W[s, γ, m₀, k]) (P : ForwardEvolutionData s γ k m₀),
      (fun t => (E (G t)).val) =ᵐ[ν] f ∧ (∫ t, ‖G t‖ ^ 2 ∂ν) < ρ ^ 2 ∧
      @ForwardDataMatches V[m₀, k] W[s, γ, m₀, k] E[m₀, k]
        (forwardTrialNorm m₀ k) (forwardTrialInner m₀ k) inferInstance
        (ProjectedSpace.instProjectedRealNorm s m₀ (k + γ / 2))
        (WeightedJet.realSubmoduleInnerProductSpace s m₀ (k + γ / 2)) inferInstance
        (forwardEnergySubmoduleNorm 0 m₀ k) (forwardEnergySubmoduleInner 0 m₀ k) inferInstance
        P T b I L S (fun t => -(Q.background (G t) + Q.maxwellian) + F)
          (fun t => 2 * A * ‖(G t).val‖ ^ 2) := by
  intro I L S E F ν
  let timeData := @ForwardCollisionDiagonalBound.exists_time_data K s γ k α β δ A D T ρ m₀
    hs hs₁ hγ hγ₁ Q
  let localData := timeData hQ hA hρ hρδ (f := f) (f₀ := f₀)
  let data := localData hloc
  obtain ⟨G, hEq, hD, _, hLp, hInt, hC₀, hDiag⟩ := data
  let build := @exists_forwardEvolutionData s γ k (α / 4) β D M b T rate m₀
    hs hs₁ hγ hγ₁ hm R hk hT hb hRate hG
  let record := build (fun t => Q.background (G t) + Q.maxwellian)
    (fun t => 2 * A * ‖(G t).val‖ ^ 2)
  let withForm := record hLp
  let withCoeff := withForm hInt hC₀
  let solution := withCoeff hDiag
  obtain ⟨P, hP⟩ := solution
  exact ⟨G, P, hEq, hD, hP⟩

end KineticTheory.Boltzmann.AMSY
