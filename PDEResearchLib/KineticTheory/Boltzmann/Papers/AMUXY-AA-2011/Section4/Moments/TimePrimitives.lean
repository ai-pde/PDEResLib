import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.SpatialSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.LocalMomentPrimitives
/-! # Time primitives of the hard-potential moment equations -/
open Filter MeasureTheory PDEResLib Set MultiIndex
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "S" => 𝓢(V, ℝ)
local notation "m" => velocityMoment (volume : Measure V)
local notation "ord" => MultiIndex.order
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
/-- The undifferentiated spatial source is the sum of the physical flux and collision pairings. -/
theorem integral_hardSpatialMomentSource_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N) (i : MacroMomentIdx)
    (u : W K N) {η : V → ℝ} (hη : MemLp η 2 volume) :
    let ψ := macroMomentDual i
    let g := u.toEnergy.representative
    let φ (z : Phase) := η z.1 * ψ z.2
    (∫ x, η x * hardSpatialMomentSource hK hhard hN h₀ i u x) =
      -(∫ x, η x * spatialFluxDivergence u ψ 0 x) -
      physicalLinearizedPairing K g φ + physicalPhaseCollision K g g φ := by
  intro ψ g φ
  let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  let F := spatialFluxDivergenceCLM ψ h₀ u
  let L := hK.linearizedSpatialMomentCLM (hhard.trilinear_range hK) ψ j u
  let Q := hardQuadraticDualMomentCLM hK hhard hN j i u u
  have hEq : hardSpatialMomentSource hK hhard hN h₀ i u = -F + L + Q := by
    simp only [hardSpatialMomentSource, momentSpatialIndex_zero, ψ, j, F, L, Q]
  have hG : Measurable g ∧ MemLp g 2 volume ∧ sliceDissipation K g ≠ ⊤ := by
    change Measurable u.toEnergy.representative ∧ MemLp u.toEnergy.representative 2 volume ∧
      sliceDissipation K u.toEnergy.representative ≠ ⊤
    rw [← rawSpatialField_eq_representative]
    exact ⟨rawSpatialField_measurable _, rawSpatialField_finite _⟩
  have hF := spatialFluxDivergenceCLM_apply_ae u ψ h₀
  have hL := hK.linearizedSpatialMomentCLM_zero_ae (hhard.trilinear_range hK) ψ u
  have hQ := (hardQuadraticDualMomentCLM_ae hK hhard hN j i u u).trans
    (hK.differentiatedCollisionMoment_zero_ae (hhard.trilinear_range hK) ψ u u)
  have hF' : (∫ x, η x * F x) = ∫ x, η x * spatialFluxDivergence u ψ 0 x :=
    integral_congr_ae (hF.mono fun x hx => congrArg (η x * ·) hx)
  have hL' : (∫ x, η x * L x) = -physicalLinearizedPairing K g φ := by
    rw [hK.physicalLinearizedPairing_eq_microscopicMoment (hhard.trilinear_range hK)
      hG.1 hG.2.1 hG.2.2 hη ψ, neg_neg]
    exact integral_congr_ae (hL.mono fun x hx => congrArg (η x * ·) hx)
  have hQ' : (∫ x, η x * Q x) = physicalPhaseCollision K g g φ := by
    rw [hK.physicalPhaseCollision_eq_integral_moment (hhard.trilinear_range hK)
      hG.1 hG.1 hG.2.1 hG.2.1
      hG.2.2 hG.2.2 η ψ]
    exact integral_congr_ae (hQ.mono fun x hx => congrArg (η x * ·) hx)
  have hI₁ : Integrable (fun x => η x * -(F x)) volume := hη.integrable_mul (Lp.memLp F).neg
  have hI₂ : Integrable (fun x => η x * L x) volume := hη.integrable_mul (Lp.memLp L)
  have hI₃ : Integrable (fun x => η x * Q x) volume := hη.integrable_mul (Lp.memLp Q)
  rw [hEq]
  have hS : (∫ x, η x * (-F + L + Q : Z) x) =
      ∫ x, (η x * -(F x) + η x * L x) + η x * Q x := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (-F + L) Q, Lp.coeFn_add (-F) L, Lp.coeFn_neg F]
      with x hx hy hz
    simp only [hx, hy, hz, Pi.add_apply, Pi.neg_apply, mul_add]
  have hI : (∫ x, η x * -(F x) + η x * L x + η x * Q x) =
      ((∫ x, η x * -(F x)) + ∫ x, η x * L x) + ∫ x, η x * Q x :=
    (integral_add (hI₁.add hI₂) hI₃).trans
      (congrArg (· + ∫ x, η x * Q x) (integral_add hI₁ hI₂))
  rw [hS, hI, hQ', hL']
  simp only [mul_neg, integral_neg, hF', sub_eq_add_neg]
/-- The physical scalar moment equation determines its primitive on
any energy space that restricts to the spatial collision graph. -/
theorem hardMoment_ae_primitive_of_velocityMomentTests
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) {T M : ℝ}
    (hT : 0 < T) {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T)))
    (hM : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ‖(u t).toEnergy‖ ≤ M) (i : MacroMomentIdx)
    (hTest : ∀ η : 𝓢(ℝ × V, ℝ), (∀ t ≥ T, ∀ x, η (t, x) = 0) →
      VelocityMomentTestIdentity K T u₀.representative (fun t => (u t).toEnergy.representative)
        η (macroMomentDual i)) :
    let ψ := macroMomentDual i
    let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    let h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N := by simp; omega
    let q (t : ℝ) := spatialMomentCLM ψ j (u t)
    let r (t : ℝ) := hardSpatialMomentSource hK hhard hN h₀ i (u t)
    let q₀ := spatialEnergyMomentCLM ψ j u₀
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  intro ψ j h₀ q r q₀
  have hq : MemLp q 2 (volume.restrict (Set.Ioo 0 T)) := (spatialMomentCLM ψ j).comp_memLp' hu
  have hr : MemLp r 2 (volume.restrict (Set.Ioo 0 T)) := memLp_hardSpatialMomentSource hK hhard hN
    h₀ i hu hM
  have hQ (t : ℝ) : (q t : V → ℝ) =ᵐ[volume] m (u t).toEnergy.representative ψ := by
    have h := spatialMomentCLM_apply_ae (u t) ψ h₀.le
    simpa only [spatialMomentDerivative_zero, momentSpatialIndex_zero] using h
  apply ae_eq_moment_primitive_of_schwartz_tests hT (hq.integrable one_le_two)
    (hr.integrable one_le_two) hQ (fun _ => EventuallyEq.rfl)
    (spatialEnergyMomentCLM_zero_apply_ae u₀ ψ)
  intro η hη
  have h := hTest η hη
  unfold VelocityMomentTestIdentity at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) h
  have hηL : MemLp (fun x => η (t, x)) 2 volume := (schwartzTimeSlice η t).memLp 2 volume
  have hR := integral_hardSpatialMomentSource_zero hK hhard hN h₀ i (u t) hηL
  dsimp only at hR ⊢
  rw [hR, weakMomentTransport_eq_fluxDivergence (u t) (by omega)]
  ring
/-- For the nonlinear moment equation every allowed spatial source gives
an actual differentiated primitive of the local solution moment. -/
theorem hardAe_eq_differentiatedMoment_primitive
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (i : MacroMomentIdx)
    (u₀ : H N) (u : ℝ → W K N) (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (h₀ : let ψ := macroMomentDual i
      let j : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
      let hz : ord 0 < N := by simp [order]; omega
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), spatialMomentCLM ψ j (u t) =
        spatialEnergyMomentCLM ψ j u₀ +
          ∫ s in 0..t, hardSpatialMomentSource hK hhard hN hz i (u s))
    (a : A) (ha : ord a < N) :
    let ψ := macroMomentDual i
    let j : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), spatialMomentCLM ψ j (u t) =
      spatialEnergyMomentCLM ψ j u₀ +
        ∫ s in 0..t, hardSpatialMomentSource hK hhard hN ha i (u s) := by
  apply ae_eq_moment_primitive_all_spatialOrders (by omega) (macroMomentDual i) u₀ u
    (fun a ha t => hardSpatialMomentSource hK hhard hN ha i (u t)) ?_ ?_ h₀ a ha
  · intro a ha
    exact (memLp_hardSpatialMomentSource hK hhard hN ha i hu hM).integrable one_le_two
  · intro b hb j hc
    exact ae_of_all _ fun t => hasWeakLineDeriv_hardSpatialMomentSource hK hhard hN hb j hc i (u t)
/-- The time primitives of the total and conserved Gaussian moments used in
the interaction estimate of AA 2011, Section 4.1. -/
structure HardSpatialMomentPrimitives {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N)
    (T : ℝ) (u₀ : H N) (u : ℝ → W K N) : Prop where
  /-- The total tested moments have the full collision and transport source. -/
  total : ∀ (a : A) (ha : (∑ j, a j) < N) (i : MacroMomentIdx),
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let ψ := macroMomentDual i
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialMomentCLM ψ k (u t) = spatialEnergyMomentCLM ψ k u₀ +
        ∫ r in 0..t, hardSpatialMomentSource hK hhard hN ha i (u r)
  /-- The macroscopic coefficients evolve by the conserved fluxes. -/
  polynomial : ∀ (a : A) (ha : (∑ j, a j) < N) (i : HydroIdx 3),
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialMacroPolynomialCLM k i (u t).toEnergy = spatialMacroPolynomialCLM k i u₀ +
        ∫ r in 0..t, spatialMacroPolynomialSource ha i (u r)
/-- The physical moment tests and spatial weak derivatives supply all
moment primitives used by the interaction estimate. Weighted solvers
can apply this statement to their restriction to the spatial graph. -/
theorem hardSpatialMomentPrimitives_of_velocityMomentTests
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {N : ℕ} (hN : 3 ≤ N) {T M : ℝ} (hT : 0 < T)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (hTest : ∀ η : 𝓢(ℝ × V, ℝ), (∀ t ≥ T, ∀ x, η (t, x) = 0) → ∀ ψ : 𝓢(V, ℝ),
      VelocityMomentTestIdentity K T u₀.representative (fun t => (u t).toEnergy.representative)
        η ψ) :
    HardSpatialMomentPrimitives hK hhard hN T u₀ u := by
  constructor
  · intro a ha i
    exact hardAe_eq_differentiatedMoment_primitive hK hhard hN i u₀ u hu hM
      (hardMoment_ae_primitive_of_velocityMomentTests hK hhard hN hT hu hM i
        (fun η hη => hTest η hη (macroMomentDual i))) a ha
  · intro a ha i
    exact ae_eq_macroPolynomial_primitive (by omega) u₀ u hu
      (fun j => conservedMoment_ae_primitive_of_velocityMomentTests hK
        (hhard.trilinear_range hK) hN hT hu j
        (fun η hη => hTest η hη (macroBasisSchwartz j))) ha i
end KineticTheory.Boltzmann.AMUXY.AA
