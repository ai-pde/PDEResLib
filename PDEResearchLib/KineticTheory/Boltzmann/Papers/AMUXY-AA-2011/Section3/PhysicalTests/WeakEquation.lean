import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.CollisionAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.TimeRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.TransportAgreement
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit
/-! # The physical weak equation of the fixed-weight energy solution -/
open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace LineDeriv SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => derivativeOrders
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
/-- The framework's fixed-weight solution satisfies the paper's physical test equation. -/
theorem fixedWeakSolution_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    let wt := scalePhaseWeight c hc (fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ)
    let H := PhaseSobolevSpace (I n n) wt
    let W := PhaseDissipationSpace K (I n n) wt
    let F (f : S) := scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
    ∀ (P : LinearEvolutionData (FixedTest n ℓ s γ) W H)
      (_hInc : P.incWH = PhaseDissipationSpace.toEnergy)
      (_hj : P.ι = (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ))
      (_hSk : ∀ u v, -P.skewForm v (P.ι u) = ⟪scaleEnergy c hc (fixedTransport n ℓ s γ u), P.ι v⟫)
      (L₁ L₂ : W →L[ℝ] W →L[ℝ] ℝ) (Γ : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
      (_h₁ : ∀ f g : S, L₁ (F f) (F g) = ∑ a : Ix (I n n), c a.val ^ 2 *
        FixedCollisionInput.first.energyComponentCore hK a.val ℓ f g)
      (_h₂ : ∀ f g : S, L₂ (F f) (F g) = ∑ a : Ix (I n n), c a.val ^ 2 *
        FixedCollisionInput.second.energyComponentCore hK a.val ℓ f g)
      (_hΓ : ∀ f g h : S, Γ (F f) (F g) (F h) = ∑ a : Ix (I n n),
        c a.val ^ 2 * collisionFixedComponentCore hK a.val ℓ f g h)
      (_hP : ∀ t u v, P.gardingForm t u v = (L₁ + L₂) u (P.incVW v))
      (u₀ : FixedEnergy n ℓ) (u : ℝ → W) (_hu : MemLp u 2 P.μ)
      (_hF : MemLp (fun t => Γ (u t) (u t)) 2 P.μ)
      (_hsol : P.IsWeakSolution (scaleEnergy c hc u₀) (fun t => Γ (u t) (u t)) u)
      (g : ℝ × Phase → ℝ) (_hg : Measurable g)
      (_hrep : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] fun z => g (t, z)),
      IsPhysicalWeakSolution K P.T u₀.representative (fun t z => g (t, z)) := by
  intro wt H W F P hInc hj hSk L₁ L₂ Γ h₁ h₂ hΓ hP u₀ u hu hF hsol g hg hrep
  obtain ⟨N, hN, hB⟩ := exists_fixedRieszLiftLinear (n := n) (ℓ := ℓ) (s := s) (γ := γ) c hc
  refine ⟨?_, hg, fun φ => ?_⟩
  · let a : Ix (I n n) := ⟨0, (derivativeOrders n n).zero_mem⟩
    unfold PhaseSobolevSpace.representative
    rw [show (0 : A) = a.val from rfl, phaseComponentRepresentative_apply]
    exact (continuous_inv_phaseWeight _).measurable.mul (Lp.stronglyMeasurable _).measurable
  let ψ : 𝓢(ℝ × Phase, ℝ) := φ.compact.toSchwartzMap φ.smooth
  let hψ : HasCompactSupport ψ := φ.compact
  let Q := compactSchwartzTimeSlice ψ hψ
  let ψ' : 𝓢(ℝ × Phase, ℝ) := ∂_{((1, 0) : ℝ × Phase)} ψ
  let Q' := compactSchwartzTimeSlice ψ' (compactSupport_timeLineDeriv hψ)
  let h (t : ℝ) := N (Q t)
  have hD (t : ℝ) : HasDerivAt h (N (Q' t)) t := hasDerivAt_fixedRiesz_timeSlice N hB ψ hψ t
  have hh : h ∈ backwardTests (FixedTest n ℓ s γ) P.T := by
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, ?_⟩, fun t ht => ?_⟩
    · have hC : Continuous (fun t => N (Q' t)) := continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_fixedRiesz_timeSlice N hB ψ' (compactSupport_timeLineDeriv hψ) t).continuousAt
      exact hC.congr (fun t => (hD t).deriv.symm)
    · obtain ⟨τ, hτ, hz⟩ := φ.vanishesBeforeEnd
      change N (Q t) = 0
      rw [show Q t = 0 from Subtype.ext (funext fun z => hz t (hτ.le.trans ht) z), map_zero]
  let E := scaleEnergyEquiv c hc («I» := I n n)
    (w := fun _ => ContinuousWeight.bracketRpow (Vel 3) ℓ)
  let v (t : ℝ) := E.symm ((u t).toEnergy)
  have hv (t : ℝ) : scaleEnergy c hc (v t) = (u t).toEnergy := E.apply_symm_apply _
  have hj' : PhaseDissipationSpace.toEnergy.comp P.incVW =
      (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ) := hInc ▸ hj
  have ht (t : ℝ) : ⟪P.incWH (u t), P.ι (deriv h t)⟫ + P.skewForm (h t) (P.incWH (u t)) =
      ∫ z, (v t).representative z * φ.freeDerivative t z := by
    rw [(hD t).deriv, hInc, ← hv t, hj, real_inner_comm]
    change ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ (N (Q' t))), scaleEnergy c hc (v t)⟫ + _ = _
    rw [hN, fixedRiesz_transport_agreement c hc P.skewForm
      (fun v u => by simpa only [hj, ContinuousLinearMap.comp_apply] using hSk u v)
      (Q t) (h t) (hN (Q t)) (v t), phasePhysicalTestDual_apply, phasePhysicalTestDual_apply,
      ← integral_add (integrable_phasePhysicalTestDual_integrand (Q' t) _)
        (integrable_phasePhysicalTestDual_integrand (phaseTransportCore (Q t)) _)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [← add_mul, mul_comm, PhysicalPhaseTest.freeDerivative]
      congr 1
      change _ = fderiv ℝ ψ (t, z) (1, 0) + _
      rw [show (Q' t : Phase → ℝ) z = fderiv ℝ ψ (t, z) (1, 0) from
        SchwartzMap.lineDerivOp_apply_eq_fderiv (1, 0) ψ (t, z)]
      congr 1
      change compactCoreSchwartz (phaseTransportCore (Q t)) z = _
      rw [compactCoreSchwartz_phaseTransportCore, compactCoreSchwartz_compactSchwartzTimeSlice,
        schwartzPhaseTransport_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg (fun r => z.2 i * r) ?_
      have hd := fderiv_smoothPhaseDerivatives ((schwartzTimeSlice ψ t).smooth ⊤) 0 (.inl i) z
      rw [smoothPhaseDerivatives_zero, zero_add] at hd
      rw [← hd]
      change _ = fderiv ℝ ψ (t, z) (0, phaseDirection (.inl i))
      have he := congrArg (fun f : 𝓢(Phase, ℝ) => f z)
        (lineDeriv_schwartzTimeSlice ψ t (phaseDirection (.inl i)))
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzTimeSlice_apply] using
        he
  let free (t : ℝ) := ∫ z, g (t, z) * φ.freeDerivative t z
  let lin (t : ℝ) := physicalLinearizedPairing K (fun z => g (t, z)) (Q t)
  let b (t : ℝ) := (L₁ + L₂) (u t) (P.incVW (h t))
  have eA : ∀ᵐ t ∂P.μ, P.adjointDual h t (u t) = -free t + b t := hrep.mono fun t hr => by
    have he := (scaleEnergy_representative c hc (v t)).symm
    rw [hv t] at he
    have ht' : _ = free t := (ht t).trans
      (integral_congr_ae ((he.trans hr).mul EventuallyEq.rfl))
    dsimp only [b]
    rw [P.adjointDual_apply, hP, ← ht']
    ring
  have eL : ∀ᵐ t ∂P.μ, b t = lin t := hrep.mono fun t hr => by
    have hm : Measurable (fun z => g (t, z)) := hg.comp (measurable_const.prodMk measurable_id)
    simp only [b, add_apply]
    rw [scaledLinearized_eq_physical hK hγ hℓ c hc P.incVW hj' .first L₁ h₁ _ (Q t) _ (hN _) hm hr,
      scaledLinearized_eq_physical hK hγ hℓ c hc P.incVW hj' .second L₂ h₂ _ (Q t) _ (hN _) hm hr]
    exact (neg_add _ _).symm
  have eQ := hrep.mono fun t hr => scaledCollision_eq_physical hK hγ hℓ c hc P.incVW hj'
    Γ hΓ _ _ (Q t) _ (hN _) (hg.comp (measurable_const.prodMk measurable_id))
    (hg.comp (measurable_const.prodMk measurable_id)) hr hr
  have hM : MemLp (fun t => P.incVW (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc (P.incVW.continuous.comp hh.1.continuous).continuousOn
  have hEq := hsol h hh
  rw [LinearEvolutionData.dataFunctional, hj, ContinuousLinearMap.comp_apply,
    real_inner_comm _ (scaleEnergy c hc u₀), hN (Q 0), phasePhysicalTestDual_apply,
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)] at hEq
  have hQ (t : ℝ) : (Q t : Phase → ℝ) = fun z => φ.toFun (t, z) := by
    funext z
    change schwartzTimeSlice ψ t z = _
    rw [schwartzTimeSlice_apply]
    rfl
  exact physicalWeakIdentity_of_pairing_agreement
    (integrable_dual_apply ((L₁ + L₂).comp_memLp' hu) hM) (integrable_zero ℝ ℝ _)
    (integrable_dual_apply (P.memLp_adjointDual hh) hu) (integrable_dual_apply hF hM)
    eA (eQ.mono fun t ht => by
      simpa only [Pi.zero_apply, sub_zero, h, Function.comp_def, id_eq, hQ t] using ht)
    (eL.mono fun t ht => by
      simpa only [Pi.zero_apply, add_zero, b, Function.comp_apply, lin, hQ t] using ht)
    (by simpa only [LinearEvolutionData.adjointDual_apply, hj, hQ 0] using hEq)
end KineticTheory.Boltzmann.AMUXY.AA
