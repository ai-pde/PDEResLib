import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedPhysicalForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.TimeRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.TransportTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.ModifiedLocalSolution

/-! # Physical weak tests for polynomially weighted solutions

Apply the framework equation to the time-dependent Riesz lift of a compact test, then identify its
free and collision terms with (1.3).

A framework solution `u` of the frozen iteration satisfies an abstract weak equation tested with
backward test curves in the regularized test space. For a compact smooth physical test `φ(t, z)` the
time-dependent weighted Riesz lift is such a test curve (`TimeRieszLift.lean`). Its free part
reproduces `∂ₜφ + v·∇ₓφ` (`TransportTest.lean`), and its collision part reproduces the pairings of
`Γ` and `L` (`WeightedPhysicalForms.lean`). The result is the paper's weak formulation of (1.3) for
the measurable representative of `u`.

## Main results

* `IsPowerLawNonCutoff.weightedNonlinearWeakSolution_physical_test`: for a scaled polynomial weight
  `ρ (ℓ - |β|)`.
* `IsPowerLawNonCutoff.modifiedNonlinearWeakSolution_physical_test`: the modified weights of Remark
  5.3 and Theorem 1.5.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal LineDeriv RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "STest" => 𝓢(ℝ × Phase, ℝ)
local notation "p" => modifiedWeightExponent
local notation "pρ" => fun ρ ℓ a => ρ * polynomialWeightExponent ℓ a
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun n r => PhaseSobolevSpace (derivativeOrders n n) (w ∘ r)
local notation "W" => MixedDerivativeGraph
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => smoothPhaseDerivatives

/-! ### The free part and the lifted test curve -/

/-- The time slice of `∂ₜF` plus the free transport of the time slice of `F` equals the space-time
expression `∂ₜF(t, z) + v·∇ₓF(t, z)` of a compactly supported Schwartz test `F`. -/
private theorem AMUXY.JFA.timeCore_add_transport_apply (f : STest) (hf : HasCompactSupport f)
    (t : ℝ) (z : Phase) :
    (compactSchwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f)
      (compactSupport_timeLineDeriv hf) t : Phase → ℝ) z +
      (phaseTransportCore (compactSchwartzTimeSlice f hf t) : Phase → ℝ) z =
        fderiv ℝ f (t, z) (1, 0) +
          ∑ j : Fin 3, z.2 j * fderiv ℝ f (t, z) (0, phaseDirection (.inl j)) := by
  have hd : (compactSchwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f)
      (compactSupport_timeLineDeriv hf) t : Phase → ℝ) z = fderiv ℝ f (t, z) (1, 0) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv (1, 0) f (t, z)
  have hT := congrArg (fun u : 𝓢(Phase, ℝ) => u z)
    (compactCoreSchwartz_phaseTransportCore (compactSchwartzTimeSlice f hf t))
  change (phaseTransportCore (compactSchwartzTimeSlice f hf t) : Phase → ℝ) z =
    schwartzPhaseTransport (compactCoreSchwartz (compactSchwartzTimeSlice f hf t)) z at hT
  rw [hd, hT, compactCoreSchwartz_compactSchwartzTimeSlice]
  congr 1
  rw [schwartzPhaseTransport_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hD := fderiv_smoothPhaseDerivatives ((schwartzTimeSlice f t).smooth ⊤) 0 (Sum.inl j) z
  rw [smoothPhaseDerivatives_zero, zero_add] at hD
  rw [← hD]
  have he := congrArg (fun u : 𝓢(Phase, ℝ) => u z)
    (lineDeriv_schwartzTimeSlice f t (phaseDirection (.inl j)))
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzTimeSlice_apply] using he

/-- The free part of a lifted compact phase test has exactly the time and transport derivatives of
the physical formulation: pairing `u` with the lift of `∂ₜφ` and with the transport of `φ` gives
`∫ u (∂ₜφ + v·∇ₓφ)`. -/
private theorem AMUXY.JFA.liftedFreeDerivative_eq_integral {n : ℕ}
    {P : PhaseMultiIndex 3 3 → ℝ} (hp : Antitone P)
    (F : STest) (hF : HasCompactSupport F) (t : ℝ) (u : H n P) :
    let lift := weightedRieszLiftLinear (N := n) (M := n) hp
    let φ := compactSchwartzTimeSlice F hF t
    let φ' := compactSchwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} F)
      (compactSupport_timeLineDeriv hF) t
    ⟪u, regularizedToEnergy n n P (lift φ')⟫ +
      phasePhysicalTestDual (phaseTransportCore φ) u =
      ∫ z, u.representative z * (fderiv ℝ F (t, z) (1, 0) +
        ∑ j : Fin 3, z.2 j * fderiv ℝ F (t, z) (0, phaseDirection (.inl j))) := by
  intro lift φ φ'
  rw [real_inner_comm, weightedRieszLiftLinear_spec, phasePhysicalTestDual_apply,
    phasePhysicalTestDual_apply, ← integral_add (integrable_phasePhysicalTestDual_integrand φ' u)
      (integrable_phasePhysicalTestDual_integrand (phaseTransportCore φ) u)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [← add_mul, timeCore_add_transport_apply F hF t z, mul_comm]

/-- Lifting a compact physical test `φ` on `[0, T)` slice by slice gives a backward test curve of
the regularized test space. In particular the lift keeps the terminal condition at `T`. -/
private theorem AMUXY.JFA.weightedRieszLift_mem_backwardTests
    {N M : ℕ} {q : PhaseMultiIndex 3 3 → ℝ} (hp : Antitone q) {T : ℝ}
    (φ : PhysicalPhaseTest T) :
    let F : 𝓢(ℝ × Phase, ℝ) := φ.compact.toSchwartzMap φ.smooth
    let hc : HasCompactSupport F := φ.compact
    let ψ := compactSchwartzTimeSlice F hc
    let N₀ := weightedRieszLiftLinear (N := N) (M := M) hp
    (fun t => N₀ (ψ t)) ∈ backwardTests (RegularizedTestSpace N M q) T := by
  intro F hc ψ N₀
  refine ⟨contDiff_weightedRieszLift_timeSlice hp F hc, ?_⟩
  intro t ht
  obtain ⟨τ, hτ, hzero⟩ := φ.vanishesBeforeEnd
  have hz : ψ t = 0 := Subtype.ext (funext fun z => hzero t (hτ.le.trans ht) z)
  exact (congrArg N₀ hz).trans N₀.map_zero

/-! ### The physical weak equation -/

/-- An energy solution in a scaled polynomial weighted space satisfies the approved compact physical
test equation, the weak form of (1.3) displayed in `README.md`. Its inputs are the frozen iteration
data and a measurable representative `g` of the curve `u`. The proof tests the framework equation
with `t ↦ N(φ(t))`. It identifies the free part with `∂ₜφ + v·∇ₓφ`
(`liftedFreeDerivative_eq_integral`), the linearized and nonlinear parts with the physical pairings
(`WeightedPhysicalForms.lean`), and the initial term with `∫ g₀ φ(0)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.weightedNonlinearWeakSolution_physical_test
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) {ρ ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ a i, pρ ρ ℓ a + (s + γ / 2) ≤ pρ ρ ℓ (a + Pi.single (Sum.inr i) 1) + 1)
    (P : LinearEvolutionData (RegularizedTestSpace n n (pρ ρ ℓ)) (W K n ρ ℓ)
      (H n (pρ ρ ℓ))) {T c R : ℝ}
    (L₁ L₂ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ)
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] ℝ)
    {hTransport : IsTransportWeight (pρ ρ ℓ)}
    (hP : FrozenIterationData hTransport T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : S, L₁ (hK.smoothGraphLinear n ρ ℓ f)
      (hK.smoothGraphLinear n ρ ℓ h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.first.energyComponentCore hK a.val (pρ ρ ℓ a.val) f h)
    (h₂ : ∀ f h : S, L₂ (hK.smoothGraphLinear n ρ ℓ f)
      (hK.smoothGraphLinear n ρ ℓ h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.second.energyComponentCore hK a.val (pρ ρ ℓ a.val) f h)
    (hΓ : ∀ f g h : S, Γ (hK.smoothGraphLinear n ρ ℓ f)
      (hK.smoothGraphLinear n ρ ℓ g) (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n), (-1 : ℝ) ^ (∑ i, a.val i) *
          phaseBackgroundPairing K (maxwellianDerivative []) f g
            (D (phaseBracketMul (2 * pρ ρ ℓ a.val) (D h a.val)) a.val))
    {u₀ : H n (pρ ρ ℓ)} {u : ℝ → W K n ρ ℓ} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (g : ℝ → Phase → ℝ) (hgM : ∀ t, Measurable (g t))
    (hRep : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] g t)
    (φ : PhysicalPhaseTest P.T) :
    let free (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
    let linear (t : ℝ) := physicalLinearizedPairing K (g t) (fun z => φ.toFun (t, z))
    let collision (t : ℝ) := physicalPhaseCollision K (g t) (g t) (fun z => φ.toFun (t, z))
    Integrable free P.μ ∧ Integrable linear P.μ ∧ Integrable collision P.μ ∧
      (∫ t, -free t + linear t - collision t ∂P.μ) = ∫ z, u₀.representative z * φ.toFun (0, z) := by
  intro free linear collision
  let F : 𝓢(ℝ × Phase, ℝ) := φ.compact.toSchwartzMap φ.smooth
  let hc : HasCompactSupport F := φ.compact
  let p₀ := pρ ρ ℓ
  have hp := antitone_scaledPolynomialWeight ρ ℓ hρ
  let N₀ := weightedRieszLiftLinear (N := n) (M := n) hp
  let ψ := compactSchwartzTimeSlice F hc
  let h (t : ℝ) := N₀ (ψ t)
  let j := P.incVW
  have hh := weightedRieszLift_mem_backwardTests (N := n) (M := n)
    hp φ
  have hd (t : ℝ) : deriv h t = N₀ (compactSchwartzTimeSlice
      (∂_{((1, 0) : ℝ × Phase)} F) (compactSupport_timeLineDeriv hc) t) :=
    (hasDerivAt_weightedRieszLift_timeSlice hp F hc t).deriv
  have hInc : P.incWH = (PhaseDissipationSpace.toEnergy : W K n ρ ℓ →L[ℝ] H n p₀) :=
    hP.inc_eq
  have hTest : P.ι = regularizedToEnergy n n p₀ := hP.test_eq
  have hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy n n p₀ := by
    exact hInc.symm ▸ hTest
  have hσ (v v' : RegularizedTestSpace n n p₀) :
      -P.skewForm v (regularizedToEnergy n n p₀ v') =
        ⟪regularizedTransport hTransport v', regularizedToEnergy n n p₀ v⟫
          := by
    rw [← hTest]
    exact hP.skew_eq v v'
  have ht (t : ℝ) : ⟪P.incWH (u t), P.ι (deriv h t)⟫ + P.skewForm (h t) (P.incWH (u t)) =
      ∫ z, (u t).toEnergy.representative z * φ.freeDerivative t z := by
    rw [hd, hInc, hTest,
      weightedRieszLift_transport_eq hp
        hTransport P.skewForm hσ (ψ t) (h t)
        (weightedRieszLiftLinear_spec hp (ψ t))]
    exact liftedFreeDerivative_eq_integral hp F hc t (u t).toEnergy
  have hMt : MemLp (fun t => j (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc (P.incVW.continuous.comp hh.1.continuous).continuousOn
  have i₁ := integrable_dual_apply (L₁.comp_memLp' hu) hMt
  have i₂ := integrable_dual_apply (L₂.comp_memLp' hu) hMt
  have iF := integrable_dual_apply hF hMt
  have eL : ∀ᵐ t ∂P.μ, L₁ (u t) (j (h t)) + L₂ (u t) (j (h t)) = linear t := by
    filter_upwards [hRep] with t hr
    have h₁' := hK.weightedLinearized_eq_physical_of_ae hsoft hγ hℓ hρ hstep j hj .first
      L₁ h₁ (u t) (ψ t) (hgM t) hr
    have h₂' := hK.weightedLinearized_eq_physical_of_ae hsoft hγ hℓ hρ hstep j hj .second
      L₂ h₂ (u t) (ψ t) (hgM t) hr
    change L₁ (u t) (j (N₀ (ψ t))) + L₂ (u t) (j (N₀ (ψ t))) = _
    rw [h₁', h₂']
    exact (neg_add _ _).symm
  have hΓ₀ (f g h : smoothCollisionCore) :
      Γ (hK.smoothGraphLinear n ρ ℓ f)
        (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear n ρ ℓ h) =
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (phaseEnergyTestAdjointCore (derivativeOrders n n) p₀ h) := by
    rw [hΓ, ← hK.physicalPhaseCollision_phaseEnergyTestAdjointCore (derivativeOrders n n) p₀ f g h,
      hK.physicalPhaseCollision_eq_core]
  have eQ : ∀ᵐ t ∂P.μ, Γ (u t) (u t) (j (h t)) = collision t := by
    filter_upwards [hRep] with t hr
    exact hK.weightedCollision_eq_physical_of_ae hsoft hγ hn hℓ hρ hstep j hj Γ hΓ₀ (u t) (u t)
      (ψ t) (hgM t) (hgM t) hr hr
  have eA : ∀ᵐ t ∂P.μ, P.adjointDual h t (u t) = -free t + L₁ (u t) (j (h t)) := by
    filter_upwards [hRep] with t hr
    have he : ⟪P.incWH (u t), P.ι (deriv h t)⟫ + P.skewForm (h t) (P.incWH (u t)) = free t :=
      (ht t).trans (integral_congr_ae (hr.mul EventuallyEq.rfl))
    have hForm : P.gardingForm t (u t) (h t) = L₁ (u t) (j (h t)) := by
      have hfEq := hP.form_eq t (u t) (h t)
      change _ = L₁ (u t) (j (h t)) - Γ 0 (u t) (j (h t)) at hfEq
      rw [map_zero, zero_apply, zero_apply, sub_zero] at hfEq
      exact hfEq
    rw [P.adjointDual_apply, hForm, ← he]
    ring
  have eF : ∀ᵐ t ∂P.μ, (Γ (u t) (u t) - L₂ (u t)) (j (h t)) = collision t - L₂ (u t) (j (h t)) := by
    filter_upwards [eQ] with t he
    rw [sub_apply, he]
  have iA := integrable_dual_apply (P.memLp_adjointDual hh) hu
  have he : (∫ t, P.adjointDual h t (u t) ∂P.μ) =
      ⟪u₀, P.ι (h 0)⟫ + ∫ t, (Γ (u t) (u t) - L₂ (u t)) (j (h t)) ∂P.μ := by
    simp only [P.adjointDual_apply]
    exact hSol h hh
  have hInit : ⟪u₀, regularizedToEnergy n n p₀ (h 0)⟫ = ∫ z, u₀.representative z * φ.toFun (0,
    z) := by
    change ⟪u₀, regularizedToEnergy n n p₀ (N₀ (ψ 0))⟫ = _
    rw [real_inner_comm, weightedRieszLiftLinear_spec, phasePhysicalTestDual_apply]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [hTest, hInit] at he
  exact physicalWeakIdentity_of_pairing_agreement i₁ i₂ iA iF eA eF eL he

/-- An energy solution in the modified weighted space satisfies the approved compact physical test
equation. This is the specialization of `weightedNonlinearWeakSolution_physical_test` to
`ρ = |2s + γ|`. It is used for Remark 5.3 and for every horizon in Theorem 1.5. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedNonlinearWeakSolution_physical_test
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (P : LinearEvolutionData (RegularizedTestSpace n n (p s γ ℓ)) (W K n |2 * s + γ| ℓ)
      (H n (p s γ ℓ))) {T c R : ℝ}
    (L₁ L₂ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (Γ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (hP : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : S, L₁ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear n |2 * s + γ| ℓ h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.first.energyComponentCore hK a.val (p s γ ℓ a.val) f h)
    (h₂ : ∀ f h : S, L₂ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear n |2 * s + γ| ℓ h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.second.energyComponentCore hK a.val (p s γ ℓ a.val) f h)
    (hΓ : ∀ f g h : S, Γ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear n |2 * s + γ| ℓ g) (hK.smoothGraphLinear n |2 * s + γ| ℓ h) =
        ∑ a : Ix (derivativeOrders n n), (-1 : ℝ) ^ (∑ i, a.val i) *
          phaseBackgroundPairing K (maxwellianDerivative []) f g
            (D (phaseBracketMul (2 * p s γ ℓ a.val) (D h a.val)) a.val))
    {u₀ : H n (p s γ ℓ)} {u : ℝ → W K n |2 * s + γ| ℓ} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (g : ℝ → Phase → ℝ) (hgM : ∀ t, Measurable (g t))
    (hRep : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] g t)
    (φ : PhysicalPhaseTest P.T) :
    let free (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
    let linear (t : ℝ) := physicalLinearizedPairing K (g t) (fun z => φ.toFun (t, z))
    let collision (t : ℝ) := physicalPhaseCollision K (g t) (g t) (fun z => φ.toFun (t, z))
    Integrable free P.μ ∧ Integrable linear P.μ ∧ Integrable collision P.μ ∧
      (∫ t, -free t + linear t - collision t ∂P.μ) = ∫ z, u₀.representative z * φ.toFun (0, z) :=
  hK.weightedNonlinearWeakSolution_physical_test hsoft hγ hn hℓ (abs_nonneg _)
    (modifiedWeight_test_step hsoft (by linarith only [(trilinear_range_iff.mp hγ).2]) ℓ)
    P L₁ L₂ Γ hP h₁ h₂ hΓ hu hF hSol g hgM hRep φ

end KineticTheory.Boltzmann
