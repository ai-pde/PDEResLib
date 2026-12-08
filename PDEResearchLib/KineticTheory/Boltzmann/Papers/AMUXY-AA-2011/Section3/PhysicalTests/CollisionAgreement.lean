import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.PlainPhysicalForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.ScaledCutoffAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLinearizedAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.WeightedMacroMicro
/-! # The fixed-weight collision forms in physical coordinates -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "S" => smoothCollisionCore
local notation "W" => fun K n ℓ c hc => PhaseDissipationSpace K (I n n)
  (scalePhaseWeight c hc (fun _ => w ℓ))
local notation "F" => fun hK n ℓ c hc f => scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
/-- The order-zero physical field of the scaled graph, with its plain collision energy. -/
private def toPlain {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    W K n ℓ c hc →L[ℝ] PlainCollisionGraph K :=
  (spatialOrderZeroCLM n).comp ((spatialDissipationRestriction hK (M := n) (p := fun _ => ℓ)
    (fun _ _ => hℓ)).comp (scaleDissipationEquiv c hc).symm.toContinuousLinearMap)
private theorem toPlain_rep {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : A → ℝ) (hc : ∀ a, 0 < c a) (u : W K n ℓ c hc) :
    (toPlain hK hℓ c hc u).toEnergy.representative =ᵐ[volume] u.toEnergy.representative := by
  let E := scaleDissipationEquiv c hc (K := K) («I» := I n n) («w» := fun _ => w ℓ)
  have hu := scaleEnergy_representative c hc (E.symm u).toEnergy
  change (scaleEnergy c hc (E.symm u).toEnergy).representative =ᵐ[volume] _ at hu
  rw [← scaleDissipation_toEnergy, show scaleDissipation c hc (E.symm u) = u from
    E.apply_symm_apply u] at hu
  unfold toPlain
  simp only [ContinuousLinearMap.comp_apply, spatialOrderZeroCLM_representative]
  exact (dissipationRestriction_representative hK _ _ (E.symm u)).trans hu.symm
/-- The continuous plain-graph pairing agrees with the physical pairing on compact tests. -/
theorem plain_pair_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (u v : PlainCollisionGraph K) (φ : S) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] g) :
    spatialCollisionPairing hK hγ u.toEnergy.representative v.toEnergy.representative φ =
      physicalPhaseCollision K f g φ := by
  let U : Fin 3 → Phase → ℝ := ![u.toEnergy.representative, v.toEnergy.representative, φ]
  let G : Fin 3 → Phase → ℝ := ![f, g, φ]
  have hm (p : PlainCollisionGraph K) := measurable_plainRepresentative p
  have h₂ (p : PlainCollisionGraph K) : MemLp p.toEnergy.representative 2 volume := by
    rw [← plainCollisionGraph_component_eq p plainZeroIndex]
    exact Lp.memLp _
  have hD (p : PlainCollisionGraph K) : sliceDissipation K p.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    exact ENNReal.pow_ne_top enorm_ne_top
  have hUm (i : Fin 3) : Measurable (U i) := by
    fin_cases i <;> first | exact hm _ | exact φ.property.1.continuous.measurable
  have hU₂ (i : Fin 3) : MemLp (U i) 2 volume := by
    fin_cases i <;> first | exact h₂ _ |
      exact φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2
  have hUD (i : Fin 3) : sliceDissipation K (U i) ≠ ⊤ := by
    fin_cases i
    exacts [hD u, hD v,
      (hK.exists_smoothSliceEnergy_le (φ.property.1.of_le (by simp)) φ.property.2).1]
  have hG (i : Fin 3) : Measurable (G i) := by
    fin_cases i <;> first | exact hf | exact hg | exact φ.property.1.continuous.measurable
  have he (i : Fin 3) : U i =ᵐ[volume] G i := by
    fin_cases i <;> first | exact hu | exact hv | exact EventuallyEq.rfl
  refine (spatialCollisionPairing_congr_ae hK hγ hUm hG hU₂ hUD he).trans
    (hK.spatialCollisionPairing_eq_physical hγ G hG (fun i => (hU₂ i).ae_eq (he i)) fun i => ?_)
  rw [sliceDissipation_eq_eLpNorm_sq K (hG i), ← eLpNorm_congr_ae
    (phaseCollisionVector_congr_ae K (he i)), ← sliceDissipation_eq_eLpNorm_sq K (hUm i)]
  exact hUD i
private theorem core_scaled_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (ℓ : ℝ) (c : A → ℝ) (hc : ∀ a, 0 < c a) (f : S) :
    (F hK n ℓ c hc f).toEnergy.representative =ᵐ[volume] (f : Phase → ℝ) := by
  rw [scaleDissipation_toEnergy, IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
  exact (scaleEnergy_representative c hc _).trans (smoothEnergyLinear_spec _ _ _).1
private theorem test_inclusion_core {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (j : FixedTest n ℓ s γ →L[ℝ] W K n ℓ c hc)
    (hj : PhaseDissipationSpace.toEnergy.comp j = (scaleEnergy c hc).comp
      (fixedTestToEnergy n ℓ s γ)) (f : S) :
    j (smoothEnergyLinear (I (n + 1) (n + 1)) (fun _ => ℓ + fixedTestShift s γ) f) =
      F hK n ℓ c hc f := by
  apply PhaseDissipationSpace.toEnergy_injective
  let z := smoothEnergyLinear (I (n + 1) (n + 1)) (fun _ => ℓ + fixedTestShift s γ) f
  have he := congrArg (fun t : FixedTest n ℓ s γ →L[ℝ] _ => t z) hj
  apply PhaseSobolevSpace.ext_ae
  refine (EventuallyEq.of_eq (congrArg PhaseSobolevSpace.representative he)).trans ?_
  exact ((scaleEnergy_representative c hc _).trans
    ((fixedTestToEnergy_representative n ℓ s γ z).trans (smoothEnergyLinear_spec _ _ _).1)).trans
    (core_scaled_representative hK n ℓ c hc f).symm
/-- The nonlinear energy form agrees with the physical collision pairing on Riesz lifts. -/
theorem scaledCollision_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (j : FixedTest n ℓ s γ →L[ℝ] W K n ℓ c hc)
    (hj : PhaseDissipationSpace.toEnergy.comp j = (scaleEnergy c hc).comp
      (fixedTestToEnergy n ℓ s γ))
    (Γ : W K n ℓ c hc →L[ℝ] W K n ℓ c hc →L[ℝ] W K n ℓ c hc →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, Γ (F hK n ℓ c hc f) (F hK n ℓ c hc g) (F hK n ℓ c hc h) =
      ∑ a : Ix (I n n), c a.val ^ 2 * collisionFixedComponentCore hK a.val ℓ f g h)
    (u v : W K n ℓ c hc) (φ : S) (z : FixedTest n ℓ s γ)
    (hz : ∀ u, ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ z), scaleEnergy c hc u⟫ =
      phasePhysicalTestDual φ u)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] g) :
    Γ u v (j z) = physicalPhaseCollision K f g φ := by
  let R := toPlain hK (n := n) hℓ c hc
  let B (u v : W K n ℓ c hc) := spatialCollisionPairing hK hγ
    (R u).toEnergy.representative (R v).toEnergy.representative φ
  let D := F hK n ℓ c hc
  have hPH (u v : W K n ℓ c hc) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] g) :
      B u v = physicalPhaseCollision K f g φ :=
    plain_pair_eq_physical hK hγ (R u) (R v) φ hf hg
      ((toPlain_rep hK hℓ c hc u).trans hu) ((toPlain_rep hK hℓ c hc v).trans hv)
  have hCore (f g : S) : Γ (D f) (D g) (j z) = B (D f) (D g) := by
    rw [hPH _ _ f.property.1.continuous.measurable g.property.1.continuous.measurable
      (core_scaled_representative hK n ℓ c hc f) (core_scaled_representative hK n ℓ c hc g),
      hK.physicalPhaseCollision_eq_core]
    apply scaledCutoff_pairing_agreement hK hℓ c hc (.compact f) (.compact g)
      (Or.inl f.property.2) ((Γ (D f) (D g)).comp j) _ φ z hz
    intro q
    rw [ContinuousLinearMap.comp_apply, test_inclusion_core hK c hc j hj, hΓ]
    change _ = hK.smoothPhaseCollisionLinear [] f g (scaledFixedEnergyAdjoint n ℓ c q)
    simp only [scaledFixedEnergyAdjoint, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
      map_smul, smul_eq_mul]
    simp only [collisionFixedComponentCore, fixedEnergyAdjointComponent, LinearMap.smul_apply,
      LinearMap.mk₂_apply, LinearMap.comp_apply, map_smul, smul_eq_mul]
  have hd : DenseRange D := (scaleDissipationEquiv c hc).surjective.denseRange.comp
    (denseRange_fixedDissipationCore hK n ℓ) (scaleDissipation c hc).continuous
  have h₁ (u : W K n ℓ c hc) (g : S) : Γ u (D g) (j z) = B u (D g) :=
    hd.induction_on u (isClosed_eq
      (((ContinuousLinearMap.apply ℝ ℝ (j z)).comp
        ((ContinuousLinearMap.apply ℝ _ (D g)).comp Γ)).continuous)
      ((continuous_plainPhysicalCollision_slot hK hγ φ (R (D g))).1.comp R.continuous))
      (fun f => hCore f g)
  have h₂ : Γ u v (j z) = B u v := hd.induction_on v
    (isClosed_eq (((Γ u).flip (j z)).continuous)
      ((continuous_plainPhysicalCollision_slot hK hγ φ (R u)).2.comp R.continuous)) (h₁ u)
  exact h₂.trans (hPH u v hf hg hu hv)
private theorem neg_sum_fixedComponents {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (ℓ : ℝ) (c : A → ℝ)
    (side : FixedCollisionInput) (f g : S) :
    -(∑ a : Ix (I n n), c a.val ^ 2 * side.energyComponentCore hK a.val ℓ f g) =
      side.pairing K [] [] f (scaledFixedEnergyAdjoint n ℓ c g) := by
  change _ = (side.pairingCore hK [] [] f) (scaledFixedEnergyAdjoint n ℓ c g)
  rw [← Finset.sum_neg_distrib]
  simp only [scaledFixedEnergyAdjoint, LinearMap.sum_apply, map_sum,
    LinearMap.smul_apply, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by
    simp only [FixedCollisionInput.energyComponentCore_apply, mul_neg, neg_neg,
      fixedEnergyAdjointComponent, LinearMap.smul_apply, map_smul, smul_eq_mul]
    rfl
private theorem scaledFixedCutoff_pairing_agreement {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (c : A → ℝ) (hc : ∀ a, 0 < c a) (side : FixedCollisionInput) (f : S)
    (T : StrongDual ℝ (FixedTest n ℓ s γ))
    (hT : ∀ g : S, T (smoothEnergyLinear (I (n + 1) (n + 1))
        (fun _ => ℓ + fixedTestShift s γ) g) = side.pairing K [] [] f
          (scaledFixedEnergyAdjoint n ℓ c g))
    (φ : S) (z : FixedTest n ℓ s γ)
    (hz : ∀ u, ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ z), scaleEnergy c hc u⟫ =
      phasePhysicalTestDual φ u) :
    T z = side.pairing K [] [] f φ := by
  cases side
  · exact scaledCutoff_pairing_agreement hK hℓ c hc .maxwellian (.compact f)
      (Or.inr f.property.2) T hT φ z hz
  · exact scaledCutoff_pairing_agreement hK hℓ c hc (.compact f) .maxwellian
      (Or.inl f.property.2) T hT φ z hz
/-- Each fixed Maxwellian slot of the linearized form agrees with the physical pairing. -/
theorem scaledLinearized_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (j : FixedTest n ℓ s γ →L[ℝ] W K n ℓ c hc)
    (hj : PhaseDissipationSpace.toEnergy.comp j = (scaleEnergy c hc).comp
      (fixedTestToEnergy n ℓ s γ))
    (side : FixedCollisionInput) (L : W K n ℓ c hc →L[ℝ] W K n ℓ c hc →L[ℝ] ℝ)
    (hL : ∀ f h : S, L (F hK n ℓ c hc f) (F hK n ℓ c hc h) = ∑ a : Ix (I n n),
      c a.val ^ 2 * side.energyComponentCore hK a.val ℓ f h)
    (u : W K n ℓ c hc) (φ : S) (z : FixedTest n ℓ s γ)
    (hz : ∀ u, ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ z), scaleEnergy c hc u⟫ =
      phasePhysicalTestDual φ u)
    {f : Phase → ℝ} (hf : Measurable f) (hu : u.toEnergy.representative =ᵐ[volume] f) :
    let q (x : Phase) := Real.sqrt (stdMaxwellian 3 x.2)
    L u (j z) = -(match side with
      | .first => physicalPhaseCollision K q f φ
      | .second => physicalPhaseCollision K f q φ) := by
  intro q
  let D := F hK n ℓ c hc
  let R := toPlain hK (n := n) hℓ c hc
  let P := R (D φ)
  let B := spatialFixedInputCLM hK hγ side
  have hPH (u : W K n ℓ c hc) {f : Phase → ℝ} (hf : Measurable f)
      (hu : u.toEnergy.representative =ᵐ[volume] f) :
      B (R u) P = -(match side with
        | .first => physicalPhaseCollision K q f φ
        | .second => physicalPhaseCollision K f q φ) := by
    change spatialFixedInputCLM hK hγ side (R u) P = _
    rw [spatialFixedInputCLM_apply]
    exact spatialFixedInputForm_eq_physical hK hγ side (R u) P hf
      φ.property.1.continuous.measurable ((toPlain_rep hK hℓ c hc u).trans hu)
      ((toPlain_rep hK hℓ c hc (D φ)).trans (core_scaled_representative hK n ℓ c hc φ))
  have hCore (f : S) : L (D f) (j z) = B (R (D f)) P := by
    rw [hPH _ f.property.1.continuous.measurable (core_scaled_representative hK n ℓ c hc f)]
    let T : StrongDual ℝ (FixedTest n ℓ s γ) := -((L (D f)).comp j)
    have hT (g : S) : T (smoothEnergyLinear (I (n + 1) (n + 1))
        (fun _ => ℓ + fixedTestShift s γ) g) = side.pairing K [] [] f
          (scaledFixedEnergyAdjoint n ℓ c g) := by
      rw [show T = -((L (D f)).comp j) from rfl, neg_apply,
        ContinuousLinearMap.comp_apply, test_inclusion_core hK c hc j hj, hL]
      exact neg_sum_fixedComponents hK n ℓ c side f g
    have h := scaledFixedCutoff_pairing_agreement hK hℓ c hc side f T hT φ z hz
    change -(L (D f) (j z)) = _ at h
    calc
      _ = -side.pairing K [] [] f φ := by simpa only [neg_neg] using congrArg Neg.neg h
      _ = _ := congrArg Neg.neg (hK.physicalFixedPairing_eq_core side f φ).symm
  have hd : DenseRange D := (scaleDissipationEquiv c hc).surjective.denseRange.comp
    (denseRange_fixedDissipationCore hK n ℓ) (scaleDissipation c hc).continuous
  have hCont : Continuous (fun y : W K n ℓ c hc => B (R y) P) := by
    change Continuous ((B.flip P) ∘ R)
    exact (B.flip P).continuous.comp R.continuous
  have he : L u (j z) = B (R u) P := hd.induction_on u (isClosed_eq (L.flip (j z)).continuous
    hCont) hCore
  exact he.trans (hPH u hf hu)
end KineticTheory.Boltzmann.AMUXY.AA
