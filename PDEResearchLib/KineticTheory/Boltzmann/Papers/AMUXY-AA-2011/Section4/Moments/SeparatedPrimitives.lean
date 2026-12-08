import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.TimePrimitives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.CollisionTensorTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroTensor
/-! # Moment primitives from separated physical tests -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal LineDeriv RealInnerProductSpace SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "H" => PhaseL2 3 3
local notation "W" => fun K n => PhaseDissipationSpace K (derivativeOrders n 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "m" => velocityMoment (volume : Measure V)
local notation "e" => fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
/-- A tensor paired against the phase pivot tests its velocity moment. -/
theorem inner_macroTensorLp_moment (y : H) (c ψ : S) :
    ⟪y, macroTensorLp (c.toLp 2 volume) (ψ.toLp 2 volume)⟫ =
      ∫ x, c x * m y ψ x := by
  have h := macroTensorLp_scalar_ae (c.toLp 2 volume) ψ
  have hc : (fun z : Phase => (c.toLp 2 volume) z.1) =ᵐ[volume] fun z => c z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq (c.coeFn_toLp 2 volume)
  have he := h.trans (hc.mul (EventuallyEq.rfl (f := fun z : Phase => ψ z.2)))
  have hL : MemLp (fun z : Phase => c z.1 * ψ z.2) 2 volume := (Lp.memLp _).ae_eq he
  rw [MeasureTheory.L2.inner_def]
  refine (integral_congr_ae (he.mono fun z hz => ?_)).trans
    (integral_mul_velocityMoment y c ψ ((Lp.memLp y).integrable_mul hL))
  change ⟪y z, (macroTensorLp (c.toLp 2 volume) (ψ.toLp 2 volume) : H) z⟫ =
    y z * (c z.1 * ψ z.2)
  simp only [Real.inner_apply, hz, Pi.mul_apply]
/-- Free transport of a separated test puts one weak spatial derivative on the flux moment. -/
theorem inner_tensorTransport_eq_flux {K : CollisionKernel 3} {n : ℕ}
    (u : W K n) (hn : 0 < n) (c ψ : S) :
    ⟪u.toEnergy.components ⟨0, (derivativeOrders n 0).zero_mem⟩,
      ∑ i : Fin 3, macroTensorLp ((∂_{e i} c).toLp 2 volume)
        ((velocityCoordinateTest i ψ).toLp 2 volume)⟫ =
      -(∫ x, c x * spatialFluxDivergence u ψ 0 x) := by
  let a : PhaseDerivativeIndex (derivativeOrders n 0) := ⟨0, (derivativeOrders n 0).zero_mem⟩
  have hy : (u.toEnergy.components a : Phase → ℝ) = u.toEnergy.representative := by
    change rawSpatialField u = u.toEnergy.representative
    exact rawSpatialField_eq_representative u
  have h₀ : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < n := by simpa using hn
  have h₁ (i : Fin 3) : ∑ j, (0 + Pi.single i 1 : Fin 3 → ℕ) j ≤ n := by
    simpa [Finset.sum_pi_single'] using (show 1 ≤ n by omega)
  let g (i : Fin 3) := spatialMomentDerivative u (velocityCoordinateTest i ψ) (0 + Pi.single i 1)
  have hG (i : Fin 3) : Integrable (fun x => c x * g i x) volume :=
    (c.memLp 2 volume).integrable_mul (memLp_spatialMomentDerivative u _ (h₁ i))
  rw [show (fun x => c x * spatialFluxDivergence u ψ 0 x) =
      (fun x => ∑ i, c x * g i x) by ext x; simp [spatialFluxDivergence, g, Finset.mul_sum],
    integral_finsetSum _ (fun i _ => hG i), ← Finset.sum_neg_distrib, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hW := hasWeakLineDeriv_spatialMomentDerivative u (velocityCoordinateTest i ψ) h₀ i
  have h := hW.integral_lineDerivOp_smul_eq_neg (memLp_spatialMomentDerivative u _ h₀.le)
    (memLp_spatialMomentDerivative u _ (h₁ i)) c
  rw [inner_macroTensorLp_moment]
  change (∫ x, (∂_{e i} c) x * m (u.toEnergy.components a) (velocityCoordinateTest i ψ) x) = _
  rw [hy, ← spatialMomentDerivative_zero]
  exact h
private theorem inner_momentTest_eq {q : Z} {f : V → ℝ} (hq : (q : V → ℝ) =ᵐ[volume] f) (c : S) :
    ⟪q, c.toLp 2 volume⟫ = ∫ x, c x * f x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq, c.coeFn_toLp 2 volume] with x hx hcx
  change ⟪q x, (c.toLp 2 volume) x⟫ = _
  rw [Real.inner_apply, hx, hcx]
  exact mul_comm _ _
/-- A physical equation on separated tests determines the time primitive of its moment. -/
theorem ae_eq_moment_primitive_of_separated_tests {T : ℝ} {q r : ℝ → Z} {q₀ : Z}
    (hq : IntegrableOn q (Ioo 0 T)) (hr : IntegrableOn r (Ioo 0 T))
    (hTest : ∀ (c : S), HasCompactSupport c → ∀ η : ℝ → ℝ,
      ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      -(∫ t in Ioo 0 T, ⟪q t, c.toLp 2 volume⟫ * deriv η t) =
        η 0 * ⟪q₀, c.toLp 2 volume⟫ + ∫ t in Ioo 0 T, ⟪r t, c.toLp 2 volume⟫ * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  let C := {z : Z | ∃ c : S, HasCompactSupport c ∧ c.toLp 2 volume = z}
  have hD : Dense C := (dense_range_toLp_of_hasCompactSupport (μ := (volume : Measure V))
    (p := 2) (by norm_num)).mono (by
      rintro z ⟨c, rfl⟩
      refine ⟨c.2.1.toSchwartzMap c.2.2, c.2.1, ?_⟩
      apply Lp.ext
      exact ((c.2.1.toSchwartzMap c.2.2).coeFn_toLp 2 volume).trans
        (MemLp.coeFn_toLp _).symm)
  apply ae_eq_add_intervalIntegral_of_forall_weak_initial
    (hD.mono (Submodule.subset_span (R := ℝ))) hq hr
  rintro z ⟨c, hc, rfl⟩ η hη hEnd
  exact hTest c hc η hη hEnd
local notation "U" => fun n => PhaseSobolevSpace (derivativeOrders n 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
private abbrev spatialZeroIndex (n : ℕ) : PhaseDerivativeIndex (derivativeOrders n 0) :=
  ⟨0, (derivativeOrders n 0).zero_mem⟩
/-- The equation tested by a smooth compact spatial factor, a smooth time factor and a Schwartz
velocity profile, after integration by parts in the spatial flux. -/
def HardSeparatedMomentTests {K : CollisionKernel 3} {n : ℕ} (T : ℝ)
    (u₀ : U n) (u : ℝ → W K n) : Prop :=
  ∀ (c ψ : S), HasCompactSupport c → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
    (∀ t, T ≤ t → η t = 0) →
    let g (t : ℝ) := (u t).toEnergy.representative
    let φ := schwartzTensor c ψ;
    -(∫ t in Ioo 0 T, (∫ x, c x * m (g t) ψ x) * deriv η t) =
      η 0 * (∫ x, c x * m u₀.representative ψ x) + ∫ t in Ioo 0 T,
        (physicalPhaseCollision K (g t) (g t) φ - physicalLinearizedPairing K (g t) φ -
          ∫ x, c x * spatialFluxDivergence (u t) ψ 0 x) * η t
/-- The separated physical tests give the total and conserved moment primitives on the
spatial restriction of the hard-potential solution. -/
theorem hardSpatialMomentPrimitives_of_separatedTests
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) {n : ℕ} (hn : 3 ≤ n) {T M : ℝ}
    {u₀ : U n} {u : ℝ → W K n} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (hTest : HardSeparatedMomentTests T u₀ u) :
    HardSpatialMomentPrimitives hK hhard hn T u₀ u := by
  have hz : (∑ i : Fin 3, (0 : Fin 3 → ℕ) i) < n := by simp; omega
  have hMoment (ψ : S) (t : ℝ) :
      (spatialMomentCLM ψ (spatialZeroIndex n) (u t) : V → ℝ) =ᵐ[volume]
        m (u t).toEnergy.representative ψ := by
    have h := spatialMomentCLM_apply_ae (u t) ψ hz.le
    simpa only [spatialMomentDerivative_zero, momentSpatialIndex_zero] using h
  have hBasis (j : HydroIdx 3) :
      (macroBasisSchwartz j : V → ℝ) = macroProj 0 1 (macroBasis 0 1 j) := by
    funext v
    rw [macroProj_macroBasis one_pos (by decide : 0 < 3), macroBasisSchwartz_apply]
  constructor
  · intro a ha i
    apply hardAe_eq_differentiatedMoment_primitive hK hhard hn i u₀ u hu hM _ a ha
    let ψ := macroMomentDual i
    let Q := spatialMomentCLM (K := K) ψ (spatialZeroIndex n)
    have hq := ((Q.comp_memLp' hu).integrable one_le_two)
    have hr := ((memLp_hardSpatialMomentSource hK hhard hn hz i hu hM).integrable one_le_two)
    refine ae_eq_moment_primitive_of_separated_tests hq hr fun c hc η hη hEnd => ?_
    have hL (t : ℝ) := inner_momentTest_eq (hMoment ψ t) c
    have h₀ := inner_momentTest_eq (spatialEnergyMomentCLM_zero_apply_ae u₀ ψ) c
    have hR (t : ℝ) := inner_momentTest_eq (q := hardSpatialMomentSource hK hhard hn hz i (u t))
      EventuallyEq.rfl c
    change -(∫ t in Ioo 0 T, ⟪Q (u t), c.toLp 2 volume⟫ * deriv η t) =
      η 0 * ⟪spatialEnergyMomentCLM ψ (spatialZeroIndex n) u₀, c.toLp 2 volume⟫ +
        ∫ t in Ioo 0 T, ⟪hardSpatialMomentSource hK hhard hn hz i (u t), c.toLp 2 volume⟫ * η t
    simp only [Q, hL, h₀, hR]
    refine (hTest c ψ hc η hη hEnd).trans (congrArg
      (fun z => η 0 * (∫ x, c x * m u₀.representative ψ x) + z) ?_)
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      have h := integral_hardSpatialMomentSource_zero hK hhard hn hz i (u t) (c.memLp 2 volume)
      dsimp only at h ⊢
      rw [h]
      rw [show (schwartzTensor c ψ : Phase → ℝ) =
        (fun z => c z.1 * (macroMomentDual i) z.2) from rfl]
      ring
  · intro a ha i
    apply ae_eq_macroPolynomial_primitive (by omega) u₀ u hu _ ha i
    intro j
    let ψ := macroBasisSchwartz j
    let Q := spatialMomentCLM (K := K) ψ (spatialZeroIndex n)
    have hq := ((Q.comp_memLp' hu).integrable one_le_two)
    have hr := (((spatialFluxDivergenceCLM ψ hz).comp_memLp' hu).neg.integrable one_le_two)
    refine ae_eq_moment_primitive_of_separated_tests hq hr fun c hc η hη hEnd => ?_
    have hR (t : ℝ) :
        ((-spatialFluxDivergenceCLM ψ hz (u t) : Z) : V → ℝ) =ᵐ[volume]
          fun x => -spatialFluxDivergence (u t) ψ 0 x :=
      (Lp.coeFn_neg _).trans ((spatialFluxDivergenceCLM_apply_ae (u t) ψ hz).neg)
    have hLeft (t : ℝ) := inner_momentTest_eq (hMoment ψ t) c
    have h₀ := inner_momentTest_eq (spatialEnergyMomentCLM_zero_apply_ae u₀ ψ) c
    have hRight (t : ℝ) := inner_momentTest_eq (hR t) c
    change -(∫ t in Ioo 0 T, ⟪Q (u t), c.toLp 2 volume⟫ * deriv η t) =
      η 0 * ⟪spatialEnergyMomentCLM ψ (spatialZeroIndex n) u₀, c.toLp 2 volume⟫ +
        ∫ t in Ioo 0 T, ⟪-spatialFluxDivergenceCLM ψ hz (u t), c.toLp 2 volume⟫ * η t
    simp only [Q, hLeft, h₀, hRight]
    refine (hTest c ψ hc η hη hEnd).trans (congrArg
      (fun z => η 0 * (∫ x, c x * m u₀.representative ψ x) + z) ?_)
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      have hRep := rawSpatialField_eq_representative (u t)
      obtain ⟨hL, hQ⟩ := hK.physicalCollisionMoments_eq_zero (hhard.trilinear_range hK)
        (hRep ▸ rawSpatialField_measurable (u t)) (hRep ▸ (rawSpatialField_finite (u t)).1)
        (hRep ▸ (rawSpatialField_finite (u t)).2) c ψ (hBasis j)
      change physicalLinearizedPairing K (u t).toEnergy.representative
        (schwartzTensor c ψ) = 0 at hL
      change physicalPhaseCollision K (u t).toEnergy.representative (u t).toEnergy.representative
        (schwartzTensor c ψ) = 0 at hQ
      simp only [hL, hQ, sub_zero, zero_sub, mul_neg, integral_neg]
/-- The zeroth fixed-weight equation on compact tests supplies the separated moment tests
on the unweighted spatial restriction. -/
theorem hardSeparatedMomentTests_of_compactEquation
    {K : CollisionKernel 3} {s γ ℓ T : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (B₁ B₂ : FixedDissipation K n ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ)
    (Q : FixedDissipation K n ℓ →L[ℝ] FixedDissipation K n ℓ →L[ℝ]
      PlainCollisionGraph K →L[ℝ] ℝ)
    (u₀ : FixedEnergy n ℓ) (u : ℝ → FixedDissipation K n ℓ)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    let a : PhaseDerivativeIndex (derivativeOrders n n) := ⟨0, (derivativeOrders n n).zero_mem⟩
    let G := fixedDissipationCore hK n ℓ
    let j := hK.smoothGraphLinear 0 0 0
    let h := fun _ _ => hℓ
    let y₀ := (spatialEnergyRestriction h u₀).components (spatialZeroIndex n)
    let R := spatialDissipationRestriction hK h
    let y (t : ℝ) := (R (u t)).toEnergy.components (spatialZeroIndex n)
    let F (t : ℝ) := Q (u t) (u t) - B₁ (u t) - B₂ (u t)
    ∀ (_h₁ : ∀ f φ : smoothCollisionCore, B₁ (G f) (j φ) =
      FixedCollisionInput.first.derivativeComponentCore hK a.val 0 f φ)
      (_h₂ : ∀ f φ : smoothCollisionCore, B₂ (G f) (j φ) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val 0 f φ)
      (_hQ : ∀ f g φ : smoothCollisionCore, Q (G f) (G g) (j φ) =
        fixedDerivativeCollisionCore hK a 0 f g φ)
      (_hF : IntegrableOn F (Ioo 0 T))
      (_hEq : ∀ φ : smoothCollisionCore, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
        (∀ t, T ≤ t → η t = 0) →
        -(∫ t in Ioo 0 T, ⟪y t, plainFieldL2 K (j φ)⟫ * deriv η t) =
          η 0 * ⟪y₀, plainFieldL2 K (j φ)⟫ + ∫ t in Ioo 0 T,
            (F t (j φ) + ⟪y t, plainFieldL2 K (j (phaseTransportCore φ))⟫) * η t),
      HardSeparatedMomentTests T (spatialEnergyRestriction h u₀) (fun t => R (u t)) := by
  intro a G j h y₀ R y F h₁ h₂ hQ hF hEq c ψ hc η hη hEnd
  have hRep (t : ℝ) : (u t).toEnergy.representative =ᵐ[volume]
      (R (u t)).toEnergy.representative :=
    (dissipationRestriction_representative hK _ _ (u t)).symm
  have hM (t : ℝ) : Measurable (R (u t)).toEnergy.representative := by
    rw [← rawSpatialField_eq_representative]
    exact rawSpatialField_measurable _
  let Y := (PiLp.proj 2 _ (spatialZeroIndex n)).comp
    (PhaseSobolevSpace.componentsIsometry.toContinuousLinearMap.comp
      (PhaseDissipationSpace.toEnergy.comp R))
  have hy : IntegrableOn y (Ioo 0 T) := (Y.comp_memLp' hu).integrable one_le_two
  have he := testedCollisionTransport_tensor hK hγ hℓ B₁ B₂ Q h₁ h₂ hQ y₀ u y hy
    (hη.of_le (by simp)) (fun t => (R (u t)).toEnergy.representative) hM hRep hF
    (fun φ => hEq φ η hη hEnd) c hc ψ
  dsimp only at he
  have hY (t : ℝ) : (y t : Phase → ℝ) = (R (u t)).toEnergy.representative :=
    rawSpatialField_eq_representative _
  have hY₀ : (y₀ : Phase → ℝ) = (spatialEnergyRestriction h u₀).representative := by
    funext z
    unfold PhaseSobolevSpace.representative
    rw [show (0 : PhaseMultiIndex 3 3) = (spatialZeroIndex n).val by rfl,
      phaseComponentRepresentative_apply]
    change _ = (bracket z.2 ^ (0 : ℝ))⁻¹ * y₀ z
    simp
  have hTransport (t : ℝ) := inner_tensorTransport_eq_flux (R (u t)) hn c ψ
  change ∀ t, ⟪y t, _⟫ = _ at hTransport
  simp only [inner_macroTensorLp_moment, hY, hY₀, hTransport] at he
  simpa only [sub_eq_add_neg] using he
end KineticTheory.Boltzmann.AMUXY.AA
