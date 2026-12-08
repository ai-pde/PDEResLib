import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.TensorTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeLinearized
/-! # Collision forms on Gaussian velocity tensor tests -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff LineDeriv RealInnerProductSpace SchwartzMap Topology ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "P" => PlainCollisionGraph
local notation "Y" => VelocityDissipationSpace
private theorem exists_integratedTensorFunctional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (U G : Lp E 2 (volume : Measure V)) (c : S) :
    ∃ L : E →L[ℝ] ℝ, ∀ w, L w = ∫ x : V, c x * B ![U x, G x, w] := by
  let b (x : V) : E →L[ℝ] ℝ := c x • B.curryRight ![U x, G x]
  have hb (x : V) (w : E) : b x w = c x * B ![U x, G x, w] := by
    change c x * B.curryRight ![U x, G x] w = _
    rw [ContinuousMultilinearMap.curryRight_apply]
    congr 2
    funext i
    fin_cases i <;> rfl
  let A := SchwartzMap.seminorm ℝ 0 0 c
  have hA (x : V) : ‖c x‖ ≤ A := SchwartzMap.norm_le_seminorm ℝ c x
  have hP : Integrable (fun x : V => ‖U x‖ * ‖G x‖) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp G).norm.mul' (Lp.memLp U).norm)
  have hI : Integrable b volume := by
    refine (hP.const_mul (A * ‖B‖)).mono' ?_ (ae_of_all _ fun x => ?_)
    · have h : Continuous (fun p : E × E => ![p.1, p.2]) := continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd
      have hc := (map_continuous B.curryRight).comp h
      exact c.continuous.aestronglyMeasurable.smul
        (hc.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable U).prodMk
          (Lp.aestronglyMeasurable G)))
    · calc
        ‖b x‖ = ‖c x‖ * ‖B.curryRight ![U x, G x]‖ := norm_smul _ _
        _ ≤ A * (‖B‖ * (‖U x‖ * ‖G x‖)) := by
          have h := B.curryRight.le_opNorm ![U x, G x]
          rw [Fin.prod_univ_two, ContinuousMultilinearMap.curryRight_norm] at h
          exact mul_le_mul (hA x) h (norm_nonneg _) ((norm_nonneg _).trans (hA x))
        _ = _ := by ring
  refine ⟨∫ x, b x, fun w => ?_⟩
  exact ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hI).symm.trans
    (integral_congr_ae (ae_of_all _ fun x => hb x w))
/-- The physical pairing of a tensor is continuous in its Schwartz velocity profile.
The spatial integral is bounded by the product of the two (L^2_x) graph norms and the
supremum norm of the spatial test. -/
theorem continuous_physicalTensorCollision {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (u v : P K) (c : S) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f)
    (hv : v.toEnergy.representative =ᵐ[volume] g) :
    Continuous (fun ψ : S => physicalPhaseCollision K f g (schwartzTensor c ψ)) := by
  let U := plainGraphSections K u
  let G := plainGraphSections K v
  let B := hK.globalCollisionForm hγ
  let F (ψ : S) := hK.schwartzToVelocityDissipation ψ
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    apply (WithLp.prod_continuous_toLp 2 _ _).comp
    exact (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)).continuous.prodMk
      hK.continuous_schwartzVelocityCollisionCoordinate
  obtain ⟨L, hL⟩ := exists_integratedTensorFunctional B U G c
  refine (L.continuous.comp hF).congr fun ψ => ?_
  have hFinite (z : P K) :
      MemLp z.toEnergy.representative 2 volume ∧
        sliceDissipation K z.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative, ← plainCollisionGraph_component_eq z plainZeroIndex]
    exact ⟨Lp.memLp _, ENNReal.pow_ne_top enorm_ne_top⟩
  have hFinite' (z : P K) {q : Phase → ℝ} (hq : Measurable q)
      (he : z.toEnergy.representative =ᵐ[volume] q) :
      MemLp q 2 volume ∧ sliceDissipation K q ≠ ⊤ := by
    refine ⟨(hFinite z).1.ae_eq he, ?_⟩
    rw [sliceDissipation_eq_eLpNorm_sq K hq,
      ← eLpNorm_congr_ae (phaseCollisionVector_congr_ae K he),
      ← sliceDissipation_eq_eLpNorm_sq K (measurable_plainRepresentative z)]
    exact (hFinite z).2
  have hf' := hFinite' u hf hu
  have hg' := hFinite' v hg hv
  change L (F ψ) = physicalPhaseCollision K f g (fun z => c z.1 * ψ z.2)
  rw [hK.physicalPhaseCollision_eq_integral_moment hγ hf hg hf'.1 hg'.1 hf'.2 hg'.2 c ψ]
  rw [hL]
  apply integral_congr_ae
  filter_upwards [plainGraphSections_ae u, plainGraphSections_ae v,
    ae_finite_velocity_section (measurable_plainRepresentative u) (hFinite u).1 (hFinite u).2,
    ae_finite_velocity_section (measurable_plainRepresentative v) (hFinite v).1 (hFinite v).2,
    Measure.ae_ae_of_ae_prod hu, Measure.ae_ae_of_ae_prod hv] with x hU hG hfx hgx hfu hgv
  change c x * B ![U x, G x, F ψ] = _
  rw [hU, hG]
  congr 1
  apply hK.globalCollisionForm_eq_of_ae hγ _ (f := ![fun z => f (x, z), fun z => g (x, z), ψ])
  · intro i
    fin_cases i
    exacts [hf.comp (by fun_prop), hg.comp (by fun_prop), ψ.continuous.measurable]
  · intro i
    fin_cases i
    exacts [hfx.2.2.trans hfu, hgx.2.2.trans hgv, ψ.coeFn_toLp 2 volume]
local notation "W" => FixedDissipation
local notation "X" => smoothCollisionCore
local notation "G" => fixedDissipationCore
private abbrev fixedZeroIndex (n : ℕ) : PhaseDerivativeIndex (derivativeOrders n n) :=
  ⟨0, (derivativeOrders n n).zero_mem⟩
private theorem weightedDerivativePhysicalCore_zero {n : ℕ} (φ : X) :
    weightedDerivativePhysicalCore (fixedZeroIndex n) 0 φ = φ := by
  apply Subtype.ext
  funext z
  change smoothPhaseDerivatives (phaseBracketMul 0 φ) 0 z = φ.val z
  simp [smoothPhaseDerivatives_zero, phaseBracketMul]
/-- Order-zero nonlinear collision tests agree with the physical form on Gaussian tensors.
Compact velocity cutoffs converge in the plain graph and in the physical pairing. -/
theorem fixedZeroCollision_tensor {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (hℓ : 0 ≤ ℓ)
    (Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hQ : ∀ f g h : X, Q (G hK n ℓ f) (G hK n ℓ g) (hK.smoothGraphLinear 0 0 0 h) =
      fixedDerivativeCollisionCore hK (fixedZeroIndex n) 0 f g h)
    (u v : W K n ℓ) (c ψ : S) (hc : HasCompactSupport c) (z : P K)
    (hz : z.toEnergy.representative =ᵐ[volume] schwartzTensor c ψ)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f)
    (hv : v.toEnergy.representative =ᵐ[volume] g) :
    Q u v z = physicalPhaseCollision K f g (schwartzTensor c ψ) := by
  obtain ⟨ψₙ, hψc, hψ⟩ := exists_compactVelocitySchwartz_tendsto ψ
  let c₀ := c.toLp 2 volume
  let T (j : ℕ) := compactPhaseTensor c (ψₙ j) hc (hψc j)
  let zₙ (j : ℕ) := hK.smoothGraphLinear 0 0 0 (T j)
  have hc₀ : (fun q : Phase => c₀ q.1) =ᵐ[volume] fun q => c q.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq (c.coeFn_toLp 2 volume)
  have hz' := hz.trans (hc₀.symm.mul (EventuallyEq.rfl (f := fun q : Phase => ψ q.2)))
  have hn (j : ℕ) : (zₙ j).toEnergy.representative =ᵐ[volume]
      fun q : Phase => c₀ q.1 * ψₙ j q.2 :=
    (hK.smoothGraphLinear_spec 0 0 0 (T j)).1.trans (hc₀.symm.mul EventuallyEq.rfl)
  have hl := ((Q u v).continuous.tendsto z).comp
    (tendsto_plainCollisionGraph_tensor hK c₀ hψ hz' hn)
  have hr := ((continuous_physicalTensorCollision hK hγ (fixedToPlain hK hℓ u)
    (fixedToPlain hK hℓ v) c hf hg ((fixedToPlain_representative hK hℓ u).trans hu)
    ((fixedToPlain_representative hK hℓ v).trans hv)).tendsto ψ).comp hψ
  refine tendsto_nhds_unique hl (hr.congr fun j => ?_)
  have he := fixedDerivativeCollision_eq_physical hK hγ (r := 0) hℓ (fixedZeroIndex n) Q hQ
    u v (T j) hf hg hu hv
  change physicalPhaseCollision K f g (T j) = Q u v (zₙ j)
  simpa only [weightedDerivativePhysicalCore_zero, Pi.zero_apply, Finset.sum_const_zero,
    pow_zero, one_mul] using he.symm
/-- The order-zero linearized test is the fixed-Maxwellian phase form on all plain graph tests. -/
theorem fixedZeroLinearized_eq_plain {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (hℓ : 0 ≤ ℓ)
    (side : FixedCollisionInput) (B : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ f h : X, B (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      side.derivativeComponentCore hK (fixedZeroIndex n).val
        0 f h)
    (u : W K n ℓ) (z : P K) :
    B u z = spatialFixedInputCLM hK hγ side (fixedToPlain hK hℓ u) z := by
  let A := spatialFixedInputCLM hK hγ side (fixedToPlain hK hℓ u)
  apply congrFun ((denseRange_plainCollisionCore hK).equalizer (B u).continuous A.continuous
    (funext fun φ => ?_)) z
  have hf := (measurable_plainRepresentative (fixedToPlain hK hℓ u))
  have hu := (fixedToPlain_representative hK hℓ u).symm
  have h := fixedLinearizedDerivative_eq_physical hK hγ (r := 0) hℓ (fixedZeroIndex n)
    side B hB u φ hf hu
  have he := spatialFixedInputForm_eq_physical hK hγ side (fixedToPlain hK hℓ u)
    (hK.smoothGraphLinear 0 0 0 φ) hf φ.property.1.continuous.measurable EventuallyEq.rfl
    (hK.smoothGraphLinear_spec 0 0 0 φ).1
  change B u _ = spatialFixedInputCLM _ _ _ _ _
  rw [spatialFixedInputCLM_apply, he]
  dsimp only at h
  rw [weightedDerivativePhysicalCore_zero] at h
  cases side <;> simpa only [linearizedPhysicalSlot, Pi.zero_apply, Finset.sum_const_zero,
    pow_zero, neg_mul, one_mul] using h
/-- The scalar equation tested by compact phase functions also holds on compact spatial tests
times any Schwartz velocity test. The collision source in the conclusion is the physical one. -/
theorem testedCollisionTransport_tensor {K : CollisionKernel 3} {s γ ℓ T : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (hℓ : 0 ≤ ℓ)
    (B₁ B₂ : W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (h₁ : ∀ f h : X, B₁ (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.first.derivativeComponentCore hK (fixedZeroIndex n).val 0 f h)
    (h₂ : ∀ f h : X, B₂ (G hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.second.derivativeComponentCore hK (fixedZeroIndex n).val 0 f h)
    (hQ : ∀ f g h : X, Q (G hK n ℓ f) (G hK n ℓ g) (hK.smoothGraphLinear 0 0 0 h) =
      fixedDerivativeCollisionCore hK (fixedZeroIndex n) 0 f g h)
    (u₀ : PhaseL2 3 3) (u : ℝ → W K n ℓ) (y : ℝ → PhaseL2 3 3)
    (hy : IntegrableOn y (Ioo 0 T)) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (f : ℝ → Phase → ℝ) (hf : ∀ t, Measurable (f t))
    (hu : ∀ t, (u t).toEnergy.representative =ᵐ[volume] f t) :
    let F (t : ℝ) := Q (u t) (u t) - B₁ (u t) - B₂ (u t)
    ∀ (_hF : IntegrableOn F (Ioo 0 T))
      (_hEq : ∀ φ : X, let v := hK.smoothGraphLinear 0 0 0 φ
        let w := plainFieldL2 K (hK.smoothGraphLinear 0 0 0 (phaseTransportCore φ));
        -(∫ t in Ioo 0 T, ⟪y t, plainFieldL2 K v⟫ * deriv η t) =
          η 0 * ⟪u₀, plainFieldL2 K v⟫ + ∫ t in Ioo 0 T, (F t v + ⟪y t, w⟫) * η t)
      (c : S) (_hc : HasCompactSupport c) (ψ : S),
      let w : PhaseL2 3 3 := ∑ i : Fin 3,
        macroTensorLp ((∂_{EuclideanSpace.single i (1 : ℝ)} c).toLp 2 volume)
          ((velocityCoordinateTest i ψ).toLp 2 volume)
      let z : PhaseL2 3 3 := macroTensorLp (c.toLp 2 volume) (ψ.toLp 2 volume)
      let φ := schwartzTensor c ψ;
      -(∫ t in Ioo 0 T, ⟪y t, z⟫ * deriv η t) =
        η 0 * ⟪u₀, z⟫ + ∫ t in Ioo 0 T, (physicalPhaseCollision K (f t) (f t) φ -
          physicalLinearizedPairing K (f t) φ + ⟪y t, w⟫) * η t := by
  intro F hF hEq c hc ψ w z φ
  obtain ⟨v, hv, he⟩ := testedTransport_tensor hK u₀ hy hF hη hEq c hc ψ
  have hz : plainFieldL2 K v = z := by
    apply Lp.ext
    rw [plainFieldL2_representative]
    have he := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure V))).ae_eq
      (c.coeFn_toLp 2 volume)
    exact hv.trans ((he.symm.mul EventuallyEq.rfl).trans
      (macroTensorLp_scalar_ae (c.toLp 2 volume) ψ).symm)
  rw [hz] at he
  refine he.trans (congrArg (η 0 * ⟪u₀, z⟫ + ·) (integral_congr_ae (ae_of_all _ fun t => ?_)))
  have hΦ : Measurable (φ : Phase → ℝ) := φ.continuous.measurable
  have hU := (fixedToPlain_representative hK hℓ (u t)).trans (hu t)
  have hQ' := fixedZeroCollision_tensor hK hγ hℓ Q hQ (u t) (u t) c ψ hc v hv
    (hf t) (hf t) (hu t) (hu t)
  have hB₁ := (fixedZeroLinearized_eq_plain hK hγ hℓ .first B₁ h₁ (u t) v).trans
    ((spatialFixedInputCLM_apply hK hγ .first _ _).trans
      (spatialFixedInputForm_eq_physical hK hγ .first _ _ (hf t) hΦ hU hv))
  have hB₂ := (fixedZeroLinearized_eq_plain hK hγ hℓ .second B₂ h₂ (u t) v).trans
    ((spatialFixedInputCLM_apply hK hγ .second _ _).trans
      (spatialFixedInputForm_eq_physical hK hγ .second _ _ (hf t) hΦ hU hv))
  simp only [F, sub_apply, hQ', hB₁, hB₂, physicalLinearizedPairing, φ]
  ring
end KineticTheory.Boltzmann.AMUXY.AA
