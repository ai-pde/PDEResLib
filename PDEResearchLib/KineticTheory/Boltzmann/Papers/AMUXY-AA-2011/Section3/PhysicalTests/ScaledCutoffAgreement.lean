import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.CutoffTestBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.ScaledTestAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.CollisionCoreBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.CutoffRiesz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.CollisionRieszAgreement
/-! # Agreement of the continuous forms with the lifted physical test -/
open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "D" => smoothPhaseDerivatives
private theorem exists_cutoffAdjointComponent_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (f g : FixedCutoffField) (hc : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    (a : A) (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε > 0, ∀ R : ℝ, ∀ φ : S,
      ‖phaseBackgroundPairing (relativeSpeedRestriction (K.angularTruncation ε) R)
        (maxwellianDerivative []) f.field g.field
        (D (phaseBracketMul (2 * ℓ) (D φ a)) a)‖ₑ ≤
      C * sliceDissipation K (phaseBracketMul ℓ (D φ a)) ^ (1 / 2 : ℝ) := by
  obtain ⟨k, hk₀⟩ := exists_phaseWordIndex_eq a
  let l := phaseLeibnizTerms k ⟨0, 0, []⟩
  choose C hC hBounds using fun t : PhaseLeibnizTerm =>
    exists_hardFixedCutoffField_weightedTest hK f g hc t.first t.second t.maxwellian ℓ
  have hSum : (l.map C).sum ≠ ⊤ := by
    induction l with
    | nil => simp
    | cons t l ih => exact ENNReal.add_ne_top.2 ⟨hC t, ih⟩
  refine ⟨(l.map C).sum, hSum, fun ε hε R φ => ?_⟩
  let J := relativeSpeedRestriction (K.angularTruncation ε) R
  let u := smoothCollisionCoreWeight ℓ (smoothCollisionCoreDerivative a φ)
  let h := smoothCollisionCoreWeight ℓ u
  have hJ : J.collisionMeasure ≤ K.collisionMeasure := by
    rw [relativeSpeedRestriction_collisionMeasure]
    exact Measure.restrict_le_self.trans (collisionMeasure_angularTruncation_le K ε)
  let F (t : PhaseLeibnizTerm) := phaseBackgroundPairing J
    (maxwellianDerivative t.maxwellian) (D f.field t.first) (D g.field t.second) h
  have hF (t : PhaseLeibnizTerm) : ‖F t‖ₑ ≤ C t * sliceDissipation K u ^ (1 / 2 : ℝ) :=
    (hBounds t u).2 J hJ
  have hL := hK.cutoffPhaseLeibnizTerms_eq_tested (R := R) hk hkin hε k f.smooth g.smooth
    f.schwartzSlices g.schwartzSlices h
  change (l.map F).sum = _ at hL
  have hW : (h : Phase → ℝ) = phaseBracketMul (2 * ℓ) (D φ a) :=
    phaseBracketMul_twice ℓ _
  rw [hk₀, hW] at hL
  have hE : ‖(l.map F).sum‖ₑ ≤ (l.map C).sum * sliceDissipation K u ^ (1 / 2 : ℝ) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact (enorm_add_le _ _).trans (add_le_add (hF t) ih)
  rw [hL, enorm_mul, ← ofReal_norm, norm_pow, norm_neg, norm_one, one_pow,
    ENNReal.ofReal_one, one_mul] at hE
  exact hE
/-- A continuous tested form agrees with the physical pairing on the lifted
test. The cutoff approximation is used only on fixed smooth input fields. -/
private theorem scaledCutoff_pairing_agreement_of_measurable
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (f g : FixedCutoffField) (hfg : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    (T : StrongDual ℝ (FixedTest n ℓ s γ))
    (hCore : ∀ φ : S, T (smoothEnergyLinear (I (n + 1) (n + 1))
      (fun _ => ℓ + fixedTestShift s γ) φ) = phaseBackgroundPairing K
        (maxwellianDerivative []) f.field g.field (scaledFixedEnergyAdjoint n ℓ c φ))
    (φ : S) (v : FixedTest n ℓ s γ)
    (hv : ∀ u : FixedEnergy n ℓ,
      ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ v), scaleEnergy c hc u⟫ =
        phasePhysicalTestDual φ u) :
    T v = phaseBackgroundPairing K (maxwellianDerivative []) f.field g.field φ := by
  let I' := I (n + 1) (n + 1)
  let V' := FixedTest n ℓ s γ
  let F₀ := smoothEnergyLinear I' (fun _ => ℓ + fixedTestShift s γ)
  let j := fixedTestToEnergy n ℓ s γ
  let j₀ := (exists_fixedTestToDissipation hK n ℓ).choose
  let adj := scaledFixedEnergyAdjoint n ℓ c
  let m := maxwellianDerivative []
  let l := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℝ)
  choose F hF using f.schwartzSlices 0
  choose G hG using g.schwartzSlices 0
  simp only [smoothPhaseDerivatives_zero] at hF hG
  have hP (z : ℝ × ℝ) (hz : 0 < z.1) := hK.exists_cutoffCollision_pivot (R := z.2)
    hk hkin hz (I n n) (fun _ => ℓ) (fun _ _ => hℓ) f.smooth g.smooth hfg F G hF hG m
  let U (z : ℝ × ℝ) : FixedEnergy n ℓ := if hz : 0 < z.1 then (hP z hz).choose else 0
  let Q (z : ℝ × ℝ) : StrongDual ℝ V' :=
    (innerSL ℝ (scaleEnergy c hc (U z))).comp ((scaleEnergy c hc).comp j)
  let Kcut (z : ℝ × ℝ) := relativeSpeedRestriction (K.angularTruncation z.1) z.2
  have hPhys (z : ℝ × ℝ) (hz : 0 < z.1) (ψ : S) :
      phasePhysicalTestDual ψ (U z) = phaseBackgroundPairing (Kcut z) m f.field g.field ψ := by
    rw [show U z = (hP z hz).choose from dif_pos hz]
    exact ((hP z hz).choose_spec ψ).1
  have hj (ψ : S) : j (F₀ ψ) = smoothEnergyLinear (I n n) (fun _ => ℓ) ψ := by
    apply PhaseSobolevSpace.ext_ae
    exact ((fixedTestToEnergy_representative n ℓ s γ _).trans
      (smoothEnergyLinear_spec _ _ ψ).1).trans (smoothEnergyLinear_spec _ _ ψ).1.symm
  have hj₀ (ψ : S) : j₀ (F₀ ψ) = fixedDissipationCore hK n ℓ ψ := by
    apply PhaseDissipationSpace.toEnergy_injective
    have he := congrArg (fun L : V' →L[ℝ] FixedEnergy n ℓ => L (F₀ ψ))
      (exists_fixedTestToDissipation hK n ℓ).choose_spec
    exact he.trans ((hj ψ).trans
      (IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy _ _ _ _).symm)
  have hQ (z : ℝ × ℝ) (hz : 0 < z.1) (ψ : S) :
      Q z (F₀ ψ) = phaseBackgroundPairing (Kcut z) m f.field g.field (adj ψ) := by
    change ⟪scaleEnergy c hc (U z), scaleEnergy c hc (j (F₀ ψ))⟫ = _
    rw [hj, inner_scaledFixedEnergyCore_eq_testDual hℓ, hPhys z hz]
  choose C hC hBound using fun a : Ix (I n n) =>
    exists_cutoffAdjointComponent_le hK hk hkin f g hfg a.val ℓ
  let B := ∑ a : Ix (I n n), ENNReal.ofReal (c a.val ^ 2) * C a
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hC a)
  have hUniform (z : ℝ × ℝ) (hz : 0 < z.1) (ψ : S) :
      ‖Q z (F₀ ψ)‖ ≤ (B.toReal * ‖j₀‖) * ‖F₀ ψ‖ := by
    have hQuad (a : Ix (I n n)) :
        ‖fixedPhysicalTestLinear (U z) (fixedEnergyAdjointComponent ℓ a.val ψ)‖ₑ ≤
          C a * ‖(j₀ (F₀ ψ)).coordinates.snd‖ₑ := by
      have h := hBound a z.1 hz z.2 ψ
      let A₀ := (smoothCollisionCoreDerivative a.val).comp
        ((smoothCollisionCoreWeight (2 * ℓ)).comp (smoothCollisionCoreDerivative a.val)) ψ
      have he : fixedEnergyAdjointComponent ℓ a.val ψ = (-1 : ℝ) ^ (∑ i, a.val i) • A₀ := rfl
      rw [he, map_smul, smul_eq_mul, enorm_mul,
        show ‖(-1 : ℝ) ^ (∑ i, a.val i)‖ₑ = 1 from by
          rw [← ofReal_norm, norm_pow, norm_neg, norm_one, one_pow, ENNReal.ofReal_one],
        one_mul]
      change ‖phasePhysicalTestDual A₀ (U z)‖ₑ ≤ _
      rw [hPhys z hz A₀, hj₀]
      exact h.trans (mul_le_mul' le_rfl (fixedDissipationCore_slice_le hK ψ a))
    have hSum : ‖Q z (F₀ ψ)‖ₑ ≤ B * ‖(j₀ (F₀ ψ)).coordinates.snd‖ₑ := by
      rw [hQ z hz, ← hPhys z hz]
      change ‖fixedPhysicalTestLinear (U z) (adj ψ)‖ₑ ≤ _
      simp only [adj, scaledFixedEnergyAdjoint, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_smul, smul_eq_mul]
      refine (enorm_sum_le _ _).trans ?_
      unfold B
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [enorm_mul, ← ofReal_norm (c a.val ^ 2),
        Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
      exact mul_le_mul' le_rfl (hQuad a)
    have hSize : ‖(j₀ (F₀ ψ)).coordinates.snd‖ ≤ ‖j₀‖ * ‖F₀ ψ‖ :=
      (WithLp.norm_snd_le _ (j₀ (F₀ ψ)).coordinates).trans (j₀.le_opNorm _)
    have h := ENNReal.toReal_mono (by finiteness) hSum
    rw [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hSize ENNReal.toReal_nonneg).trans_eq
      (mul_assoc ..).symm)
  have hd := denseRange_smoothEnergyLinear I' (p := fun _ => ℓ + fixedTestShift s γ) antitone_const
  have hNorm (z : ℝ × ℝ) : ‖Q z‖ ≤ B.toReal * ‖j₀‖ := by
    by_cases hz : 0 < z.1
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro ψ
      refine hd.induction_on ψ
        (isClosed_le (Q z).continuous.norm (continuous_const.mul continuous_norm)) fun ψ => ?_
      exact hUniform z hz ψ
    · have hZero : Q z = 0 := by ext ψ; simp [Q, U, hz]
      rw [hZero, norm_zero]
      positivity
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε : ∀ᶠ z in l, 0 < z.1 :=
    eventually_curry_iff.2 (hPos.mono fun _ hx => Eventually.of_forall fun _ => hx)
  haveI : NeBot l := ⟨fun h => by
    have he : ∀ᶠ _ in l, False := eventually_false_iff_eq_bot.2 h
    have ha := eventually_curry_iff.mp he
    simp only [eventually_const] at ha⟩
  obtain ⟨_, _, hAbs⟩ := exists_hardFixedCutoffField_weightedTest hK f g hfg 0 0 [] 0
  have hInt (ψ : S) :=
    (hAbs ψ).1
  have hWeight (ψ : S) : phaseBracketMul 0 (ψ : Phase → ℝ) = ψ := by
    funext z
    simp [phaseBracketMul]
  simp only [smoothPhaseDerivatives_zero, hWeight] at hInt
  have hTest (ψ : S) : Tendsto (fun z => Q z (F₀ ψ)) l (𝓝 (T (F₀ ψ))) := by
    rw [hCore]
    exact (tendsto_phaseBackgroundPairing_cutoffs hk hK.measurable_angular (hInt (adj ψ))).congr'
      (hε.mono fun z hz => (hQ z hz ψ).symm)
  have hLim : Tendsto (fun z => Q z v) l (𝓝 (T v)) :=
    ContinuousLinearMap.tendsto_apply_of_dense hNorm hd (by rintro _ ⟨ψ, rfl⟩; exact hTest ψ) v
  have hP' : Tendsto (fun z => Q z v) l (𝓝 (phaseBackgroundPairing K m f.field g.field φ)) := by
    refine (tendsto_phaseBackgroundPairing_cutoffs hk hK.measurable_angular (hInt φ)).congr' ?_
    filter_upwards [hε] with z hz
    change _ = ⟪scaleEnergy c hc (U z), scaleEnergy c hc (j v)⟫
    rw [real_inner_comm, hv, hPhys z hz]
  exact tendsto_nhds_unique hLim hP'
/-- The cutoff test identity depends only on the collision measure of the power-law kernel. -/
theorem scaledCutoff_pairing_agreement
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (c : A → ℝ) (hc : ∀ a, 0 < c a)
    (f g : FixedCutoffField) (hfg : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    (T : StrongDual ℝ (FixedTest n ℓ s γ))
    (hCore : ∀ φ : S, T (smoothEnergyLinear (I (n + 1) (n + 1))
      (fun _ => ℓ + fixedTestShift s γ) φ) = phaseBackgroundPairing K
        (maxwellianDerivative []) f.field g.field (scaledFixedEnergyAdjoint n ℓ c φ))
    (φ : S) (v : FixedTest n ℓ s γ)
    (hv : ∀ u : FixedEnergy n ℓ,
      ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ v), scaleEnergy c hc u⟫ =
        phasePhysicalTestDual φ u) :
    T v = phaseBackgroundPairing K (maxwellianDerivative []) f.field g.field φ := by
  obtain ⟨J, hJ, hk, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  simp only [phaseBackgroundPairing, backgroundCollisionPairing, hmeasure] at hCore ⊢
  exact scaledCutoff_pairing_agreement_of_measurable hJ hk hkin hℓ c hc f g hfg T hCore φ v hv
end KineticTheory.Boltzmann.AMUXY.AA
