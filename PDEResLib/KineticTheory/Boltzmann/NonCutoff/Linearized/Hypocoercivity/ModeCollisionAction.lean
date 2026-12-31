import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.ModeMicroscopicWeight
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper

/-! # The action of the linearized collision operator on a velocity mode -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

open NonCutoff

local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1

/-- The form realization of the linearized collision action. The sign is the
dissipative sign in the generator. The datum `l` represents the Dirichlet form of
`f` against every test in the non-isotropic form domain. -/
structure IsModeVelocityCollisionAction (K : CollisionKernel 3) (f l : ModeVelocity) : Prop where
  /-- `f` has finite non-isotropic energy. -/
  formDomain : nonIsotropicEnergy K f ≠ ⊤
  /-- The pairing of `l` with a test function `g` of finite energy is minus the Dirichlet form. -/
  pairing : ∀ (g : Vel 3 → ℝ) (_ : Measurable g) (hg₂ : MemLp g 2 volume),
    nonIsotropicEnergy K g ≠ ⊤ →
    ⟪l, hg₂.toLp g⟫ = -(1 / 4 : ℝ) *
      ∫ z, linearizedDifference f z * linearizedDifference g z ∂K.collisionMeasure

/-- The real and imaginary parts satisfy the same linearized collision equation. -/
def IsModeCollisionAction (K : CollisionKernel 3) (f l : VelocityMode) : Prop :=
  IsModeVelocityCollisionAction K f.fst l.fst ∧ IsModeVelocityCollisionAction K f.snd l.snd

/-- The linearized collision difference of a measurable function is measurable. -/
private theorem measurable_modeCollisionDifference {f : Vel 3 → ℝ} (hf : Measurable f) :
    Measurable (linearizedDifference f) := by
  have he := continuous_collisionPair (d := 3) |>.measurable
  have h := measurable_perturbationTest hf
  exact ((h.comp he.snd).add (h.comp (measurable_swap.comp he.snd))).sub
    ((h.comp he.fst).add (h.comp (measurable_swap.comp he.fst)))

/-- A function with finite non-isotropic energy has finite Dirichlet form. -/
private theorem modeCollisionEnergy_finite {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {g : Vel 3 → ℝ}
    (hg : Measurable g) (hd : nonIsotropicEnergy K g ≠ ⊤) :
    linearizedDirichletForm K g ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hd)
    (linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
      hK.kinetic_power hK.measurable_angular hg)

/-- If the Dirichlet form is finite, the collision difference is square integrable. -/
private theorem memLp_modeCollisionDifference {K : CollisionKernel 3} {g : Vel 3 → ℝ}
    (hg : Measurable g) (hd : linearizedDirichletForm K g ≠ ⊤) :
    MemLp (linearizedDifference g) 2 K.collisionMeasure := by
  have hm := measurable_modeCollisionDifference hg
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ sq_nonneg _)]
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hd
  rw [linearizedDirichletForm, he, ENNReal.mul_top (by norm_num)]

/-- The integral of the squared collision difference is four times the Dirichlet form. -/
private theorem integral_modeCollisionDifference_sq {K : CollisionKernel 3}
    {f : Vel 3 → ℝ} (hf : Measurable f) :
    (∫ z, linearizedDifference f z ^ 2 ∂K.collisionMeasure) =
      4 * (linearizedDirichletForm K f).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((measurable_modeCollisionDifference hf).pow_const 2).aestronglyMeasurable]
  simp only [linearizedDirichletForm, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

/-- Pairing the collision action with its input recovers the negative Dirichlet energy. -/
theorem IsModeVelocityCollisionAction.inner_self {K : CollisionKernel 3} {f l : ModeVelocity}
    (h : IsModeVelocityCollisionAction K f l) :
    ⟪l, f⟫ = -(linearizedDirichletForm K f).toReal := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have e := h.pairing f hf (Lp.memLp f) h.formDomain
  have hsq : (∫ z, linearizedDifference f z * linearizedDifference f z ∂K.collisionMeasure) =
      4 * (linearizedDirichletForm K f).toReal := by
    simpa only [pow_two] using integral_modeCollisionDifference_sq (K := K) hf
  rw [Lp.toLp_coeFn, hsq] at e
  linarith only [e]

/-- Collision preserves all five macroscopic moments. -/
theorem IsModeVelocityCollisionAction.starProjection_eq_zero {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {f l : ModeVelocity}
    (h : IsModeVelocityCollisionAction K f l) :
    modeMacroVelocity.starProjection l = 0 := by
  rw [modeMacroVelocity_starProjection, velocityMacroProjection_apply]
  apply Finset.sum_eq_zero
  intro i _
  let ψ : 𝓢(Vel 3, ℝ) := macroBasisSchwartz i
  obtain ⟨C, _, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hψ : nonIsotropicEnergy K ψ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch ψ)
  have he : (ψ : Vel 3 → ℝ) = macroProj 0 1 (macroBasis 0 1 i) := by
    rw [macroProj_macroBasis one_pos (by decide : 0 < 3)]
    exact funext (macroBasisSchwartz_apply i)
  have e := h.pairing ψ ψ.continuous.measurable (ψ.memLp 2 two_ne_zero volume) hψ
  rw [← SchwartzMap.toLp_of_ne_zero ψ two_ne_zero] at e
  change ⟪l, ψ.toLp 2 volume⟫ = _ at e
  rw [show (∫ z, linearizedDifference f z * linearizedDifference ψ z ∂K.collisionMeasure) = 0 by
    simp only [he, linearizedDifference_macroProj_eq_zero, mul_zero, integral_zero], mul_zero] at e
  have e' : ⟪macroBasisL2 i, l⟫ = 0 := by
    rw [real_inner_comm]
    exact e
  rw [e', zero_smul]

/-- Testing the collision action against a Schwartz function costs at most the square root
of the Dirichlet energy times a constant depending on the test alone. -/
theorem exists_modeVelocityCollisionMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (φ : 𝓢(Vel 3, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f l : ModeVelocity}, IsModeVelocityCollisionAction K f l →
      |⟪φ.toLp 2 volume, l⟫| ≤ C * Real.sqrt (linearizedDirichletForm K f).toReal := by
  obtain ⟨A, _, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hφ := φ.continuous.measurable
  have hφD : nonIsotropicEnergy K φ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch φ)
  let D := Real.sqrt (linearizedDirichletForm K φ).toReal
  refine ⟨D, Real.sqrt_nonneg _, fun {f l} h ↦ ?_⟩
  have hf := (Lp.stronglyMeasurable f).measurable
  have hf₂ := memLp_modeCollisionDifference hf (modeCollisionEnergy_finite hK hf h.formDomain)
  have hφ₂ := memLp_modeCollisionDifference hφ (modeCollisionEnergy_finite hK hφ hφD)
  let F := hf₂.toLp (linearizedDifference f)
  let G := hφ₂.toLp (linearizedDifference φ)
  have hpair : ⟪F, G⟫ =
      ∫ z, linearizedDifference f z * linearizedDifference φ z ∂K.collisionMeasure := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp, hφ₂.coeFn_toLp] with z h₁ h₂
    change ⟪F z, G z⟫ = _
    rw [h₁, h₂, Real.inner_apply, mul_comm]
  have hn {g : Vel 3 → ℝ} (hg : Measurable g)
      (hg₂ : MemLp (linearizedDifference g) 2 K.collisionMeasure) :
      ‖hg₂.toLp (linearizedDifference g)‖ = 2 * Real.sqrt (linearizedDirichletForm K g).toReal := by
    let U := hg₂.toLp (linearizedDifference g)
    have he : ‖U‖ ^ 2 = 4 * (linearizedDirichletForm K g).toReal := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
        ← integral_modeCollisionDifference_sq hg]
      apply integral_congr_ae
      filter_upwards [hg₂.coeFn_toLp] with z hz
      change ⟪U z, U z⟫ = _
      rw [hz, Real.inner_apply, pow_two]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [he, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    ring
  have hφPair := h.pairing φ hφ (φ.memLp 2 two_ne_zero volume) hφD
  rw [← SchwartzMap.toLp_of_ne_zero φ two_ne_zero] at hφPair
  rw [real_inner_comm, hφPair, ← hpair, abs_mul]
  rw [show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
  have hb : |⟪F, G⟫| ≤ ‖F‖ * ‖G‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) F G
  calc
    _ ≤ (1 / 4 : ℝ) * (‖F‖ * ‖G‖) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by
      change (1 / 4 : ℝ) * (‖hf₂.toLp _‖ * ‖hφ₂.toLp _‖) = _
      rw [hn hf hf₂, hn hφ hφ₂]
      dsimp only [D]
      ring

/-- Dissipation of the collision action on both real Fourier components. -/
def modeCollisionDissipation (K : CollisionKernel 3) (f : VelocityMode) : ℝ :=
  (linearizedDirichletForm K f.fst).toReal + (linearizedDirichletForm K f.snd).toReal

/-- The collision dissipation of a mode is nonnegative. -/
theorem modeCollisionDissipation_nonneg (K : CollisionKernel 3) (f : VelocityMode) :
    0 ≤ modeCollisionDissipation K f := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The collision action paired with its argument is minus the dissipation. -/
theorem IsModeCollisionAction.inner_self {K : CollisionKernel 3} {f l : VelocityMode}
    (h : IsModeCollisionAction K f l) : ⟪l, f⟫ = -modeCollisionDissipation K f := by
  rw [WithLp.prod_inner_apply]
  change ⟪l.fst, f.fst⟫ + ⟪l.snd, f.snd⟫ = _
  rw [h.1.inner_self, h.2.inner_self, modeCollisionDissipation, neg_add]

/-- The collision action has no macroscopic part. -/
theorem IsModeCollisionAction.starProjection_eq_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f l : VelocityMode}
    (h : IsModeCollisionAction K f l) : modeMacroSpace.starProjection l = 0 := by
  rw [modeMacroSpace_starProjection, h.1.starProjection_eq_zero hK, h.2.starProjection_eq_zero hK]
  rfl

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity
