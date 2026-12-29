import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.ModeCollisionAction
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.KernelFormDomain

/-! # Microscopic coercivity and linear collision moments for the Guo mode -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

open NonCutoff

/-- The weighted norm of the microscopic part as a weighted velocity energy. -/
private theorem modeWeightedMicroscopic_norm_sq (q : ℝ) (hq : q / 2 ≤ 0) (f : ModeVelocity) :
    ‖modeVelocityWeight (q / 2) hq (f - modeMacroVelocity.starProjection f)‖ ^ 2 =
      (weightedVelocityEnergy q (fun v ↦ f v - macroProj 0 1 f v)).toReal := by
  let w := f - modeMacroVelocity.starProjection f
  have hp : (modeMacroVelocity.starProjection f : Vel 3 → ℝ) =ᵐ[volume] macroProj 0 1 f := by
    rw [modeMacroVelocity_starProjection]
    exact velocityMacroProjection_apply_ae f
  have he : (modeVelocityWeight (q / 2) hq w : Vel 3 → ℝ) =ᵐ[volume]
      fun v ↦ bracket v ^ (q / 2) * (f v - macroProj 0 1 f v) := by
    refine (coeFn_modeVelocityWeight (q / 2) hq w).trans ?_
    filter_upwards [Lp.coeFn_sub f (modeMacroVelocity.starProjection f), hp] with v hv hP
    rw [show w v = _ from hv, Pi.sub_apply, hP]
  have hm : AEStronglyMeasurable (fun v ↦ f v - macroProj 0 1 f v) volume :=
    (Lp.aestronglyMeasurable f).sub
      ((Lp.aestronglyMeasurable (modeMacroVelocity.starProjection f)).congr hp)
  rw [weightedVelocityEnergy_eq_eLpNorm_sq _ hm, ENNReal.toReal_pow]
  change ‖modeVelocityWeight (q / 2) hq w‖ ^ 2 = _
  rw [Lp.norm_def,
    eLpNorm_congr_ae he]

/-- JFA microscopic coercivity supplies the soft-potential seminorm bound in the abstract
modified-entropy estimate. -/
theorem exists_modeMicroscopicSeminorm_le_dissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : γ + 2 * s ≤ 0) :
    ∃ lm : ℝ, 0 < lm ∧ ∀ {f l : VelocityMode}, IsModeCollisionAction K f l →
      lm * (modeMicroscopicSeminorm ((γ + 2 * s) / 2)
        (div_nonpos_of_nonpos_of_nonneg hsoft zero_le_two) f) ^ 2 ≤
        modeCollisionDissipation K f := by
  obtain ⟨A, _, hA, hMicro⟩ := hK.exists_microscopic_energy_bounds_on_formDomain
  obtain ⟨B, hB, hWeight⟩ := hK.exists_weightedVelocityEnergy_le
  let C := (B * A).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  let q := γ + 2 * s
  let hp : q / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsoft zero_le_two
  have hNorm {u z : ModeVelocity} (h : IsModeVelocityCollisionAction K u z) :
      ‖modeVelocityWeight (q / 2) hp (u - modeMacroVelocity.starProjection u)‖ ^ 2 ≤
        C * (linearizedDirichletForm K u).toReal := by
    have hu := (Lp.stronglyMeasurable u).measurable
    have he := hMicro u hu (Lp.memLp u) h.formDomain
    have hfin : linearizedDirichletForm K u ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) h.formDomain) he.2
    have hP : Measurable (macroProj 0 1 (u : Vel 3 → ℝ)) := by
      unfold macroProj
      exact Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (continuous_macroBasis (u := (0 : Vel 3)) (θ := 1) i).measurable
    have hw := (hWeight (hu.sub hP)).trans
      (mul_le_mul' le_rfl he.1)
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hB (ENNReal.mul_ne_top hA hfin)) hw
    rw [← mul_assoc, ENNReal.toReal_mul] at hh
    rw [modeWeightedMicroscopic_norm_sq q hp u]
    exact hh
  refine ⟨(1 + C)⁻¹, by positivity, fun {f l} h ↦ ?_⟩
  let Y := modeCollisionDissipation K f
  have hY := modeCollisionDissipation_nonneg K f
  have hm : modeMicroscopicSeminorm (q / 2) hp f ^ 2 ≤ C * Y := by
    rw [modeMicroscopicSeminorm_apply, modePairWeight_apply,
      WithLp.prod_norm_sq_eq_of_L2, modeMacroSpace_starProjection]
    change ‖modeVelocityWeight (q / 2) hp (f.fst - modeMacroVelocity.starProjection f.fst)‖ ^ 2 +
      ‖modeVelocityWeight (q / 2) hp (f.snd - modeMacroVelocity.starProjection f.snd)‖ ^ 2 ≤
      C * Y
    refine (add_le_add (hNorm h.1) (hNorm h.2)).trans_eq ?_
    dsimp only [Y, modeCollisionDissipation]
    ring
  change (1 + C)⁻¹ * modeMicroscopicSeminorm (q / 2) hp f ^ 2 ≤ Y
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith only [hm, hY]

/-- The velocity interaction of a collision term is bounded by the square root of the Dirichlet
form. -/
private theorem exists_norm_guoVelocityInteraction_collision_le {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ξ : Vel 3) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u l : ModeVelocity}, IsModeVelocityCollisionAction K u l →
      ‖guoVelocityInteraction ξ δ l‖ ≤ C * Real.sqrt (linearizedDirichletForm K u).toReal := by
  choose c hc h using fun i : MacroMomentIdx ↦
    exists_modeVelocityCollisionMoment_le hK (macroMomentDual i)
  let M := EuclideanSpace ℝ MacroMomentIdx
  let B := guoVelocityInteractionOf (fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := MacroMomentIdx) i)
    ξ δ
  let C := Real.sqrt (∑ i, c i ^ 2)
  refine ⟨‖B‖ * C, by positivity, fun {u l} hl ↦ ?_⟩
  let D := (linearizedDirichletForm K u).toReal
  let v : M := WithLp.toLp 2 (fun i ↦ modeDualMoment i l)
  have e : B v = guoVelocityInteraction ξ δ l :=
    guoVelocityInteractionOf_apply_eq (fun _ ↦ rfl) ξ δ
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hC := Real.sqrt_nonneg (∑ i, c i ^ 2)
  have hv : ‖v‖ ≤ C * Real.sqrt D := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hD,
      show C ^ 2 = ∑ i, c i ^ 2 from Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h' := pow_le_pow_left₀ (abs_nonneg _) (h i hl) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hD] at h'
    rw [Real.norm_eq_abs, sq_abs]
    exact h'
  rw [← e]
  exact (B.le_opNorm v).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq
    (by ring))

/-- The collision term in the Guo dissipation costs the square root of the Dirichlet energy. -/
theorem exists_norm_guoModeInteraction_collision_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ξ : Vel 3) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u l : VelocityMode}, IsModeCollisionAction K u l →
      ‖guoModeInteraction ξ δ l‖ ≤ C * Real.sqrt (modeCollisionDissipation K u) := by
  obtain ⟨C, hC, h⟩ := exists_norm_guoVelocityInteraction_collision_le hK ξ δ
  refine ⟨C, hC, fun {u l} hu ↦ ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [guoModeInteraction_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (modeCollisionDissipation_nonneg K u)]
  change ‖guoVelocityInteraction ξ δ l.snd‖ ^ 2 + ‖-guoVelocityInteraction ξ δ l.fst‖ ^ 2 ≤ _
  rw [norm_neg]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h hu.1) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h hu.2) 2
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at h₁ h₂
  dsimp only [modeCollisionDissipation]
  nlinarith only [h₁, h₂]

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity
