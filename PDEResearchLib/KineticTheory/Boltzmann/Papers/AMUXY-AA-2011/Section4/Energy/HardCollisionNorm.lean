import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentCollisionNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.PhaseVelocityAbsorption
/-! # The hard collision norm bounds the energy part of the phase graph -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
/-- Proposition 2.2 on the whole phase space, at any lower velocity exponent. -/
theorem exists_phaseVelocityEnergy_le_sliceDissipation {K : CollisionKernel 3} {s γ q : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hq : q ≤ γ + 2 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      phaseVelocityEnergy q f ≤ C * sliceDissipation K f := by
  obtain ⟨C, hC, h⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨C, hC, fun {f} hf => ?_⟩
  rw [phaseVelocityEnergy, sliceDissipation, ← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun x => ?_
  refine le_trans ?_ (h (hf.comp (by fun_prop)))
  unfold weightedVelocityEnergy
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (bracket_rpow_mono (ξ := v) hq) (sq_nonneg _))
/-- The hard-potential lower bound controls the ordinary L² norm of a phase field
from its slice dissipation. -/
theorem exists_hardPhaseL2_le_sliceDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      eLpNorm f 2 volume ^ 2 ≤ C * sliceDissipation K f := by
  obtain ⟨C, hC, h⟩ := exists_phaseVelocityEnergy_le_sliceDissipation hK
    (show 0 < γ + 2 * s from hhard).le
  refine ⟨C, hC, fun {f} hf => ?_⟩
  have he := h hf
  rw [phaseVelocityEnergy_eq_eLpNorm_sq 0 hf,
    show phaseBracketMul (0 / 2) f = f by
      funext z
      simp only [zero_div, phaseBracketMul, Real.rpow_zero, one_mul]] at he
  exact he
/-- On the hard graph, all energy coordinates together are bounded by the collision seminorm.
The bound is uniform over finite derivative families and their weights. -/
theorem exists_hardEnergyNorm_le_collisionNorm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3}
      (u : PhaseDissipationSpace K I w), ‖u.toEnergy‖ ≤ C * phaseCollisionNorm u := by
  obtain ⟨C, hC, h⟩ := exists_hardPhaseL2_le_sliceDissipation hK hhard
  refine ⟨Real.sqrt C.toReal, Real.sqrt_nonneg _, fun {I w} u => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  change ‖u.toEnergy‖ ^ 2 ≤ C.toReal * phaseCollisionNorm u ^ 2
  rw [phaseCollisionNorm_sq_eq_sum, Finset.mul_sum]
  change ‖u.toEnergy.components‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun a _ => ?_
  let v := u.plainComponent a
  let f := u.toEnergy.components a
  have hm := (Lp.stronglyMeasurable f).measurable
  have he : v.toEnergy.representative = f :=
    (plainCollisionGraph_component_eq v plainZeroIndex).symm
  have hD : sliceDissipation K f ≠ ⊤ :=
    (ENNReal.lt_top_of_sum_ne_top u.finite_dissipation (Finset.mem_univ a)).ne
  have hL := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hD) (h hm)
  rw [ENNReal.toReal_pow, ← Lp.enorm_def, toReal_enorm, ENNReal.toReal_mul,
    ← plainCollisionNorm_sq_of_representative v hm (EventuallyEq.of_eq he)] at hL
  exact hL
/-- Multiplication by the lower velocity weight takes the plain graph continuously into phase
L². The graph bound covers positive exponents used in the hard-potential commutator. -/
theorem exists_plainWeightedL2 {K : CollisionKernel 3} {s γ q : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hq : q ≤ γ + 2 * s) :
    ∃ M : PlainCollisionGraph K →L[ℝ] PhaseL2 3 3, ∀ u,
      ⇑(M u) =ᵐ[volume] phaseBracketMul (q / 2) u.toEnergy.representative := by
  obtain ⟨C, hC, h⟩ := exists_phaseVelocityEnergy_le_sliceDissipation hK hq
  let P := PlainCollisionGraph K
  let R (u : P) := phaseBracketMul (q / 2) u.toEnergy.representative
  have hm (u : P) : Measurable (R u) :=
    ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (measurable_plainRepresentative u)
  have hD (u : P) : eLpNorm (R u) 2 volume ^ 2 ≤ C * ‖u.coordinates.snd‖ₑ ^ 2 := by
    have he := h (measurable_plainRepresentative u)
    rw [phaseVelocityEnergy_eq_eLpNorm_sq q (measurable_plainRepresentative u),
      sliceDissipation_plainRepresentative] at he
    refine he.trans (mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ plainZeroIndex)
  have hR (u : P) : MemLp (R u) 2 volume := by
    refine ⟨(hm u).aestronglyMeasurable, lt_top_iff_ne_top.2 (fun ht => ?_)⟩
    have he := hD u
    rw [ht, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)] at he
    exact (not_le_of_gt (lt_top_iff_ne_top.mpr (by finiteness))) he
  let L (u : P) := (hR u).toLp (R u)
  have hL (u : P) : ⇑(L u) =ᵐ[volume] R u := (hR u).coeFn_toLp
  have he (u : P) : ⇑(L u) =ᵐ[volume] phaseBracketMul (q / 2) (plainFieldL2 K u) := by
    exact (hL u).trans (EventuallyEq.rfl.mul (plainFieldL2_representative u).symm.eventuallyEq)
  let B : P →ₗ[ℝ] PhaseL2 3 3 :=
    { toFun := L
      map_add' := fun u v => by
        apply Lp.ext
        have hAdd : ⇑(plainFieldL2 K (u + v)) =ᵐ[volume]
            fun z => plainFieldL2 K u z + plainFieldL2 K v z := by
          rw [map_add]
          exact Lp.coeFn_add _ _
        filter_upwards [he (u + v), he u, he v, Lp.coeFn_add (L u) (L v), hAdd]
          with z hUV hU hV hSum hZ
        change L (u + v) z = (L u + L v) z
        simp only [hUV, hU, hV, hSum, hZ, phaseBracketMul, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        have hSmul : ⇑(plainFieldL2 K (c • u)) =ᵐ[volume] fun z => c • plainFieldL2 K u z := by
          rw [map_smul]
          exact Lp.coeFn_smul _ _
        filter_upwards [he (c • u), he u, Lp.coeFn_smul c (L u), hSmul] with z hCU hU hS hZ
        change L (c • u) z = (c • L u) z
        simp only [hCU, hU, hS, hZ, phaseBracketMul, Pi.smul_apply, smul_eq_mul]
        ring }
  have hBound (u : P) : ‖B u‖ ≤ Real.sqrt C.toReal * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    have H := hD u
    rw [← eLpNorm_congr_ae (hL u), ← Lp.enorm_def] at H
    have H' := ENNReal.toReal_mono (by finiteness) H
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ u.coordinates) 2)
      ENNReal.toReal_nonneg)
  exact ⟨B.mkContinuous _ hBound, hL⟩
end KineticTheory.Boltzmann.AMUXY.AA
