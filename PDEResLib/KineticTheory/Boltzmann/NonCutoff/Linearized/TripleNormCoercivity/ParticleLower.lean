import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.DirichletForm
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.RegularizedNonIsotropicEnergy

/-! # The single-particle lower bound with a weighted defect

The lower bound for the first linearized collision term follows by splitting
off the Maxwellian difference. The existing angular moment estimate absorbs
that contribution in the order `γ + 2s` velocity moment.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- The non-isotropic energy is bounded by the single-particle part of
dissipation and the Maxwellian-difference contribution. This is the
energy form of the square comparison in AMUXY JFA (2012), (2.17). -/
theorem nonIsotropicEnergy_le_particleDirichletForm_add_maxwellianDifferenceEnergy
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    {g : Vel d → ℝ} (hg : Measurable g) :
    nonIsotropicEnergy K g ≤
      4 * particleDirichletForm K g + 3 * maxwellianDifferenceEnergy K g := by
  let A (p : P × P) := ENNReal.ofReal (particleTestDifference g p ^ 2)
  let B (p : P × P) := ENNReal.ofReal
    (g p.2.1 ^ 2 * (q p.2.2 - q p.1.2) ^ 2)
  let J (p : P × P) := ENNReal.ofReal
    (stdMaxwellian d p.1.2 * (g p.2.1 - g p.1.1) ^ 2)
  have hq : Measurable q := (continuous_maxwellian.sqrt : Continuous q).measurable
  have hA : Measurable A := ((measurable_particleTestDifference hg).pow_const _).ennreal_ofReal
  have hB : Measurable B := by
    exact ((hg.comp (measurable_fst.comp measurable_snd)).pow_const _ |>.mul
      (((hq.comp (measurable_snd.comp measurable_snd)).sub
        (hq.comp (measurable_snd.comp measurable_fst))).pow_const _)).ennreal_ofReal
  have hswap : (∫⁻ x : Z, B (collisionPair x) ∂K.collisionMeasure) =
      ∫⁻ x : Z, B (collisionPair x).swap ∂K.collisionMeasure := by
    rw [← lintegral_map hB continuous_collisionPair.measurable, map_collisionPair_eq K hk hb,
      lintegral_map hB (continuous_swap.comp continuous_collisionPair).measurable]
    rfl
  have hB2 : (∫⁻ x : Z, B (collisionPair x) ∂K.collisionMeasure) =
      maxwellianDifferenceEnergy K g := by
    rw [hswap]
    let U (p : P × P) :=
      ENNReal.ofReal (g p.1.1 ^ 2 * (q p.1.2 - q p.2.2) ^ 2)
    have hU : Measurable U := by
      exact ((hg.comp (measurable_fst.comp measurable_fst)).pow_const _ |>.mul
        (((hq.comp (measurable_snd.comp measurable_fst)).sub
          (hq.comp (measurable_snd.comp measurable_snd))).pow_const _)).ennreal_ofReal
    change (∫⁻ x : Z, U (collisionPair x) ∂K.collisionMeasure) = _
    rw [lintegral_collisionPair_swap_labels K hk hb hU]
    unfold maxwellianDifferenceEnergy
    apply lintegral_congr
    intro x
    simp only [U, Prod.fst_swap, Prod.snd_swap, collisionPair]
    rw [sub_sq_comm (q x.1.1) (q (postVel x.1.1 x.1.2 x.2))]
  have hpt (p : P × P) : J p ≤ 2 * (A p + B p) := by
    let a := q p.2.2 * g p.2.1 - q p.1.2 * g p.1.1
    let b := g p.2.1 * (q p.2.2 - q p.1.2)
    have he : q p.1.2 * (g p.2.1 - g p.1.1) = a - b := by dsimp [a, b]; ring
    have hq2 : q p.1.2 ^ 2 = stdMaxwellian d p.1.2 := Real.sq_sqrt (stdMaxwellian_pos _).le
    have hJ : J p = ENNReal.ofReal ((a - b) ^ 2) := by rw [← he, mul_pow, hq2]
    have hB' : B p = ENNReal.ofReal (b ^ 2) := by simp only [B, b, mul_pow]
    rw [hJ, hB']
    change ENNReal.ofReal ((a - b) ^ 2) ≤ 2 * (ENNReal.ofReal (a ^ 2) + _)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])
  have hmain : collisionDifferenceEnergy K g ≤
      2 * ((∫⁻ x : Z, A (collisionPair x) ∂K.collisionMeasure) +
            maxwellianDifferenceEnergy K g) := by
    rw [← collisionDifferenceEnergyWith_stdMaxwellian]
    change (∫⁻ x : Z, J (collisionPair x) ∂K.collisionMeasure) ≤ _
    have hAm : Measurable (fun x : Z => A (collisionPair x)) :=
      hA.comp continuous_collisionPair.measurable
    refine (lintegral_mono fun x => hpt (collisionPair x)).trans_eq ?_
    rw [lintegral_const_mul' 2 (fun x => A (collisionPair x) + B (collisionPair x))
      (by norm_num), lintegral_add_left hAm, hB2]
  rw [nonIsotropicEnergy_eq_add]
  refine (add_le_add_left hmain _).trans_eq ?_
  unfold particleDirichletForm
  have h4 : (4 : ℝ≥0∞) * (1 / 2) = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, one_div, ENNReal.mul_inv_cancel]
    all_goals norm_num
  rw [← mul_assoc 4, h4, mul_add, add_assoc, ← (show (2 : ℝ≥0∞) + 1 = 3 by norm_num)]
  rw [add_mul, one_mul]

/-- The single-particle lower estimate with the weighted error needed for
absorption by the zero-loss weighted coercivity theorem. -/
theorem NonCutoff.HasAngularTailBound.exists_nonIsotropicEnergy_le_particleDirichletForm_add
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hd : 2 ≤ d)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -(d : ℝ) < γ + 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Measurable g →
      nonIsotropicEnergy K g ≤ 4 * particleDirichletForm K g +
        D * ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) := by
  obtain ⟨B, hB, hest⟩ := h.exists_lintegral_maxwellianDifferenceEnergy_le
    hfwd hd hs₀ hs hγ hkin
  refine ⟨3 * B, ENNReal.mul_ne_top (by norm_num) hB, fun {g} hg => ?_⟩
  refine (nonIsotropicEnergy_le_particleDirichletForm_add_maxwellianDifferenceEnergy
    K hk h.measurable_ang hg).trans ?_
  rw [mul_assoc]
  exact add_le_add_right (mul_le_mul_right (hest g hg) _) _

end KineticTheory.Boltzmann
