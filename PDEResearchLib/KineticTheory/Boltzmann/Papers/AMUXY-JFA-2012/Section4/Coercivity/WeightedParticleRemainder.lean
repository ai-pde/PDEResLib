import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticWeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedGaussianEstimate

/-! # The squared weight increment in the diagonal estimate of Proposition 4.8

In the proof of Proposition 4.8 of [AMUXY12], symmetrizing the commutator `([W^ℓ, L₁] g, W^ℓ g)`
leaves the error

  `2I = -∫∫∫ B (μ_*)^{1/2} (μ'_*)^{1/2} g g' (W'^ℓ - W^ℓ)² dv dv_* dσ`.

This file bounds its absolute integral by `‖W^ℓ g‖²_{L²_{γ/2}}`: by pre/post symmetry the cross
term `g g'` is bounded by one incoming square and the outgoing Gaussian is discarded. The
remaining integral `∫ G(v_*) g(v)² (⟨v'⟩^ℓ - ⟨v⟩^ℓ)² dμ_K` is a Gaussian-weighted bracket
difference whose angular integral is bounded through the angular tail bound of the kernel (the
computation leading to (4.10)). The estimate holds in the whole range `γ > -3`.

## Main definitions

* `AMUXY.JFA.particleWeightError ℓ g`: `μ_*^{1/2} μ'^{1/2}_* g g' (⟨v'⟩^ℓ - ⟨v⟩^ℓ)²`.

## Main results

* `IsPowerLawNonCutoff.exists_lintegral_particleWeightError_le`:
  `∫ |particleWeightError ℓ g| dμ_K ≤ C ‖g‖²_{L²_{(γ+2ℓ)/2}}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "Z" => (V × V) × S
local notation "P" => (V × V) × (V × V)
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The signed error obtained from the square of the weight increment in (4.10):
`μ(v_*)^{1/2} μ(v'_*)^{1/2} g(v) g(v') (⟨v'⟩^ℓ - ⟨v⟩^ℓ)²` on a pre/post pair. -/
def AMUXY.JFA.particleWeightError (ℓ : ℝ) (g : V → ℝ) (p : P) : ℝ :=
  (q p.1.2 * q p.2.2) * (g p.1.1 * g p.2.1) *
    (bracket p.2.1 ^ ℓ - bracket p.1.1 ^ ℓ) ^ 2

/-- The Gaussian from the outgoing particle can be discarded after keeping the
appropriate width at the incoming particle. -/
private theorem AMUXY.JFA.sqrtMaxwellian_mul_le_gaussian (v w : V) :
    q v * q w ≤ collisionGaussian 3 (1 / 4) v := by
  let c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq (u : V) : q u = Real.sqrt c * Real.exp (-(1 / 4 * ‖u‖ ^ 2)) := by
    change Real.sqrt (stdMaxwellian 3 u) = _
    rw [stdMaxwellian_def]
    change Real.sqrt (c * Real.exp (-‖u‖ ^ 2 / 2)) = _
    rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    congr 2
    ring
  rw [hq v, hq w, collisionGaussian]
  change _ ≤ c * Real.exp (-(1 / 4 * ‖v‖ ^ 2))
  calc
    _ = (Real.sqrt c * Real.sqrt c) *
        (Real.exp (-(1 / 4 * ‖v‖ ^ 2)) * Real.exp (-(1 / 4 * ‖w‖ ^ 2))) := by ring
    _ ≤ _ := by
      rw [Real.mul_self_sqrt hc, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hc (Real.exp_nonneg _))
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖w‖]))

/-- Pre/post symmetry bounds the absolute cross term by one incoming square: after
`|g g'| ≤ (g² + g'²)/2` and reversal, the integral is at most
`∫ G_{1/4}(v_*) g(v)² (⟨v'⟩^ℓ - ⟨v⟩^ℓ)² dμ_K` with the collision Gaussian `G_{1/4}`. -/
private theorem AMUXY.JFA.lintegral_particleWeightError_le_incoming (K : CollisionKernel 3)
    (hk : Measurable K.kin) (hb : Measurable K.ang) (ℓ : ℝ) {g : V → ℝ} (hg : Measurable g) :
    (∫⁻ x : Z, ‖particleWeightError ℓ g (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
      ∫⁻ x : Z, ENNReal.ofReal (collisionGaussian 3 (1 / 4) x.1.2 * g x.1.1 ^ 2 *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) ^ 2)
        ∂K.collisionMeasure := by
  let A (p : P) := q p.1.2 * q p.2.2 *
    (bracket p.2.1 ^ ℓ - bracket p.1.1 ^ ℓ) ^ 2
  let F (p : P) := ENNReal.ofReal (A p * g p.1.1 ^ 2)
  have hq : Continuous q := continuous_maxwellian.sqrt
  have hw := continuous_bracket_rpow (E := V) ℓ
  have hA : Continuous A := ((hq.comp continuous_fst.snd).mul (hq.comp continuous_snd.snd)).mul
    (((hw.comp continuous_snd.fst).sub (hw.comp continuous_fst.fst)).pow 2)
  have hF : Measurable F := (hA.measurable.mul ((hg.comp measurable_fst.fst).pow_const
    _)).ennreal_ofReal
  have hA₀ (p : P) : 0 ≤ A p :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hswap : (∫⁻ x : Z, F (collisionPair x).swap ∂K.collisionMeasure) =
      ∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure := by
    change (∫⁻ x : Z, F ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure) = _
    rw [← lintegral_map hF (continuous_swap.comp continuous_collisionPair).measurable,
      ← map_collisionPair_eq K hk hb]
    exact lintegral_map hF continuous_collisionPair.measurable
  have hpoint (p : P) : ‖particleWeightError ℓ g p‖ₑ ≤ (1 / 2 : ℝ≥0∞) * (F p + F p.swap) := by
    have he : A p.swap = A p := by
      simp only [A, Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (q p.2.2), ← neg_sub (bracket p.2.1 ^ ℓ), neg_sq]
    simp only [F, he, Prod.fst_swap]
    rw [← ENNReal.ofReal_add (mul_nonneg (hA₀ _) (sq_nonneg _))
      (mul_nonneg (hA₀ _) (sq_nonneg _)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← ofReal_norm, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    have hh : 2 * |g p.1.1 * g p.2.1| ≤ g p.1.1 ^ 2 + g p.2.1 ^ 2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|g p.1.1| - |g p.2.1|), sq_abs (g p.1.1), sq_abs (g p.2.1)]
    have herr : particleWeightError ℓ g p = A p * (g p.1.1 * g p.2.1) := by
      unfold particleWeightError A
      ring
    rw [herr, abs_mul, abs_of_nonneg (hA₀ p)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (hA₀ p)]
  refine (lintegral_mono fun x => hpoint (collisionPair x)).trans ?_
  have hF' : Measurable (fun x : Z => F (collisionPair x)) :=
    hF.comp continuous_collisionPair.measurable
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hF',
    hswap, ← two_mul, ← mul_assoc]
  have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel] <;> norm_num
  rw [hhalf, one_mul]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  simp only [A, collisionPair]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sqrtMaxwellian_mul_le_gaussian _ _) (sq_nonneg _))
    (sq_nonneg _)

/-- The remainder in (4.9) costs only the velocity (L²) norm of the weighted
input at exponent (γ/2), including the soft local range (γ > −3):
`∫ |particleWeightError ℓ g| dμ_K ≤ C ‖g‖²_{L²_{(γ+2ℓ)/2}}` for measurable `g`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_particleWeightError_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g →
      (∫⁻ x : Z, ‖particleWeightError ℓ g (collisionPair x)‖ₑ ∂K.collisionMeasure) ≤
        C * weightedVelocityEnergy (γ + 2 * ℓ) g := by
  obtain ⟨R, hR, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨A, hA⟩ := hR.exists_angular_tail_bound
  obtain ⟨C, hC, h⟩ := hA.exists_lintegral_gaussian_bracket_difference_le hR.forward_supported
    (by decide) hR.s_lt_one (α := γ) (β := 0) (a := ℓ) (ρ := 1 / 4)
    (by norm_num; linarith [hR.neg_three_lt_gamma]) (by norm_num) hk
    (fun r hr => by rw [hkin r hr.le, Real.rpow_zero, mul_one])
  refine ⟨C, hC, fun {g} hg => ?_⟩
  rw [he]
  exact (lintegral_particleWeightError_le_incoming R hk hR.measurable_angular ℓ hg).trans
    (by simpa only [add_zero, weightedVelocityEnergy] using h g hg)

end KineticTheory.Boltzmann
