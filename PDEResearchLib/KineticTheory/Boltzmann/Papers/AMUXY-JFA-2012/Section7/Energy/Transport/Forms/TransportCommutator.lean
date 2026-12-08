import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.SoftTrilinear
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.WeightedPhaseTermBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives

/-! # The weight splitting in the transport commutator of (6.12)

This file proves velocity-only and phase estimates for the transport commutator `K₂` (p. 1003).

## Main results

* `IsPowerLawNonCutoff.exists_phaseVelocityNorm_le_collisionRoot`: the second inequality of (4.5),
  `‖f‖_{L²_{s+γ/2}} ≲ |||f|||`, integrated over position.
* `modifiedWeightExponent_transport_commutator`: replacing a velocity derivative by a spatial one
  raises the modified exponent by `|2s + γ|`, i.e. one power of `W̃`.
* `IsPowerLawNonCutoff.exists_transportWeightPairing_le`:
  `|∫ ⟨v⟩^{-|2s+γ|} f g| ≤ C |||f||| |||g|||`, splitting the weight evenly between the two factors.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "D" =>
  fun (K : CollisionKernel 3) (f : Phase → ℝ) => sliceDissipation K f ^ (1 / 2 : ℝ)

/-! ### The velocity norm `L²_{s+γ/2}` -/

/-- The velocity `L²` bound with power `s + γ/2`, integrated over space:
`‖⟨v⟩^{s+γ/2} f‖_{L²(ℝ⁶)} ≤ C |||f|||`. This is (4.5), from Proposition 2.2. It integrates the
velocity bound `‖⟨v⟩^{s+γ/2} f(x, ·)‖ ≤ C |||f(x, ·)|||` over `x`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseVelocityNorm_le_collisionRoot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      eLpNorm (phaseBracketMul (s + γ / 2) f) 2 volume ≤ C * D K f := by
  obtain ⟨C, hC, h⟩ := hK.exists_weightedVelocityNorm_le_collisionRoot
  refine ⟨C, hC, fun {f} hf => ?_⟩
  let F := phaseBracketMul (s + γ / 2) f
  have hF : Measurable F := ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hf
  have hx (x : V) : velocityL2Profile F x ≤ C *
      (nonIsotropicEnergy K (fun v => f (x, v))) ^ (1 / 2 : ℝ) :=
    h (hf.comp (by fun_prop))
  have hSq : eLpNorm F 2 volume ^ 2 ≤ C ^ 2 * sliceDissipation K f := by
    rw [← eLpNorm_velocityL2Profile hF, eLpNorm_ennreal_two_sq]
    refine (lintegral_mono fun x => pow_le_pow_left' (hx x) 2).trans_eq ?_
    have hp (y : ℝ≥0∞) : (y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = y := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simp only [mul_pow, hp]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC)]
    rfl
  have hPow := ENNReal.rpow_le_rpow hSq (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hPow
  simpa only [show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using hPow

/-! ### The commutator weight -/

/-- In a transport commutator, replacing one velocity derivative by one spatial derivative raises
the weight exponent by `|γ + 2s|`. The velocity order drops by one, so the exponent
`|2s + γ| (ℓ - |β|)` grows by `|2s + γ|`. -/
theorem AMUXY.JFA.modifiedWeightExponent_transport_commutator {s γ ℓ : ℝ} (a : A) (i : Fin 3)
    (hi : 0 < a (.inr i)) :
    modifiedWeightExponent s γ ℓ (a - Pi.single (Sum.inr i) 1 + Pi.single (Sum.inl i) 1) =
      modifiedWeightExponent s γ ℓ a + |2 * s + γ| := by
  let b : A := a - Pi.single (Sum.inr i) 1 + Pi.single (Sum.inl i) 1
  have hb : velocityOrder b + 1 = velocityOrder a := by
    let d : Fin 3 → ℕ := Pi.single i 1
    have hs : (∑ j : Fin 3, d j) = 1 := by simp [d]
    change (∑ j : Fin 3, b (.inr j)) + 1 = _
    rw [show (∑ j : Fin 3, b (.inr j)) + 1 =
      (∑ j : Fin 3, (b (.inr j) + d j)) from by
        rw [Finset.sum_add_distrib, hs]]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j
      simp only [b, d, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne Sum.inr_ne_inl,
        add_zero]
      exact Nat.sub_add_cancel hi
    · simp [b, d, Pi.add_apply, h]
  change |2 * s + γ| * (ℓ - (velocityOrder b : ℝ)) =
    |2 * s + γ| * (ℓ - (velocityOrder a : ℝ)) + |2 * s + γ|
  rw [← hb, Nat.cast_add, Nat.cast_one]
  ring

/-- The individual transport commutator pairing in (6.12) loses half of the exponent difference on
each of the two components. Both resulting norms are controlled by the full collision norm at their
original weights. Write the integrand as `⟨⟨v⟩^{s+γ/2} f, ⟨v⟩^{s+γ/2} g⟩`, which uses
`-|2s + γ| = 2s + γ` for soft potentials, and apply Cauchy–Schwarz with
`exists_phaseVelocityNorm_le_collisionRoot`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_transportWeightPairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : Phase → ℝ}, Measurable f → Measurable g →
      sliceDissipation K f ≠ ⊤ → sliceDissipation K g ≠ ⊤ →
      ‖∫ z, bracket z.2 ^ (-|2 * s + γ|) * f z * g z‖ₑ ≤ C * D K f * D K g := by
  obtain ⟨C, hC, hN⟩ := hK.exists_phaseVelocityNorm_le_collisionRoot
  refine ⟨C * C, ENNReal.mul_ne_top hC hC, fun {f g} hf hg hfD hgD => ?_⟩
  let r := s + γ / 2
  let F := phaseBracketMul r f
  let G := phaseBracketMul r g
  have hF : MemLp F 2 volume :=
    ⟨(((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hf).aestronglyMeasurable,
      (hN hf).trans_lt (ENNReal.mul_lt_top hC.lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfD))⟩
  have hG : MemLp G 2 volume :=
    ⟨(((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hg).aestronglyMeasurable,
      (hN hg).trans_lt (ENNReal.mul_lt_top hC.lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hgD))⟩
  let u := hF.toLp F
  let v := hG.toLp G
  have he : (∫ z, bracket z.2 ^ (-|2 * s + γ|) * f z * g z) = ⟪u, v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with z hu hv
    rw [Real.inner_apply, hu, hv]
    have hρ : 2 * r = -|2 * s + γ| := by
      have hh : γ + 2 * s ≤ 0 := hsoft
      rw [abs_of_nonpos (by linarith)]
      dsimp only [r]
      ring
    have hp : bracket z.2 ^ r * bracket z.2 ^ r = bracket z.2 ^ (-|2 * s + γ|) := by
      rw [← Real.rpow_add (bracket_pos _), ← hρ, two_mul]
    change _ = (bracket z.2 ^ r * f z) * (bracket z.2 ^ r * g z)
    rw [mul_mul_mul_comm, hp]
    ring
  rw [he, ← ofReal_norm, Real.norm_eq_abs]
  have hCS := ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm u v)
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm,
    Lp.enorm_toLp, Lp.enorm_toLp] at hCS
  exact hCS.trans ((mul_le_mul' (hN hf) (hN hg)).trans_eq (by ac_rfl))

end KineticTheory.Boltzmann
