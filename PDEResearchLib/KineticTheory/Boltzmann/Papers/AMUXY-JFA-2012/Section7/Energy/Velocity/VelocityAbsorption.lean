import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.VelocityInterpolation

/-! # Absorbing the lower velocity weight in (6.15)

This file proves velocity-space versions of the two absorption steps in the proof of (6.15) (pp.
1004–1005). The coercivity remainder `‖⟨v⟩^p u‖²_{L²_γ}` is bounded by a small multiple of the
weighted dissipation plus a term that the energy hierarchy already controls.

* Without velocity derivatives (`β = 0`, the first case of `K₄₁`): split at a large velocity
  `|v| ≤ R`. Inside, the weight is bounded and `‖u‖²_{L²_{γ+2s}} ≲ |||u|||²`. Outside,
  `⟨v⟩^γ ≤ R^{-2s} ⟨v⟩^{γ+2s}`, which is small against the weighted dissipation.
* With a velocity derivative (`|β| ≥ 1`): by (6.14), charge the remainder to the predecessor.

## Main results

* `IsPowerLawNonCutoff.exists_weightedVelocityEnergy_absorb`.
* `IsPowerLawNonCutoff.exists_weightedLineDerivEnergy_absorb`.

## Implementation notes

Both estimates are stated for Schwartz velocity functions with arbitrary weights `p`, `q`. The phase
versions in `PhaseVelocityAbsorption.lean` apply them slice by slice.
-/

open MeasureTheory PDEResLib
open scoped ENNReal LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "W" => weightedSchwartzCLM

/-- `‖⟨v⟩^p u‖²_{L²_q} = ‖u‖²_{L²_{q+2p}}`, in the squared-exponent convention of
`weightedVelocityEnergy`. -/
private theorem AMUXY.JFA.weightedVelocityEnergy_weightedSchwartz (p q : ℝ) (u : S) :
    weightedVelocityEnergy q (W p u) = weightedVelocityEnergy (q + 2 * p) u := by
  apply lintegral_congr
  intro v
  rw [weightedSchwartzCLM_apply, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le,
    ← mul_assoc, ← Real.rpow_add (bracket_pos _)]
  norm_num
  rw [mul_comm p 2]

/-- With no velocity derivative, split the lower weight at a fixed velocity radius. Inside, use the
unweighted dissipation `|||u|||²`; outside, a small part `δ |||⟨v⟩^p u|||²` of the weighted one. The
radius is `R = max(1, (a/δ)^{1/(2s)})`, with `a` the constant of `‖u‖²_{L²_{γ+2s}} ≤ a |||u|||²`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedVelocityEnergy_absorb
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {p : ℝ} (hp : 0 ≤ p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : S,
      weightedVelocityEnergy γ (W p u) ≤ C * nonIsotropicEnergy K u +
        ENNReal.ofReal δ * nonIsotropicEnergy K (W p u) := by
  obtain ⟨A, hA, hWeight⟩ := hK.exists_weightedVelocityEnergy_le
  let a := max 1 A.toReal
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  let R := max 1 ((a / δ) ^ (1 / (2 * s)))
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hBig : a / δ ≤ R ^ (2 * s) := by
    have he : ((a / δ) ^ (1 / (2 * s))) ^ (2 * s) = a / δ := by
      rw [← Real.rpow_mul (div_pos ha hδ).le, one_div_mul_cancel (by linarith [hK.s_pos]),
        Real.rpow_one]
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith [hK.s_pos])
  have hRs : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR₀ _
  let B := ENNReal.ofReal (R ^ (2 * p))
  let C := ENNReal.ofReal ((R ^ (2 * s))⁻¹)
  have hC : C * A ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div, div_le_iff₀ hRs]
    exact (le_max_right _ _).trans ((div_le_iff₀ hδ).mp hBig |>.trans_eq (mul_comm _ _))
  have hpw (v : V) : bracket v ^ γ * bracket v ^ (2 * p) ≤
      R ^ (2 * p) * bracket v ^ (γ + 2 * s) +
        (R ^ (2 * s))⁻¹ * bracket v ^ (γ + 2 * s + 2 * p) := by
    have hvγ := bracket_rpow_nonneg v γ
    have hvγs := bracket_rpow_nonneg v (γ + 2 * s)
    have hvγsp := bracket_rpow_nonneg v (γ + 2 * s + 2 * p)
    have hvs := bracket_rpow_nonneg v (2 * s)
    have hvp := bracket_rpow_nonneg v (2 * p)
    by_cases hv : bracket v ≤ R
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.mpr hRs.le) hvγsp)
      rw [Real.rpow_add (bracket_pos v)]
      have h₁ : bracket v ^ (2 * p) ≤ R ^ (2 * p) :=
        Real.rpow_le_rpow (bracket_pos _).le hv (by positivity)
      have h₂ : bracket v ^ γ ≤ bracket v ^ γ * bracket v ^ (2 * s) := by
        exact le_mul_of_one_le_right (bracket_rpow_nonneg _ _)
          (Real.one_le_rpow (one_le_bracket _) (by linarith [hK.s_pos]))
      exact (mul_le_mul h₂ h₁ (bracket_rpow_nonneg _ _) (by positivity)).trans_eq (mul_comm _ _)
    · refine le_add_of_nonneg_of_le (mul_nonneg (Real.rpow_nonneg hR₀.le _) hvγs) ?_
      rw [Real.rpow_add (bracket_pos _), Real.rpow_add (bracket_pos _)]
      have ha : R ^ (2 * s) ≤ bracket v ^ (2 * s) :=
        Real.rpow_le_rpow hR₀.le (lt_of_not_ge hv).le (by linarith [hK.s_pos])
      have hb : 1 ≤ (R ^ (2 * s))⁻¹ * bracket v ^ (2 * s) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hRs, one_mul]
        exact ha
      exact (le_mul_of_one_le_left (by positivity) hb).trans_eq (by ring)
  refine ⟨B * A, by dsimp only [B]; finiteness, fun u => ?_⟩
  have hPoint : weightedVelocityEnergy γ (W p u) ≤
      B * weightedVelocityEnergy (γ + 2 * s) u +
        C * weightedVelocityEnergy (γ + 2 * s) (W p u) := by
    rw [weightedVelocityEnergy_weightedSchwartz, weightedVelocityEnergy_weightedSchwartz]
    unfold weightedVelocityEnergy
    have hm : Measurable (fun v : V => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * u v ^ 2)) :=
      (((continuous_bracket_rpow _).measurable.mul (u.continuous.measurable.pow_const
        _))).ennreal_ofReal
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hm.const_mul B)]
    refine lintegral_mono fun v => ?_
    have hB₁ : 0 ≤ R ^ (2 * p) * (bracket v ^ (γ + 2 * s) * u v ^ 2) :=
      mul_nonneg (Real.rpow_nonneg hR₀.le _) (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
    have hC₁ : 0 ≤ (R ^ (2 * s))⁻¹ * (bracket v ^ (γ + 2 * s + 2 * p) * u v ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hRs.le) (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
    dsimp only [B, C]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hB₁ hC₁,
      Real.rpow_add (bracket_pos v), ← mul_assoc, ← mul_assoc, ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpw v) (sq_nonneg _))
  refine hPoint.trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul' le_rfl (hWeight u.continuous.measurable)
  · refine (mul_le_mul' le_rfl (hWeight (W p u).continuous.measurable)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' hC le_rfl

/-- When a velocity derivative is present, the lower weight is charged to the predecessor
dissipation and an arbitrarily small part of the diagonal. This uses (6.14). It combines (6.14) with
`‖·‖²_{L²_{γ+2s}} ≲ |||·|||²` at the predecessor weight `q ≥ p`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedLineDerivEnergy_absorb
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {p q : ℝ} (hpq : p ≤ q)
    (e : V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : S,
      weightedVelocityEnergy γ (W p (∂_{e} u : S)) ≤ C * nonIsotropicEnergy K (W q u) +
        ENNReal.ofReal δ * nonIsotropicEnergy K (W p (∂_{e} u : S)) := by
  obtain ⟨A, hA, h⟩ := hK.exists_weightedLineDeriv_interpolation p e hδ
  obtain ⟨B, hB, hWeight⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨A * B, by finiteness, fun u => ?_⟩
  have he (v : S) : weightedVelocityEnergy γ (W p v) =
      eLpNorm (W (p + γ / 2) v : V → ℝ) 2 volume ^ 2 := by
    rw [weightedVelocityEnergy_weightedSchwartz, weightedVelocityEnergy_eq_eLpNorm_sq]
    congr 1
    apply congrArg (fun f : V → ℝ => eLpNorm f 2 volume)
    funext x
    rw [weightedSchwartzCLM_apply, show (γ + 2 * p) / 2 = p + γ / 2 by ring]
  rw [he]
  refine (h u).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc, ← he]
  apply mul_le_mul' le_rfl
  refine le_trans ?_ (hWeight (W q u).continuous.measurable)
  rw [weightedVelocityEnergy_weightedSchwartz, weightedVelocityEnergy_weightedSchwartz]
  apply lintegral_mono
  exact fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (bracket_rpow_mono (by linarith [hK.s_pos])) (sq_nonneg _))

end KineticTheory.Boltzmann
