import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# Interpolation of the `H^s` norms

For a complex Hilbert space `F`, the norms of the Bessel potential spaces `H^s = H^{s,2}(E; F)`
(`PDEResLib.BesselPotentialSpace`, built on Mathlib's `MemSobolev`) are log-convex in `s`: for
`s = θ s₁ + (1 - θ) s₂` with `0 ≤ θ ≤ 1`,

`‖u‖_{H^s} ≤ ‖u‖_{H^{s₁}}^θ ‖u‖_{H^{s₂}}^{1-θ}`.

## Main results

* `BesselPotentialSpace.enorm_le_enorm_rpow_mul_enorm_rpow` (in `ℝ≥0∞`) and
  `BesselPotentialSpace.norm_le_norm_rpow_mul_norm_rpow`: the interpolation inequality, for three
  elements `u ∈ H^s`, `u₁ ∈ H^{s₁}`, `u₂ ∈ H^{s₂}` which are the same tempered distribution.
* `BesselPotentialSpace.norm_ofSchwartz_le_rpow`: the special case of Schwartz functions.
* `BesselPotentialSpace.norm_inclusion_sq_le_interp` (**interpolation between Sobolev levels**): for
  `r ≤ t ≤ s` and `R > 0`, `‖u‖²_{H^t} ≤ R^{2(t−r)} ‖u‖²_{H^r} + R^{−2(s−t)} ‖u‖²_{H^s}` (split the
  frequencies at `1 + ‖ξ‖² = R²`).
* `BesselPotentialSpace.exists_norm_inclusion_le_add`: the inequality
  `‖u‖_{H^r} ≤ ε ‖u‖_{H^s} + C ‖u‖_{H^t}` for `r < s` and `t ≤ s`.

(Membership is automatic: `u ∈ H^{s₁} ∩ H^{s₂}` lies in `H^s` by `MemSobolev.mono`, since
`s ≥ min s₁ s₂`.)

## Implementation notes

The Fourier transform of `u` does not depend on the order (`fourierRep_ae_eq`), so
`‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ` with the same function `𝓕u` for the three orders. The
integrand factors as `((1 + ‖ξ‖²)^{s₁} ‖𝓕u‖²)^θ ((1 + ‖ξ‖²)^{s₂} ‖𝓕u‖²)^{1-θ}`, and Hölder's
inequality in geometric-mean form (`Inequalities.lintegral_rpow_mul_rpow_le`) applies.
-/

open MeasureTheory
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise factorization of the `H^s` integrand for `s = θ s₁ + (1 - θ) s₂`. -/
theorem ofReal_rpow_mul_sq_interpolate (s₁ s₂ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ξ : E)
    (N : ℝ≥0∞) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (θ * s₁ + (1 - θ) * s₂)) * N ^ 2 =
      (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s₁) * N ^ 2) ^ θ *
        (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s₂) * N ^ 2) ^ (1 - θ) := by
  have ha : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [← ENNReal.ofReal_rpow_of_pos ha]
  exact rpow_mul_sq_interpolate (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top s₁ s₂ hθ0 hθ1 N

namespace BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Interpolation of `H^s` norms** (in `ℝ≥0∞`): for `0 ≤ θ ≤ 1` and `s = θ s₁ + (1 - θ) s₂`,
`‖u‖_{H^s} ≤ ‖u‖_{H^{s₁}}^θ ‖u‖_{H^{s₂}}^{1-θ}`, where `u ∈ H^s`, `u₁ ∈ H^{s₁}`, `u₂ ∈ H^{s₂}`
are the same tempered distribution. -/
theorem enorm_le_enorm_rpow_mul_enorm_rpow {θ s₁ s₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (u : BesselPotentialSpace E F (θ * s₁ + (1 - θ) * s₂) 2)
    (u₁ : BesselPotentialSpace E F s₁ 2) (u₂ : BesselPotentialSpace E F s₂ 2)
    (h₁ : u₁.toDistribution = u.toDistribution) (h₂ : u₂.toDistribution = u.toDistribution) :
    ‖u‖ₑ ≤ ‖u₁‖ₑ ^ θ * ‖u₂‖ₑ ^ (1 - θ) := by
  -- the endpoints
  rcases hθ0.eq_or_lt with rfl | hθ0'
  · simpa using enorm_le_enorm_of_le (by simp) u₂ u h₂
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · simpa using enorm_le_enorm_of_le (by simp) u₁ u h₁
  -- the interior: Hölder's inequality on the Fourier side
  have hint (t : ℝ) : AEMeasurable (fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) *
      ‖fourierRep u ξ‖ₑ ^ 2) volume :=
    (by fun_prop : Measurable fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t)).aemeasurable.mul
      ((aestronglyMeasurable_fourierRep u).eNorm.pow_const 2)
  have hsq (x : ℝ≥0∞) (t : ℝ) : (x ^ 2) ^ t = (x ^ t) ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← hsq, ← hsq,
    enorm_sq_eq_lintegral_of_ae_eq u (G := fourierRep u) (Filter.EventuallyEq.refl _ _),
    enorm_sq_eq_lintegral_of_ae_eq u₁ (fourierRep_ae_eq u₁ u h₁),
    enorm_sq_eq_lintegral_of_ae_eq u₂ (fourierRep_ae_eq u₂ u h₂)]
  simp_rw [ofReal_rpow_mul_sq_interpolate s₁ s₂ hθ0 hθ1]
  exact Inequalities.lintegral_rpow_mul_rpow_le (hint s₁) (hint s₂) hθ0' hθ1'

/-- **Interpolation of `H^s` norms**: for `0 ≤ θ ≤ 1` and `s = θ s₁ + (1 - θ) s₂`,
`‖u‖_{H^s} ≤ ‖u‖_{H^{s₁}}^θ ‖u‖_{H^{s₂}}^{1-θ}`, where `u ∈ H^s`, `u₁ ∈ H^{s₁}`, `u₂ ∈ H^{s₂}`
are the same tempered distribution. -/
theorem norm_le_norm_rpow_mul_norm_rpow {θ s₁ s₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (u : BesselPotentialSpace E F (θ * s₁ + (1 - θ) * s₂) 2)
    (u₁ : BesselPotentialSpace E F s₁ 2) (u₂ : BesselPotentialSpace E F s₂ 2)
    (h₁ : u₁.toDistribution = u.toDistribution) (h₂ : u₂.toDistribution = u.toDistribution) :
    ‖u‖ ≤ ‖u₁‖ ^ θ * ‖u₂‖ ^ (1 - θ) := by
  have h1 : 0 ≤ 1 - θ := by linarith
  have h := ENNReal.toReal_mono (by finiteness)
    (enorm_le_enorm_rpow_mul_enorm_rpow hθ0 hθ1 u u₁ u₂ h₁ h₂)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm] using h

/-- **Interpolation of `H^s` norms on the Schwartz space**: for `0 ≤ θ ≤ 1`,
`‖f‖_{H^{θ s₁ + (1 - θ) s₂}} ≤ ‖f‖_{H^{s₁}}^θ ‖f‖_{H^{s₂}}^{1-θ}`. -/
theorem norm_ofSchwartz_le_rpow {θ : ℝ} (s₁ s₂ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : 𝓢(E, F)) :
    ‖(ofSchwartz f : BesselPotentialSpace E F (θ * s₁ + (1 - θ) * s₂) 2)‖ ≤
      ‖(ofSchwartz f : BesselPotentialSpace E F s₁ 2)‖ ^ θ *
        ‖(ofSchwartz f : BesselPotentialSpace E F s₂ 2)‖ ^ (1 - θ) :=
  norm_le_norm_rpow_mul_norm_rpow hθ0 hθ1 _ _ _
    ((toDistribution_ofSchwartz f).trans (toDistribution_ofSchwartz f).symm)
    ((toDistribution_ofSchwartz f).trans (toDistribution_ofSchwartz f).symm)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise interpolation inequality `xᵗ ≤ R^{2(t−r)} xʳ + R^{−2(s−t)} xˢ`, `x > 0`. -/
private theorem rpow_le_interp {r t s R x : ℝ} (hrt : r ≤ t) (hts : t ≤ s) (hR : 0 < R)
    (hx : 0 < x) : x ^ t ≤ R ^ (2 * (t - r)) * x ^ r + (R ^ (2 * (s - t)))⁻¹ * x ^ s := by
  rw [Real.rpow_mul hR.le, Real.rpow_mul hR.le, Real.rpow_two]
  rcases le_or_gt x (R ^ 2) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show x ^ t = x ^ (t - r) * x ^ r by rw [← Real.rpow_add hx, sub_add_cancel]]
    gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [show x ^ t = (x ^ (s - t))⁻¹ * x ^ s by
      rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx]; ring_nf]
    gcongr

variable {s t r : ℝ}

/-- **Interpolation between Sobolev levels**: for `r ≤ t ≤ s` and `R > 0`,
`‖u‖²_{H^t} ≤ R^{2(t−r)} ‖u‖²_{H^r} + R^{−2(s−t)} ‖u‖²_{H^s}`. -/
theorem norm_inclusion_sq_le_interp (hrt : r ≤ t) (hts : t ≤ s) {R : ℝ} (hR : 0 < R)
    (u : BesselPotentialSpace E F s 2) :
    ‖inclusion F hts u‖ ^ 2 ≤
      R ^ (2 * (t - r)) * ‖inclusion F (hrt.trans hts) u‖ ^ 2 +
        (R ^ (2 * (s - t)))⁻¹ * ‖u‖ ^ 2 := by
  have ha : 0 ≤ R ^ (2 * (t - r)) := by positivity
  have hb : 0 ≤ (R ^ (2 * (s - t)))⁻¹ := by positivity
  have hm : Measurable fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * ‖fourierRep u ξ‖ₑ ^ 2 :=
    (by fun_prop : Measurable fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r)).mul
      ((Lp.stronglyMeasurable (fourierRep u)).eNorm.pow_const 2)
  have key : ‖inclusion F hts u‖ₑ ^ 2 ≤ ENNReal.ofReal (R ^ (2 * (t - r))) *
      ‖inclusion F (hrt.trans hts) u‖ₑ ^ 2 + ENNReal.ofReal (R ^ (2 * (s - t)))⁻¹ * ‖u‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_inclusion hts u),
      enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_inclusion (hrt.trans hts) u),
      enorm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hm.const_mul _)]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    exact rpow_le_interp hrt hts hR (by positivity)
  have h := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] using h

/-- **Interpolation with a small constant**: for `r < s` and `t ≤ s` every `ε > 0` has a constant
`C` with `‖u‖_{H^r} ≤ ε ‖u‖_{H^s} + C ‖u‖_{H^t}`. -/
theorem exists_norm_inclusion_le_add {r s t : ℝ} (hrs : r < s) (hts : t ≤ s) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BesselPotentialSpace E F s 2,
      ‖inclusion F hrs.le u‖ ≤ ε * ‖u‖ + C * ‖inclusion F hts u‖ := by
  rcases le_or_gt r t with hrt | htr
  · refine ⟨1, zero_le_one, fun u ↦ ?_⟩
    have h1 := norm_inclusion_apply_le hrt (inclusion F hts u)
    rw [inclusion_inclusion] at h1
    linarith [mul_nonneg hε.le (norm_nonneg u)]
  · -- split the frequencies at `R` with `R^{-2(s - r)} = ε²`
    set R : ℝ := ε⁻¹ ^ (s - r)⁻¹
    have hR : 0 < R := by positivity
    have hRε : (R ^ (2 * (s - r)))⁻¹ = ε ^ 2 := by
      rw [← Real.rpow_mul (by positivity), mul_left_comm, inv_mul_cancel₀ (sub_pos.2 hrs).ne',
        mul_one, Real.rpow_two, inv_pow, inv_inv]
    refine ⟨R ^ (r - t), by positivity, fun u ↦ ?_⟩
    have h := norm_inclusion_sq_le_interp htr.le hrs.le hR u
    rw [hRε, mul_comm 2, Real.rpow_mul hR.le, Real.rpow_two] at h
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hε.le (norm_nonneg u))
      (mul_nonneg (Real.rpow_nonneg hR.le (r - t)) (norm_nonneg (inclusion F hts u)))]

end BesselPotentialSpace

end PDEResLib
