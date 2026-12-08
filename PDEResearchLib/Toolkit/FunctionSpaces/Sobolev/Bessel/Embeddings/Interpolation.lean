import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpInterpolation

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
  · simp only [sub_zero, one_mul, ENNReal.rpow_zero, ENNReal.rpow_one]
    exact enorm_le_enorm_of_le (by simp) u₂ u h₂
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · simp only [sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one]
    exact enorm_le_enorm_of_le (by simp) u₁ u h₁
  -- the interior: Hölder's inequality on the Fourier side
  set G : E → F := ⇑(fourierRep u)
  have hGm : AEStronglyMeasurable G volume := aestronglyMeasurable_fourierRep u
  have hint : ∀ t : ℝ,
      AEMeasurable (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖G ξ‖ₑ ^ 2) volume := fun t =>
    (by fun_prop : Measurable fun ξ : E => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t)).aemeasurable.mul
      (hGm.enorm.pow_const 2)
  have hsq : ‖u‖ₑ ^ 2 ≤ (‖u₁‖ₑ ^ 2) ^ θ * (‖u₂‖ₑ ^ 2) ^ (1 - θ) := by
    rw [enorm_sq_eq_lintegral_of_ae_eq u (G := G) (Filter.EventuallyEq.refl _ _),
      enorm_sq_eq_lintegral_of_ae_eq u₁ (fourierRep_ae_eq u₁ u h₁),
      enorm_sq_eq_lintegral_of_ae_eq u₂ (fourierRep_ae_eq u₂ u h₂)]
    simp_rw [ofReal_rpow_mul_sq_interpolate s₁ s₂ hθ0 hθ1]
    exact Inequalities.lintegral_rpow_mul_rpow_le (hint s₁) (hint s₂) hθ0' hθ1'
  have hrhs : (‖u₁‖ₑ ^ 2) ^ θ * (‖u₂‖ₑ ^ 2) ^ (1 - θ) = (‖u₁‖ₑ ^ θ * ‖u₂‖ₑ ^ (1 - θ)) ^ 2 := by
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_comm θ, mul_comm (1 - θ)]
  rw [hrhs] at hsq
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-- **Interpolation of `H^s` norms**: for `0 ≤ θ ≤ 1` and `s = θ s₁ + (1 - θ) s₂`,
`‖u‖_{H^s} ≤ ‖u‖_{H^{s₁}}^θ ‖u‖_{H^{s₂}}^{1-θ}`, where `u ∈ H^s`, `u₁ ∈ H^{s₁}`, `u₂ ∈ H^{s₂}`
are the same tempered distribution. -/
theorem norm_le_norm_rpow_mul_norm_rpow {θ s₁ s₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (u : BesselPotentialSpace E F (θ * s₁ + (1 - θ) * s₂) 2)
    (u₁ : BesselPotentialSpace E F s₁ 2) (u₂ : BesselPotentialSpace E F s₂ 2)
    (h₁ : u₁.toDistribution = u.toDistribution) (h₂ : u₂.toDistribution = u.toDistribution) :
    ‖u‖ ≤ ‖u₁‖ ^ θ * ‖u₂‖ ^ (1 - θ) := by
  have h := enorm_le_enorm_rpow_mul_enorm_rpow hθ0 hθ1 u u₁ u₂ h₁ h₂
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ0,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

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

end BesselPotentialSpace

end PDEResLib
