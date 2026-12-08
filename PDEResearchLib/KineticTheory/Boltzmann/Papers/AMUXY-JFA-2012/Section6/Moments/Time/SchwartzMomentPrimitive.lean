import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestSeparation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.FluxIntegration

/-!
# Time primitives from the physical spacetime moment tests

A scalar moment equation tested against spacetime Schwartz functions `η(t, x)` vanishing after `T`
determines the time primitive of the moment in `L²(ℝ³_x)`, with the prescribed initial moment. This
file states it as a direct application of the Toolkit theorem
`ae_eq_add_intervalIntegral_of_forall_weak_schwartz`.

## Main results

* `ae_eq_moment_primitive_of_schwartz_tests`: the primitive.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)

/-- A physical spacetime Schwartz moment equation determines the time
primitive in spatial L², with the prescribed initial moment. -/
theorem ae_eq_moment_primitive_of_schwartz_tests {T : ℝ} (hT : 0 < T)
    {f g : ℝ → V → ℝ} {f₀ : V → ℝ} {q r : ℝ → Z} {q₀ : Z}
    (hq : IntegrableOn q (Ioo 0 T)) (hr : IntegrableOn r (Ioo 0 T))
    (hQ : ∀ t, (q t : V → ℝ) =ᵐ[volume] f t)
    (hR : ∀ t, (r t : V → ℝ) =ᵐ[volume] g t) (h₀ : (q₀ : V → ℝ) =ᵐ[volume] f₀)
    (he : ∀ η : 𝓢(ℝ × V, ℝ), (∀ t ≥ T, ∀ x, η (t, x) = 0) →
      (∫ t in Ioo 0 T, -(∫ x, fderiv ℝ η (t, x) (1, 0) * f t x) -
        (∫ x, η (t, x) * g t x)) = ∫ x, η (0, x) * f₀ x) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s :=
  ae_eq_add_intervalIntegral_of_forall_weak_schwartz hT hq hr hQ hR h₀ he


end KineticTheory.Boltzmann.AMUXY.JFA
