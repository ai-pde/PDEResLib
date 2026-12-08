import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.ProductTest

/-!
# Moments of a real perturbation as physical pairings

For a real perturbation `f ∈ Y_l`, the mode moment `f.moment n φ` is the iterated pairing
`∫_{𝕋³} e_{-n}(θ) ∫ φ(v) f(θ, v) dv dθ` of the real representative `f.perturbation`
(`PhaseSobolev.moment_eq_integral_perturbation`). Pairing with the real product test
`Re(e_{-n}(θ) φ(v))` gives the real part of the moment
(`PhaseSobolev.integral_perturbation_mul_re`).
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "S" => 𝓢(Vel 3, ℂ)
local notation "H₀" => fun w => WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2

/-- A Schwartz test times the velocity representative is integrable. -/
theorem integrable_mul_velocityRepresentative {w : ℝ} (u : H₀ w) (φ : S) :
    Integrable fun v => φ v * velocityRepresentative u v := by
  let ψ : S := SchwartzMap.smulLeftCLM ℂ (bracketWeight (-w)) φ
  let F := BesselPotentialSpace.besselLp u.toBessel
  have hψ (v : Vel 3) : ψ v = bracketWeight (-w) v * φ v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _), smul_eq_mul]
  have h := (ψ.memLp 2 (μ := volume)).integrable_mul (Lp.memLp F)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.mul_apply, hψ, velocityRepresentative]
  change bracketWeight (-w) v * φ v * F v = φ v * (bracketWeight (-w) v * F v)
  ring

private theorem integral_complex_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : Integrable g μ) : ∫ x, (g x).re ∂μ = (∫ x, g x ∂μ).re :=
  integral_re hg

variable {m₀ : ℝ≥0} {k : ℝ}

/-- For a real perturbation the velocity representative is the real representative. -/
theorem PhaseSobolev.ae_velocityRepresentative_eq_perturbation (f : PhaseSobolev 0 m₀ k)
    (hf : f.IsReal) : ∀ᵐ θ : Position, ∀ᵐ v : Vel 3,
      velocityRepresentative (f.derivative none θ) v = (f.perturbation θ v : ℂ) := by
  filter_upwards [hf none] with θ hθ
  filter_upwards [ae_velocityRepresentative_im_eq_zero _ hθ] with v hv
  exact Complex.ext rfl (by simp [hv])

/-- **L1.** The mode moment of a real perturbation is the iterated physical pairing. -/
theorem PhaseSobolev.moment_eq_integral_perturbation (f : PhaseSobolev 0 m₀ k)
    (hf : f.IsReal) (n : Fin 3 → ℤ) (φ : S) :
    f.moment n φ = ∫ θ : Position, UnitAddTorus.mFourier (-n) θ *
      ∫ v, φ v * (f.perturbation θ v : ℂ) := by
  rw [f.moment_eq_integral_velocityRepresentative]
  apply integral_congr_ae
  filter_upwards [f.ae_velocityRepresentative_eq_perturbation hf] with θ hθ
  congr 1
  exact integral_congr_ae (hθ.mono fun v hv => by simp only [hv])

/-- The tested perturbation is integrable on the torus. -/
theorem PhaseSobolev.integrable_mFourier_mul_perturbation (f : PhaseSobolev 0 m₀ k)
    (hf : f.IsReal) (n : Fin 3 → ℤ) (φ : S) :
    Integrable fun θ : Position => UnitAddTorus.mFourier (-n) θ *
      ∫ v, φ v * (f.perturbation θ v : ℂ) := by
  have hc : Integrable (⇑(f.testComponent none φ)) (volume : Measure Position) :=
    (Lp.memLp _).integrable (by norm_num)
  have hm : Integrable fun θ : Position =>
      UnitAddTorus.mFourier (-n) θ * f.testComponent none φ θ := by
    refine hc.norm.mono' ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul
      hc.aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
    have h := ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-n)) θ
    rw [UnitAddTorus.mFourier_norm] at h
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  refine hm.congr ?_
  filter_upwards [f.coeFn_testComponent none φ, f.ae_velocityRepresentative_eq_perturbation hf]
    with θ hθ hr
  rw [hθ, toDistribution_apply_eq_integral_velocityRepresentative]
  congr 1
  exact integral_congr_ae (hr.mono fun v hv => by simp only [hv])

/-- Pairing a real perturbation with the real product test gives the real part of the moment. -/
theorem PhaseSobolev.integral_perturbation_mul_re (f : PhaseSobolev 0 m₀ k)
    (hf : f.IsReal) (n : Fin 3 → ℤ) (φ : S) :
    (∫ θ : Position, ∫ v, f.perturbation θ v * (UnitAddTorus.mFourier (-n) θ * φ v).re) =
      (f.moment n φ).re := by
  rw [f.moment_eq_integral_perturbation hf, ← integral_complex_re
    (f.integrable_mFourier_mul_perturbation hf n φ)]
  apply integral_congr_ae
  filter_upwards [f.ae_velocityRepresentative_eq_perturbation hf] with θ hθ
  have hi : Integrable fun v => φ v * (f.perturbation θ v : ℂ) :=
    (integrable_mul_velocityRepresentative (f.derivative none θ) φ).congr
      (hθ.mono fun v hv => by simp only [hv])
  rw [← integral_const_mul, ← integral_complex_re (hi.const_mul _)]
  congr 1
  funext v
  rw [← mul_assoc, Complex.re_mul_ofReal, mul_comm]

/-- The moment is linear in the velocity test. -/
theorem PhaseSobolev.moment_smul (f : PhaseSobolev 0 m₀ k) (n : Fin 3 → ℤ) (c : ℂ) (φ : S) :
    f.moment n (c • φ) = c * f.moment n φ := by
  simp only [PhaseSobolev.moment, map_smul, smul_eq_mul]

end KineticTheory.Boltzmann.AMSY
