import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.DifferentiatedWeightEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticleCoercivity
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication

/-! # Gaussian continuity estimates on the weighted collision-energy domain

The local alternative of Corollary 3.15 in [AMUXY12] contains `‖μ^{1/40} g‖_{H^s}`. For the
linearized operator, whose first input is a Maxwellian derivative, this factor must be controlled
by the weighted dissipation `|||W^ℓ g|||` (Proposition 4.8). Since `μ^{1/40}` decays faster than any
polynomial, `‖μ^{1/40} g‖_{H^s} ≲ ‖⟨v⟩^{s+γ/2} ⟨v⟩^ℓ g‖_{H^s}`, which the lower bound of
Proposition 2.2 controls by `|||⟨v⟩^ℓ g|||`.

## Main results

* `IsPowerLawNonCutoff.exists_gaussianLocalized_sobolev_le_weighted`:
  `‖μ^{1/40} g‖_{H^s} ≤ C |||⟨v⟩^ℓ g|||` for every `ℓ` and Schwartz `g`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "J(" K ", " f ")" => nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
local notation "W" => weightedSchwartzCLM
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)

/-- The local Sobolev factor of Corollary 3.15 can be controlled by an
arbitrary polynomially weighted dissipation norm when the first input
is a Maxwellian derivative: `‖μ^{1/40} g‖_{H^s} ≤ C |||⟨v⟩^ℓ g|||`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianLocalized_sobolev_le_weighted
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ s 2)‖ₑ ≤ C * J(K, W ℓ g) := by
  let a : ℝ := 1 / 80
  have ha : 0 < a := by norm_num [a]
  let A := gaussianLocalized a ha
  let φ := (W (-ℓ) (stdMaxwellianPowerRealSchwartz 3 a ha)).postcompCLM Complex.ofRealCLM
  let C : ℝ := 2 ^ (|s| / 2) * ∫ ζ : V, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) *
    ‖𝓕 (φ : V → ℂ) ζ‖
  have hC : 0 ≤ C := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg (fun _ => by positivity)
  obtain ⟨D, hD, hD'⟩ := hK.exists_gaussianLocalized_sobolev_le_of_pos a ha
  refine ⟨ENNReal.ofReal C * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, fun g => ?_⟩
  have he : (U g).postcompCLM Complex.ofRealCLM = SchwartzMap.smulLeftCLM ℂ
      (φ : V → ℂ) ((A (W ℓ g)).postcompCLM Complex.ofRealCLM) := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth]
    simp only [φ, A, gaussianLocalized_apply, weightedSchwartzCLM_apply,
      stdMaxwellianPowerRealSchwartz_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    rw [show (1 / 40 : ℝ) = a + a by norm_num [a], Real.rpow_add (stdMaxwellian_pos v)]
    have hW : bracket v ^ (-ℓ) * bracket v ^ ℓ = 1 := by
      rw [← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero]
    calc
      _ = (bracket v ^ (-ℓ) * bracket v ^ ℓ) *
          (stdMaxwellian 3 v ^ a * stdMaxwellian 3 v ^ a * g v) := by rw [hW, one_mul]
      _ = _ := by ring
  have hb := BesselPotentialSpace.norm_ofSchwartz_smulLeftCLM_le (s := s) φ
    ((A (W ℓ g)).postcompCLM Complex.ofRealCLM)
  rw [← he] at hb
  let u : BesselPotentialSpace V ℂ s 2 :=
    BesselPotentialSpace.ofSchwartz ((A (W ℓ g)).postcompCLM Complex.ofRealCLM)
  change _ ≤ C * ‖u‖ at hb
  have hb' := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm] at hb'
  exact hb'.trans (by simpa only [mul_assoc] using
    (mul_le_mul' (le_rfl : ENNReal.ofReal C ≤ ENNReal.ofReal C) (hD' (W ℓ g))))

end KineticTheory.Boltzmann
