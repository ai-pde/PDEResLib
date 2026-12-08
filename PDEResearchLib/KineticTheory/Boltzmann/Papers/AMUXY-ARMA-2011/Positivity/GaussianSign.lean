import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.ExtensionSign

/-! # Polynomially weighted sign approximations from a Gaussian margin -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- With a strict Gaussian margin, a polynomial multiple of the conjugated
slice has any prescribed polynomial weight. -/
theorem exists_weightedVelocitySobolev_of_gaussianSlice_mul_bracket
    {a b ρ ρ₀ : ℝ} (hab : a ≤ b) (hρ : ρ < ρ₀) (r w : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : PhaseSpace 3 3 → ℝ} {x : V} {N : ℝ},
      VelocitySobolevBound b (gaussianWeightedSlice ρ₀ f x) N →
      WeightedVelocitySobolevBound a w
        (fun v => bracket v ^ r * gaussianWeightedSlice ρ f x v) (C * N) := by
  let c := ρ₀ - ρ
  let k := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * c)
  have hc : 0 < 2 * c := by dsimp only [c]; linarith
  let ψ₀ : S := (Real.exp (-c) / k) • stdMaxwellianPowerRealSchwartz 3 (2 * c) hc
  let ψ := weightedSchwartzCLM r ψ₀
  have hψ₀ (v : V) : ψ₀ v = muKappa c 0 0 v := by
    simp only [ψ₀, smul_apply, smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply]
    simpa only [zero_mul, sub_zero, k] using (muKappa_eq_maxwellianPower c 0 0 v).symm
  obtain ⟨C, hC, hLift⟩ := exists_weightedVelocitySobolev_of_schwartz_mul ψ a w
  refine ⟨C, hC, fun {f x N} hf => ?_⟩
  obtain ⟨u, U, hu, hU, hn⟩ := hLift (hf.mono_order hab)
  refine ⟨u, U, hu.trans (ae_of_all _ fun v => ?_), hU, hn⟩
  change ψ v * gaussianWeightedSlice ρ₀ f x v = _
  rw [show ψ v = bracket v ^ r * ψ₀ v from weightedSchwartzCLM_apply r ψ₀ v,
    mul_assoc, hψ₀]
  simp only [gaussianWeightedSlice, muKappa, zero_mul, sub_zero]
  rw [← mul_assoc _ _ (f _), ← Real.exp_add, ← bracket_sq]
  congr 3
  dsimp only [c]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA
