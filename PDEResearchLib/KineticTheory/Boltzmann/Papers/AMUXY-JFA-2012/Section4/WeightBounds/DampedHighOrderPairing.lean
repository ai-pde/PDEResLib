import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundUpperBounds

/-! # The high-first-order estimate with velocity-localized Sobolev factors

When most derivatives of a Leibniz term of Proposition 4.6 in [AMUXY12] fall on the first input,
the second input carries the spatial `L^∞` bound and must be estimated in velocity with two
derivatives. This file gives the corresponding velocity estimate for
`(T(f, g, ∂^{β₃} μ^{1/2}), h)` in the soft range, in which the velocity Sobolev norms of `g`
appear only after Gaussian localization (`μ^{1/40} g` and `μ^{1/60} g` in `H²`), matching the
localized alternatives of Corollary 3.15.

## Main results

* `IsPowerLawNonCutoff.exists_backgroundPairing_le_damped_sobolevTwo`:
  `|(T(f, g, ∂^β μ^{1/2}), h)|` is at most
  `C (‖f‖_{L²} |||g||| + |||f||| (‖g‖_{L²} + ‖μ^{1/40} g‖_{H²} + ‖μ^{1/60} g‖_{H²})) |||h|||`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "W" => gaussianLocalized (1 / 60) (by norm_num)
local notation "B" "[" g "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (g : S)) :
    BesselPotentialSpace V ℂ 2 2)
local notation "J(" K ", " f ")" => nonIsotropicEnergy K f ^ (1 / 2 : ℝ)

/-- The high-first-derivative case of Proposition 4.6 uses the dissipation
of the weighted second input and its Gaussian-localized Sobolev norms. The bound holds on Schwartz
`f, g, h` with a constant depending only on the kernel and on `directions`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_backgroundPairing_le_damped_sobolevTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (directions : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative directions) f g h‖ₑ ≤
        C * (eLpNorm (f : V → ℝ) 2 volume * J(K, g) + J(K, f) *
          (eLpNorm (g : V → ℝ) 2 volume + ‖B[U g]‖ₑ + ‖B[W g]‖ₑ)) * J(K, h) := by
  obtain ⟨R, hR, hk, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨A, hA, hI⟩ := hR.exists_localInputEnergy_le_damped_besselTwo hsoft hk hkin
  obtain ⟨C, hC, hT⟩ := hK.exists_backgroundPairing_le_inputEnergy directions
  obtain ⟨D, _, hD⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hp : 0 ≤ (1 / 2 : ℝ) := by norm_num
  refine ⟨C * A ^ (1 / 2 : ℝ), ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hp hA),
    fun f g h => ?_⟩
  have hEq (u : V → ℝ) : nonIsotropicEnergy R u = nonIsotropicEnergy K u := by
    simp only [nonIsotropicEnergy, ← hmeasure]
  have hEqI : gaussianWeightedInputEnergy R 1 f g = gaussianWeightedInputEnergy K 1 f g := by
    simp only [gaussianWeightedInputEnergy, ← hmeasure]
  have hb := hI f g
  simp only [hEq, hEqI, weightedVelocityEnergy_eq_eLpNorm_sq, zero_div, Real.rpow_zero,
    one_mul] at hb
  have hb' := ENNReal.rpow_le_rpow hb hp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp] at hb'
  have hroot (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hSum (a b : ℝ≥0∞) : (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_add_le_add_rpow _ _ hp (by norm_num)
  let X := eLpNorm (f : V → ℝ) 2 volume ^ (2 : ℕ) * nonIsotropicEnergy K g
  let Y := nonIsotropicEnergy K f
  let a := eLpNorm (g : V → ℝ) 2 volume
  let b := ‖B[U g]‖ₑ
  let c := ‖B[W g]‖ₑ
  let Z := a ^ (2 : ℕ) + b ^ (2 : ℕ) + c ^ (2 : ℕ)
  let G := a + b + c
  have hZ : Z ^ (1 / 2 : ℝ) ≤ G := by
    have hz := (hSum (a ^ (2 : ℕ) + b ^ (2 : ℕ)) (c ^ (2 : ℕ))).trans
      (add_le_add (hSum (a ^ (2 : ℕ)) (b ^ (2 : ℕ))) le_rfl)
    rw [hroot a, hroot b, hroot c] at hz
    exact hz
  have hYZ : (Y * Z) ^ (1 / 2 : ℝ) ≤ J(K, f) * G := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact mul_le_mul' le_rfl hZ
  have hG := (hSum X (Y * Z)).trans (add_le_add le_rfl hYZ)
  have hBound := hb'.trans (mul_le_mul' le_rfl hG)
  simp only [X, G, a, b, c, ENNReal.mul_rpow_of_nonneg _ _ hp, hroot] at hBound
  exact (hT f.continuous.measurable g.continuous.measurable h.continuous.measurable
    (ne_top_of_le_ne_top (by finiteness) (hD h))).trans
    ((mul_le_mul' (mul_le_mul' le_rfl hBound) le_rfl).trans_eq (by ac_rfl))

end KineticTheory.Boltzmann
