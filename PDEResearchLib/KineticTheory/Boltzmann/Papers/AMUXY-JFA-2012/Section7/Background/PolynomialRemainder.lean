import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.MaxwellianPolynomial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.QuarticMultiplierError
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.RegularKineticEstimate

/-! # Polynomial multipliers of the Gaussian-localized signed pairing

In the proof of Proposition 4.7 (p. 981) the background of the trilinear operator is a derivative of
`μ^{1/2}`. After `momentumSeparated` (`MaxwellianPolynomial.lean`) each input carries a polynomial
factor together with a positive power of the Gaussian. This file shows that such factors do not
change the input side of the Theorem 1.2 estimate (p. 921):
`‖f‖_{L²_{s+γ/2}} |||g||| + ‖g‖_{L²_{s+γ/2}} |||f||| + min{…}`. Its square is `globalInputSquare`
with exponent `γ + 2s`.

## Main results

* `exists_globalInputSquare_schwartz_mul_le`: multiplying `f` and `g` by Schwartz functions changes
  `globalInputSquare` by at most a constant factor.
* `IsPowerLawNonCutoff.exists_signedWeakCollision_polynomialGaussian_le`: the signed weak collision
  form with inputs `μ^τ P₁ f`, `μ^τ P₂ g` and test `P₃ μ^c u` is bounded by
  `C (globalInputSquare f g)^{1/2} |||u|||`, on the global range `γ + 2s > -3/2`.

## Proof outline

Write `μ^τ P₁ f = m₁ f` and `μ^τ P₂ g = m₂ g` with Schwartz multipliers `mᵢ`, and similarly for the
test. `exists_enorm_signedWeakCollision_maxwellianPower_le` gives the Theorem 1.2 bound for the
signed form with the multiplied inputs. `exists_globalInputSquare_schwartz_mul_le` removes the
multipliers from the input side. For the test, a Schwartz multiplier is bounded on the non-isotropic
norm (`exists_nonIsotropicEnergy_mul_schwartz_le`).
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "P" => (V × V)
local notation "Z" => P × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "L" => fun (r : ℝ) (f : V → ℝ) => ∫⁻ v, ENNReal.ofReal (bracket v ^ r * f v ^ 2)

/-- A Schwartz multiplier is bounded on the weighted velocity norms of the sharp trilinear estimate,
including its mixed minimum term. This covers both `L²_{s+γ/2}` and the non-isotropic norm
`|||·|||`. -/
theorem AMUXY.JFA.exists_globalInputSquare_schwartz_mul_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (m n : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      globalInputSquare K (γ + 2 * s) (fun v => m v * f v) (fun v => n v * g v) ≤
        C * globalInputSquare K (γ + 2 * s) f g := by
  obtain ⟨b₀, hb₀, hAsymp⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, r, hr, hrπ, d, hd, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hK.s_pos hb₀ hK.measurable_angular
      hK.angular_mass_finite hAsymp
  have hγs : -(3 : ℝ) < γ + 2 * s := by linarith [hK.neg_three_lt_gamma, hK.s_pos]
  obtain ⟨B, hB, hM⟩ := hA.exists_nonIsotropicEnergy_mul_schwartz_le (by decide)
    hK.s_pos.le hK.s_lt_one hγs hk hkin hr hrπ hd hlo m
  obtain ⟨D, hD, hN⟩ := hA.exists_nonIsotropicEnergy_mul_schwartz_le (by decide)
    hK.s_pos.le hK.s_lt_one hγs hk hkin hr hrπ hd hlo n
  let C₁ := B + ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 m ^ 2)
  let C₂ := D + ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 n ^ 2)
  refine ⟨C₁ * C₂, by dsimp only [C₁, C₂]; finiteness, fun {f g} hf hg => ?_⟩
  have hL (q : S) (p : ℝ) (u : V → ℝ) :
      L p (fun v => q v * u v) ≤ ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 q ^ 2) * L p u := by
    have hC : 0 ≤ SchwartzMap.seminorm ℝ 0 0 q := apply_nonneg _ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ q v) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_right h (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
  have hLf (p : ℝ) : L p (fun v => m v * f v) ≤ C₁ * L p f :=
    (hL m p f).trans (mul_le_mul' (le_add_self (α := ℝ≥0∞)) le_rfl)
  have hLg (p : ℝ) : L p (fun v => n v * g v) ≤ C₂ * L p g :=
    (hL n p g).trans (mul_le_mul' (le_add_self (α := ℝ≥0∞)) le_rfl)
  have hEf : nonIsotropicEnergy K (fun v => m v * f v) ≤ C₁ * nonIsotropicEnergy K f :=
    (hM f hf).trans (mul_le_mul' (le_self_add (α := ℝ≥0∞)) le_rfl)
  have hEg : nonIsotropicEnergy K (fun v => n v * g v) ≤ C₂ * nonIsotropicEnergy K g :=
    (hN g hg).trans (mul_le_mul' (le_self_add (α := ℝ≥0∞)) le_rfl)
  let β := γ + 2 * s
  have hMix (p q : ℝ) : L p (fun v => m v * f v) * L q (fun v => n v * g v) ≤
      (C₁ * C₂) * (L p f * L q g) :=
    (mul_le_mul' (hLf p) (hLg q)).trans_eq (by rw [mul_mul_mul_comm])
  have hmin : min (L 0 (fun v => m v * f v) * L β (fun v => n v * g v))
      (L β (fun v => m v * f v) * L 0 (fun v => n v * g v)) ≤
      (C₁ * C₂) * min (L 0 f * L β g) (L β f * L 0 g) := by
    rcases le_total (L 0 f * L β g) (L β f * L 0 g) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (hMix 0 β)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (hMix β 0)
  unfold globalInputSquare
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add
    ((mul_le_mul' (hLf β) hEg).trans_eq (by rw [mul_mul_mul_comm]))
    ((mul_le_mul' (hLg β) hEf).trans_eq (by rw [mul_mul_mul_comm, mul_comm C₂ C₁]))) hmin

/-- Polynomial factors are harmless in the signed remainder when each factor retains a positive
Gaussian power. The bound is the Theorem 1.2 input side times the non-isotropic norm of `u`, on the
global range `γ + 2s > -3/2`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_signedWeakCollision_polynomialGaussian_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hβ : -3 / 2 < γ + 2 * s) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (P₁ P₂ P₃ : VelocityPolynomial) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g u : S,
      ‖signedWeakCollision K K.kin
        (fun v => M v ^ τ * (P₁.eval v * f v)) (fun v => M v ^ τ * (P₂.eval v * g v))
        ((SchwartzMap.smulLeftCLM ℝ (P₃.gaussianProfile c hc : V → ℝ) u).postcompCLM
          Complex.ofRealCLM)‖ₑ ≤
        C * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
          nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  obtain ⟨b₀, hb₀, hAsymp⟩ := hK.grazing_asymptotic
  have hτ' : 0 < τ / 2 := by positivity
  have hc' : 0 < c / 2 := by positivity
  let m₁ := P₁.gaussianProfile (τ / 2) hτ'
  let m₂ := P₂.gaussianProfile (τ / 2) hτ'
  let m₃ := P₃.gaussianProfile (c / 2) hc'
  obtain ⟨A, hA, hBound⟩ := exists_enorm_signedWeakCollision_maxwellianPower_le
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma (by linarith) hb₀ hK.forward_supported
    hK.measurable_angular hK.angular_mass_finite hk hkin hAsymp hτ' hc'
  obtain ⟨B, hB, hI⟩ := exists_globalInputSquare_schwartz_mul_le hK hk hkin m₁ m₂
  obtain ⟨C, hC, r, hr, hrπ, d, hd, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto
      K hK.s_pos hb₀ hK.measurable_angular hK.angular_mass_finite hAsymp
  obtain ⟨D, hD, hU⟩ := hC.exists_nonIsotropicEnergy_mul_schwartz_le (by decide)
    hK.s_pos.le hK.s_lt_one (by linarith : -(3 : ℝ) < γ + 2 * s) hk hkin hr hrπ hd hlo m₃
  refine ⟨A * B ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ), by finiteness, fun f g u => ?_⟩
  let F := SchwartzMap.smulLeftCLM ℝ (m₁ : V → ℝ) f
  let G := SchwartzMap.smulLeftCLM ℝ (m₂ : V → ℝ) g
  let U := SchwartzMap.smulLeftCLM ℝ (m₃ : V → ℝ) u
  have hF : (F : V → ℝ) = fun v => m₁ v * f v :=
    funext (SchwartzMap.smulLeftCLM_apply_apply m₁.hasTemperateGrowth f)
  have hG : (G : V → ℝ) = fun v => m₂ v * g v :=
    funext (SchwartzMap.smulLeftCLM_apply_apply m₂.hasTemperateGrowth g)
  have hUe : (U : V → ℝ) = fun v => m₃ v * u v :=
    funext (SchwartzMap.smulLeftCLM_apply_apply m₃.hasTemperateGrowth u)
  have h₁ : (fun v => M v ^ (τ / 2) * F v) = fun v => M v ^ τ * (P₁.eval v * f v) := by
    funext v
    rw [hF]
    simp only [m₁, VelocityPolynomial.gaussianProfile_apply]
    rw [mul_comm (P₁.eval v), ← mul_assoc (M v ^ (τ / 2)), ← mul_assoc (M v ^ (τ / 2)),
      ← Real.rpow_add (stdMaxwellian_pos _), add_halves, mul_assoc]
  have h₂ : (fun v => M v ^ (τ / 2) * G v) = fun v => M v ^ τ * (P₂.eval v * g v) := by
    funext v
    rw [hG]
    simp only [m₂, VelocityPolynomial.gaussianProfile_apply]
    rw [mul_comm (P₂.eval v), ← mul_assoc (M v ^ (τ / 2)), ← mul_assoc (M v ^ (τ / 2)),
      ← Real.rpow_add (stdMaxwellian_pos _), add_halves, mul_assoc]
  have h₃ : SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 (c / 2) hc' : V → ℂ)
        (U.postcompCLM Complex.ofRealCLM) =
      (SchwartzMap.smulLeftCLM ℝ (P₃.gaussianProfile c hc : V → ℝ) u).postcompCLM
        Complex.ofRealCLM := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply (stdMaxwellianPowerSchwartz 3 _ hc').hasTemperateGrowth]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      stdMaxwellianPowerSchwartz_apply, hUe, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (P₃.gaussianProfile c hc).hasTemperateGrowth,
      m₃, VelocityPolynomial.gaussianProfile_apply, ← Complex.ofReal_mul]
    congr 1
    rw [mul_comm (P₃.eval v), ← mul_assoc (M v ^ (c / 2)), ← mul_assoc (M v ^ (c / 2)),
      ← Real.rpow_add (stdMaxwellian_pos _), add_halves]
    ring
  rw [← h₁, ← h₂, ← h₃]
  have hI' : globalInputSquare K (γ + 2 * s) F G ≤ B * globalInputSquare K (γ + 2 * s) f g := by
    rw [hF, hG]
    exact hI f.continuous.measurable g.continuous.measurable
  have hU' : nonIsotropicEnergy K U ≤ D * nonIsotropicEnergy K u := by
    rw [hUe]
    exact hU u u.continuous.measurable
  refine (hBound F G U).trans ?_
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hI' (by norm_num)))
    (ENNReal.rpow_le_rpow hU' (by norm_num))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  ac_rfl

end KineticTheory.Boltzmann
