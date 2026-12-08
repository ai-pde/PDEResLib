import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalForms.LocalFormDensity

/-! # Velocity estimates for the differentiated terms in Proposition 4.6

After the Leibniz rule (4.4) of [AMUXY12], the weighted trilinear estimate of Proposition 4.6
reduces to velocity bounds for `(T(f, g, ∂^{β₃} μ^{1/2}), h)`. In this folder the background
derivative `∂^{β₃} μ^{1/2}` is `maxwellianDerivative directions`, and the tested operator is the
symmetric form `backgroundCollisionPairing`. This file collects the three velocity bounds that
the spatial argument needs, all with `|||h|||` on the test.

## Main results

* `IsPowerLawNonCutoff.backgroundCollisionPairing_nil_eq_collisionForm`: with no derivative on the
  Maxwellian the pairing is the collision form `(Γ(f, g), h)`.
* `IsPowerLawNonCutoff.exists_backgroundPairing_le_inputEnergy`: a bound by the
  Gaussian-weighted input energy of `(f, g)` times `|||h|||`.
* `IsPowerLawNonCutoff.exists_backgroundPairing_le_lipschitz`: for `|f| ≤ A` and `f` `L`-Lipschitz,
  `|(T(f, g, ∂^β μ^{1/2}), h)| ≤ C (L + 2A) |||g||| |||h|||`.
* `IsPowerLawNonCutoff.exists_backgroundPairing_le_sobolevTwo`: in the soft range `γ + 2s ≤ 0`,
  `|(T(f, g, ∂^β μ^{1/2}), h)| ≤ C (‖f‖_{L²} + |||f|||) ‖g‖_{H²} |||h|||`.

In the spatial estimate the Lipschitz form is used when few `x`-derivatives fall on `f` (the sup
norms come from Sobolev embedding in `x` and `v`), and the `H²` form when most of them do.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "J(" K ", " u ")" => (nonIsotropicEnergy K u) ^ (1 / 2 : ℝ)

/-- For the undifferentiated Maxwellian, the tested form is the perturbative
collision form on the common velocity core: `(T(f, g, μ^{1/2}), h) = (Γ(f, g), h)` for Schwartz
`f, g, h`, as noted after (4.4) in [AMUXY12]. -/
theorem NonCutoff.IsPowerLawNonCutoff.backgroundCollisionPairing_nil_eq_collisionForm
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (f g h : S) :
    backgroundCollisionPairing K (maxwellianDerivative []) f g h = collisionForm K f g h := by
  rw [hK.collisionForm_eq_symmetricPairing]
  unfold backgroundCollisionPairing symmetricPerturbationPairing
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [backgroundCollisionIntegrand, backgroundTestDifference, maxwellianDerivative,
      List.foldr_nil, stdMaxwellianPowerRealSchwartz_apply, perturbationTest, Real.sqrt_eq_rpow]

/-- The only input-side energy needed after distributing the derivatives
across the background and the two velocity fields:
`‖(T(f, g, ∂^β μ^{1/2}), h)‖ ≤ C E(f, g)^{1/2} |||h|||`, where `E` is the Gaussian-weighted
input energy `gaussianWeightedInputEnergy K 1 f g`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_backgroundPairing_le_inputEnergy
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (directions : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K h ≠ ⊤ →
      ‖backgroundCollisionPairing K (maxwellianDerivative directions) f g h‖ₑ ≤
        C * gaussianWeightedInputEnergy K 1 f g ^ (1 / 2 : ℝ) * J(K, h) := by
  obtain ⟨D, hD, hBound⟩ := hK.exists_lintegral_backgroundCollisionIntegrand_le
  obtain ⟨A, hA, hm, hd⟩ := exists_maxwellianDerivative_bounds directions
  refine ⟨ENNReal.ofReal (1 / 2) * (D * ENNReal.ofReal A), by finiteness,
    fun {f g h} hf hg hh hhD => ?_⟩
  rw [backgroundCollisionPairing, enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans
    ((mul_le_mul_right (hBound (maxwellianDerivative directions) hA hm hd hf hg hh hhD) _).trans_eq
      (by ac_rfl))

/-- Low and intermediate first-input orders in Proposition 4.6.
A bounded Lipschitz first input costs at most three extra velocity derivatives
in the intermediate case of the spatial estimate. For any background `m` with
`|m|, |∇m| ≤ a G_{3/16}`, the absolute symmetric integrand is bounded by
`C (L + 2A) |||g||| |||h|||` when `|f| ≤ A` and `f` is `L`-Lipschitz. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_backgroundCollisionIntegrand_le_lipschitz
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (m : S) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ v : V, ‖m v‖ ≤ a * backgroundGaussian (3 / 16) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ a * backgroundGaussian (3 / 16) v) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ} {A : ℝ} {L : ℝ≥0},
      0 ≤ A → (∀ v : V, |f v| ≤ A) → LipschitzWith L f → Measurable g → Measurable h →
      nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      (∫⁻ z, ‖backgroundCollisionIntegrand m f g h z‖ₑ ∂K.collisionMeasure) ≤
        C * ENNReal.ofReal ((L : ℝ) + 2 * A) * J(K, g) * J(K, h) := by
  obtain ⟨R, hR, hk, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨U, _, hU, _, hinput, _⟩ := hR.exists_lipschitz_redistributed_squares_le hk hkin
  obtain ⟨B, hB, hBg⟩ := hK.exists_weightedVelocityEnergy_le
  obtain ⟨C₀, hC₀, hT⟩ := hK.exists_lintegral_backgroundCollisionIntegrand_le
  let C := C₀ * ENNReal.ofReal a
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top
  let p : ℝ := 1 / 2
  let D := 2 * U * (1 + B)
  have hD : D ≠ ⊤ := by unfold D; finiteness
  refine ⟨C * D ^ p, ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num [p]) hD), ?_⟩
  intro f g h A L hA hf hLip hg hh hgD hhD
  have hEq (g : V → ℝ) : nonIsotropicEnergy R g = nonIsotropicEnergy K g := by
    simp only [nonIsotropicEnergy, ← hmeasure]
  have hEqInput : gaussianWeightedInputEnergy R 1 f g = gaussianWeightedInputEnergy K 1 f g := by
    simp only [gaussianWeightedInputEnergy, ← hmeasure]
  have hb := hinput hA hf hLip hg (by rwa [hEq])
  rw [hEqInput, hEq] at hb
  let X := ENNReal.ofReal ((L : ℝ) + 2 * A)
  have hx : ENNReal.ofReal A ≤ X := ENNReal.ofReal_le_ofReal (by linarith [L.coe_nonneg])
  have hi := hb.trans (mul_le_mul_right
    (add_le_add (mul_le_mul_left (pow_le_pow_left' hx 2) _) (mul_le_mul_right (hBg hg) _)) _)
  have hi' : gaussianWeightedInputEnergy K 1 f g ≤ D * X ^ 2 * nonIsotropicEnergy K g := by
    refine hi.trans_eq ?_
    unfold D
    change 2 * U * (X ^ 2 * nonIsotropicEnergy K g + X ^ 2 * (B * nonIsotropicEnergy K g)) = _
    simp only [mul_assoc, add_mul, mul_add, one_mul]
    ac_rfl
  have hp : 0 ≤ p := by norm_num [p]
  have hr := ENNReal.rpow_le_rpow hi' hp
  have hX : (X ^ (2 : ℕ)) ^ p = X := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * p = 1 by norm_num [p],
      ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp, hX] at hr
  refine (hT m ha hm hd hLip.continuous.measurable hg hh hhD).trans
    ((mul_le_mul_left (mul_le_mul_right hr _) _).trans_eq ?_)
  simp only [C, X, p]
  ac_rfl

/-- The Lipschitz input estimate for the differentiated signed pairing:
`‖(T(f, g, ∂^β μ^{1/2}), h)‖ ≤ C (L + 2A) |||g||| |||h|||` for `|f| ≤ A`, `f` `L`-Lipschitz. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_backgroundPairing_le_lipschitz
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (directions : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ} {A : ℝ} {L : ℝ≥0},
      0 ≤ A → (∀ v : V, |f v| ≤ A) → LipschitzWith L f → Measurable g → Measurable h →
      nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      ‖backgroundCollisionPairing K (maxwellianDerivative directions) f g h‖ₑ ≤
        C * ENNReal.ofReal ((L : ℝ) + 2 * A) * J(K, g) * J(K, h) := by
  obtain ⟨a, ha, hm, hd⟩ := exists_maxwellianDerivative_bounds directions
  obtain ⟨C, hC, hBound⟩ :=
    hK.exists_lintegral_backgroundCollisionIntegrand_le_lipschitz _ ha hm hd
  refine ⟨ENNReal.ofReal (1 / 2) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ?_⟩
  intro f g h A L hA hf hLip hg hh hgD hhD
  rw [backgroundCollisionPairing, enorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
  have he := (enorm_integral_le_lintegral_enorm
    (backgroundCollisionIntegrand (maxwellianDerivative directions) f g h)).trans
    (hBound hA hf hLip hg hh hgD hhD)
  exact (mul_le_mul_right he (ENNReal.ofReal (1 / 2))).trans_eq (by ac_rfl)

/-- The high-first-derivative case of Proposition 4.6 uses two ordinary
velocity derivatives of the second input instead of a Lipschitz first input:
`‖(T(f, g, ∂^β μ^{1/2}), h)‖ ≤ C (‖f‖_{L²} + |||f|||) ‖u‖_{H²} |||h|||`, where `u` is the element
of the velocity space `H²(ℝ³)` represented by `g`. The soft-potential assumption is used. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_backgroundPairing_le_sobolevTwo
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (directions : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      MemLp f 2 volume → nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      ∀ u : VelocitySobolevTwo, RepresentsVelocitySobolevTwo u g →
      ‖backgroundCollisionPairing K (maxwellianDerivative directions) f g h‖ₑ ≤
        C * (eLpNorm f 2 volume + J(K, f)) * ‖u‖ₑ * J(K, h) := by
  obtain ⟨R, hR, hk, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨B, hB, hinput⟩ := hR.exists_localInputEnergy_le_graph_sobolevTwo hsoft hk hkin
  obtain ⟨C, hC, hT⟩ := hK.exists_backgroundPairing_le_inputEnergy directions
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨C * B ^ p, ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hp hB), ?_⟩
  intro f g h hf hg hh hf₂ hfD hhD u hu
  have hEq : nonIsotropicEnergy R f = nonIsotropicEnergy K f := by
    simp only [nonIsotropicEnergy, ← hmeasure]
  have hEqInput : gaussianWeightedInputEnergy R 1 f g = gaussianWeightedInputEnergy K 1 f g := by
    simp only [gaussianWeightedInputEnergy, ← hmeasure]
  have hi := hinput hf hg hf₂ (by rwa [hEq]) u hu
  simp only [hEqInput, hEq, weightedVelocityEnergy_eq_eLpNorm_sq, zero_div,
    Real.rpow_zero, one_mul] at hi
  have hr := ENNReal.rpow_le_rpow hi hp
  have hs (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ p = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * p = 1 by norm_num [p],
      ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp, hs] at hr
  have hsum : (eLpNorm f 2 volume ^ 2 + nonIsotropicEnergy K f) ^ p ≤
      eLpNorm f 2 volume + J(K, f) := by
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp (by norm_num [p])).trans_eq
      (by rw [hs])
  have hnew := hr.trans (mul_le_mul_left (mul_le_mul_right hsum (B ^ p)) ‖u‖ₑ)
  refine (hT hf hg hh hhD).trans ((mul_le_mul_left (mul_le_mul_right hnew C) _).trans_eq ?_)
  simp only [p]
  ac_rfl

end KineticTheory.Boltzmann
