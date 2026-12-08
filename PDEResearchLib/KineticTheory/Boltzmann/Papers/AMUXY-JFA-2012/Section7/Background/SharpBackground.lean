import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.QuarticRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit

/-! # The global-range trilinear estimate with differentiated background

This file proves the differentiated version of Theorem 1.2 (p. 921) used in Proposition 4.7 (p.
981). By the Leibniz formula (4.4), `W̃^{ℓ-|β|} ∂^α_β Γ(f, g)` is a sum of terms
`T(∂f, ∂g, ∂^{β₃} μ^{1/2})`. Each must satisfy the bound of Theorem 1.2 with background
`∂^{β₃} μ^{1/2} = P(v) μ^{1/2}` in place of `μ^{1/2}`.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_backgroundCollisionPairing_le_global_normalized`: for a
  normalized power-law kinetic factor `|v - v_*|^γ`.
* `IsPowerLawNonCutoff.exists_enorm_backgroundCollisionPairing_le_global`: for the kernel as given
  in the paper. Both bound the pairing with background `∂^E μ^{1/2}` by
  `B (globalInputSquare f g)^{1/2} |||u|||` when `γ + 2s > -3/2`.

## Proof outline

Write `x = μ_*^{1/20}` and `y = μ^{1/20}`. The partner factor `μ_*^{1/2} = x^{10}` is decomposed
algebraically (`maxwellian_half_eq_sum`) into six quartic terms `(y - x)⁴ x^{6-i} y^i` and four
remainder terms `(xy)^{4-i} y^{2+2i}`. The quartic terms are absolutely integrable
(`QuarticRemainder.lean`). The remainder terms are Gaussian-localized pairings
(`InvariantRemainder.lean`). The full pairing is the limit of its angular truncations
(`backgroundCollisionPairing_cutoff_limit`).
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "VV" => (V × V)
local notation "Z" => VV × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)

/-! ### The algebraic decomposition of `μ_*^{1/2}`

With `x = μ_*^{1/20}` and `y = μ^{1/20}`, the partner factor `x^{10}` is a combination of six
quartic terms `(y - x)⁴ x^{6-i} y^i` and four remainder terms `(xy)^{4-i} y^{2+2i}`.
-/

/-- Coefficients `1, 4, 10, 20, 35, 56` of the six quartic terms in the decomposition of
`μ_*^{1/2}`. -/
private def AMUXY.JFA.quarticCoefficient : Fin 6 → ℝ := ![1, 4, 10, 20, 35, 56]
/-- Coefficients `84, -216, 189, -56` of the four remainder terms in the decomposition of
`μ_*^{1/2}`. -/
private def AMUXY.JFA.remainderCoefficient : Fin 4 → ℝ := ![84, -216, 189, -56]
/-- Partner Gaussian power `(6 - i)/20` in the `i`-th quartic term. -/
private def AMUXY.JFA.quarticPartnerPower (i : Fin 6) : ℝ := (6 - (i : ℕ) : ℝ) / 20
/-- Tested-velocity Gaussian power `i/20` in the `i`-th quartic term. -/
private def AMUXY.JFA.quarticTestPower (i : Fin 6) : ℝ := (i : ℕ) / 20
/-- Common Gaussian power `(4 - i)/20` of both velocities in the `i`-th remainder term. -/
private def AMUXY.JFA.remainderInputPower (i : Fin 4) : ℝ := (4 - (i : ℕ) : ℝ) / 20
/-- Additional tested-velocity Gaussian power `(2 + 2i)/20` in the `i`-th remainder term. -/
private def AMUXY.JFA.remainderTestPower (i : Fin 4) : ℝ := (2 + 2 * (i : ℕ) : ℝ) / 20

/-- The `i`-th quartic term `(μ^{1/20} - μ_*^{1/20})⁴ μ_*^{(6-i)/20} μ^{i/20}` on a velocity pair
`(v, v_*)`. -/
private def AMUXY.JFA.quarticGaussian (i : Fin 6) (p : VV) : ℝ :=
  (M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 *
    M p.2 ^ quarticPartnerPower i * M p.1 ^ quarticTestPower i

/-- The `i`-th remainder term `(μ μ_*)^{(4-i)/20} μ^{(2+2i)/20}`, a symmetric Gaussian times an
extra power of the tested velocity. -/
private def AMUXY.JFA.remainderGaussian (i : Fin 4) (p : VV) : ℝ :=
  M p.1 ^ remainderInputPower i * M p.2 ^ remainderInputPower i *
    M p.1 ^ remainderTestPower i

/-- `(μ^{1/20})ⁿ = μ^{n/20}`. -/
private theorem AMUXY.JFA.maxwellian_rpow_nat (v : V) (n : ℕ) :
    (M v ^ (1 / 20 : ℝ)) ^ n = M v ^ ((n : ℝ) / 20) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le]
  congr 1
  ring

/-- `quarticGaussian i` as a monomial in `x = μ_*^{1/20}` and `y = μ^{1/20}`. -/
private theorem AMUXY.JFA.quarticGaussian_eq_monomial (i : Fin 6) (p : VV) :
    quarticGaussian i p = (M p.1 ^ (1 / 20 : ℝ) - M p.2 ^ (1 / 20 : ℝ)) ^ 4 *
      (M p.2 ^ (1 / 20 : ℝ)) ^ (6 - (i : ℕ)) * (M p.1 ^ (1 / 20 : ℝ)) ^ (i : ℕ) := by
  rw [maxwellian_rpow_nat, maxwellian_rpow_nat]
  unfold quarticGaussian quarticPartnerPower quarticTestPower
  rw [Nat.cast_sub (Nat.le_of_lt i.isLt)]
  norm_num

/-- `remainderGaussian i` as a monomial in `x = μ_*^{1/20}` and `y = μ^{1/20}`. -/
private theorem AMUXY.JFA.remainderGaussian_eq_monomial (i : Fin 4) (p : VV) :
    remainderGaussian i p = (M p.2 ^ (1 / 20 : ℝ) * M p.1 ^ (1 / 20 : ℝ)) ^ (4 - (i : ℕ)) *
      (M p.1 ^ (1 / 20 : ℝ)) ^ (2 + 2 * (i : ℕ)) := by
  rw [mul_pow, maxwellian_rpow_nat, maxwellian_rpow_nat, maxwellian_rpow_nat]
  unfold remainderGaussian remainderInputPower remainderTestPower
  rw [Nat.cast_sub (Nat.le_of_lt i.isLt), Nat.cast_add, Nat.cast_mul]
  norm_num
  ring_nf
  simp

/-- The algebraic decomposition `μ_*^{1/2} = ∑ cᵢ quarticGaussian i + ∑ rᵢ remainderGaussian i`, a
polynomial identity of degree ten in `μ_*^{1/20}` and `μ^{1/20}`. -/
private theorem AMUXY.JFA.maxwellian_half_eq_sum (p : VV) :
    M p.2 ^ (1 / 2 : ℝ) =
      (∑ i, quarticCoefficient i * quarticGaussian i p) +
        ∑ i, remainderCoefficient i * remainderGaussian i p := by
  rw [← Real.sqrt_eq_rpow, sqrt_stdMaxwellian_eq_quartic_difference_add p.1 p.2]
  simp [quarticGaussian_eq_monomial, remainderGaussian_eq_monomial, quarticCoefficient,
    remainderCoefficient, Fin.sum_univ_succ]
  ring

/-! ### The cutoff limit -/

/-- `‖(1/2) ∫ F‖ₑ ≤ ∫ ‖F‖ₑ`. -/
private theorem AMUXY.JFA.enorm_half_integral_le {μ : Measure Z} (F : Z → ℝ) :
    ‖(1 / 2 : ℝ) * ∫ x, F x ∂μ‖ₑ ≤ ∫⁻ x, ‖F x‖ₑ ∂μ := by
  rw [enorm_mul]
  have h : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by norm_num [← ofReal_norm, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left' h).trans (enorm_integral_le_lintegral_enorm _)

/-- Identify the cutoff limit of the normalized background collision pairing. If the quartic terms
are integrable and their truncations converge, and the remainder terms converge to some `q i`, then
the truncated pairings converge to the combination with the coefficients of
`maxwellian_half_eq_sum`. -/
private theorem AMUXY.JFA.backgroundCollisionPairing_cutoff_limit
    {K : CollisionKernel 3} (E : List V) (P : VelocityPolynomial)
    (hP : ∀ v : V, maxwellianDerivative E v = P.eval v * M v ^ (1 / 2 : ℝ)) (f g u : S) :
    let Δ (p : VV × VV) := perturbationInputDifference f g p
    let T (a : VV → ℝ) (p : VV) := a p * P.eval p.2 * u p.1
    let F (a : VV → ℝ) (p : VV × VV) := Δ p * (T a p.1 - T a p.2)
    let pair (J : CollisionKernel 3) (a : VV → ℝ) :=
      (1 / 2 : ℝ) * ∫ x : Z, F a (collisionPair x) ∂J.collisionMeasure
    (∀ i : Fin 6, Integrable (fun x : Z => F (quarticGaussian i) (collisionPair x))
      K.collisionMeasure) →
    (∀ i : Fin 6, Tendsto
      (fun ε => (pair (K.angularTruncation ε) (quarticGaussian i) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (pair K (quarticGaussian i) : ℂ))) →
    ∀ q : Fin 4 → ℂ,
      (∀ (i : Fin 4) (ε : ℝ), 0 < ε →
        Integrable (fun x : Z => F (remainderGaussian i) (collisionPair x))
          (K.angularTruncation ε).collisionMeasure) →
      (∀ i : Fin 4, Tendsto
        (fun ε => (pair (K.angularTruncation ε) (remainderGaussian i) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (q i))) →
      let Q : ℂ := (∑ i, (quarticCoefficient i : ℂ) * pair K (quarticGaussian i)) +
        ∑ i, (remainderCoefficient i : ℂ) * q i
      Tendsto (fun ε =>
        (backgroundCollisionPairing (K.angularTruncation ε) (maxwellianDerivative E) f g u : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 Q) := by
  intro Δ T F pair hInt₀ hLim₀ q hInt₁ hLim₁' Q
  have hleft := tendsto_finsetSum Finset.univ fun i _ =>
    (hLim₀ i).const_mul (quarticCoefficient i : ℂ)
  have hright := tendsto_finsetSum Finset.univ fun i _ =>
    (hLim₁' i).const_mul (remainderCoefficient i : ℂ)
  refine (hleft.add hright).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let J := K.angularTruncation ε
  have hi (i : Fin 6) : Integrable (fun z => F (quarticGaussian i) (collisionPair z))
      J.collisionMeasure := (hInt₀ i).mono_measure (collisionMeasure_angularTruncation_le K ε)
  have hj (i : Fin 4) : Integrable (fun z => F (remainderGaussian i) (collisionPair z))
      J.collisionMeasure := hInt₁ i ε hε
  have hIntegrand (x : Z) :
      backgroundCollisionIntegrand (maxwellianDerivative E) f g u x =
        (∑ i, quarticCoefficient i * F (quarticGaussian i) (collisionPair x)) +
          ∑ i, remainderCoefficient i * F (remainderGaussian i) (collisionPair x) := by
    unfold backgroundCollisionIntegrand backgroundTestDifference F T
    simp only [hP, maxwellian_half_eq_sum, Fin.sum_univ_succ, Δ]
    ring
  have he : backgroundCollisionPairing J (maxwellianDerivative E) f g u =
      (∑ i, quarticCoefficient i * pair J (quarticGaussian i)) +
        ∑ i, remainderCoefficient i * pair J (remainderGaussian i) := by
    unfold backgroundCollisionPairing pair
    simp_rw [hIntegrand]
    rw [integral_add (integrable_finsetSum _ fun i _ => (hi i).const_mul _)
      (integrable_finsetSum _ fun i _ => (hj i).const_mul _),
      integral_finsetSum _ (fun i _ => (hi i).const_mul _),
      integral_finsetSum _ (fun i _ => (hj i).const_mul _)]
    simp only [integral_const_mul, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  change (∑ i, (quarticCoefficient i : ℂ) * pair J (quarticGaussian i)) +
    (∑ i, (remainderCoefficient i : ℂ) * pair J (remainderGaussian i)) =
      (((∑ i, quarticCoefficient i * pair J (quarticGaussian i)) +
        ∑ i, remainderCoefficient i * pair J (remainderGaussian i) : ℝ) : ℂ)
  push_cast
  rfl

/-! ### The differentiated Theorem 1.2 -/

/-- The differentiated version of Theorem 1.2 (p. 921), used in Proposition 4.7, for the normalized
kinetic factor `|v - v_*|^γ`. The same mixed velocity norms control each Maxwellian derivative
`∂^E μ^{1/2}` on the range `γ + 2s > -3/2` of the global theorem. After `maxwellian_half_eq_sum`,
the quartic terms are bounded by `exists_quarticRemainder_bound`. The remainder terms are bounded by
`exists_invariantRemainder_bound`. `backgroundCollisionPairing_cutoff_limit` identifies the pairing
with the combination of the limits. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_backgroundCollisionPairing_le_global_normalized
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (E : List V) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g u : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f g u‖ₑ ≤
        B * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
          nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨P, hP⟩ := exists_maxwellianDerivative_polynomial E
  have hPos₀ (i : Fin 6) : 0 < quarticPartnerPower i := by
    unfold quarticPartnerPower
    exact div_pos (sub_pos.mpr (by exact_mod_cast i.isLt)) (by norm_num)
  have hPos₁ (i : Fin 4) : 0 < remainderInputPower i := by
    unfold remainderInputPower
    exact div_pos (sub_pos.mpr (by exact_mod_cast i.isLt)) (by norm_num)
  have hNonneg (i : Fin 6) : 0 ≤ quarticTestPower i := by unfold quarticTestPower; positivity
  have hPos₂ (i : Fin 4) : 0 < remainderTestPower i := by unfold remainderTestPower; positivity
  choose C hC hQuartic using fun i => hK.exists_quarticRemainder_bound hk hkin
    (show (0 : ℝ) < 1 / 20 by norm_num) (hPos₀ i) (hNonneg i) P
  choose D hD hRem using fun i => hK.exists_invariantRemainder_bound hβ hk hkin
    (hPos₁ i) (hPos₂ i) P
  let A (i : Fin 6) := ‖quarticCoefficient i‖ₑ * C i
  let B (i : Fin 4) := ‖remainderCoefficient i‖ₑ * D i
  have hA (i : Fin 6) : A i ≠ ⊤ := ENNReal.mul_ne_top (by rw [← ofReal_norm]; exact
    ENNReal.ofReal_ne_top) (hC i)
  have hB (i : Fin 4) : B i ≠ ⊤ := ENNReal.mul_ne_top (by rw [← ofReal_norm]; exact
    ENNReal.ofReal_ne_top) (hD i)
  refine ⟨(∑ i, A i) + ∑ i, B i, ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.mpr fun i _ => hA i, ENNReal.sum_ne_top.mpr fun i _ => hB i⟩,
    fun f g u => ?_⟩
  let Δ (p : VV × VV) := perturbationInputDifference f g p
  let T (a : VV → ℝ) (p : VV) := a p * P.eval p.2 * u p.1
  let F (a : VV → ℝ) (p : VV × VV) := Δ p * (T a p.1 - T a p.2)
  let pair (J : CollisionKernel 3) (a : VV → ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∫ x : Z, F a (collisionPair x) ∂J.collisionMeasure
  let Sq := globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ)
  let Uq := nonIsotropicEnergy K u ^ (1 / 2 : ℝ)
  have hInt₀ (i : Fin 6) : Integrable (fun x : Z => F (quarticGaussian i) (collisionPair x))
      K.collisionMeasure := (hQuartic i f g u).1
  have hLim₀ (i : Fin 6) : Tendsto
      (fun ε => (pair (K.angularTruncation ε) (quarticGaussian i) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (pair K (quarticGaussian i) : ℂ)) := by
    have hl := tendsto_integral_collisionPair_angularTruncation K hk hK.measurable_angular
      (D := F (quarticGaussian i)) (fun p => by simp [F, Δ, perturbationInputDifference]) (hInt₀ i)
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hl.const_mul _)
  choose q hInt₁ hLim₁ hBound₁ using fun i => hRem i f g u
  have hLim₁' (i : Fin 4) : Tendsto
      (fun ε => (pair (K.angularTruncation ε) (remainderGaussian i) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (q i)) := hLim₁ i
  let Q : ℂ := (∑ i, (quarticCoefficient i : ℂ) * pair K (quarticGaussian i)) +
    ∑ i, (remainderCoefficient i : ℂ) * q i
  have hLim : Tendsto (fun ε =>
      (backgroundCollisionPairing (K.angularTruncation ε) (maxwellianDerivative E) f g u : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 Q) := by
    exact @backgroundCollisionPairing_cutoff_limit K E P hP f g u hInt₀ hLim₀ q hInt₁ hLim₁'
  obtain ⟨r, hr, hm, hd⟩ := exists_maxwellianDerivative_bounds E
  have hBg := hK.integrable_backgroundCollisionIntegrand_schwartz (maxwellianDerivative E) f g u
    hr hm hd
  have hLim' : Tendsto (fun ε =>
      (backgroundCollisionPairing (K.angularTruncation ε) (maxwellianDerivative E) f g u : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (backgroundCollisionPairing K (maxwellianDerivative E) f g u : ℂ)) := by
    have ht := tendsto_integral_collisionPair_angularTruncation K hk hK.measurable_angular
      (D := fun p => Δ p * backgroundTestDifference (maxwellianDerivative E) u p)
      (fun p => by simp [Δ, perturbationInputDifference]) hBg
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (ht.const_mul _)
  have he := tendsto_nhds_unique hLim' hLim
  rw [← show ‖(backgroundCollisionPairing K (maxwellianDerivative E) f g u : ℂ)‖ₑ =
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f g u‖ₑ by
      simp [← ofReal_norm], he]
  have h₀ (i : Fin 6) : ‖(quarticCoefficient i : ℂ) * pair K (quarticGaussian i)‖ₑ ≤
      A i * Sq * Uq := by
    rw [enorm_mul, show ‖(quarticCoefficient i : ℂ)‖ₑ = ‖quarticCoefficient i‖ₑ by
      simp [← ofReal_norm], show ‖(pair K (quarticGaussian i) : ℂ)‖ₑ =
        ‖pair K (quarticGaussian i)‖ₑ by simp [← ofReal_norm]]
    exact (mul_le_mul' le_rfl ((enorm_half_integral_le _).trans (hQuartic i f g u).2)).trans_eq
      (by dsimp only [A, Sq, Uq]; ac_rfl)
  have h₁ (i : Fin 4) : ‖(remainderCoefficient i : ℂ) * q i‖ₑ ≤ B i * Sq * Uq := by
    rw [enorm_mul, show ‖(remainderCoefficient i : ℂ)‖ₑ = ‖remainderCoefficient i‖ₑ by
      simp [← ofReal_norm]]
    exact (mul_le_mul' le_rfl (hBound₁ i)).trans_eq (by dsimp only [B, Sq, Uq]; ac_rfl)
  refine (enorm_add_le _ _).trans ((add_le_add
    ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₀ i))
    ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₁ i))).trans_eq ?_)
  simp only [← Finset.sum_mul, ← add_mul, Sq, Uq]

/-- The differentiated background bound for the kernel as given in the paper, reduced to the
normalized case. A kernel satisfying (1.2) has the same collision measure as one whose kinetic
factor is exactly `|v - v_*|^γ`, to which the normalized estimate applies. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_backgroundCollisionPairing_le_global
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (E : List V) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g u : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E) f g u‖ₑ ≤
        B * globalInputSquare K (γ + 2 * s) f g ^ (1 / 2 : ℝ) *
          nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  obtain ⟨J, hJ, hk, hkin, he, ha⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨B, hB, h⟩ := hJ.exists_enorm_backgroundCollisionPairing_le_global_normalized hβ hk hkin E
  refine ⟨B, hB, fun f g u => ?_⟩
  have hE (u : S) : nonIsotropicEnergy J u = nonIsotropicEnergy K u := by
    unfold nonIsotropicEnergy
    rw [he]
  have hIn : globalInputSquare J (γ + 2 * s) f g = globalInputSquare K (γ + 2 * s) f g := by
    unfold globalInputSquare
    rw [hE f, hE g]
  have hh := h f g u
  rw [hIn, hE u] at hh
  simpa only [backgroundCollisionPairing, he] using hh

end KineticTheory.Boltzmann
