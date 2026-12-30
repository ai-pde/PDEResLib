import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.Estimate.WeightCommutator

/-! # Gaussian factors on the local part of AMUXY JFA 2012 §3.4 -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- Write a Maxwellian power as its normalization times a radial Gaussian. -/
theorem maxwellian_power_gaussian (v : V) (p : ℝ) :
    M v ^ p = ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ p * Real.exp (-(p / 2) * ‖v‖ ^ 2) := by
  rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (-‖v‖ ^ 2 / 2) * p = -(p / 2) * ‖v‖ ^ 2 by ring]

/-- A stronger Gaussian at a neighboring velocity absorbs a bracket and an inverse Gaussian. -/
theorem exists_local_bracket_maxwellian_product_le (p a b : ℝ) (hab : 2 * b < a)
    (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w y : V, ‖w - y‖ ≤ 1 →
      bracket w ^ p * M w ^ (-b) * M y ^ a ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_ge p
  obtain ⟨A, hA, hpoly⟩ := bracket_pow_mul_exp_le (E := V) n
    (b := a / 4 - b / 2) (by linarith)
  let k : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  let D := k ^ (-b) * k ^ a * Real.exp (a / 2)
  have hD : 0 ≤ D := by unfold D k; positivity
  refine ⟨D * A, mul_nonneg hD hA, fun w y hwy ↦ ?_⟩
  have hnw : ‖w‖ ≤ 1 + ‖y‖ := by linarith [norm_le_norm_sub_add w y]
  have hsq : ‖w‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hnw 2
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hexp : -(a / 2) * ‖y‖ ^ 2 + b / 2 * ‖w‖ ^ 2 ≤
      a / 2 - (a / 4 - b / 2) * ‖w‖ ^ 2 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hsq)]
  have hG : M w ^ (-b) * M y ^ a ≤ D * Real.exp (-((a / 4 - b / 2) * ‖w‖ ^ 2)) := by
    rw [maxwellian_power_gaussian w, maxwellian_power_gaussian y]
    change (k ^ (-b) * _) * (k ^ a * _) ≤ _
    rw [mul_mul_mul_comm, ← Real.exp_add]
    have hh : Real.exp (-(-b / 2) * ‖w‖ ^ 2 + -(a / 2) * ‖y‖ ^ 2) ≤
        Real.exp (a / 2) * Real.exp (-((a / 4 - b / 2) * ‖w‖ ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    exact (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (Real.rpow_nonneg (by unfold k; positivity) _)
        (Real.rpow_nonneg (by unfold k; positivity) _))).trans_eq (by unfold D; ring)
  calc
    _ = bracket w ^ p * (M w ^ (-b) * M y ^ a) := mul_assoc _ _ _
    _ ≤ bracket w ^ p * (D * Real.exp (-((a / 4 - b / 2) * ‖w‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hG (bracket_rpow_nonneg _ _)
    _ ≤ D * A := by
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hD
      have hp := hpoly w
      rw [← Real.rpow_natCast] at hp
      exact (mul_le_mul_of_nonneg_right (bracket_rpow_mono hn) (Real.exp_nonneg _)).trans
        (hp.trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ a / 4 - b / 2 := by linarith
          exact neg_nonpos.mpr (mul_nonneg (by linarith) (sq_nonneg _))))))

/-- The residual Gaussian after assigning the three local input factors
the exponent (1/40). Its arguments are the outgoing test and partner. -/
def localCommutatorGaussian (w y : V) : ℝ := M w ^ (-(1 / 20 : ℝ)) * M y ^ (19 / 40 : ℝ)

/-- The collision identity for the Gaussian factors in the local commutator. -/
theorem localCommutatorGaussian_factorization (v u : V) (σ : sphere (0 : V) 1) :
    let w := postVel v u σ
    let y := postVelStar v u σ
    M y ^ (1 / 2 : ℝ) = M u ^ (1 / 40 : ℝ) * M v ^ (1 / 40 : ℝ) *
      M w ^ (1 / 40 : ℝ) * localCommutatorGaussian w y := by
  intro w y
  have hbalance : M u ^ (1 / 40 : ℝ) * M v ^ (1 / 40 : ℝ) =
      M y ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) := by
    simpa only [mul_comm] using
      (stdMaxwellian_rpow_mul_post v u σ (norm_eq_of_mem_sphere σ) (1 / 40)).symm
  rw [hbalance]
  unfold localCommutatorGaussian
  rw [show M y ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) *
      (M w ^ (-(1 / 20 : ℝ)) * M y ^ (19 / 40 : ℝ)) =
      (M y ^ (1 / 40 : ℝ) * M y ^ (19 / 40 : ℝ)) *
        (M w ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) * M w ^ (-(1 / 20 : ℝ))) by ring]
  simp only [← Real.rpow_add (stdMaxwellian_pos y), ← Real.rpow_add (stdMaxwellian_pos w)]
  norm_num

/-- AMUXY JFA 2012, §3.4 local gain. The residual Gaussian absorbs the
polynomial weight. Its partner difference retains a displacement factor. -/
theorem exists_localCommutatorGaussian_bounds (ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ w y : V, ‖w - y‖ ≤ 1 → bracket w ^ ℓ * ‖localCommutatorGaussian w y‖ ≤ C) ∧
      (∀ w y u : V, ‖w - y‖ ≤ 1 → ‖w - u‖ ≤ 1 →
        bracket w ^ ℓ * ‖localCommutatorGaussian w y - localCommutatorGaussian w u‖ ≤
          C * ‖y - u‖) := by
  obtain ⟨A, hA, hAest⟩ := exists_local_bracket_maxwellian_product_le ℓ (19 / 40) (1 / 20)
    (by norm_num) (by norm_num)
  obtain ⟨B, hB, hBest⟩ := exists_local_bracket_maxwellian_product_le ℓ (19 / 80) (1 / 20)
    (by norm_num) (by norm_num)
  obtain ⟨L, hL, hLip⟩ := exists_abs_stdMaxwellian_rpow_sub_le_min (d := 3)
    (a := 19 / 80) (by norm_num)
  have hM (v : V) (p : ℝ) := Real.rpow_nonneg (stdMaxwellian_pos v).le p
  refine ⟨A + 2 * B * L, by positivity, ?_, ?_⟩
  · intro w y hwy
    rw [localCommutatorGaussian, Real.norm_of_nonneg (mul_nonneg (hM _ _) (hM _ _)), ← mul_assoc]
    exact (hAest w y hwy).trans (le_add_of_nonneg_right
      (show 0 ≤ 2 * B * L from by positivity))
  · intro w y u hwy hwu
    rw [localCommutatorGaussian, localCommutatorGaussian, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (hM _ _), ← mul_assoc]
    have hs (z : V) : M z ^ (19 / 40 : ℝ) = (M z ^ (19 / 80 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos z).le]
      norm_num
    rw [hs y, hs u, sq_sub_sq, norm_mul, Real.norm_of_nonneg (add_nonneg (hM _ _) (hM _ _)),
      ← mul_assoc, mul_add]
    have hLip' : ‖M y ^ (19 / 80 : ℝ) - M u ^ (19 / 80 : ℝ)‖ ≤ L * ‖y - u‖ := by
      rw [Real.norm_eq_abs]
      exact (hLip u y).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hL)
    have hh := mul_le_mul (add_le_add (hBest w y hwy) (hBest w u hwu))
      hLip' (norm_nonneg _) (add_nonneg hB hB)
    refine hh.trans ?_
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (norm_nonneg _)

/-- A bracket increment at distance at most one has one displacement
factor and the bracket weight at the anchor. -/
theorem exists_enorm_bracket_increment_local (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v w : V, ‖w - v‖ ≤ 1 →
      ‖bracket w ^ ℓ - bracket v ^ ℓ‖ₑ ≤
        C * ENNReal.ofReal (bracket v ^ ℓ) * ‖w - v‖ₑ := by
  obtain ⟨D, hD, hTaylor⟩ := exists_enorm_local_bracketTaylorRemainder_le ℓ hℓ
  let W (v : V) := bracket v ^ ℓ
  refine ⟨D + ENNReal.ofReal |ℓ|, by finiteness, fun v w hvw ↦ ?_⟩
  let d := w - v
  have hder : ‖fderiv ℝ W v d‖ₑ ≤
      ENNReal.ofReal |ℓ| * ENNReal.ofReal (bracket v ^ ℓ) * ‖d‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg _ _))]
    apply ENNReal.ofReal_le_ofReal
    refine ((fderiv ℝ W v).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      ((norm_fderiv_bracketPower_le ℓ v).trans
        (mul_le_mul_of_nonneg_left (bracket_rpow_mono (by linarith)) (abs_nonneg _)))
      (norm_nonneg _))
  have hR := hTaylor v w hvw
  have hr : ‖d‖ ^ 2 ≤ ‖d‖ := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left (show ‖d‖ ≤ 1 from hvw) (norm_nonneg d)).trans_eq (mul_one _)
  have hR' : ‖W w - W v - fderiv ℝ W v d‖ₑ ≤
      D * ENNReal.ofReal (bracket v ^ ℓ) * ‖d‖ₑ := by
    rw [mul_assoc]
    refine hR.trans (mul_le_mul' le_rfl ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr (bracket_rpow_nonneg _ _))
  change ‖W w - W v‖ₑ ≤ _
  rw [← sub_add_cancel (W w - W v) (fderiv ℝ W v d)]
  exact ((eNorm_add_le _ _).trans (add_le_add hR' hder)).trans_eq (by rw [add_mul, add_mul])

/-- AMUXY JFA 2012, Corollary 3.15, the two absolute local gain factors.
Freezing the residual Gaussian at the incoming partner retains a second
displacement. The test slot stays at the outgoing velocity. -/
theorem exists_enorm_localCommutator_gain_factors_of_bounds (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (R : V → V → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hR₁ : ∀ w y : V, ‖w - y‖ ≤ 1 → bracket w ^ ℓ * ‖R w y‖ ≤ B)
    (hR₂ : ∀ w y u : V, ‖w - y‖ ≤ 1 → ‖w - u‖ ≤ 1 →
      bracket w ^ ℓ * ‖R w y - R w u‖ ≤ B * ‖y - u‖) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (v u : V) (σ : sphere (0 : V) 1), ‖v - u‖ ≤ 1 →
      let w := postVel v u σ
      let y := postVelStar v u σ
      let Δ := bracket w ^ ℓ - bracket v ^ ℓ
      ‖R w y * Δ‖ₑ ≤ D * ‖w - v‖ₑ ∧
      ‖(R w y - R w u) * Δ‖ₑ ≤
        D * ‖w - v‖ₑ ^ 2 := by
  obtain ⟨A, hA, hAbs⟩ := exists_enorm_bracket_increment_local ℓ hℓ
  refine ⟨A * ENNReal.ofReal B, by finiteness, ?_⟩
  intro v u σ hlocal w y Δ
  have hσ := norm_eq_of_mem_sphere σ
  have hwu : ‖w - u‖ ≤ 1 :=
    (norm_sub_le_of_mem_segment_postVel hσ.le (right_mem_segment ℝ v w)).trans hlocal
  have hwy : ‖w - y‖ ≤ 1 := by
    have he : w - y = ‖v - u‖ • (σ : V) := by
      unfold w y postVel postVelStar
      module
    rwa [he, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one]
  have hy : y - u = -(w - v) := by
    unfold w y postVel postVelStar
    module
  have hwv : ‖w - v‖ ≤ 1 := by
    rw [postVel_sub_self_eq_neg, norm_neg]
    exact (norm_postVelStar_zero_le (v - u) hσ).trans hlocal
  have habs : ‖Δ‖ₑ ≤ A * ENNReal.ofReal (bracket w ^ ℓ) * ‖w - v‖ₑ := by
    simpa only [Δ, norm_sub_rev v w, eNorm_sub_rev] using hAbs w v (by rwa [norm_sub_rev])
  have h₁ : ENNReal.ofReal (bracket w ^ ℓ) * ‖R w y‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (hR₁ w y hwy)
  have h₂ : ENNReal.ofReal (bracket w ^ ℓ) *
      ‖R w y - R w u‖ₑ ≤
      ENNReal.ofReal B * ‖w - v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
      ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    simpa only [hy, norm_neg] using hR₂ w y u hwy hwu
  constructor <;> rw [eNorm_mul]
  · refine (mul_le_mul' le_rfl habs).trans ?_
    calc
      _ = A * (ENNReal.ofReal (bracket w ^ ℓ) * ‖R w y‖ₑ) * ‖w - v‖ₑ := by
        ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl h₁) le_rfl
  · refine (mul_le_mul' le_rfl habs).trans ?_
    calc
      _ = A * (ENNReal.ofReal (bracket w ^ ℓ) *
          ‖R w y - R w u‖ₑ) * ‖w - v‖ₑ := by ac_rfl
      _ ≤ _ := (mul_le_mul' (mul_le_mul' le_rfl h₂) le_rfl).trans_eq (by rw [pow_two]; ac_rfl)

/-- AMUXY JFA 2012, Corollary 3.15, the two absolute local gain factors.
Freezing the residual Gaussian at the incoming partner retains a second
displacement. The test slot stays at the outgoing velocity. -/
theorem exists_enorm_localCommutator_gain_factors (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (v u : V) (σ : sphere (0 : V) 1), ‖v - u‖ ≤ 1 →
      let w := postVel v u σ
      let y := postVelStar v u σ
      let Δ := bracket w ^ ℓ - bracket v ^ ℓ
      ‖localCommutatorGaussian w y * Δ‖ₑ ≤ D * ‖w - v‖ₑ ∧
      ‖(localCommutatorGaussian w y - localCommutatorGaussian w u) * Δ‖ₑ ≤
        D * ‖w - v‖ₑ ^ 2 := by
  obtain ⟨B, hB, hR₁, hR₂⟩ := exists_localCommutatorGaussian_bounds ℓ
  exact exists_enorm_localCommutator_gain_factors_of_bounds ℓ hℓ _ hB hR₁ hR₂

/-- Freezing the first argument of the residual Gaussian costs one
displacement. This is used in the test-difference decomposition in
AMUXY JFA 2012, Proposition 3.13. -/
theorem exists_localCommutatorGaussian_first_difference_le (ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v u : V, ‖w - u‖ ≤ 1 → ‖v - u‖ ≤ 1 →
      bracket w ^ ℓ * ‖localCommutatorGaussian w u - localCommutatorGaussian v u‖ ≤
        C * ‖w - v‖ := by
  let a : ℝ := 19 / 80
  let b : ℝ := 1 / 20
  obtain ⟨A, hA, hAb⟩ := exists_local_bracket_maxwellian_product_le ℓ a b
    (by norm_num [a, b]) (by norm_num [a])
  obtain ⟨B, hB, hBb⟩ := exists_local_bracket_maxwellian_product_le 0 a b
    (by norm_num [a, b]) (by norm_num [a])
  obtain ⟨L, hL, hLip⟩ := exists_abs_stdMaxwellian_rpow_sub_le_min (d := 3) (a := b)
    (by norm_num [b])
  refine ⟨A * B * L, by positivity, fun w v u hw hv ↦ ?_⟩
  have hM (z : V) (p : ℝ) := Real.rpow_pos_of_pos (stdMaxwellian_pos z) p
  have he : localCommutatorGaussian w u - localCommutatorGaussian v u =
      (M w ^ (-b) * M u ^ a) * (M v ^ (-b) * M u ^ a) * (M v ^ b - M w ^ b) := by
    unfold localCommutatorGaussian
    change M w ^ (-b) * M u ^ (19 / 40 : ℝ) - M v ^ (-b) * M u ^ (19 / 40 : ℝ) = _
    rw [show (19 / 40 : ℝ) = a + a by norm_num [a], Real.rpow_add (stdMaxwellian_pos u),
      Real.rpow_neg (stdMaxwellian_pos w).le, Real.rpow_neg (stdMaxwellian_pos v).le]
    field_simp [(hM w b).ne', (hM v b).ne']
  rw [he, norm_mul, norm_mul,
    Real.norm_of_nonneg (mul_nonneg (hM w _).le (hM u _).le),
    Real.norm_of_nonneg (mul_nonneg (hM v _).le (hM u _).le)]
  have hLip' : ‖M v ^ b - M w ^ b‖ ≤ L * ‖w - v‖ := by
    rw [Real.norm_eq_abs, norm_sub_rev w v]
    exact (hLip w v).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hL)
  have h₂ : M v ^ (-b) * M u ^ a ≤ B := by simpa using hBb v u hv
  calc
    _ = (bracket w ^ ℓ * (M w ^ (-b) * M u ^ a)) *
        (M v ^ (-b) * M u ^ a) * ‖M v ^ b - M w ^ b‖ := by ring
    _ ≤ _ := by
      rw [mul_assoc (A * B)]
      exact mul_le_mul (mul_le_mul (by simpa only [mul_assoc] using hAb w u hw) h₂
        (mul_nonneg (hM v _).le (hM u _).le) hA) hLip' (norm_nonneg _) (mul_nonneg hA hB)

end KineticTheory.Boltzmann.AMUXY.JFA
