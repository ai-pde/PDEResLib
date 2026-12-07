import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Pointwise weight estimates in the proof of AMSY Proposition 4.7

AMSY Proposition 4.7 (pp. 28–30) uses three pointwise facts about the post-collisional weight
`⟨v′⟩^k` and the tail kinetic factor `Φ₂ = Φ (1 - χ)`:

* (4.29) `(1 + X)^m ≤ (1 + ν) X^m + C_{m,ν}` and its difference form
  `(m + X)^k - m^k ≤ (1 + ν) X^k + C m^{k-1} X` (`add_rpow_le_mul_rpow_add`,
  `add_rpow_sub_rpow_le`);
* (4.28) `|⟨v′⟩^k - ⟨v⟩^k| ≤ (1 + ν) sin^k(θ/2) ⟨v⋆⟩^k + C_{k,ν} sin(θ/2) ⟨v⟩^k ⟨v⋆⟩`
  (`abs_bracket_postVel_rpow_sub_le`);
* the one-sided weight expansion behind (4.33),
  `⟨v′⟩^{2k} ≤ cos^{2k}(θ/2) ⟨v⟩^{2k} + C_k ⟨v⟩^{2k-1} ⟨v⋆⟩^{2k}`
  (`bracket_postVel_rpow_le`); the paper's second-order expansion with the average over the
  azimuth is not needed, since every term it controls carries the small factor `δ^γ` and the
  constants may depend on `ε` (see `TailWeighted`);
* `Φ₂ ≤ 4 δ^γ ⟨v⟩^{2γ} ⟨v⋆⟩^{2γ}` when `χ = 1` on `[δ, δ⁻¹]` is `tail_kin_le`
  (`GaussianSpectrum/CutoffDissipation`).

In (4.28) the paper's first line has `(1 + ν) |u|^k` where `(1 + ν) |v - v′|^k` is meant; the
proof gives `(1 + ν)²`, so the statement is proved with `ν/3` in place of `ν` (any `ν ≤ 1`).
-/

open Set PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Scalar inequalities -/

/-- Bernoulli's inequality in difference form: `(x + y)^k - x^k ≤ k (x + y)^{k-1} y`. -/
theorem add_rpow_sub_rpow_le_mul {k x y : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ k - x ^ k ≤ k * (x + y) ^ (k - 1) * y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow (by linarith : k ≠ 0)]
  have hs : -1 ≤ -y / (x + y) := by
    rw [le_div_iff₀ hpos]; linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hk
  have h1 : 1 + -y / (x + y) = x / (x + y) := by field_simp; ring
  rw [h1, Real.div_rpow hx hpos.le, le_div_iff₀ (Real.rpow_pos_of_pos hpos k)] at hb
  have h2 : (x + y) ^ k = (x + y) ^ (k - 1) * (x + y) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have h3 : (1 + k * (-y / (x + y))) * (x + y) ^ k = (x + y) ^ k - k * (x + y) ^ (k - 1) * y := by
    rw [h2]; field_simp; ring
  linarith

/-- AMSY (4.29): `(A + B)^k ≤ (1 + ν) A^k + C B^k` for `A, B ≥ 0`. -/
theorem add_rpow_le_mul_rpow_add {k ν : ℝ} (hk : 1 ≤ k) (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (A + B) ^ k ≤ (1 + ν) * A ^ k + C * B ^ k := by
  have hk0 : 0 < k := by linarith
  set t₀ := (1 + ν) ^ (1 / k) - 1
  have ht₀ : 0 < t₀ := by
    have : 1 < (1 + ν) ^ (1 / k) := Real.one_lt_rpow (by linarith) (by positivity)
    linarith
  have ht₁ : (1 + t₀) ^ k = 1 + ν := by
    simp only [t₀, add_sub_cancel]
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hk0.ne', Real.rpow_one]
  refine ⟨(1 + 1 / t₀) ^ k, by positivity, fun A B hA hB => ?_⟩
  rcases le_or_gt B (t₀ * A) with hBA | hBA
  · calc (A + B) ^ k ≤ ((1 + t₀) * A) ^ k :=
          Real.rpow_le_rpow (by positivity) (by linarith) hk0.le
      _ = (1 + ν) * A ^ k := by rw [Real.mul_rpow (by positivity) hA, ht₁]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hA' : A ≤ B / t₀ := by rw [le_div_iff₀ ht₀]; linarith
    calc (A + B) ^ k ≤ ((1 + 1 / t₀) * B) ^ k := by
          refine Real.rpow_le_rpow (by positivity) ?_ hk0.le
          have : B / t₀ = 1 / t₀ * B := by ring
          linarith
      _ = (1 + 1 / t₀) ^ k * B ^ k := Real.mul_rpow (by positivity) hB
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The difference form of (4.29): `(m + X)^k - m^k ≤ (1 + ν) X^k + C m^{k-1} X`. -/
theorem add_rpow_sub_rpow_le {k ν : ℝ} (hk : 1 ≤ k) (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m X : ℝ, 0 ≤ m → 0 ≤ X →
      (m + X) ^ k - m ^ k ≤ (1 + ν) * X ^ k + C * m ^ (k - 1) * X := by
  have hk0 : 0 < k := by linarith
  set t₀ := (1 + ν) ^ (1 / k) - 1
  have ht₀ : 0 < t₀ := by
    have : 1 < (1 + ν) ^ (1 / k) := Real.one_lt_rpow (by linarith) (by positivity)
    linarith
  have ht₁ : (1 + t₀) ^ k = 1 + ν := by
    simp only [t₀, add_sub_cancel]
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hk0.ne', Real.rpow_one]
  refine ⟨k * (1 + 1 / t₀) ^ (k - 1), by positivity, fun m X hm hX => ?_⟩
  rcases le_or_gt m (t₀ * X) with hmX | hmX
  · have h1 : (m + X) ^ k ≤ (1 + ν) * X ^ k :=
      calc (m + X) ^ k ≤ ((1 + t₀) * X) ^ k :=
            Real.rpow_le_rpow (by positivity) (by linarith) hk0.le
        _ = (1 + ν) * X ^ k := by rw [Real.mul_rpow (by positivity) hX, ht₁]
    have h2 : 0 ≤ m ^ k := Real.rpow_nonneg hm _
    have h3 : 0 ≤ k * (1 + 1 / t₀) ^ (k - 1) * m ^ (k - 1) * X := by positivity
    linarith
  · have hB := add_rpow_sub_rpow_le_mul hk hm hX
    have hX' : X ≤ m / t₀ := by rw [le_div_iff₀ ht₀]; linarith
    have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hmX
    have h1 : (m + X) ^ (k - 1) ≤ ((1 + 1 / t₀) * m) ^ (k - 1) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have : m / t₀ = 1 / t₀ * m := by ring
      nlinarith
    rw [Real.mul_rpow (by positivity) hm0.le] at h1
    have h2 : k * (m + X) ^ (k - 1) * X ≤ k * ((1 + 1 / t₀) ^ (k - 1) * m ^ (k - 1)) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk0.le) hX
    have h3 : 0 ≤ (1 + ν) * X ^ k := by positivity
    nlinarith

/-! ### The weight difference (4.28) -/

variable {d : ℕ}

/-- The half-angle sine `sin(θ/2)` lies in `[0, 1]`. -/
theorem sin_half_deviationAngle_mem (z σ : Vel d) :
    0 ≤ Real.sin (deviationAngle z σ / 2) ∧ Real.sin (deviationAngle z σ / 2) ≤ 1 := by
  have h0 : 0 ≤ deviationAngle z σ := Real.arccos_nonneg _
  have hπ : deviationAngle z σ ≤ Real.pi := Real.arccos_le_pi _
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), Real.sin_le_one _⟩

/-- **AMSY (4.28)**: `|⟨v′⟩^k - ⟨v⟩^k| ≤ (1 + ν) sin^k(θ/2) ⟨v⋆⟩^k + C sin(θ/2) ⟨v⟩^k ⟨v⋆⟩`
for `k ≥ 1`, `0 < ν ≤ 1`. -/
theorem abs_bracket_postVel_rpow_sub_le {k ν : ℝ} (hk : 1 ≤ k) (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v w σ : Vel d), ‖σ‖ = 1 →
      let s := Real.sin (deviationAngle (v - w) σ / 2)
      |bracket (postVel v w σ) ^ k - bracket v ^ k| ≤
        (1 + ν) * s ^ k * bracket w ^ k + C * s * bracket v ^ k * bracket w := by
  have hk0 : 0 < k := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := add_rpow_sub_rpow_le hk (by positivity : 0 < ν / 3)
  obtain ⟨C₂, hC₂, h₂⟩ := add_rpow_le_mul_rpow_add hk (by positivity : 0 < ν / 3)
  refine ⟨(1 + ν / 3) * C₂ + C₁, by positivity, fun v w σ hσ => ?_⟩
  intro s
  obtain ⟨hs0, hs1⟩ := sin_half_deviationAngle_mem (v - w) σ
  set p := postVel v w σ
  set X := ‖p - v‖
  have hX : X = ‖v - w‖ * s := norm_postVel_sub_eq_mul_sin_half v w σ hσ
  have hbv := bracket_pos v
  have hbp := bracket_pos p
  have hbw := one_le_bracket w
  -- the difference of the two brackets is at most `X`
  have hlip1 : bracket p ≤ bracket v + X := bracket_le_add_norm_sub p v
  have hlip2 : bracket v ≤ bracket p + X := by
    have := bracket_le_add_norm_sub v p
    rwa [norm_sub_rev] at this
  set m := min (bracket p) (bracket v)
  have hm0 : 0 < m := lt_min hbp hbv
  have hmv : m ≤ bracket v := min_le_right _ _
  have hX0 : 0 ≤ X := norm_nonneg _
  have hdiff : |bracket p ^ k - bracket v ^ k| ≤ (m + X) ^ k - m ^ k := by
    rcases le_total (bracket p) (bracket v) with hpv | hvp
    · have hm : m = bracket p := min_eq_left hpv
      rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow hbp.le hpv hk0.le)), neg_sub, hm]
      linarith [Real.rpow_le_rpow hbv.le hlip2 hk0.le]
    · have hm : m = bracket v := min_eq_right hvp
      rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hbv.le hvp hk0.le)), hm]
      linarith [Real.rpow_le_rpow hbp.le hlip1 hk0.le]
  have hstep := h₁ m X hm0.le hX0
  -- `X^k ≤ ((1 + ν/3) ⟨w⟩^k + C₂ ⟨v⟩^k) s^k`
  have hu : ‖v - w‖ ≤ bracket w + bracket v := by
    linarith [norm_sub_le v w, norm_le_bracket v, norm_le_bracket w]
  have hXk : X ^ k ≤ ((1 + ν / 3) * bracket w ^ k + C₂ * bracket v ^ k) * s ^ k := by
    rw [hX, Real.mul_rpow (norm_nonneg _) hs0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0 _)
    exact (Real.rpow_le_rpow (norm_nonneg _) hu hk0.le).trans
      (h₂ _ _ (bracket_pos w).le hbv.le)
  -- `m^{k-1} X ≤ ⟨v⟩^k ⟨w⟩ s`
  have hmX : m ^ (k - 1) * X ≤ bracket v ^ k * bracket w * s := by
    have h1 : m ^ (k - 1) ≤ bracket v ^ (k - 1) := Real.rpow_le_rpow hm0.le hmv (by linarith)
    have h2 : X ≤ bracket v * bracket w * s := by
      rw [hX]; exact mul_le_mul_of_nonneg_right (norm_sub_le_bracket_mul v w) hs0
    have h3 : bracket v ^ (k - 1) * bracket v = bracket v ^ k := by
      rw [← Real.rpow_add_one hbv.ne']; ring_nf
    calc m ^ (k - 1) * X ≤ bracket v ^ (k - 1) * (bracket v * bracket w * s) :=
          mul_le_mul h1 h2 hX0 (Real.rpow_nonneg hbv.le _)
      _ = bracket v ^ k * bracket w * s := by rw [← h3]; ring
  have hsk : s ^ k ≤ s := by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · have hs : s = 0 := h0.symm
      rw [hs, Real.zero_rpow hk0.ne']
    · have := Real.rpow_le_rpow_of_exponent_ge hpos hs1 hk
      rwa [Real.rpow_one] at this
  have hνs : (1 + ν / 3) * (1 + ν / 3) ≤ 1 + ν := by nlinarith
  have hvk : 0 ≤ bracket v ^ k := Real.rpow_nonneg hbv.le _
  have hwk : 0 ≤ bracket w ^ k := Real.rpow_nonneg (bracket_pos w).le _
  have hsk0 : 0 ≤ s ^ k := Real.rpow_nonneg hs0 _
  have hvs : bracket v ^ k * s ^ k ≤ bracket v ^ k * bracket w * s := by
    calc bracket v ^ k * s ^ k ≤ bracket v ^ k * s := mul_le_mul_of_nonneg_left hsk hvk
      _ ≤ bracket v ^ k * s * bracket w := le_mul_of_one_le_right (by positivity) hbw
      _ = bracket v ^ k * bracket w * s := by ring
  calc |bracket p ^ k - bracket v ^ k| ≤ (1 + ν / 3) * X ^ k + C₁ * m ^ (k - 1) * X :=
        hdiff.trans hstep
    _ ≤ (1 + ν / 3) * (((1 + ν / 3) * bracket w ^ k + C₂ * bracket v ^ k) * s ^ k) +
        C₁ * (bracket v ^ k * bracket w * s) := by
        rw [mul_assoc C₁]
        exact add_le_add (mul_le_mul_of_nonneg_left hXk (by positivity))
          (mul_le_mul_of_nonneg_left hmX hC₁)
    _ = (1 + ν / 3) * (1 + ν / 3) * s ^ k * bracket w ^ k +
        (1 + ν / 3) * C₂ * (bracket v ^ k * s ^ k) + C₁ * (bracket v ^ k * bracket w * s) := by
        ring
    _ ≤ (1 + ν) * s ^ k * bracket w ^ k + (1 + ν / 3) * C₂ * (bracket v ^ k * bracket w * s) +
        C₁ * (bracket v ^ k * bracket w * s) := by
        gcongr
    _ = _ := by ring

/-! ### The one-sided expansion of `⟨v′⟩^{2k}` -/

/-- If `0 ≤ x`, then `(x ^ 2) ^ k` equals `x ^ (2 * k)`. -/
theorem sq_rpow_eq {x k : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ k = x ^ (2 * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `⟨v′⟩^{2k} ≤ cos^{2k}(θ/2) ⟨v⟩^{2k} + 5k 6^{k-1} ⟨v⟩^{2k-1} ⟨v⋆⟩^{2k}` for `k ≥ 1`. -/
theorem bracket_postVel_rpow_le {k : ℝ} (hk : 1 ≤ k) (v w σ : Vel d) (hσ : ‖σ‖ = 1) :
    bracket (postVel v w σ) ^ (2 * k) ≤
      Real.cos (deviationAngle (v - w) σ / 2) ^ (2 * k) * bracket v ^ (2 * k) +
        5 * k * 6 ^ (k - 1) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)) := by
  set θ := deviationAngle (v - w) σ
  set c := Real.cos (θ / 2)
  set sn := Real.sin (θ / 2)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc1 : c ≤ 1 := Real.cos_le_one _
  obtain ⟨hs0, hs1⟩ := sin_half_deviationAngle_mem (v - w) σ
  have hk0 : 0 ≤ k := by linarith
  have hbv := one_le_bracket v
  have hbw := one_le_bracket w
  set A := bracket v ^ 2 * c ^ 2
  set D := bracket w ^ 2 * sn ^ 2 + 2 * ⟪v, tangentialDisplacement v w σ⟫
  have hsq := bracket_sq_postVel v w σ hσ
  have he := abs_twice_inner_tangentialDisplacement_le v w σ hσ
  have hA0 : 0 ≤ A := by positivity
  have hD : |D| ≤ 5 * bracket v * bracket w ^ 2 := by
    have hcs : c * sn ≤ 1 := by
      have := mul_le_mul hc1 hs1 hs0 zero_le_one
      linarith
    have hvw : 0 ≤ bracket v * bracket w := by positivity
    have h1 : |2 * ⟪v, tangentialDisplacement v w σ⟫| ≤ 4 * bracket v * bracket w := by
      refine he.trans ?_
      have : bracket v * c * (bracket w * sn) ≤ bracket v * bracket w := by
        calc bracket v * c * (bracket w * sn) = (bracket v * bracket w) * (c * sn) := by ring
          _ ≤ (bracket v * bracket w) * 1 := mul_le_mul_of_nonneg_left hcs hvw
          _ = _ := mul_one _
      linarith
    have h2 : |bracket w ^ 2 * sn ^ 2| ≤ bracket v * bracket w ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hs2 : sn ^ 2 ≤ 1 := by nlinarith
      calc bracket w ^ 2 * sn ^ 2 ≤ bracket w ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ ≤ bracket v * bracket w ^ 2 := by
            rw [mul_one]; exact le_mul_of_one_le_left (by positivity) hbv
    calc |D| ≤ |bracket w ^ 2 * sn ^ 2| + |2 * ⟪v, tangentialDisplacement v w σ⟫| :=
          abs_add_le _ _
      _ ≤ bracket v * bracket w ^ 2 + 4 * bracket v * bracket w := add_le_add h2 h1
      _ ≤ 5 * bracket v * bracket w ^ 2 := by
          have : bracket w ≤ bracket w ^ 2 := by nlinarith
          have : bracket v * bracket w ≤ bracket v * bracket w ^ 2 :=
            mul_le_mul_of_nonneg_left this (by positivity)
          nlinarith
  have hD0 : 0 ≤ |D| := abs_nonneg _
  have hle : bracket (postVel v w σ) ^ 2 ≤ A + |D| := by rw [hsq]; linarith [le_abs_self D]
  have hAD : A + |D| ≤ 6 * bracket v ^ 2 * bracket w ^ 2 := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hw2 : 1 ≤ bracket w ^ 2 := by nlinarith
    have hA : A ≤ bracket v ^ 2 * bracket w ^ 2 := by
      calc A ≤ bracket v ^ 2 * 1 := mul_le_mul_of_nonneg_left hc2 (by positivity)
        _ ≤ _ := by rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hw2
    have hv2 : bracket v ≤ bracket v ^ 2 := by nlinarith
    have : 5 * bracket v * bracket w ^ 2 ≤ 5 * bracket v ^ 2 * bracket w ^ 2 := by
      have := mul_le_mul_of_nonneg_right hv2 (by positivity : (0 : ℝ) ≤ bracket w ^ 2)
      linarith
    linarith
  have hB := add_rpow_sub_rpow_le_mul hk hA0 hD0
  have hpow : bracket (postVel v w σ) ^ (2 * k) ≤ (A + |D|) ^ k := by
    rw [← sq_rpow_eq (bracket_pos _).le]
    exact Real.rpow_le_rpow (by positivity) hle hk0
  have hAk : A ^ k = c ^ (2 * k) * bracket v ^ (2 * k) := by
    rw [show A = (c * bracket v) ^ 2 by ring, sq_rpow_eq (by positivity),
      Real.mul_rpow hc0 (bracket_pos v).le]
  have hpow2 : (A + |D|) ^ (k - 1) ≤ 6 ^ (k - 1) * (bracket v ^ (2 * k - 2) *
      bracket w ^ (2 * k - 2)) := by
    refine (Real.rpow_le_rpow (by positivity) hAD (by linarith)).trans_eq ?_
    rw [show 6 * bracket v ^ 2 * bracket w ^ 2 = 6 * (bracket v * bracket w) ^ 2 by ring,
      Real.mul_rpow (by norm_num) (by positivity), sq_rpow_eq (by positivity),
      Real.mul_rpow (bracket_pos v).le (bracket_pos w).le]
    ring_nf
  have hfin : k * (A + |D|) ^ (k - 1) * |D| ≤
      5 * k * 6 ^ (k - 1) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)) := by
    have hv : bracket v ^ (2 * k - 2) * bracket v = bracket v ^ (2 * k - 1) := by
      rw [← Real.rpow_add_one (bracket_pos v).ne']; ring_nf
    have hw : bracket w ^ (2 * k - 2) * bracket w ^ 2 = bracket w ^ (2 * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (bracket_pos w)]; ring_nf
    calc k * (A + |D|) ^ (k - 1) * |D| ≤
          k * (6 ^ (k - 1) * (bracket v ^ (2 * k - 2) * bracket w ^ (2 * k - 2))) *
            (5 * bracket v * bracket w ^ 2) := by
          gcongr
      _ = 5 * k * 6 ^ (k - 1) * ((bracket v ^ (2 * k - 2) * bracket v) *
            (bracket w ^ (2 * k - 2) * bracket w ^ 2)) := by ring
      _ = _ := by rw [hv, hw]
  linarith

end KineticTheory.Boltzmann.AMSY
