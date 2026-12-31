import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Criteria

/-!
# Expansion of positivity for parabolic equations

If a nonnegative weak solution of `∂ₜu − ∇·(A ∇u) + b·∇u = 0` is at least `m` on a small cylinder
`Q_ρ(s, x)`, then it is at least `2^{−βn} m` on the larger cylinder `Q_{2ⁿρ}(t, x)` at the later
times `t − s ≈ (2ⁿρ)²`.

## Main results

* `SolutionsBoundedBelow.expansion_step`: one step, from the radius `ρ` to the radius `2ρ`.
* `SolutionsBoundedBelow.exists_expansion_of_positivity`: the iteration of the step.

## Implementation notes

One step is the lower bound from the past for the function `u/m`: the cylinder `Q_ρ(s, x)` is a
fixed fraction of the past region of `Q_{8ρ}(t, x)`. The times reached after `n` steps are
`t = s + c (4ⁿ − 1) ρ²` with a free parameter `c ∈ [32/3, 21]`.

## References

* E. DiBenedetto, U. Gianazza, V. Vespri, *Harnack's Inequality for Degenerate and Singular
  Parabolic Equations*, Springer, 2012.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- The cylinder `Q_ρ(s, x)` is a fixed fraction of the past region of `Q_{8ρ}(t, x)`, if
`32 ρ² ≤ t − s ≤ 63 ρ²`. -/
private theorem past_density {x : EuclideanSpace ℝ (Fin d)} {s t ρ : ℝ} (hρ : 0 < ρ)
    (h1 : 32 * ρ ^ 2 ≤ t - s) (h2 : t - s ≤ 63 * ρ ^ 2) {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ᵐ y ∂volume.restrict (cylinder (s, x) ρ), 1 ≤ v y) :
    ENNReal.ofReal ((32 * 4 ^ (d : ℕ))⁻¹) *
        volume (Ioc (t - (8 * ρ) ^ 2) (t - (8 * ρ) ^ 2 / 2) ×ˢ ball x (8 * ρ / 2)) ≤
      volume (Ioc (t - (8 * ρ) ^ 2) (t - (8 * ρ) ^ 2 / 2) ×ˢ ball x (8 * ρ / 2) ∩
        {y | 1 ≤ v y}) := by
  have hsub : cylinder (s, x) ρ ⊆
      Ioc (t - (8 * ρ) ^ 2) (t - (8 * ρ) ^ 2 / 2) ×ˢ ball x (8 * ρ / 2) := by
    refine prod_mono (Ioc_subset_Ioc ?_ ?_) (ball_subset_ball ?_)
    · dsimp only
      nlinarith
    · dsimp only
      nlinarith
    · linarith
  have hle : volume (cylinder (s, x) ρ) ≤ volume
      (Ioc (t - (8 * ρ) ^ 2) (t - (8 * ρ) ^ 2 / 2) ×ˢ ball x (8 * ρ / 2) ∩ {y | 1 ≤ v y}) := by
    refine measure_mono_ae ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_cylinder _ _)).1 hv] with y hy hyc
    exact ⟨hsub hyc, hy hyc⟩
  refine le_trans (le_of_eq ?_) hle
  change _ * (volume.prod volume) _ = (volume.prod volume) _
  rw [cylinder, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioc, show 8 * ρ / 2 = 4 * ρ by ring,
    show t - (8 * ρ) ^ 2 / 2 - (t - (8 * ρ) ^ 2) = 32 * ρ ^ 2 by ring, sub_sub_cancel,
    Measure.addHaar_ball_mul volume x zero_le_four ρ, finrank_euclideanSpace, Fintype.card_fin,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [← Measure.addHaar_ball_center volume x ρ]
  congr 2
  field_simp

/-- **One step of the expansion of positivity**: if a weak solution is nonnegative on
`(T₀, T₁) × Ω` and at least `m > 0` on `Q_ρ(s, x)`, then it is at least `θ m` on `Q_{2ρ}(t, x)` if
`32 ρ² ≤ t − s ≤ 63 ρ²` and `Q_{8ρ}(t, x)` lies in the domain. -/
theorem SolutionsBoundedBelow.expansion_step {lam Lam κ θ : ℝ}
    (h : SolutionsBoundedBelow d lam Lam κ (32 * 4 ^ (d : ℕ))⁻¹ θ) {T₀ T₁ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {B : ℝ}
    (hu : IsWeakSolution T₀ T₁ Ω A b 0 0 u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b)
    (hu0 : ∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y)
    {x : EuclideanSpace ℝ (Fin d)} {s t ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (h0 : T₀ ≤ t - (8 * ρ) ^ 2) (h1 : t ≤ T₁) (hΩ : ball x (8 * ρ) ⊆ Ω) (hκ : B * (8 * ρ) ≤ κ)
    (ht1 : 32 * ρ ^ 2 ≤ t - s) (ht2 : t - s ≤ 63 * ρ ^ 2)
    (hum : ∀ᵐ y ∂volume.restrict (cylinder (s, x) ρ), m ≤ u y) :
    ∀ᵐ y ∂volume.restrict (cylinder (t, x) (2 * ρ)), θ * m ≤ u y := by
  have h2 := h (t, x) (8 * ρ) A b _ _ B (by positivity)
    ((hu.mono (Ω' := openBall x (8 * ρ)) h0 h1 hΩ).const_mul_add (volume_cylinder_ne_top _ _ _ _)
      m⁻¹ 0) (hA.mono (timeCylinder_mono h0 h1 hΩ)) hκ ?_ (past_density hρ ht1 ht2 ?_)
  · rw [show 8 * ρ / 4 = 2 * ρ by ring] at h2
    filter_upwards [h2] with y hy
    rwa [add_zero, ← div_eq_inv_mul, le_div_iff₀ hm] at hy
  · filter_upwards [ae_mono (restrict_cylinder_le (z := (t, x)) h0 h1 hΩ) hu0] with y hy
    positivity
  · filter_upwards [hum] with y hy
    rwa [add_zero, ← div_eq_inv_mul, le_div_iff₀ hm, one_mul]

/-- **Expansion of positivity**: if a weak solution is nonnegative on `(T₀, T₁) × Ω` and at least
`m > 0` on `Q_ρ(s, x)`, then it is at least `2^{−βn} m` on `Q_{2ⁿρ}(t, x)`, where
`t = s + c (4ⁿ − 1) ρ²`, for every `c ∈ [32/3, 21]`. -/
theorem SolutionsBoundedBelow.exists_expansion_of_positivity {lam Lam κ θ : ℝ} (hθ : 0 < θ)
    (h : SolutionsBoundedBelow d lam Lam κ (32 * 4 ^ (d : ℕ))⁻¹ θ) :
    ∃ β : ℕ, 0 < β ∧ ∀ (T₀ T₁ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (B : ℝ),
      IsWeakSolution T₀ T₁ Ω A b 0 0 u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ Ω) lam Lam B A b →
      (∀ᵐ y ∂volume.restrict (timeCylinder T₀ T₁ Ω), 0 ≤ u y) →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (s ρ m c : ℝ), 0 < ρ → 0 < m → 32 / 3 ≤ c → c ≤ 21 →
      ∀ n : ℕ, T₀ ≤ s - 8 * (2 ^ n * ρ) ^ 2 → s + c * (4 ^ n - 1) * ρ ^ 2 ≤ T₁ →
      ball x (4 * (2 ^ n * ρ)) ⊆ Ω → B * (4 * (2 ^ n * ρ)) ≤ κ →
      (∀ᵐ y ∂volume.restrict (cylinder (s, x) ρ), m ≤ u y) →
        ∀ᵐ y ∂volume.restrict (cylinder (s + c * (4 ^ n - 1) * ρ ^ 2, x) (2 ^ n * ρ)),
          ((1 / 2) ^ β) ^ n * m ≤ u y := by
  obtain ⟨β, hβ⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨β + 1, β.succ_pos,
    fun T₀ T₁ Ω A b u Du B hu hA hu0 x s ρ m c hρ hm hc1 hc2 n ↦ ?_⟩
  have hβ' : (1 / 2 : ℝ) ^ (β + 1) ≤ θ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) β.le_succ).trans hβ.le
  induction n with
  | zero =>
    intro _ _ _ _ hum
    simpa using hum
  | succ n ih =>
    intro h0 h1 hΩ hκ hum
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    have h41 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hsq : (2 ^ n * ρ) ^ 2 = 4 ^ n * ρ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have h2n : (2 : ℝ) ^ (n + 1) * ρ = 2 * (2 ^ n * ρ) := by ring
    have h2p : 0 < 2 ^ n * ρ := by positivity
    have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
    have hX : 0 < 4 ^ n * ρ ^ 2 := by positivity
    rw [h2n] at h0 hΩ hκ ⊢
    have hB := hA.bound_nonneg
    have e : c * (4 ^ (n + 1) - 1) * ρ ^ 2 = c * (4 ^ n - 1) * ρ ^ 2 + 3 * c * (4 ^ n * ρ ^ 2) := by
      ring
    rw [e] at h1 ⊢
    have h5 : 32 * (4 ^ n * ρ ^ 2) ≤ 3 * c * (4 ^ n * ρ ^ 2) := by gcongr; linarith
    have h6 : 3 * c * (4 ^ n * ρ ^ 2) ≤ 63 * (4 ^ n * ρ ^ 2) := by gcongr; linarith
    have h7 : 32 / 3 * (4 ^ n * ρ ^ 2) - 32 / 3 * ρ ^ 2 ≤ c * (4 ^ n - 1) * ρ ^ 2 := by
      calc 32 / 3 * (4 ^ n * ρ ^ 2) - 32 / 3 * ρ ^ 2 = 32 / 3 * (4 ^ n - 1) * ρ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h8 : ρ ^ 2 ≤ 4 ^ n * ρ ^ 2 := le_mul_of_one_le_left hρ2.le h41
    have hprev := ih (h0.trans (by nlinarith)) (by linarith)
      ((ball_subset_ball (by linarith)).trans hΩ)
      ((mul_le_mul_of_nonneg_left (by linarith) hB).trans hκ) hum
    have hnext := h.expansion_step hu hA hu0
      (t := s + (c * (4 ^ n - 1) * ρ ^ 2 + 3 * c * (4 ^ n * ρ ^ 2)))
      (m := ((1 / 2) ^ (β + 1)) ^ n * m) h2p (by positivity) (h0.trans (by nlinarith)) h1
      ((ball_subset_ball (by linarith)).trans hΩ)
      ((mul_le_mul_of_nonneg_left (by linarith) hB).trans hκ)
      (by rw [hsq]; linarith) (by rw [hsq]; linarith) hprev
    refine hnext.mono fun y hy ↦ le_trans ?_ hy
    rw [pow_succ, mul_comm (((1 / 2 : ℝ) ^ (β + 1)) ^ n), mul_assoc]
    gcongr

end EllipticRegularity.Parabolic
