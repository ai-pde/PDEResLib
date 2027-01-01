import PDEResLib.EllipticRegularity.Nonlocal.Schauder.Linear

/-!
# Interpolation of the size of the second differences
 The quantity `(2 − σ) ∫ |δ(u, x, y)| |y|^{−d−σ} dy` is bounded by a small multiple of a bound for
the third differences by `‖h‖^{σ+α}` and a large multiple of `sup |u|`, uniformly for `σ ∈ [σ₀, 2)`.
This also shows that the integrals of nonlocal operators of order `σ` converge absolutely for such
functions.

## Main results

* `exists_abs_secondDiff_le_rpow`: pointwise bounds of the second differences.
* `exists_secondDiffSize_le`: the interpolation inequality.
* `secondDiffSize_comp_affine`: scaling.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ α : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The second differences at the steps `y` and `2 y` differ by third differences. -/
theorem secondDiff_two_smul_sub (u : E → ℝ) (x y : E) :
    secondDiff u x ((2 : ℝ) • y) - 4 * secondDiff u x y =
      Δ_[y]^[3] u (x - y) - Δ_[y]^[3] u (x - (2 : ℝ) • y) := by
  have e1 : x + y + y = x + (2 : ℝ) • y := by module
  have e2 : x - (2 : ℝ) • y + y = x - y := by module
  simp only [secondDiff, Function.iterate_succ_apply, Function.iterate_zero_apply, fwdDiff, e1, e2,
    sub_add_cancel]
  ring

/-- Bounds of third differences bound the comparison of the second differences at the steps `y` and
`2 y`. -/
theorem abs_secondDiff_two_smul_sub_le {x : E} {N ρ γ : ℝ}
    (h : ∀ y : E, ‖y‖ < ρ → ∀ z ∈ ball x (2 * ρ), |Δ_[y]^[3] u z| ≤ N * ‖y‖ ^ γ) {y : E}
    (hy : ‖y‖ < ρ / 2) :
    |secondDiff u x ((2 : ℝ) • y) - 4 * secondDiff u x y| ≤ 2 * N * ‖y‖ ^ γ := by
  have hy0 := norm_nonneg y
  rw [secondDiff_two_smul_sub]
  have h3 := h y (by linarith) (x - y) (by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]; linarith)
  have h4 := h y (by linarith) (x - (2 : ℝ) • y) (by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_ofNat]
    linarith)
  linarith [abs_sub (Δ_[y]^[3] u (x - y)) (Δ_[y]^[3] u (x - (2 : ℝ) • y))]

/-- The constants in the bound of the second differences by powers. -/
private theorem interpolation_const_le {γ A N ρ κ g X t : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : γ ≤ 2) (hκ : 2 / g ≤ κ) (ht : 0 ≤ t)
    (hX : X ≤ 2 * N * t / g) :
    4 * A * ((ρ / 2) ^ γ)⁻¹ + X ≤ 16 * A * (ρ ^ 2)⁻¹ + κ * N * t := by
  have h3 : (ρ / 2) ^ (2 : ℝ) ≤ (ρ / 2) ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hγ
  rw [Real.rpow_two] at h3
  refine add_le_add ?_ ?_
  · calc _ ≤ 4 * A * ((ρ / 2) ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp; ring
  · calc _ ≤ 2 / g * N * t := hX.trans_eq (by ring)
      _ ≤ _ := by gcongr

/-- **Pointwise bounds of second differences by third differences**: there is an exponent
`γ ∈ (σ, 2]`, with `(2 − σ)/(γ − σ)` bounded, such that `|δ(u, x, y)|` is bounded by `|y|^γ` near
`0`, with a constant which is small in the bound for the third differences. -/
theorem exists_abs_secondDiff_le_rpow (hα : 0 < α) (hα1 : α < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : ℝ, 0 < σ → σ < 2 → ∃ γ : ℝ, σ < γ ∧ γ ≤ 2 ∧
      (2 - σ) / (γ - σ) ≤ 8 / α ∧ ∀ (u : E → ℝ) (x : E) (A N ρ : ℝ), 0 ≤ A → 0 ≤ N → 0 < ρ →
        ρ ≤ 1 → (∀ y, |u y| ≤ A) → (∀ y : E, ‖y‖ < ρ → ∀ z ∈ ball x (2 * ρ),
          |Δ_[y]^[3] u z| ≤ N * ‖y‖ ^ (σ + α)) →
        ∀ y : E, ‖y‖ < ρ →
          |secondDiff u x y| ≤ (16 * A * (ρ ^ 2)⁻¹ + κ * N * ρ ^ (α / 2)) * ‖y‖ ^ γ := by
  have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  set g₁ : ℝ := 4 - 2 ^ (2 - α / 4) with hg₁
  set g₂ : ℝ := 2 ^ (2 + α / 2) - 4 with hg₂
  have hg₁0 : 0 < g₁ := by
    rw [hg₁, ← h2]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  have hg₂0 : 0 < g₂ := by
    rw [hg₂, ← h2]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  refine ⟨2 / g₁ + 2 / g₂, by positivity, fun σ hσ0 hσ ↦ ?_⟩
  have hzero (u : E → ℝ) (x : E) : secondDiff u x 0 = 0 := by
    simp only [secondDiff, add_zero, sub_zero]
    ring
  rcases le_total σ (2 - α / 2) with hc | hc
  · refine ⟨σ + α / 4, by linarith, by linarith, ?_, fun u x A N ρ hA hN hρ hρ1 huA h y hy ↦ ?_⟩
    · rw [add_sub_cancel_left, div_le_div_iff₀ (by positivity) hα]
      nlinarith
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hzero, abs_zero]; positivity
    have hγ : (2 : ℝ) ^ (σ + α / 4) ≤ 4 - g₁ := by
      rw [hg₁, sub_sub_cancel]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    refine (abs_le_rpow_of_forall_abs_sub_mul_le (γ := σ + α / 4) (q := 4) (by linarith)
      (by linarith) hρ (A := 4 * A) (B := 2 * N * ρ ^ (3 * α / 4)) (by positivity) (by positivity)
      (fun y _ ↦ abs_secondDiff_le_four_mul huA x y) (fun y hy ↦ ?_) hy0 hy).trans
      (mul_le_mul_of_nonneg_right (interpolation_const_le (g := g₁) hA hN hρ hρ1 (by linarith)
        (le_add_of_nonneg_right (by positivity)) (by positivity) ?_) (by positivity))
    · refine (abs_secondDiff_two_smul_sub_le h hy).trans ?_
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero,
          mul_zero]
      rw [show σ + α = 3 * α / 4 + (σ + α / 4) by ring, Real.rpow_add (norm_pos_iff.2 hy0),
        ← mul_assoc]
      gcongr
      linarith
    · have h4 : ρ ^ (3 * α / 4) ≤ ρ ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
      gcongr
      linarith
  · refine ⟨2, hσ, le_rfl, ?_, fun u x A N ρ hA hN hρ hρ1 huA h y hy ↦ ?_⟩
    · rw [div_self (by linarith), le_div_iff₀ hα]
      linarith
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hzero, abs_zero]; positivity
    refine (abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le (p := 2) (γ := σ + α) zero_le_two
      (by linarith) hρ (A := 4 * A) (B := 2 * N) (by positivity) (by positivity)
      (fun y _ ↦ abs_secondDiff_le_four_mul huA x y)
      (fun y hy ↦ by rw [h2]; exact abs_secondDiff_two_smul_sub_le h hy) hy0 hy).trans
      (mul_le_mul_of_nonneg_right (interpolation_const_le (g := g₂) hA hN hρ hρ1 le_rfl
        (le_add_of_nonneg_left (by positivity)) (by positivity) ?_) (by positivity))
    have h4 : ρ ^ (σ + α - 2) ≤ ρ ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    have h5 : g₂ ≤ 2 ^ (σ + α) - 2 ^ (2 : ℝ) := by
      rw [h2, hg₂]
      exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _
    gcongr

/-- **Convergence of the integral of the second differences** which are bounded by `P |y|^γ`,
`γ > σ`, on `B_ρ` and by `Q` outside. -/
theorem integrable_and_integral_abs_secondDiff_le (hd : 0 < d) {γ P Q ρ : ℝ} {x : E} (hσ0 : 0 < σ)
    (hγ : σ < γ) (hρ : 0 < ρ) (hum : AEStronglyMeasurable u volume)
    (hnear : ∀ y : E, ‖y‖ < ρ → |secondDiff u x y| ≤ P * ‖y‖ ^ γ)
    (hfar : ∀ y : E, |secondDiff u x y| ≤ Q) :
    (Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) ∧
      ∫ y, |secondDiff u x y| * nlKernel d σ y ≤
        P * (d * volume.real (ball (0 : E) 1) * ρ ^ (γ - σ) / (γ - σ)) +
          Q * (d * volume.real (ball (0 : E) 1) * ρ ^ (-σ) / σ) := by
  have hγσ : 0 < γ - σ := sub_pos.2 hγ
  have hk := nlKernel_nonneg (d := d) σ
  have hm : AEStronglyMeasurable (fun y ↦ |secondDiff u x y| * nlKernel d σ y) volume :=
    (aestronglyMeasurable_secondDiff hum x).norm.mul (measurable_nlKernel σ).aestronglyMeasurable
  have i1 : IntegrableOn (fun y : E ↦ P * ‖y‖ ^ ((γ - σ) - d)) (ball 0 ρ) :=
    (integrableOn_ball_rpow hd hγσ hρ).const_mul P
  have i2 : IntegrableOn (fun y : E ↦ Q * nlKernel d σ y) (ball 0 ρ)ᶜ :=
    (integrableOn_compl_ball_kernel hd hσ0 hρ).const_mul _
  have h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) ρ), |secondDiff u x y| * nlKernel d σ y ≤
      P * ‖y‖ ^ ((γ - σ) - d) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_ne_zero hd)]
      with y hy hy0
    rw [show γ - σ - d = γ + -(d + σ) by ring, Real.rpow_add (norm_pos_iff.2 hy0), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hnear y (by simpa using hy)) (hk y)
  have h2 (y : E) : |secondDiff u x y| * nlKernel d σ y ≤ Q * nlKernel d σ y :=
    mul_le_mul_of_nonneg_right (hfar y) (hk y)
  have j1 : IntegrableOn (fun y ↦ |secondDiff u x y| * nlKernel d σ y) (ball 0 ρ) :=
    i1.mono' hm.restrict (h1.mono fun y hy ↦ by
      rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hk y))])
  have j2 : IntegrableOn (fun y ↦ |secondDiff u x y| * nlKernel d σ y) (ball 0 ρ)ᶜ :=
    i2.mono' hm.restrict (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hk y))]
      exact h2 y)
  have hint : Integrable fun y ↦ |secondDiff u x y| * nlKernel d σ y := by
    simpa using j1.union j2
  refine ⟨hint.mono' ((aestronglyMeasurable_secondDiff hum x).mul
    (measurable_nlKernel σ).aestronglyMeasurable) (.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hk y)]), ?_⟩
  rw [← integral_add_compl measurableSet_ball hint, ← integral_ball_rpow hd hγσ hρ.le,
    ← integral_compl_ball_kernel hd hσ0 hρ, ← integral_const_mul, ← integral_const_mul]
  exact add_le_add (integral_mono_ae j1 i1 h1) (integral_mono j2 i2 h2)

/-- **Interpolation**: `(2 − σ) ∫ |δ(u, x, y)| |y|^{−d−σ} dy ≤ ε N + C sup |u|` if
`|Δ_y³ u| ≤ N ‖y‖^{σ+α}` near `x` for small `y`. The integral converges. The constant is uniform for
`σ ∈ [σ₀, 2)`. -/
theorem exists_secondDiffSize_le (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hα : 0 < α) (hα1 : α < 1)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (u : E → ℝ) (x : E) (A N : ℝ), 0 ≤ A → 0 ≤ N →
      AEStronglyMeasurable u volume → (∀ y, |u y| ≤ A) →
      (∀ y : E, ‖y‖ < r → ∀ z ∈ ball x r, |Δ_[y]^[3] u z| ≤ N * ‖y‖ ^ (σ + α)) →
      (Integrable fun y ↦ secondDiff u x y * nlKernel d σ y) ∧
        secondDiffSize σ u x ≤ ε * N + C * A := by
  obtain ⟨κ, hκ, key⟩ := exists_abs_secondDiff_le_rpow (d := d) hα hα1
  set c : ℝ := d * volume.real (ball (0 : E) 1)
  have hc0 : 0 ≤ c := by positivity
  -- the choice of the radius
  obtain ⟨ρ, hρε, hρ, hρr⟩ : ∃ ρ : ℝ, 8 / α * c * κ * ρ ^ (α / 2) ≤ ε ∧
      ρ ∈ Ioo 0 (min 1 (r / 2)) := by
    have h1 := ((Real.continuousAt_rpow_const 0 (α / 2) (.inr (by positivity))).tendsto.const_mul
      (8 / α * c * κ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (by positivity), mul_zero] at h1
    exact ((h1.eventually (ge_mem_nhds hε)).and (Ioo_mem_nhdsGT (by positivity))).exists
  obtain ⟨hρ1, hρr⟩ := lt_min_iff.1 hρr
  refine ⟨16 * (ρ ^ 2)⁻¹ * (8 / α * c) + 8 * c * (ρ ^ 2)⁻¹ / σ₀ + 1, by positivity,
    fun σ hσ0 hσ u x A N hA hN hum huA h3 ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have h2σ : 0 < 2 - σ := by linarith
  obtain ⟨γ, hγσ, hγ2, hγ, hpt⟩ := key σ hσ' hσ
  obtain ⟨hint, h4⟩ := integrable_and_integral_abs_secondDiff_le hd hσ' hγσ hρ hum
    (hpt u x A N ρ hA hN hρ hρ1.le huA fun y hy z hz ↦
      h3 y (by linarith) z (ball_subset_ball (by linarith) hz)) (abs_secondDiff_le_four_mul huA x)
  refine ⟨hint, ?_⟩
  set P := 16 * A * (ρ ^ 2)⁻¹ + κ * N * ρ ^ (α / 2) with hP
  have hP0 : 0 ≤ P := by positivity
  have h5 : ρ ^ (γ - σ) ≤ 1 := Real.rpow_le_one hρ.le hρ1.le (by linarith)
  have h6 : ρ ^ (-σ) ≤ (ρ ^ 2)⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith : (-2 : ℝ) ≤ -σ)
    rwa [Real.rpow_neg hρ.le 2, Real.rpow_two] at this
  have h10 := mul_le_mul_of_nonneg_right hρε hN
  calc _ ≤ (2 - σ) * (P * (c * ρ ^ (γ - σ) / (γ - σ)) + 4 * A * (c * ρ ^ (-σ) / σ)) :=
        mul_le_mul_of_nonneg_left h4 h2σ.le
    _ = (2 - σ) / (γ - σ) * c * P * ρ ^ (γ - σ) + (2 - σ) * (4 * A * (c * ρ ^ (-σ) / σ)) := by
        ring
    _ ≤ 8 / α * c * P * 1 + 2 * (4 * A * (c * (ρ ^ 2)⁻¹ / σ₀)) := by gcongr; linarith
    _ = 8 / α * c * κ * ρ ^ (α / 2) * N +
        (16 * (ρ ^ 2)⁻¹ * (8 / α * c) + 8 * c * (ρ ^ 2)⁻¹ / σ₀) * A := by rw [hP]; ring
    _ ≤ _ := by linarith

/-- **Scaling** of the size of the second differences. -/
theorem secondDiffSize_comp_affine (σ : ℝ) (u : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r) (x : E) :
    secondDiffSize σ (fun z ↦ u (a + r • z)) x = r ^ σ * secondDiffSize σ u (a + r • x) := by
  rw [secondDiffSize, integral_secondDiff_comp_affine (fun t ↦ |t|) σ u a hr x, secondDiffSize]
  ring

end EllipticRegularity
