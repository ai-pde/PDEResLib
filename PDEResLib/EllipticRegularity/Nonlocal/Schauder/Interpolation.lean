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
  -- the comparison of the steps `y` and `2 y`
  have hD : ∀ (u : E → ℝ) (x : E) (N ρ : ℝ), 0 ≤ N →
      (∀ y : E, ‖y‖ < ρ → ∀ z ∈ ball x (2 * ρ), |Δ_[y]^[3] u z| ≤ N * ‖y‖ ^ (σ + α)) →
      ∀ y : E, ‖y‖ < ρ / 2 →
        |secondDiff u x ((2 : ℝ) • y) - 4 * secondDiff u x y| ≤ 2 * N * ‖y‖ ^ (σ + α) := by
    intro u x N ρ hN h y hy
    have hy0 := norm_nonneg y
    rw [secondDiff_two_smul_sub]
    have h3 := h y (by linarith) (x - y) (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
    have h4 := h y (by linarith) (x - (2 : ℝ) • y) (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_ofNat]
      linarith)
    linarith [abs_sub (Δ_[y]^[3] u (x - y)) (Δ_[y]^[3] u (x - (2 : ℝ) • y))]
  have hbd : ∀ (u : E → ℝ) (x : E) (A : ℝ), (∀ y, |u y| ≤ A) → ∀ y, |secondDiff u x y| ≤ 4 * A := by
    intro u x A hA y
    have h3 := abs_le.1 (hA (x + y))
    have h4 := abs_le.1 (hA (x - y))
    have h5 := abs_le.1 (hA x)
    rw [secondDiff]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hzero : ∀ (u : E → ℝ) (x : E), secondDiff u x 0 = 0 := fun u x ↦ by
    simp only [secondDiff, add_zero, sub_zero]
    ring
  have hρ2 : ∀ ρ γ : ℝ, 0 < ρ → ρ ≤ 1 → γ ≤ 2 → ((ρ / 2) ^ γ)⁻¹ ≤ 4 * (ρ ^ 2)⁻¹ := by
    intro ρ γ hρ hρ1 hγ
    have h3 : (ρ / 2) ^ (2 : ℝ) ≤ (ρ / 2) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hγ
    rw [Real.rpow_two] at h3
    calc _ ≤ ((ρ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h3
      _ = _ := by field_simp; norm_num
  rcases le_total σ (2 - α / 2) with hc | hc
  · refine ⟨σ + α / 4, by linarith, by linarith, ?_, fun u x A N ρ hA hN hρ hρ1 huA h y hy ↦ ?_⟩
    · rw [add_sub_cancel_left, div_le_div_iff₀ (by positivity) hα]
      nlinarith
    · rcases eq_or_ne y 0 with rfl | hy0
      · rw [hzero, abs_zero]; positivity
      have hγ : (2 : ℝ) ^ (σ + α / 4) ≤ 4 - g₁ := by
        rw [hg₁, sub_sub_cancel]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h3 := abs_le_rpow_of_forall_abs_sub_mul_le (γ := σ + α / 4) (q := 4) (by linarith)
        (by linarith) hρ (A := 4 * A) (B := 2 * N * ρ ^ (3 * α / 4)) (by positivity)
        (by positivity) (fun y _ ↦ hbd u x A huA y) (fun y hy ↦ ?_) hy0 hy
      · refine h3.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity))
        · calc _ ≤ 4 * A * (4 * (ρ ^ 2)⁻¹) := by
                gcongr
                exact hρ2 ρ _ hρ hρ1 (by linarith)
            _ = _ := by ring
        · have h4 : ρ ^ (3 * α / 4) ≤ ρ ^ (α / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
          calc _ ≤ 2 * N * ρ ^ (α / 2) / g₁ := by gcongr; linarith
            _ = 2 / g₁ * N * ρ ^ (α / 2) := by ring
            _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ 2 / g₂)]
      · refine (hD u x N ρ hN h y hy).trans ?_
        rcases eq_or_ne y 0 with rfl | hy0
        · rw [norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero,
            mul_zero]
        have hyn := norm_pos_iff.2 hy0
        have h4 : ‖y‖ ^ (σ + α) = ‖y‖ ^ (3 * α / 4) * ‖y‖ ^ (σ + α / 4) := by
          rw [← Real.rpow_add hyn]; congr 1; ring
        rw [h4, ← mul_assoc]
        gcongr
        linarith
  · refine ⟨2, hσ, le_rfl, ?_, fun u x A N ρ hA hN hρ hρ1 huA h y hy ↦ ?_⟩
    · rw [div_self (by linarith), le_div_iff₀ hα]
      linarith
    · rcases eq_or_ne y 0 with rfl | hy0
      · rw [hzero, abs_zero]; positivity
      have h3 := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le (p := 2) (γ := σ + α) zero_le_two
        (by linarith) hρ (A := 4 * A) (B := 2 * N) (by positivity) (by positivity)
        (fun y _ ↦ hbd u x A huA y)
        (fun y hy ↦ by rw [h2]; exact hD u x N ρ hN h y hy) hy0 hy
      refine h3.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity))
      · calc _ ≤ 4 * A * (4 * (ρ ^ 2)⁻¹) := by
              gcongr
              exact hρ2 ρ _ hρ hρ1 le_rfl
          _ = _ := by ring
      · have h4 : ρ ^ (σ + α - 2) ≤ ρ ^ (α / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
        have h5 : g₂ ≤ 2 ^ (σ + α) - 2 ^ (2 : ℝ) := by
          rw [h2, hg₂]
          exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _
        calc _ ≤ 2 * N * ρ ^ (α / 2) / g₂ := by gcongr
          _ = 2 / g₂ * N * ρ ^ (α / 2) := by ring
          _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ 2 / g₁)]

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
  set c : ℝ := d * volume.real (ball (0 : E) 1) with hc
  have hc0 : 0 ≤ c := by positivity
  -- the choice of the radius
  obtain ⟨ρ, hρ, hρ1, hρr, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 * ρ ≤ r ∧
      8 / α * c * κ * ρ ^ (α / 2) ≤ ε := by
    have h1 : Filter.Tendsto (fun ρ : ℝ ↦ 8 / α * c * κ * ρ ^ (α / 2)) (nhdsWithin 0 (Ioi 0))
        (nhds (8 / α * c * κ * 0)) := by
      refine Filter.Tendsto.const_mul _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have := (Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (by positivity))).tendsto
      rwa [Real.zero_rpow (by positivity)] at this
    rw [mul_zero] at h1
    have h5 : ∀ᶠ ρ : ℝ in nhdsWithin 0 (Ioi 0), ρ ∈ Ioo 0 (min 1 (r / 2)) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨ρ, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hε)).and h5).exists
    exact ⟨ρ, h3.1, (h3.2.trans_le (min_le_left _ _)).le,
      by linarith [h3.2.trans_le (min_le_right _ _)], h2⟩
  refine ⟨16 * (ρ ^ 2)⁻¹ * (8 / α * c) + 8 * c * (ρ ^ 2)⁻¹ / σ₀ + 1, by positivity,
    fun σ hσ0 hσ u x A N hA hN hum huA h3 ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  have h2σ : 0 < 2 - σ := by linarith
  obtain ⟨γ, hγσ, hγ2, hγ, hpt⟩ := key σ hσ' hσ
  have hγσ' : 0 < γ - σ := by linarith
  have hnear := hpt u x A N ρ hA hN hρ hρ1 huA fun y hy z hz ↦
    h3 y (by linarith) z (ball_subset_ball hρr hz)
  set P := 16 * A * (ρ ^ 2)⁻¹ + κ * N * ρ ^ (α / 2) with hP
  have hP0 : 0 ≤ P := by positivity
  have hfar : ∀ y, |secondDiff u x y| ≤ 4 * A := fun y ↦ by
    have h3 := abs_le.1 (huA (x + y))
    have h4 := abs_le.1 (huA (x - y))
    have h5 := abs_le.1 (huA x)
    rw [secondDiff]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the dominating function
  set B : E → ℝ := fun y ↦ (ball (0 : E) ρ).indicator (fun y ↦ P * ‖y‖ ^ ((γ - σ) - d)) y +
    (ball (0 : E) ρ)ᶜ.indicator (fun y ↦ 4 * A * nlKernel d σ y) y with hB
  have i1 : IntegrableOn (fun y : E ↦ P * ‖y‖ ^ ((γ - σ) - d)) (ball 0 ρ) :=
    (integrableOn_ball_rpow hd hγσ' hρ).const_mul P
  have i2 : IntegrableOn (fun y : E ↦ 4 * A * nlKernel d σ y) (ball 0 ρ)ᶜ :=
    (integrableOn_compl_ball_kernel hd hσ' hρ).const_mul _
  have i3 := i1.integrable_indicator measurableSet_ball
  have i4 := i2.integrable_indicator measurableSet_ball.compl
  have hBi : Integrable B := i3.add i4
  have hle : ∀ᵐ y : E, |secondDiff u x y| * nlKernel d σ y ≤ B y := by
    filter_upwards [ae_ne_zero hd] with y hy0
    have hyn := norm_pos_iff.2 hy0
    by_cases hy : y ∈ ball (0 : E) ρ
    · have e : ‖y‖ ^ γ * nlKernel d σ y = ‖y‖ ^ ((γ - σ) - d) := by
        rw [nlKernel, ← Real.rpow_add hyn]
        congr 1
        ring
      simp only [B, indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.2 hy), add_zero]
      rw [← e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hnear y (by simpa using hy)) (nlKernel_nonneg σ y)
    · simp only [B, indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add]
      exact mul_le_mul_of_nonneg_right (hfar y) (nlKernel_nonneg σ y)
  have hint : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y := by
    refine hBi.mono' ((aestronglyMeasurable_secondDiff hum x).mul
      (measurable_nlKernel σ).aestronglyMeasurable) ?_
    filter_upwards [hle] with y hy
    rwa [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (nlKernel_nonneg σ y)]
  have hint' : Integrable fun y ↦ |secondDiff u x y| * nlKernel d σ y :=
    hint.norm.congr (.of_forall fun y ↦ by
      simp [abs_of_nonneg (nlKernel_nonneg (d := d) σ y)])
  refine ⟨hint, ?_⟩
  have h4 : ∫ y, |secondDiff u x y| * nlKernel d σ y ≤
      P * (c * ρ ^ (γ - σ) / (γ - σ)) + 4 * A * (c * ρ ^ (-σ) / σ) := by
    refine (integral_mono_ae hint' hBi hle).trans (le_of_eq ?_)
    simp only [B]
    rw [integral_add i3 i4, integral_indicator measurableSet_ball,
      integral_indicator measurableSet_ball.compl, integral_const_mul, integral_const_mul,
      integral_ball_rpow hd hγσ' hρ.le, integral_compl_ball_kernel hd hσ' hρ]
  have h5 : ρ ^ (γ - σ) ≤ 1 := Real.rpow_le_one hρ.le hρ1 hγσ'.le
  have h6 : ρ ^ (-σ) ≤ (ρ ^ 2)⁻¹ := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith : (-2 : ℝ) ≤ -σ)
    rwa [Real.rpow_neg hρ.le 2, Real.rpow_two] at this
  have h7 : (2 - σ) * (P * (c * ρ ^ (γ - σ) / (γ - σ))) ≤ 8 / α * c * P := by
    calc _ = (2 - σ) / (γ - σ) * c * P * ρ ^ (γ - σ) := by ring
      _ ≤ 8 / α * c * P * 1 := by gcongr
      _ = _ := mul_one _
  have h8 : (2 - σ) * (4 * A * (c * ρ ^ (-σ) / σ)) ≤ 8 * c * (ρ ^ 2)⁻¹ / σ₀ * A := by
    calc _ ≤ 2 * (4 * A * (c * (ρ ^ 2)⁻¹ / σ₀)) := by gcongr; linarith
      _ = _ := by ring
  have h9 := mul_le_mul_of_nonneg_left h4 h2σ.le
  have h10 := mul_le_mul_of_nonneg_right hρε hN
  rw [secondDiffSize]
  have h11 : 8 / α * c * P = 16 * (ρ ^ 2)⁻¹ * (8 / α * c) * A + 8 / α * c * κ * ρ ^ (α / 2) * N :=
    by
    rw [hP]; ring
  linarith

/-- **Scaling** of the size of the second differences. -/
theorem secondDiffSize_comp_affine (σ : ℝ) (u : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r) (x : E) :
    secondDiffSize σ (fun z ↦ u (a + r • z)) x = r ^ σ * secondDiffSize σ u (a + r • x) := by
  rw [secondDiffSize, integral_secondDiff_comp_affine (fun t ↦ |t|) σ u a hr x, secondDiffSize]
  ring

end EllipticRegularity
