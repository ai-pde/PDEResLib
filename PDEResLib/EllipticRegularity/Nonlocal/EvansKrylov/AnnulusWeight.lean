import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.SignedIncrements

/-!
# Replacing small displacements by an annulus

The averages of the second differences of a solution are taken over displacements `|y| ≥ ρ`. For
orders `σ` close to `2` the weight `(2 − σ) |y|^{−d−σ}` concentrates at the origin, and the
displacements `|y| < ρ` cannot be neglected. By the doubling of the displacements, their
contribution is that of the annulus `ρ ≤ |y| < 2ρ` with the additional factor
`2^{σ−2} / (1 − 2^{σ−2})`, up to an error which is uniform for `σ < 2`. This gives a weight on
`|y| ≥ ρ` which is at most `3 |y|^{−d−σ}`.

## Main definitions

* `annulusWeight`: the weight `(2 − σ) |y|^{−d−σ}` with the additional mass in the annulus.

## Main results

* `isJumpWeight_annulusWeight`: the upper bound, uniform for `σ ∈ [0, 2)`.
* `abs_signedIncrement_sub_annulusWeight_le`: the comparison with all displacements.
* `setIntegral_sq_mul_annulusWeight_le`: the second moment.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ σ₀ α ρ r N : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
  {x x' : EuclideanSpace ℝ (Fin d)}

/-- The weight `(2 − σ) |y|^{−d−σ}`, multiplied by `1 + 2^{σ−2} / (1 − 2^{σ−2})` for `|y| < 2ρ`. -/
def annulusWeight (d : ℕ) (σ ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 - σ) * (1 + (ball 0 (2 * ρ)).indicator (fun _ ↦ 2 ^ (σ - 2) / (1 - 2 ^ (σ - 2))) y) *
    nlKernel d σ y

/-- The factor of one doubling: `2^{σ−2} ≤ 1 − 3 (2 − σ) / 8` for `σ ∈ [0, 2]`. -/
theorem two_rpow_sub_two_le (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    (2 : ℝ) ^ (σ - 2) ≤ 1 - 3 / 8 * (2 - σ) := by
  have h1 := rpow_one_add_le_one_add_mul_self (s := -3 / 4) (p := (2 - σ) / 2) (by norm_num)
    (by linarith) (by linarith)
  have h2 : (1 + -3 / 4 : ℝ) = 2 ^ (-2 : ℝ) := by rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h2, ← Real.rpow_mul (by norm_num), show -2 * ((2 - σ) / 2) = σ - 2 by ring] at h1
  linarith

/-- The additional factor, multiplied by `2 − σ`, is bounded uniformly in the order. -/
private theorem mul_factor_le (hσ0 : 0 ≤ σ) (hσ2 : σ < 2) :
    0 < 1 - (2 : ℝ) ^ (σ - 2) ∧ (2 - σ) / (1 - 2 ^ (σ - 2)) ≤ 3 := by
  have h1 := two_rpow_sub_two_le hσ0 hσ2.le
  have h2 : 0 < 1 - (2 : ℝ) ^ (σ - 2) := by linarith
  exact ⟨h2, (div_le_iff₀ h2).2 (by linarith)⟩

/-- **The weight is at most `3 |y|^{−d−σ}`**, uniformly for `σ ∈ [0, 2)`. -/
theorem isJumpWeight_annulusWeight (hσ0 : 0 ≤ σ) (hσ2 : σ < 2) (ρ : ℝ) :
    IsJumpWeight σ 3 (annulusWeight d σ ρ) := by
  obtain ⟨h1, h2⟩ := mul_factor_le hσ0 hσ2
  have hq : (0 : ℝ) < 2 ^ (σ - 2) := Real.rpow_pos_of_pos two_pos _
  have h3 : 0 < 2 - σ := by linarith
  refine ⟨?_, fun y ↦ mul_nonneg (mul_nonneg h3.le (add_nonneg zero_le_one
    (indicator_nonneg (fun _ _ ↦ by positivity) y))) (nlKernel_nonneg σ y), fun y ↦ ?_⟩
  · exact (((measurable_const.indicator measurableSet_ball).const_add 1).const_mul _).mul
      (measurable_nlKernel σ)
  · refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ y)
    by_cases hy : y ∈ ball (0 : E) (2 * ρ)
    · rw [indicator_of_mem hy]
      refine le_trans (le_of_eq ?_) h2
      field_simp
      ring
    · rw [indicator_of_notMem hy]
      linarith

/-- **Small displacements are replaced by the annulus**: if the third differences of `u` with the
step `y`, `|y| < ρ`, are at most `N |y|^{σ+α}`, then the integral of `(δ(u, x, y) − δ(u, x', y))⁺`
against `(2 − σ) |y|^{−d−σ}` over `|y| < r` is the integral over `ρ ≤ |y| < r` against the weight
`annulusWeight`, up to `C N ρ^α`. The error is uniform for `σ ∈ [0, 2)`. -/
theorem abs_signedIncrement_sub_annulusWeight_le (hd : 0 < d) (hσ0 : 0 ≤ σ) (hσ2 : σ < 2)
    (hα : 0 < α) (hρ : 0 < ρ) (hρr : 2 * ρ ≤ r) (hu : Continuous u)
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y)
    (hN : ∀ y ∈ ball (0 : E) ρ, |Δ_[y]^[3] u (x - y)| ≤ N * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (x - (2 : ℝ) • y)| ≤ N * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (x' - y)| ≤ N * ‖y‖ ^ (σ + α) ∧
      |Δ_[y]^[3] u (x' - (2 : ℝ) • y)| ≤ N * ‖y‖ ^ (σ + α)) :
    |signedIncrement (modelWeight d σ) (ball 0 r) u x x' -
      signedIncrement (annulusWeight d σ ρ) (annulus d ρ r) u x x'| ≤
        3 * (N * (d * volume.real (ball (0 : E) 1) * ρ ^ α / α)) := by
  obtain ⟨h1, h2⟩ := mul_factor_le hσ0 hσ2
  have h3 : 0 < 2 - σ := by linarith
  have hi := integrable_posPart_secondDiff_sub hu hx hx'
  have hdbl := abs_setIntegral_posPart_sub_le hd hα hρ hi hN
  set q : ℝ := 2 ^ (σ - 2)
  set H : E → ℝ := fun y ↦ max (secondDiff u x y - secondDiff u x' y) 0 * nlKernel d σ y
  rw [setIntegral_ball_eq_add_annulus hi (by linarith : ρ ≤ 2 * ρ)] at hdbl
  have e1 : signedIncrement (modelWeight d σ) (ball 0 r) u x x' =
      (2 - σ) * ((∫ y in ball (0 : E) ρ, H y) + ∫ y in annulus d ρ r, H y) := by
    rw [← setIntegral_ball_eq_add_annulus hi (by linarith : ρ ≤ r), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [H, modelWeight]; ring)
  have e2 : signedIncrement (annulusWeight d σ ρ) (annulus d ρ r) u x x' =
      (2 - σ) * ((∫ y in annulus d ρ r, H y) + q / (1 - q) * ∫ y in annulus d ρ (2 * ρ), H y) := by
    have h4 : annulus d ρ r ∩ ball 0 (2 * ρ) = annulus d ρ (2 * ρ) := by
      rw [annulus, annulus, inter_assoc, inter_eq_right.2 (ball_subset_ball hρr)]
    rw [← h4, ← setIntegral_indicator measurableSet_ball, ← integral_const_mul (q / (1 - q)),
      ← integral_add hi.integrableOn ((hi.indicator measurableSet_ball).const_mul _).integrableOn,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [H, annulusWeight]
    by_cases hy : y ∈ ball (0 : E) (2 * ρ)
    · simp only [indicator_of_mem hy]
      ring
    · simp only [indicator_of_notMem hy]
      ring
  set a := ∫ y in ball (0 : E) ρ, H y
  set b := ∫ y in annulus d ρ (2 * ρ), H y
  have e3 : signedIncrement (modelWeight d σ) (ball 0 r) u x x' -
      signedIncrement (annulusWeight d σ ρ) (annulus d ρ r) u x x' =
        (2 - σ) / (1 - q) * (a - q * (a + b)) := by
    rw [e1, e2]
    field_simp
    ring
  rw [e3, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul h2 hdbl (abs_nonneg _) (by norm_num)

/-- **The second moment of the weight** over subsets of the annulus `ρ ≤ |y| < r`, `ρ, r ≤ 1`, is
bounded uniformly for `σ ∈ [σ₀, 2)`. -/
theorem setIntegral_sq_mul_annulusWeight_le (hd : 0 < d) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ2 : σ < 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hD : D ⊆ annulus d ρ r) :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ 2 * annulusWeight d σ ρ y) D ∧
      ∫ y in D, ‖y‖ ^ 2 * annulusWeight d σ ρ y ≤
        d * volume.real (ball (0 : E) 1) * (1 + 12 / σ₀) := by
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  obtain ⟨h1, h2⟩ := mul_factor_le hσ'.le hσ2
  have h3 : 0 < 2 - σ := by linarith
  have hw := isJumpWeight_annulusWeight (d := d) hσ'.le hσ2 ρ
  have hD1 : D ⊆ ball 0 r := fun y hy ↦ (hD hy).2
  have hD2 : D ⊆ (ball 0 ρ)ᶜ := fun y hy ↦ (hD hy).1
  have i1 : IntegrableOn (fun y : E ↦ (2 - σ) * (‖y‖ ^ 2 * nlKernel d σ y)) (ball 0 r) :=
    (integrableOn_ball_kernel_sq hd hσ2 hr).const_mul _
  have i2 : IntegrableOn (fun y : E ↦ 12 * ρ ^ 2 * nlKernel d σ y) (ball 0 ρ)ᶜ :=
    (integrableOn_compl_ball_kernel hd hσ' hρ).const_mul _
  have hq : (0 : ℝ) < 2 ^ (σ - 2) := Real.rpow_pos_of_pos two_pos _
  have hq1 : (2 - σ) * (2 ^ (σ - 2) / (1 - 2 ^ (σ - 2))) ≤ 3 := by
    refine le_trans ?_ h2
    rw [mul_div_assoc']
    gcongr
    exact mul_le_of_le_one_right h3.le (by linarith)
  have hpt : ∀ y : E, ‖y‖ ^ 2 * annulusWeight d σ ρ y ≤
      (2 - σ) * (‖y‖ ^ 2 * nlKernel d σ y) + 12 * ρ ^ 2 * nlKernel d σ y := fun y ↦ by
    have hk := nlKernel_nonneg σ y
    rw [annulusWeight]
    by_cases hy : y ∈ ball (0 : E) (2 * ρ)
    · rw [indicator_of_mem hy]
      have h4 : ‖y‖ ^ 2 ≤ (2 * ρ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy).le 2
      have h5 : ‖y‖ ^ 2 * ((2 - σ) * (2 ^ (σ - 2) / (1 - 2 ^ (σ - 2)))) ≤ (2 * ρ) ^ 2 * 3 :=
        mul_le_mul h4 hq1 (by positivity) (by positivity)
      have h6 := mul_le_mul_of_nonneg_right h5 hk
      linarith
    · rw [indicator_of_notMem hy]
      have : 0 ≤ 12 * ρ ^ 2 * nlKernel d σ y := by positivity
      linarith
  have hsum := (i1.mono_set hD1).add (i2.mono_set hD2)
  have hint : IntegrableOn (fun y : E ↦ ‖y‖ ^ 2 * annulusWeight d σ ρ y) D := by
    refine Integrable.mono' hsum
      ((by fun_prop : Measurable fun y : E ↦ ‖y‖ ^ 2).mul hw.measurable).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw.nonneg y))]
    exact hpt y
  refine ⟨hint, (integral_mono hint hsum hpt).trans ?_⟩
  have h7 := integral_add (i1.mono_set hD1) (i2.mono_set hD2)
  have h8 := setIntegral_mono_set i1 (.of_forall fun y ↦
    mul_nonneg h3.le (mul_nonneg (sq_nonneg _) (nlKernel_nonneg σ y))) (.of_forall hD1)
  have h9 := setIntegral_mono_set i2 (.of_forall fun y ↦
    mul_nonneg (by positivity) (nlKernel_nonneg σ y)) (.of_forall hD2)
  simp only [integral_const_mul] at h7 h8 h9
  rw [integral_ball_kernel_sq hd hσ2 hr] at h8
  rw [integral_compl_ball_kernel hd hσ' hρ] at h9
  simp only [Pi.add_apply]
  rw [h7]
  set c₀ : ℝ := d * volume.real (ball (0 : E) 1)
  have hc₀ : 0 ≤ c₀ := by positivity
  have h10 : c₀ * r ^ (2 - σ) ≤ c₀ :=
    mul_le_of_le_one_right hc₀ (Real.rpow_le_one hr.le hr1 h3.le)
  have h11 : 12 * ρ ^ 2 * (c₀ * ρ ^ (-σ) / σ) ≤ c₀ * (12 / σ₀) := by
    have h12 : ρ ^ 2 * ρ ^ (-σ) ≤ 1 := by
      rw [← Real.rpow_two, ← Real.rpow_add hρ]
      exact Real.rpow_le_one hρ.le hρ1 (by linarith)
    calc _ = c₀ * (12 / σ) * (ρ ^ 2 * ρ ^ (-σ)) := by ring
      _ ≤ c₀ * (12 / σ₀) * 1 := by gcongr
      _ = _ := mul_one _
  linarith

end EllipticRegularity
