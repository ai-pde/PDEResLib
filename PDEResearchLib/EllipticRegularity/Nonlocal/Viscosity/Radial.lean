import PDEResearchLib.EllipticRegularity.Nonlocal.Viscosity.Operator
import PDEResearchLib.EllipticRegularity.Affine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Radial power integrals

`∫_{B_r} |y|^{b−d} dy = d |B_1| r^b / b` and `∫_{ℝᵈ ∖ B_r} |y|^{−d−b} dy = d |B_1| r^{−b} / b`
(`b, r > 0`), by polar coordinates (`integral_fun_norm_addHaar`). These give the uniform-in-`σ`
bounds for the kernel `(2 − σ) |y|^{−d−σ}`.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ℝᵈ` is nontrivial for `d > 0`. -/
theorem nontrivial_euclidean (hd : 0 < d) : Nontrivial E :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)

/-- A real-valued function with nonzero Bochner integral is integrable. -/
theorem integrable_of_integral_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : ∫ x, f x ∂μ ≠ 0) : Integrable f μ := by
  by_contra hf; exact h (integral_undef hf)

/-- `∫_{B_r} |y|^{b−d} dy = d |B_1| r^b / b`. -/
theorem integral_ball_rpow (hd : 0 < d) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∫ y in ball (0 : E) r, ‖y‖ ^ (b - d) = d * volume.real (ball (0 : E) 1) * r ^ b / b := by
  haveI := nontrivial_euclidean hd
  rw [← integral_indicator measurableSet_ball]
  have h1 : (ball (0 : E) r).indicator (fun y => ‖y‖ ^ (b - d)) =
      fun y => (Iio r).indicator (fun s : ℝ => s ^ (b - d)) ‖y‖ := by
    funext y; simp [indicator]
  rw [h1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ (d - 1) • (Iio r).indicator (fun s : ℝ => s ^ (b - d)) s =
      ∫ s in Ioo (0 : ℝ) r, s ^ (b - 1) := by
    have : (fun s : ℝ => s ^ (d - 1) • (Iio r).indicator (fun s : ℝ => s ^ (b - d)) s) =
        (Iio r).indicator (fun s : ℝ => s ^ (d - 1) * s ^ (b - d)) := by
      funext s; by_cases hs : s ∈ Iio r <;> simp [hs]
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hs.1, Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hb.ne', sub_zero,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- Integrability of `|y|^{b−d}` on balls (`b > 0`). -/
theorem integrableOn_ball_rpow (hd : 0 < d) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    IntegrableOn (fun y : E => ‖y‖ ^ (b - d)) (ball 0 r) :=
  integrable_of_integral_ne_zero (by
    rw [integral_ball_rpow hd hb hr]
    have := volume_real_ball_pos d
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity)

/-- `∫_{ℝᵈ ∖ B_r} |y|^{−d−b} dy = d |B_1| r^{−b} / b`. -/
theorem integral_compl_ball_rpow (hd : 0 < d) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∫ y in (ball (0 : E) r)ᶜ, ‖y‖ ^ (-((d : ℝ) + b)) =
      d * volume.real (ball (0 : E) 1) * r ^ (-b) / b := by
  haveI := nontrivial_euclidean hd
  rw [← integral_indicator measurableSet_ball.compl]
  have h1 : (ball (0 : E) r)ᶜ.indicator (fun y => ‖y‖ ^ (-((d : ℝ) + b))) =
      fun y => (Ici r).indicator (fun s : ℝ => s ^ (-((d : ℝ) + b))) ‖y‖ := by
    funext y; simp [indicator]
  rw [h1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ (d - 1) •
      (Ici r).indicator (fun s : ℝ => s ^ (-((d : ℝ) + b))) s = ∫ s in Ioi r, s ^ (-b - 1) := by
    have : (fun s : ℝ => s ^ (d - 1) • (Ici r).indicator (fun s : ℝ => s ^ (-((d : ℝ) + b))) s) =
        (Ici r).indicator (fun s : ℝ => s ^ (d - 1) * s ^ (-((d : ℝ) + b))) := by
      funext s; by_cases hs : s ∈ Ici r <;> simp [hs]
    rw [this, setIntegral_indicator measurableSet_Ici,
      show Ioi (0 : ℝ) ∩ Ici r = Ici r from inter_eq_right.2 (Ici_subset_Ioi.2 hr),
      integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hr.trans hs
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0, Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  rw [h2, integral_Ioi_rpow_of_lt (by linarith) hr, nsmul_eq_mul, smul_eq_mul,
    show -b - 1 + 1 = -b by ring]
  field_simp

/-- Integrability of `|y|^{−d−b}` outside balls (`b > 0`). -/
theorem integrableOn_compl_ball_rpow (hd : 0 < d) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    IntegrableOn (fun y : E => ‖y‖ ^ (-((d : ℝ) + b))) (ball 0 r)ᶜ :=
  integrable_of_integral_ne_zero (by
    rw [integral_compl_ball_rpow hd hb hr]
    have := volume_real_ball_pos d
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : 0 < r ^ (-b) := Real.rpow_pos_of_pos hr _
    positivity)

/-- Almost every point is nonzero (`d > 0`). -/
theorem ae_ne_zero (hd : 0 < d) : ∀ᵐ y ∂(volume : Measure E), y ≠ 0 := by
  haveI := nontrivial_euclidean hd
  rw [ae_iff]; simp

/-- `|y|² |y|^{−d−σ} = |y|^{(2−σ)−d}` away from `0`. -/
theorem sq_mul_nlKernel {σ : ℝ} {y : E} (hy : y ≠ 0) :
    ‖y‖ ^ 2 * nlKernel d σ y = ‖y‖ ^ ((2 - σ) - d) := by
  rw [nlKernel, ← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 hy)]
  congr 1; push_cast; ring

/-- `(2 − σ) ∫_{B_r} |y|² |y|^{−d−σ} dy = d |B_1| r^{2−σ}`. -/
theorem integral_ball_kernel_sq (hd : 0 < d) {σ r : ℝ} (hσ : σ < 2) (hr : 0 < r) :
    (2 - σ) * ∫ y in ball (0 : E) r, ‖y‖ ^ 2 * nlKernel d σ y =
      d * volume.real (ball (0 : E) 1) * r ^ (2 - σ) := by
  rw [setIntegral_congr_ae measurableSet_ball
      ((ae_ne_zero hd).mono fun y hy _ => sq_mul_nlKernel hy),
    integral_ball_rpow hd (by linarith) hr]
  field_simp [(by linarith : (2 : ℝ) - σ ≠ 0)]

/-- Integrability of `|y|² |y|^{−d−σ}` on balls (`σ < 2`). -/
theorem integrableOn_ball_kernel_sq (hd : 0 < d) {σ r : ℝ} (hσ : σ < 2) (hr : 0 < r) :
    IntegrableOn (fun y : E => ‖y‖ ^ 2 * nlKernel d σ y) (ball 0 r) :=
  (integrableOn_ball_rpow hd (by linarith : 0 < 2 - σ) hr).congr_fun_ae
    ((ae_restrict_of_ae (ae_ne_zero hd)).mono fun y hy => (sq_mul_nlKernel hy).symm)

/-- `∫_{ℝᵈ ∖ B_r} |y|^{−d−σ} dy = d |B_1| r^{−σ} / σ`. -/
theorem integral_compl_ball_kernel (hd : 0 < d) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∫ y in (ball (0 : E) r)ᶜ, nlKernel d σ y = d * volume.real (ball (0 : E) 1) * r ^ (-σ) / σ :=
  integral_compl_ball_rpow hd hσ hr

/-- Integrability of `|y|^{−d−σ}` outside balls (`σ > 0`). -/
theorem integrableOn_compl_ball_kernel (hd : 0 < d) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    IntegrableOn (fun y : E => nlKernel d σ y) (ball 0 r)ᶜ :=
  integrableOn_compl_ball_rpow hd hσ hr

/-! ### Dyadic rings -/

/-- The dyadic ring `{r₀ 2^{−(j+1)} ≤ |y| < r₀ 2^{−j}}`. -/
def dyRing (d : ℕ) (r₀ : ℝ) (j : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | r₀ / 2 ^ (j + 1) ≤ ‖y‖ ∧ ‖y‖ < r₀ / 2 ^ j}

/-- The annulus `{r₀ 2^{−K} ≤ |y| < r₀}`. -/
def dyAnnulus (d : ℕ) (r₀ : ℝ) (K : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | r₀ / 2 ^ K ≤ ‖y‖ ∧ ‖y‖ < r₀}

/-- Dyadic rings are measurable. -/
theorem measurableSet_dyRing (r₀ : ℝ) (j : ℕ) : MeasurableSet (dyRing d r₀ j) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-- The annulus is the disjoint union of the first `K` rings. -/
theorem lintegral_dyAnnulus {r₀ : ℝ} (hr₀ : 0 < r₀) (f : E → ℝ≥0∞) (K : ℕ) :
    ∫⁻ y in dyAnnulus d r₀ K, f y = ∑ j ∈ Finset.range K, ∫⁻ y in dyRing d r₀ j, f y := by
  induction K with
  | zero =>
    have : dyAnnulus d r₀ 0 = ∅ := by
      ext y; simp only [dyAnnulus, pow_zero, div_one, mem_setOf_eq, mem_empty_iff_false,
        iff_false, not_and, not_lt]; exact fun h => h
    simp [this]
  | succ K ih =>
    have hU : dyAnnulus d r₀ (K + 1) = dyAnnulus d r₀ K ∪ dyRing d r₀ K := by
      ext y
      simp only [dyAnnulus, dyRing, mem_setOf_eq, mem_union]
      have h1 : r₀ / 2 ^ (K + 1) ≤ r₀ / 2 ^ K :=
        div_le_div_of_nonneg_left hr₀.le (by positivity) (pow_le_pow_right₀ (by norm_num)
          (Nat.le_succ K))
      have h2 : r₀ / 2 ^ K ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ (by norm_num))
      constructor
      · rintro ⟨ha, hb⟩
        by_cases hc : r₀ / 2 ^ K ≤ ‖y‖
        · exact Or.inl ⟨hc, hb⟩
        · exact Or.inr ⟨ha, not_le.1 hc⟩
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact ⟨h1.trans ha, hb⟩
        · exact ⟨ha, hb.trans_le h2⟩
    have hD : Disjoint (dyAnnulus d r₀ K) (dyRing d r₀ K) := by
      rw [Set.disjoint_left]
      rintro y ⟨ha, -⟩ ⟨-, hb⟩
      exact (not_le.2 hb) ha
    rw [hU, lintegral_union (measurableSet_dyRing r₀ K) hD, ih, Finset.sum_range_succ]

/-- `|dyRing j| ≥ |B_1| r_j^d / 2`. -/
theorem volume_dyRing_ge (hd : 0 < d) {r₀ : ℝ} (hr₀ : 0 < r₀) (j : ℕ) :
    ENNReal.ofReal (volume.real (ball (0 : E) 1) * (r₀ / 2 ^ j) ^ d / 2) ≤
      volume (dyRing d r₀ j) := by
  set ρ := r₀ / 2 ^ j
  have hρ : 0 < ρ := by positivity
  have hring : dyRing d r₀ j = ball (0 : E) ρ \ ball 0 (ρ / 2) := by
    ext y
    simp only [dyRing, mem_setOf_eq, mem_sdiff, mem_ball_zero_iff, not_lt, pow_succ, ρ]
    rw [div_mul_eq_div_div]; tauto
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [hring, measure_sdiff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, volume_ball_eq _ hρ, volume_ball_eq _ (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hω := volume_real_ball_pos d
  have h2 : (ρ / 2) ^ d ≤ ρ ^ d / 2 := by
    rw [div_pow]
    have : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    gcongr
  nlinarith [pow_pos hρ d]

end EllipticRegularity
