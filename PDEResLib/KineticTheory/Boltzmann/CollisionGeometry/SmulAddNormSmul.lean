import PDEResLib.Toolkit.Calculus.Differentiation.NormDerivative
import PDEResLib.Toolkit.MeasureTheory.Integrals.SphereIntegrals
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The map `u ↦ a u + b|u|σ` and its change of variables

For real `a, b` and a vector `σ` of a real inner product space `E`, `smulAddNormSmul a b σ` is the
map `u ↦ a u + b|u|σ`. For `a + b = 1` and a unit vector `σ` it sends `u` to the point of the
segment `[u, |u|σ]` with parameter `b`; this is the family of Taylor points between a velocity and
its post-collisional velocity in kinetic theory (`(u + |u|σ)/2` for `a = b = 1/2`).

## Main statements

* `det_fderiv_smulAddNormSmul`: the Jacobian determinant is `a^{n−1}(a + b⟪û, σ⟫)` for `a ≠ 0`
  (`n = dim E`); lower bounds `a^{n−1}(a − b)` (`pow_mul_sub_le_det_fderiv_smulAddNormSmul`) and,
  on the half-space `⟪u, σ⟫ ≥ 0`, `aⁿ` (`pow_finrank_le_det_fderiv_smulAddNormSmul`);
* `injective_smulAddNormSmul` (`0 ≤ b < a`, `|σ| ≤ 1`), `injOn_smulAddNormSmul` (`0 ≤ b ≤ a`, on
  the complement of the ray `−ℝ₊σ`);
* `smulAddNormSmulInv`: the explicit inverse for `0 ≤ b < a`, `|σ| = 1`
  (`smulAddNormSmul_smulAddNormSmulInv`, `smulAddNormSmulInv_smulAddNormSmul`), measurable jointly
  in the parameters (`Measurable.smulAddNormSmulInv`), with its norm and its component along `σ`
  as functions of `⟪w, σ⟫` and `|w|` (`norm_smulAddNormSmulInv`, `inner_smulAddNormSmulInv`);
* norm comparisons for `a + b = 1`: `|(u + |u|σ)/2| ≤ |a u + b|u|σ| ≤ |u|`, and
  `|u|² ≤ 2|a u + b|u|σ|²` on `⟪u, σ⟫ ≥ 0`;
* angle comparison, with `cos θ = ⟪û, σ⟫` and `cos θ̃ = ⟪ŵ, σ⟫` for `w = a u + b|u|σ`:
  `θ̃ ≤ θ` (`a > 0`, `b ≥ 0`, `inner_div_norm_le_inner_smulAddNormSmul_div_norm`) and `θ/2 ≤ θ̃`
  (`b ≤ a`, `inner_smulAddNormSmul_div_norm_le_sqrt`); deviations
  `|w| sin(θ̃/2) ≤ |u| sin(θ/2) ≤ 2√2 |w| sin(θ̃/2)` (`norm_smulAddNormSmul_sq_mul_one_sub_le`;
  the second on `⟪u, σ⟫ ≥ 0`, `norm_sq_mul_one_sub_le_eight_mul`);
* change of variables for an additive Haar measure: `lintegral_image_smulAddNormSmul` (any set
  avoiding `0` on which the map is injective), `lintegral_jacobian_mul_comp_smulAddNormSmul` and
  `lintegral_jacobian_mul_smulAddNormSmul_eq` (`0 ≤ b < a`, whole space, integrands depending on
  `u` and on `a u + b|u|σ`), Bochner forms `integral_jacobian_smul_comp_smulAddNormSmul`,
  `integral_jacobian_smul_smulAddNormSmul_eq`;
* the inequalities used with these changes of variables, with the constant `a^{−n}` from the
  Jacobian lower bound on the half-space: `lintegral_comp_smulAddNormSmul_le` (`0 ≤ b ≤ a`, open
  half-space) and `lintegral_smulAddNormSmul_le` (`0 ≤ b < a`, integrand depending on `u` and
  `a u + b|u|σ`);
* the `σ`-integral at a fixed image point `w ≠ 0` (`dim E ≥ 2`, `0 ≤ b < a`), with `u = u(σ)` the
  preimage and `cos θ = ⟪û, σ⟫`: `lintegral_toSphere_smulAddNormSmulInv` (exact, a `θ`-integral
  through the zonal formula around `w` and the substitution `θ̃ ↦ θ`), and
  `lintegral_toSphere_smulAddNormSmulInv_le` for integrands vanishing on the backward hemisphere,
  `∫ f(cos θ, |u|) dσ ≤ ∫ f(⟪e, σ⟫, |w|/√(a² + 2ab⟪e, σ⟫ + b²)) dσ` for any unit vector `e`.
-/

open MeasureTheory Module Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {σ u : E}

/-- The map `u ↦ a u + b|u|σ`. -/
def smulAddNormSmul (a b : ℝ) (σ u : E) : E := a • u + (b * ‖u‖) • σ

/-- Assume `a` is continuous, `b` is continuous, `σ` is continuous, and `u` is continuous. Then
the map `fun x => smulAddNormSmul (a x) (b x) (σ x) (u x)` is continuous. -/
@[fun_prop]
theorem _root_.Continuous.smulAddNormSmul {α : Type*} [TopologicalSpace α] {a b : α → ℝ}
    {σ u : α → E} (ha : Continuous a) (hb : Continuous b) (hσ : Continuous σ)
    (hu : Continuous u) : Continuous fun x => smulAddNormSmul (a x) (b x) (σ x) (u x) := by
  unfold PDEResLib.smulAddNormSmul
  fun_prop

/-- `smulAddNormSmul a b σ 0` vanishes. -/
@[simp]
theorem smulAddNormSmul_zero (a b : ℝ) (σ : E) : smulAddNormSmul a b σ 0 = 0 := by
  simp [smulAddNormSmul]

/-! ### Inner products and norms -/

/-- `⟪a u + b|u|σ, σ⟫ = a⟪u, σ⟫ + b|u|` for a unit vector `σ`. -/
theorem inner_smulAddNormSmul_left (hσ : ‖σ‖ = 1) (a b : ℝ) (u : E) :
    ⟪smulAddNormSmul a b σ u, σ⟫ = a * ⟪u, σ⟫ + b * ‖u‖ := by
  rw [smulAddNormSmul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hσ]
  ring

/-- `|a u + b|u|σ|² = (a² + b²)|u|² + 2ab|u|⟪u, σ⟫` for a unit vector `σ`. -/
theorem norm_smulAddNormSmul_sq (hσ : ‖σ‖ = 1) (a b : ℝ) (u : E) :
    ‖smulAddNormSmul a b σ u‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 + 2 * a * b * ‖u‖ * ⟪u, σ⟫ := by
  rw [smulAddNormSmul, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hσ, ]
  ring

/-- `|a u + b|u|σ| ≤ (a + b)|u|` for `a, b ≥ 0`, `|σ| ≤ 1`. -/
theorem norm_smulAddNormSmul_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : ‖σ‖ ≤ 1) (u : E) :
    ‖smulAddNormSmul a b σ u‖ ≤ (a + b) * ‖u‖ := by
  calc ‖smulAddNormSmul a b σ u‖ ≤ ‖a • u‖ + ‖(b * ‖u‖) • σ‖ := norm_add_le _ _
    _ = a * ‖u‖ + b * ‖u‖ * ‖σ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (by positivity)]
    _ ≤ (a + b) * ‖u‖ := by nlinarith [norm_nonneg u, mul_nonneg hb (norm_nonneg u)]

/-- `(a − b)|u| ≤ |a u + b|u|σ|` for `b ≥ 0`, `|σ| ≤ 1`. -/
theorem sub_mul_norm_le_norm_smulAddNormSmul (hb : 0 ≤ b) (hσ : ‖σ‖ ≤ 1) (u : E) :
    (a - b) * ‖u‖ ≤ ‖smulAddNormSmul a b σ u‖ := by
  have h := norm_sub_le (smulAddNormSmul a b σ u) ((b * ‖u‖) • σ)
  rw [smulAddNormSmul, add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)] at h
  rw [smulAddNormSmul]
  nlinarith [le_abs_self a, norm_nonneg u,
    mul_le_of_le_one_right (mul_nonneg hb (norm_nonneg u)) hσ]

/-- For `a + b = 1`: `|a u + b|u|σ|² = |u|² − 2ab(|u|² − |u|⟪u, σ⟫)`. -/
theorem norm_smulAddNormSmul_sq_of_add_eq_one (hσ : ‖σ‖ = 1) (hab : a + b = 1) (u : E) :
    ‖smulAddNormSmul a b σ u‖ ^ 2 = ‖u‖ ^ 2 - 2 * a * b * (‖u‖ ^ 2 - ‖u‖ * ⟪u, σ⟫) := by
  rw [norm_smulAddNormSmul_sq hσ, eq_sub_of_add_eq hab]
  ring

/-- For `a + b = 1`, the midpoint `(u + |u|σ)/2` of the segment `[u, |u|σ]` is its point of
smallest norm: `|(u + |u|σ)/2| ≤ |a u + b|u|σ|`. -/
theorem norm_smulAddNormSmul_half_le (hσ : ‖σ‖ = 1) (hab : a + b = 1) (u : E) :
    ‖smulAddNormSmul (1 / 2) (1 / 2) σ u‖ ≤ ‖smulAddNormSmul a b σ u‖ := by
  have hc : ⟪u, σ⟫ ≤ ‖u‖ := (real_inner_le_norm u σ).trans_eq (by rw [hσ, mul_one])
  have h1 : 0 ≤ ‖u‖ ^ 2 - ‖u‖ * ⟪u, σ⟫ := by nlinarith [norm_nonneg u]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smulAddNormSmul_sq_of_add_eq_one hσ hab,
    norm_smulAddNormSmul_sq_of_add_eq_one hσ (by norm_num)]
  have hab' : 4 * a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_le_mul_of_nonneg_right hab' h1]

/-- `|a u + b|u|σ| ≤ |u|` for `a, b ≥ 0`, `a + b = 1`, `|σ| ≤ 1`. -/
theorem norm_smulAddNormSmul_le_norm (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hσ : ‖σ‖ ≤ 1) (u : E) : ‖smulAddNormSmul a b σ u‖ ≤ ‖u‖ :=
  (norm_smulAddNormSmul_le ha hb hσ u).trans_eq (by rw [hab, one_mul])

/-- On the half-space `⟪u, σ⟫ ≥ 0`, `|u|² ≤ 2|a u + b|u|σ|²` for `a + b = 1`. -/
theorem norm_sq_le_two_mul_norm_smulAddNormSmul_sq (hσ : ‖σ‖ = 1) (hab : a + b = 1)
    (hu : 0 ≤ ⟪u, σ⟫) : ‖u‖ ^ 2 ≤ 2 * ‖smulAddNormSmul a b σ u‖ ^ 2 := by
  have hc : ⟪u, σ⟫ ≤ ‖u‖ := (real_inner_le_norm u σ).trans_eq (by rw [hσ, mul_one])
  have h1 : 0 ≤ ‖u‖ ^ 2 - ‖u‖ * ⟪u, σ⟫ := by nlinarith [norm_nonneg u]
  rw [norm_smulAddNormSmul_sq_of_add_eq_one hσ hab]
  have hab' : 4 * a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_le_mul_of_nonneg_right hab' h1, mul_nonneg (norm_nonneg u) hu]

/-- For `a + b = 1`: `(a u + b|u|σ) − u = b(|u|σ − u)`. -/
theorem smulAddNormSmul_sub_self (hab : a + b = 1) (σ u : E) :
    smulAddNormSmul a b σ u - u = b • (‖u‖ • σ - u) := by
  rw [smulAddNormSmul, eq_sub_of_add_eq hab, mul_smul]
  module

/-! ### Angle comparison -/

/-- The cosine data of `w = a u + b|u|σ` in terms of `t = ⟪û, σ⟫`: `⟪w, σ⟫ = |u|(at + b)` and
`|w|² = |u|²(a² + 2abt + b²)`. -/
private theorem inner_norm_smulAddNormSmul_eq (hσ : ‖σ‖ = 1) (hu : u ≠ 0) :
    ⟪smulAddNormSmul a b σ u, σ⟫ = ‖u‖ * (a * (⟪u, σ⟫ / ‖u‖) + b) ∧
      ‖smulAddNormSmul a b σ u‖ ^ 2 =
        ‖u‖ ^ 2 * (a ^ 2 + 2 * a * b * (⟪u, σ⟫ / ‖u‖) + b ^ 2) := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  refine ⟨?_, ?_⟩
  · rw [inner_smulAddNormSmul_left hσ]
    field_simp
  · rw [norm_smulAddNormSmul_sq hσ]
    field_simp
    ring

/-- `|⟪u, σ⟫/|u|| ≤ 1` for a unit vector `σ` (also for `u = 0`, where the quotient is `0`). -/
theorem abs_inner_div_norm_le_one (u : E) (hσ : ‖σ‖ = 1) : |⟪u, σ⟫ / ‖u‖| ≤ 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [abs_div, abs_norm, div_le_one (norm_pos_iff.2 hu)]
  exact (abs_real_inner_le_norm u σ).trans_eq (by rw [hσ, mul_one])

/-- **The angle to `σ` decreases** from `u` to `w = a u + b|u|σ` (`a > 0`, `b ≥ 0`, `|σ| = 1`):
`⟪û, σ⟫ ≤ ⟪ŵ, σ⟫`, i.e. `θ̃ ≤ θ` for `cos θ = ⟪û, σ⟫`, `cos θ̃ = ⟪ŵ, σ⟫`. -/
theorem inner_div_norm_le_inner_smulAddNormSmul_div_norm (ha : 0 < a) (hb : 0 ≤ b)
    (hσ : ‖σ‖ = 1) (u : E) :
    ⟪u, σ⟫ / ‖u‖ ≤ ⟪smulAddNormSmul a b σ u, σ⟫ / ‖smulAddNormSmul a b σ u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨hq, hW2⟩ := inner_norm_smulAddNormSmul_eq (a := a) (b := b) hσ hu
  set t := ⟪u, σ⟫ / ‖u‖
  set W := ‖smulAddNormSmul a b σ u‖
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨ht1, ht2⟩ : -1 ≤ t ∧ t ≤ 1 := abs_le.1 (abs_inner_div_norm_le_one u hσ)
  have hW : 0 ≤ W := norm_nonneg _
  have hWle : W ≤ (a + b) * ‖u‖ := norm_smulAddNormSmul_le ha.le hb hσ.le u
  rw [hq]
  rcases hW.eq_or_lt with hW0 | hWpos
  · rw [← hW0, div_zero]
    by_contra! htpos
    have : 0 < ‖u‖ ^ 2 * (a ^ 2 + 2 * a * b * t + b ^ 2) := by
      have : 0 < a ^ 2 + 2 * a * b * t + b ^ 2 := by nlinarith [mul_nonneg ha.le hb]
      positivity
    rw [← hW2, ← hW0] at this
    simp at this
  rw [le_div_iff₀ hWpos]
  rcases le_or_gt 0 t with ht0 | ht0
  · nlinarith [mul_le_mul_of_nonneg_left hWle ht0, mul_nonneg hr.le (mul_nonneg hb
      (sub_nonneg.2 ht2))]
  rcases le_or_gt 0 (a * t + b) with hc | hc
  · nlinarith [mul_nonneg hr.le hc, mul_nonneg (neg_nonneg.2 ht0.le) hW]
  -- both sides negative: compare squares
  have key : (‖u‖ * (a * t + b)) ^ 2 ≤ (t * W) ^ 2 := by
    rw [mul_pow t, hW2]
    have h1 : 0 ≤ (1 - t ^ 2) * (-(b * (2 * a * t + b))) := by
      refine mul_nonneg (by nlinarith) ?_
      nlinarith
    nlinarith [sq_nonneg ‖u‖, mul_nonneg (sq_nonneg ‖u‖) h1]
  have h2 : -(‖u‖ * (a * t + b)) ≤ -(t * W) :=
    (sq_le_sq₀ (by nlinarith) (by nlinarith [mul_nonneg (neg_nonneg.2 ht0.le) hW])).1
      (by simpa only [neg_sq] using key)
  linarith

/-- **The angle to `σ` is at least halved** from `u` to `w = a u + b|u|σ` (`b ≤ a`,
`|σ| = 1`): `⟪ŵ, σ⟫ ≤ √((1 + ⟪û, σ⟫)/2)`, i.e. `θ/2 ≤ θ̃` (`cos(θ/2) = √((1 + cos θ)/2)`). -/
theorem inner_smulAddNormSmul_div_norm_le_sqrt (hba : b ≤ a) (hσ : ‖σ‖ = 1) (u : E) :
    ⟪smulAddNormSmul a b σ u, σ⟫ / ‖smulAddNormSmul a b σ u‖ ≤ √((1 + ⟪u, σ⟫ / ‖u‖) / 2) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨hq, hW2⟩ := inner_norm_smulAddNormSmul_eq (a := a) (b := b) hσ hu
  set t := ⟪u, σ⟫ / ‖u‖
  set W := ‖smulAddNormSmul a b σ u‖
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨ht1, ht2⟩ : -1 ≤ t ∧ t ≤ 1 := abs_le.1 (abs_inner_div_norm_le_one u hσ)
  rw [hq]
  rcases le_or_gt (‖u‖ * (a * t + b)) 0 with hc | hc
  · exact (div_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)).trans (Real.sqrt_nonneg _)
  have hc' : 0 < a * t + b := pos_of_mul_pos_right hc hr.le
  have hWpos : 0 < W := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := hq
    rw [h0, inner_zero_left] at this
    linarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (by positivity), hW2]
  have h1 : 0 ≤ (1 - t) * (a - b) * (2 * (a * t + b) + (a - b)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith [mul_nonneg (sq_nonneg ‖u‖) h1]

/-- The deviation does not increase from `u` to `w = a u + b|u|σ` (`a > 0`, `b ≥ 0`, `a + b ≤ 1`,
`|σ| = 1`): `|w|²(1 − ⟪ŵ, σ⟫) ≤ |u|²(1 − ⟪û, σ⟫)`, i.e. `|w| sin(θ̃/2) ≤ |u| sin(θ/2)`. -/
theorem norm_smulAddNormSmul_sq_mul_one_sub_le (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hσ : ‖σ‖ = 1) (u : E) :
    ‖smulAddNormSmul a b σ u‖ ^ 2 *
        (1 - ⟪smulAddNormSmul a b σ u, σ⟫ / ‖smulAddNormSmul a b σ u‖) ≤
      ‖u‖ ^ 2 * (1 - ⟪u, σ⟫ / ‖u‖) := by
  have hW : ‖smulAddNormSmul a b σ u‖ ≤ ‖u‖ :=
    (norm_smulAddNormSmul_le ha.le hb hσ.le u).trans
      (mul_le_of_le_one_left (norm_nonneg u) hab)
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW 2)
    (by linarith [inner_div_norm_le_inner_smulAddNormSmul_div_norm ha hb hσ u])
    (by linarith [(abs_le.1 (abs_inner_div_norm_le_one (smulAddNormSmul a b σ u) hσ)).2])
    (sq_nonneg _)

/-- Conversely, on the half-space `⟪u, σ⟫ ≥ 0` (`b ≤ a`, `a + b = 1`, `|σ| = 1`):
`|u|²(1 − ⟪û, σ⟫) ≤ 8|w|²(1 − ⟪ŵ, σ⟫)`, i.e. `|u| sin(θ/2) ≤ 2√2 |w| sin(θ̃/2)`. -/
theorem norm_sq_mul_one_sub_le_eight_mul (hba : b ≤ a) (hab : a + b = 1)
    (hσ : ‖σ‖ = 1) (hu : 0 ≤ ⟪u, σ⟫) :
    ‖u‖ ^ 2 * (1 - ⟪u, σ⟫ / ‖u‖) ≤
      8 * (‖smulAddNormSmul a b σ u‖ ^ 2 *
        (1 - ⟪smulAddNormSmul a b σ u, σ⟫ / ‖smulAddNormSmul a b σ u‖)) := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 (abs_inner_div_norm_le_one u hσ)
  set t := ⟪u, σ⟫ / ‖u‖
  set c := √((1 + t) / 2)
  have hc2 : c ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
  have hc1 : c ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have h1 : 1 - t ≤ 4 * (1 - ⟪smulAddNormSmul a b σ u, σ⟫ / ‖smulAddNormSmul a b σ u‖) := by
    have := inner_smulAddNormSmul_div_norm_le_sqrt hba hσ u
    nlinarith
  have h2 := norm_sq_le_two_mul_norm_smulAddNormSmul_sq hσ hab hu
  have h3 : 0 ≤ 1 - t := by linarith
  nlinarith [mul_le_mul h2 h1 h3 (by positivity)]

/-! ### Derivative and Jacobian determinant -/

/-- The derivative of `u ↦ a u + b|u|σ` at `u ≠ 0` is `h ↦ a h + b⟪û, h⟫σ`. -/
theorem hasStrictFDerivAt_smulAddNormSmul (a b : ℝ) (σ : E) (hu : u ≠ 0) :
    HasStrictFDerivAt (smulAddNormSmul a b σ)
      (a • ContinuousLinearMap.id ℝ E + ((b * ‖u‖⁻¹) • innerSL ℝ u).smulRight σ) u := by
  have h := ((hasStrictFDerivAt_id u).const_smul a).add
    (((hasStrictFDerivAt_norm hu).const_mul b).smul_const σ)
  refine h.congr_fderiv ?_
  ext x
  simp [smul_smul]

/-- The determinant of `h ↦ a h + b⟪û, h⟫σ` is `a^{n−1}(a + b⟪û, σ⟫)`. -/
theorem det_smul_id_add_smulRight_innerSL [FiniteDimensional ℝ E] [Nontrivial E] (ha : a ≠ 0)
    (b : ℝ) (σ u : E) :
    (a • ContinuousLinearMap.id ℝ E + ((b * ‖u‖⁻¹) • innerSL ℝ u).smulRight σ).det =
      a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖)) := by
  have h : ((a • ContinuousLinearMap.id ℝ E + ((b * ‖u‖⁻¹) • innerSL ℝ u).smulRight σ :
      E →L[ℝ] E) : E →ₗ[ℝ] E) = a • LinearMap.transvection
        (((a⁻¹ * (b * ‖u‖⁻¹)) • innerSL ℝ u : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) σ := by
    ext x
    simp [LinearMap.transvection.apply, smul_smul]
    congr 1
    field_simp
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [ContinuousLinearMap.det, h, LinearMap.det_smul, LinearMap.transvection.det, hm,
    Nat.add_sub_cancel, pow_succ]
  simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  field_simp

/-- The Jacobian determinant of `u ↦ a u + b|u|σ` at `u ≠ 0` is `a^{n−1}(a + b⟪û, σ⟫)`,
`n = dim E` (for `a = b = 1/2`: `2^{−n}(1 + ⟪û, σ⟫)`). -/
theorem det_fderiv_smulAddNormSmul [FiniteDimensional ℝ E] (ha : a ≠ 0) (b : ℝ) (σ : E)
    (hu : u ≠ 0) :
    (fderiv ℝ (smulAddNormSmul a b σ) u).det =
      a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖)) := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  rw [(hasStrictFDerivAt_smulAddNormSmul a b σ hu).hasFDerivAt.fderiv,
    det_smul_id_add_smulRight_innerSL ha]

/-- `a^{n−1}(a − b) ≤ a^{n−1}(a + b⟪û, σ⟫)` for `a, b ≥ 0`, `|σ| ≤ 1`. -/
theorem pow_mul_sub_le_pow_mul_add_mul_inner_div_norm (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : ‖σ‖ ≤ 1) (n : ℕ) (u : E) :
    a ^ n * (a - b) ≤ a ^ n * (a + b * (⟪u, σ⟫ / ‖u‖)) := by
  have hc : -1 ≤ ⟪u, σ⟫ / ‖u‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rw [le_div_iff₀ (norm_pos_iff.2 hu)]
    have := (abs_le.1 (abs_real_inner_le_norm u σ)).1
    nlinarith [norm_nonneg u]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg ha n)

/-- `aⁿ ≤ a^{n−1}(a + b⟪û, σ⟫)` on the half-space `⟪u, σ⟫ ≥ 0`, for `a, b ≥ 0`. -/
theorem pow_succ_le_pow_mul_add_mul_inner_div_norm (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    (hu : 0 ≤ ⟪u, σ⟫) : a ^ (n + 1) ≤ a ^ n * (a + b * (⟪u, σ⟫ / ‖u‖)) := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hb (by positivity)))
    (pow_nonneg ha n)

/-- **Uniform Jacobian lower bound**: `a^{n−1}(a − b) ≤ det D(a u + b|u|σ)` for `0 ≤ b`,
`0 < a`, `|σ| ≤ 1`. -/
theorem pow_mul_sub_le_det_fderiv_smulAddNormSmul [FiniteDimensional ℝ E] (ha : 0 < a)
    (hb : 0 ≤ b) (hσ : ‖σ‖ ≤ 1) (hu : u ≠ 0) :
    a ^ (finrank ℝ E - 1) * (a - b) ≤ (fderiv ℝ (smulAddNormSmul a b σ) u).det := by
  rw [det_fderiv_smulAddNormSmul ha.ne' b σ hu]
  exact pow_mul_sub_le_pow_mul_add_mul_inner_div_norm ha.le hb hσ _ u

/-- **Jacobian lower bound on the half-space** `⟪u, σ⟫ ≥ 0`: `aⁿ ≤ det D(a u + b|u|σ)` for
`0 ≤ b`, `0 < a`; no condition on `|σ|`. -/
theorem pow_finrank_le_det_fderiv_smulAddNormSmul [FiniteDimensional ℝ E] (ha : 0 < a)
    (hb : 0 ≤ b) (hu : u ≠ 0) (hfw : 0 ≤ ⟪u, σ⟫) :
    a ^ finrank ℝ E ≤ (fderiv ℝ (smulAddNormSmul a b σ) u).det := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  rw [det_fderiv_smulAddNormSmul ha.ne' b σ hu,
    ← Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))]
  simpa using pow_succ_le_pow_mul_add_mul_inner_div_norm ha.le hb (finrank ℝ E - 1) hfw

/-! ### Injectivity and the inverse -/

/-- `u ↦ a u + b|u|σ` is injective for `0 ≤ b < a`, `|σ| ≤ 1`. -/
theorem injective_smulAddNormSmul (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ ≤ 1) :
    Function.Injective (smulAddNormSmul a b σ) := by
  intro u u' h
  have h1 : a • (u - u') = (b * (‖u'‖ - ‖u‖)) • σ := by
    simp only [smulAddNormSmul] at h
    linear_combination (norm := module) h
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hb.trans hba.le), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hb] at h2
  have h3 : |‖u'‖ - ‖u‖| ≤ ‖u - u'‖ := by
    rw [← norm_neg (u - u'), neg_sub]
    exact abs_norm_sub_norm_le u' u
  have h4 : ‖u - u'‖ = 0 := by
    nlinarith [norm_nonneg (u - u'), mul_nonneg hb (abs_nonneg (‖u'‖ - ‖u‖)),
      mul_nonneg (mul_nonneg hb (abs_nonneg (‖u'‖ - ‖u‖))) (norm_nonneg σ)]
  rwa [norm_eq_zero, sub_eq_zero] at h4

/-- For `a = b ≠ 0`, `u ↦ a(u + |u|σ)` is injective on the complement `{|u| + ⟪u, σ⟫ ≠ 0}` of
the ray `−ℝ₊σ`: `|u| = |w|²/(2a⟪w, σ⟫)` for `w = a(u + |u|σ)`. -/
theorem injOn_smulAddNormSmul_self (ha : a ≠ 0) (hσ : ‖σ‖ = 1) :
    InjOn (smulAddNormSmul a a σ) {u : E | ‖u‖ + ⟪u, σ⟫ ≠ 0} := by
  have key : ∀ u : E, ‖smulAddNormSmul a a σ u‖ ^ 2 =
      ‖u‖ * (2 * a * ⟪smulAddNormSmul a a σ u, σ⟫) := fun u => by
    rw [norm_smulAddNormSmul_sq hσ, inner_smulAddNormSmul_left hσ]
    ring
  intro u hu u' hu' h
  have hw : ⟪smulAddNormSmul a a σ u, σ⟫ ≠ 0 := by
    rw [inner_smulAddNormSmul_left hσ, ← mul_add, add_comm]
    exact mul_ne_zero ha hu
  have hn : ‖u‖ = ‖u'‖ := by
    have := (key u).symm.trans ((congrArg (‖·‖ ^ 2) h).trans (key u'))
    rw [← h] at this
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero ha) hw) this
  simp only [smulAddNormSmul, hn, add_left_inj] at h
  exact smul_right_injective E ha h

/-- `u ↦ a u + b|u|σ` is injective on `{|u| + ⟪u, σ⟫ ≠ 0}` for `0 ≤ b ≤ a`, `a > 0`. -/
theorem injOn_smulAddNormSmul (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hσ : ‖σ‖ = 1) :
    InjOn (smulAddNormSmul a b σ) {u : E | ‖u‖ + ⟪u, σ⟫ ≠ 0} := by
  rcases hba.lt_or_eq with hlt | rfl
  · exact (injective_smulAddNormSmul hb hlt hσ.le).injOn
  · exact injOn_smulAddNormSmul_self ha.ne' hσ

/-- The inverse of `u ↦ a u + b|u|σ` for `0 ≤ b < a`, `|σ| = 1`: `w ↦ (w − b r σ)/a`, where
`r = |u|` is the nonnegative root of `(a² − b²)r² + 2b⟪w, σ⟫r = |w|²`. -/
def smulAddNormSmulInv (a b : ℝ) (σ w : E) : E :=
  a⁻¹ • (w - (b * ((√((b * ⟪w, σ⟫) ^ 2 + (a ^ 2 - b ^ 2) * ‖w‖ ^ 2) - b * ⟪w, σ⟫) /
    (a ^ 2 - b ^ 2))) • σ)

/-- The norm of the inverse: `|u| = r`, the nonnegative root of
`(a² − b²)r² + 2b⟪w, σ⟫r = |w|²` (`0 ≤ b < a`, `|σ| = 1`). -/
theorem norm_smulAddNormSmulInv (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1) (w : E) :
    ‖smulAddNormSmulInv a b σ w‖ =
      (√((b * ⟪w, σ⟫) ^ 2 + (a ^ 2 - b ^ 2) * ‖w‖ ^ 2) - b * ⟪w, σ⟫) / (a ^ 2 - b ^ 2) := by
  set c := ⟪w, σ⟫
  set D := a ^ 2 - b ^ 2 with hD
  have ha : 0 < a := hb.trans_lt hba
  have hD0 : 0 < D := by nlinarith
  set s := √((b * c) ^ 2 + D * ‖w‖ ^ 2) with hs
  have hs2 : s ^ 2 = (b * c) ^ 2 + D * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  set r := (s - b * c) / D with hr
  have hbc : b * c ≤ s := by
    rw [hs]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity)))
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hbc) hD0.le
  have hrD : D * r ^ 2 + 2 * (b * c) * r = ‖w‖ ^ 2 := by
    rw [hr]
    field_simp
    linear_combination hs2
  have hnorm : ‖w - (b * r) • σ‖ = a * r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, norm_smul,
      real_inner_smul_right, hσ, Real.norm_eq_abs, mul_one, sq_abs]
    rw [hD] at hrD
    linear_combination (-1 : ℝ) * hrD
  rw [smulAddNormSmulInv, norm_smul, hnorm, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
    inv_mul_cancel_left₀ ha.ne']

/-- `⟪u, σ⟫ = (⟪w, σ⟫ − b|u|)/a` for the inverse `u` of `w` (`0 ≤ b < a`, `|σ| = 1`). -/
theorem inner_smulAddNormSmulInv (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1) (w : E) :
    ⟪smulAddNormSmulInv a b σ w, σ⟫ = (⟪w, σ⟫ - b * ‖smulAddNormSmulInv a b σ w‖) / a := by
  rw [norm_smulAddNormSmulInv hb hba hσ, smulAddNormSmulInv, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hσ]
  field_simp

/-- Assume `0 ≤ b`, `b < a`, and `‖σ‖ = 1`. Then `smulAddNormSmul a b σ (smulAddNormSmulInv a b σ
w)` equals `w`. -/
theorem smulAddNormSmul_smulAddNormSmulInv (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1) (w : E) :
    smulAddNormSmul a b σ (smulAddNormSmulInv a b σ w) = w := by
  rw [smulAddNormSmul, norm_smulAddNormSmulInv hb hba hσ, smulAddNormSmulInv, smul_smul,
    mul_inv_cancel₀ (hb.trans_lt hba).ne', one_smul, sub_add_cancel]

/-- Assume `0 ≤ b`, `b < a`, and `‖σ‖ = 1`. Then `smulAddNormSmulInv a b σ (smulAddNormSmul a b σ
u)` equals `u`. -/
theorem smulAddNormSmulInv_smulAddNormSmul (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1) (u : E) :
    smulAddNormSmulInv a b σ (smulAddNormSmul a b σ u) = u :=
  injective_smulAddNormSmul hb hba hσ.le (smulAddNormSmul_smulAddNormSmulInv hb hba hσ _)

/-- Assume `0 ≤ b`, `b < a`, and `‖σ‖ = 1`. Then `smulAddNormSmul a b σ` is surjective. -/
theorem surjective_smulAddNormSmul (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1) :
    Function.Surjective (smulAddNormSmul a b σ) :=
  fun w => ⟨_, smulAddNormSmul_smulAddNormSmulInv hb hba hσ w⟩

/-- Assume `a` is measurable, `b` is measurable, and `w` is measurable. Then the map `fun x =>
smulAddNormSmulInv (a x) (b x) σ (w x)` is measurable. -/
theorem _root_.Measurable.smulAddNormSmulInv [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {α : Type*} [MeasurableSpace α] {a b : α → ℝ} {w : α → E}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) (σ : E) :
    Measurable fun x => smulAddNormSmulInv (a x) (b x) σ (w x) := by
  have hc : Measurable fun x => ⟪w x, σ⟫ :=
    (continuous_id.inner continuous_const).measurable.comp hw
  unfold PDEResLib.smulAddNormSmulInv
  fun_prop

/-- Assume `0 ≤ b`, `b < a`, and `‖σ‖ = 1`. Then `smulAddNormSmul a b σ '' {(0 : E)}ᶜ` equals
`{0}ᶜ`. -/
private theorem image_compl_zero (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1) :
    smulAddNormSmul a b σ '' {(0 : E)}ᶜ = {0}ᶜ := by
  rw [image_compl_eq ⟨injective_smulAddNormSmul hb hba hσ.le,
    surjective_smulAddNormSmul hb hba hσ⟩, image_singleton, smulAddNormSmul_zero]

/-- Assume `0 ≤ b`, `b < a`, and `‖σ‖ ≤ 1`. Then `a ^ n * (a + b * (⟪u, σ⟫ / ‖u‖))` is
nonnegative. -/
private theorem jacobian_nonneg (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ ≤ 1) (n : ℕ) (u : E) :
    0 ≤ a ^ n * (a + b * (⟪u, σ⟫ / ‖u‖)) :=
  (mul_nonneg (pow_nonneg (hb.trans hba.le) n) (sub_nonneg.2 hba.le)).trans
    (pow_mul_sub_le_pow_mul_add_mul_inner_div_norm (hb.trans hba.le) hb hσ n u)

omit [InnerProductSpace ℝ E] in
/-- If `‖σ‖ = 1`, then `E` contains at least two distinct elements. -/
private theorem nontrivial_of_norm_eq_one (hσ : ‖σ‖ = 1) : Nontrivial E :=
  ⟨⟨σ, 0, by rintro rfl; simp at hσ⟩⟩

/-! ### Change of variables -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **Change of variables** `w = a u + b|u|σ` on a measurable set `s ∌ 0` on which the map is
injective (`a ≠ 0`): `∫_{T(s)} g = ∫_s |a^{n−1}(a + b⟪û, σ⟫)| g(a u + b|u|σ) du`. No
measurability of `g` is needed. -/
theorem lintegral_image_smulAddNormSmul [Nontrivial E] (ha : a ≠ 0) {s : Set E}
    (hs : MeasurableSet s) (hs0 : (0 : E) ∉ s) (hinj : InjOn (smulAddNormSmul a b σ) s)
    (g : E → ℝ≥0∞) :
    ∫⁻ w in smulAddNormSmul a b σ '' s, g w ∂μ =
      ∫⁻ u in s, ENNReal.ofReal |a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖))| *
        g (smulAddNormSmul a b σ u) ∂μ := by
  have hne : ∀ u ∈ s, u ≠ 0 := fun u hu h => hs0 (h ▸ hu)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs
    (fun u hu => (hasStrictFDerivAt_smulAddNormSmul a b σ (hne u hu)).hasFDerivAt
      |>.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hs fun u hu => ?_
  rw [det_smul_id_add_smulRight_innerSL ha]

/-- **Change of variables** `w = a u + b|u|σ` on the whole space, `0 ≤ b < a`, `|σ| = 1`:
`∫ a^{n−1}(a + b⟪û, σ⟫) g(a u + b|u|σ) du = ∫ g`. No measurability of `g` is needed. -/
theorem lintegral_jacobian_mul_comp_smulAddNormSmul (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1)
    (g : E → ℝ≥0∞) :
    ∫⁻ u, ENNReal.ofReal (a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖))) *
      g (smulAddNormSmul a b σ u) ∂μ = ∫⁻ w, g w ∂μ := by
  have := nontrivial_of_norm_eq_one hσ
  have h := lintegral_image_smulAddNormSmul μ (hb.trans_lt hba).ne'
    (measurableSet_singleton (0 : E)).compl (fun h => h rfl)
    (injective_smulAddNormSmul hb hba hσ.le).injOn g
  rw [image_compl_zero hb hba hσ, restrict_compl_singleton] at h
  rw [h]
  simp_rw [abs_of_nonneg (jacobian_nonneg hb hba hσ.le _ _)]

/-- **Change of variables** `w = a u + b|u|σ` for an integrand depending on both `u` and `w`
(`0 ≤ b < a`, `|σ| = 1`): `∫ J(u) G(u, a u + b|u|σ) du = ∫ G(T⁻¹w, w) dw`. -/
theorem lintegral_jacobian_mul_smulAddNormSmul_eq (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1)
    (G : E → E → ℝ≥0∞) :
    ∫⁻ u, ENNReal.ofReal (a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖))) *
      G u (smulAddNormSmul a b σ u) ∂μ = ∫⁻ w, G (smulAddNormSmulInv a b σ w) w ∂μ := by
  rw [← lintegral_jacobian_mul_comp_smulAddNormSmul μ hb hba hσ
    fun w => G (smulAddNormSmulInv a b σ w) w]
  simp only [smulAddNormSmulInv_smulAddNormSmul hb hba hσ]

/-- A lower bound for the cosine above −1 gives a uniform inverse-Jacobian bound
on any measurable restriction of the map `u ↦ a u + b |u| σ`, including when `a = b`. -/
theorem lintegral_comp_smulAddNormSmul_le_of_inner_ratio_ge (ha : 0 < a)
    (hb : 0 ≤ b) (hba : b ≤ a) (hσ : ‖σ‖ = 1) {s : Set E} (hs : MeasurableSet s)
    (hs0 : (0 : E) ∉ s) {η : ℝ} (hη : -1 < η)
    (hdir : ∀ u ∈ s, η ≤ ⟪u, σ⟫ / ‖u‖) (g : E → ℝ≥0∞) :
    (∫⁻ u in s, g (smulAddNormSmul a b σ u) ∂μ) ≤
      ENNReal.ofReal (a ^ (finrank ℝ E - 1) * (a + b * η))⁻¹ * ∫⁻ w, g w ∂μ := by
  have := nontrivial_of_norm_eq_one hσ
  let J := a ^ (finrank ℝ E - 1) * (a + b * η)
  have hJ : 0 < J := by
    unfold J
    apply mul_pos (pow_pos ha _)
    by_cases h : b = 0
    · simpa [h] using ha
    · linarith [mul_lt_mul_of_pos_left hη (lt_of_le_of_ne hb (Ne.symm h))]
  have hu (u : E) (hus : u ∈ s) : 0 < ‖u‖ :=
    norm_pos_iff.mpr (fun he => hs0 (he ▸ hus))
  have hinj : InjOn (smulAddNormSmul a b σ) s :=
    (injOn_smulAddNormSmul ha hb hba hσ).mono fun u hus => by
      have hp := (le_div_iff₀ (hu u hus)).1 (hdir u hus)
      have hlt := mul_lt_mul_of_pos_right hη (hu u hus)
      intro hzero
      linarith
  rw [← one_mul (∫⁻ u in s, g (smulAddNormSmul a b σ u) ∂μ),
    ← ENNReal.ofReal_one, ← inv_mul_cancel₀ hJ.ne',
    ENNReal.ofReal_mul (inv_nonneg.mpr hJ.le), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hest : (∫⁻ u in s, ENNReal.ofReal J * g (smulAddNormSmul a b σ u) ∂μ) ≤
      ∫⁻ w in smulAddNormSmul a b σ '' s, g w ∂μ := by
    rw [lintegral_image_smulAddNormSmul μ ha.ne' hs hs0 hinj]
    apply setLIntegral_mono' hs
    intro u hus
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (hdir u hus) hb) a) (pow_nonneg ha.le _)).trans (le_abs_self _)
  exact mul_le_mul_right (hest.trans (lintegral_mono' Measure.restrict_le_self le_rfl)) _

/-- **The change of variables as an inequality, uniformly in `0 ≤ b ≤ a`**: on the open
half-space `⟪u, σ⟫ > 0` the Jacobian is at least `aⁿ`, so
`∫_{⟪u,σ⟫>0} g(a u + b|u|σ) du ≤ a^{−n} ∫ g`. Includes the degenerate case `a = b`. -/
theorem lintegral_comp_smulAddNormSmul_le (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hσ : ‖σ‖ = 1) (g : E → ℝ≥0∞) :
    ∫⁻ u in {u : E | 0 < ⟪u, σ⟫}, g (smulAddNormSmul a b σ u) ∂μ ≤
      ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ * ∫⁻ w, g w ∂μ := by
  have := nontrivial_of_norm_eq_one hσ
  have hs : MeasurableSet {u : E | 0 < ⟪u, σ⟫} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hc : ∀ u : E, 0 < ⟪u, σ⟫ → ‖u‖ + ⟪u, σ⟫ ≠ 0 := fun u hu => by
    have := norm_nonneg u
    linarith
  have h := lintegral_image_smulAddNormSmul μ ha.ne' hs (by simp)
    ((injOn_smulAddNormSmul ha hb hba hσ).mono fun u hu => hc u hu) g
  have hpos : 0 < a ^ finrank ℝ E := pow_pos ha _
  calc ∫⁻ u in {u : E | 0 < ⟪u, σ⟫}, g (smulAddNormSmul a b σ u) ∂μ
      = ∫⁻ u in {u : E | 0 < ⟪u, σ⟫}, ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ *
          (ENNReal.ofReal (a ^ finrank ℝ E) * g (smulAddNormSmul a b σ u)) ∂μ := by
        congr 1
        ext u
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpos.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ u in {u : E | 0 < ⟪u, σ⟫}, ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ *
          (ENNReal.ofReal |a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖))| *
            g (smulAddNormSmul a b σ u)) ∂μ := by
        refine setLIntegral_mono' hs fun u (hu : 0 < ⟪u, σ⟫) => ?_
        have hu0 : u ≠ 0 := by rintro rfl; simp at hu
        gcongr
        rw [← det_fderiv_smulAddNormSmul ha.ne' b σ hu0]
        exact (pow_finrank_le_det_fderiv_smulAddNormSmul ha hb hu0 hu.le).trans (le_abs_self _)
    _ = ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ * ∫⁻ w in smulAddNormSmul a b σ '' {u | 0 < ⟪u, σ⟫},
          g w ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
    _ ≤ ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ * ∫⁻ w, g w ∂μ := by
        gcongr
        exact Measure.restrict_le_self

/-- **The change of variables as an inequality** for an integrand depending on `u` and on
`w = a u + b|u|σ` (`0 ≤ b < a`, `|σ| = 1`): on the half-space `⟪u, σ⟫ ≥ 0`,
`∫_{⟪u,σ⟫≥0} G(u, a u + b|u|σ) du ≤ a^{−n} ∫ G(T⁻¹w, w) dw`. -/
theorem lintegral_smulAddNormSmul_le (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1)
    (G : E → E → ℝ≥0∞) :
    ∫⁻ u in {u : E | 0 ≤ ⟪u, σ⟫}, G u (smulAddNormSmul a b σ u) ∂μ ≤
      ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ * ∫⁻ w, G (smulAddNormSmulInv a b σ w) w ∂μ := by
  have := nontrivial_of_norm_eq_one hσ
  have ha : 0 < a := hb.trans_lt hba
  have hs : MeasurableSet {u : E | 0 ≤ ⟪u, σ⟫} :=
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hpos : 0 < a ^ finrank ℝ E := pow_pos ha _
  rw [← lintegral_jacobian_mul_smulAddNormSmul_eq μ hb hba hσ, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine (setLIntegral_le_lintegral _ _).trans' (setLIntegral_mono' hs fun u hu => ?_)
  rcases eq_or_ne u 0 with rfl | hu0
  · simp only [smulAddNormSmul_zero, inner_zero_left, norm_zero, div_zero, mul_zero, add_zero]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ,
      Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E)), inv_mul_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left bot_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← det_fderiv_smulAddNormSmul ha.ne' b σ hu0, inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
  exact pow_finrank_le_det_fderiv_smulAddNormSmul ha hb hu0 hu

/-! ### Bochner forms -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Change of variables** `w = a u + b|u|σ`, Bochner form of
`lintegral_jacobian_mul_comp_smulAddNormSmul`. No integrability is needed. -/
theorem integral_jacobian_smul_comp_smulAddNormSmul (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1)
    (g : E → F) :
    ∫ u, (a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖))) • g (smulAddNormSmul a b σ u) ∂μ =
      ∫ w, g w ∂μ := by
  have := nontrivial_of_norm_eq_one hσ
  have hne : ∀ u ∈ ({0}ᶜ : Set E), u ≠ 0 := fun u hu => hu
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ
    (measurableSet_singleton (0 : E)).compl
    (fun u hu => (hasStrictFDerivAt_smulAddNormSmul a b σ (hne u hu)).hasFDerivAt
      |>.hasFDerivWithinAt) (injective_smulAddNormSmul hb hba hσ.le).injOn g
  rw [image_compl_zero hb hba hσ, restrict_compl_singleton] at h
  rw [h]
  simp_rw [det_smul_id_add_smulRight_innerSL (hb.trans_lt hba).ne',
    abs_of_nonneg (jacobian_nonneg hb hba hσ.le _ _)]

/-- **Change of variables** for an integrand depending on `u` and on `w = a u + b|u|σ`, Bochner
form of `lintegral_jacobian_mul_smulAddNormSmul_eq`. -/
theorem integral_jacobian_smul_smulAddNormSmul_eq (hb : 0 ≤ b) (hba : b < a) (hσ : ‖σ‖ = 1)
    (G : E → E → F) :
    ∫ u, (a ^ (finrank ℝ E - 1) * (a + b * (⟪u, σ⟫ / ‖u‖))) • G u (smulAddNormSmul a b σ u) ∂μ =
      ∫ w, G (smulAddNormSmulInv a b σ w) w ∂μ := by
  rw [← integral_jacobian_smul_comp_smulAddNormSmul μ hb hba hσ
    fun w => G (smulAddNormSmulInv a b σ w) w]
  simp only [smulAddNormSmulInv_smulAddNormSmul hb hba hσ]


/-! ### The `σ`-integral at a fixed image point

For fixed `w` and `σ ∈ S^{n−1}`, let `u = u(σ)` be the preimage of `w`, `θ` the angle between `u`
and `σ` and `θ̃` the angle between `w` and `σ`. In the plane of `u` and `σ`,
`w/|u| = (a cos θ + b, a sin θ)`, so `θ̃ = angleMap a b θ` depends on `θ` only, increasingly, with
`dθ̃/dθ = a(a + b cos θ)/q²` and `sin θ̃ = a sin θ/q`, `q² = a² + 2ab cos θ + b²`; and
`|u| = |w|/q`. The zonal formula around `w` and the substitution `θ̃ ↦ θ` give the `σ`-integral of
any function of `(θ, |u|)` as a `θ`-integral. -/

section SphereIntegral

open Real

/-- Assume `0 ≤ b`, `b < a`, and `-1 ≤ t`. Then `a ^ 2 + 2 * a * b * t + b ^ 2` is positive. -/
private theorem quad_pos (hb : 0 ≤ b) (hba : b < a) {t : ℝ} (ht : -1 ≤ t) :
    0 < a ^ 2 + 2 * a * b * t + b ^ 2 := by
  nlinarith [mul_nonneg (hb.trans hba.le) hb]

/-- `1 − φ² = (a sin θ / S)²` for `φ = (a cos θ + b)/S`, `S = √(a² + 2ab cos θ + b²)`. -/
private theorem one_sub_sq_angle (hb : 0 ≤ b) (hba : b < a) (θ : ℝ) :
    1 - ((a * cos θ + b) / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2)) ^ 2 =
      (a * sin θ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2)) ^ 2 := by
  have hQ := quad_pos hb hba (neg_one_le_cos θ)
  rw [div_pow, div_pow, Real.sq_sqrt hQ.le, mul_pow, sin_sq,
    eq_div_iff hQ.ne', sub_mul, div_mul_cancel₀ _ hQ.ne', one_mul]
  ring

/-- The angle `θ̃ = ∠(a u + b|u|σ, σ)` as a function of `θ = ∠(u, σ)`. -/
private def angleMap (a b θ : ℝ) : ℝ :=
  arccos ((a * cos θ + b) / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2))

/-- Assume `0 ≤ b`, `b < a`, and `θ ∈ Ioo 0 π`. Then the derivative of `angleMap a b` at `θ` is `a
* (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2)`. -/
private theorem hasDerivAt_angleMap (hb : 0 ≤ b) (hba : b < a) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (angleMap a b) (a * (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2)) θ := by
  have ha : 0 < a := hb.trans_lt hba
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hQ := quad_pos hb hba (neg_one_le_cos θ)
  have hS : 0 < √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) := Real.sqrt_pos.2 hQ
  have hS2 := Real.sq_sqrt hQ.le
  have h1 := one_sub_sq_angle hb hba θ
  have hpos : 0 < a * sin θ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) := by positivity
  have hne : ∀ c : ℝ, c ^ 2 = 1 → (a * cos θ + b) / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) ≠ c :=
    fun c hc h => by rw [h, hc, sub_self] at h1; nlinarith
  have hq : HasDerivAt (fun x => a ^ 2 + 2 * a * b * cos x + b ^ 2)
      (2 * a * b * -sin θ) θ :=
    (((hasDerivAt_cos θ).const_mul (2 * a * b)).const_add (a ^ 2)).add_const (b ^ 2)
  have hφ := (((hasDerivAt_cos θ).const_mul a).add_const b).div (hq.sqrt hQ.ne') hS.ne'
  have := (hasDerivAt_arccos (hne (-1) (by norm_num)) (hne 1 (by norm_num))).comp θ hφ
  refine HasDerivAt.congr_deriv (f := angleMap a b) this ?_
  rw [h1, Real.sqrt_sq hpos.le]
  generalize √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) = S at hS hS2 ⊢
  field_simp
  rw [hS2, eq_div_iff (by linarith)]
  ring


/-- If `0 ≤ b` and `b < a`, then `a * (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2)` is
positive. -/
private theorem angleDeriv_pos (hb : 0 ≤ b) (hba : b < a) (θ : ℝ) :
    0 < a * (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2) :=
  div_pos (mul_pos (hb.trans_lt hba)
    (by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hb]))
    (quad_pos hb hba (neg_one_le_cos θ))

/-- If `0 ≤ b` and `b < a`, then `angleMap a b` is continuous. -/
private theorem continuous_angleMap (hb : 0 ≤ b) (hba : b < a) : Continuous (angleMap a b) := by
  have hnum : Continuous (fun θ : ℝ => a * Real.cos θ + b) :=
    (continuous_const.mul Real.continuous_cos).add continuous_const
  have hden : Continuous (fun θ : ℝ => Real.sqrt (a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2)) :=
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add continuous_const).sqrt
  exact continuous_arccos.comp (hnum.div hden
    fun θ => (Real.sqrt_pos.2 (quad_pos hb hba (neg_one_le_cos θ))).ne')

/-- If `0 ≤ b` and `b < a`, then `angleMap a b` is strictly increasing on `Icc 0 π`. -/
private theorem strictMonoOn_angleMap (hb : 0 ≤ b) (hba : b < a) :
    StrictMonoOn (angleMap a b) (Icc 0 π) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 π) (continuous_angleMap hb hba).continuousOn
    fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hasDerivAt_angleMap hb hba hθ).deriv]
      exact angleDeriv_pos hb hba θ

/-- If `0 ≤ b` and `b < a`, then `angleMap a b 0` vanishes. -/
private theorem angleMap_zero (hb : 0 ≤ b) (hba : b < a) : angleMap a b 0 = 0 := by
  rw [angleMap, cos_zero, mul_one, mul_one, show a ^ 2 + 2 * a * b + b ^ 2 = (a + b) ^ 2 by ring,
    Real.sqrt_sq (by linarith), div_self (by linarith), arccos_one]

/-- If `b < a`, then `angleMap a b π` equals `π`. -/
private theorem angleMap_pi (hba : b < a) : angleMap a b π = π := by
  rw [angleMap, cos_pi, show a ^ 2 + 2 * a * b * -1 + b ^ 2 = (a - b) ^ 2 by ring,
    Real.sqrt_sq (by linarith), show a * -1 + b = -(a - b) by ring, neg_div,
    div_self (by linarith), arccos_neg_one]

/-- If `0 ≤ b` and `b < a`, then `angleMap a b '' Ioo 0 π` equals `Ioo 0 π`. -/
private theorem image_angleMap (hb : 0 ≤ b) (hba : b < a) : angleMap a b '' Ioo 0 π = Ioo 0 π := by
  have hm := strictMonoOn_angleMap hb hba
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    have h0 := hm ⟨le_rfl, pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
    have hπ := hm (Ioo_subset_Icc_self hθ) ⟨pi_pos.le, le_rfl⟩ hθ.2
    rw [angleMap_zero hb hba] at h0
    rw [angleMap_pi hba] at hπ
    exact ⟨h0, hπ⟩
  obtain ⟨θ, hθ, rfl⟩ := intermediate_value_Icc pi_pos.le
    (continuous_angleMap hb hba).continuousOn (show y ∈ Icc (angleMap a b 0) (angleMap a b π) by
      rw [angleMap_zero hb hba, angleMap_pi hba]; exact Ioo_subset_Icc_self hy)
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, rfl⟩
  · rintro rfl
    rw [angleMap_zero hb hba] at hy
    exact lt_irrefl _ hy.1
  · rintro rfl
    rw [angleMap_pi hba] at hy
    exact lt_irrefl _ hy.2

/-- Change of variables `θ̃ = angleMap a b θ` on `(0, π)`. -/
private theorem lintegral_Ioo_eq_angleMap (hb : 0 ≤ b) (hba : b < a) (G : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo 0 π, G x = ∫⁻ θ in Ioo 0 π, ENNReal.ofReal
      (a * (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2)) * G (angleMap a b θ) := by
  conv_lhs => rw [← image_angleMap hb hba]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_angleMap hb hba hθ).hasDerivWithinAt)
    ((strictMonoOn_angleMap hb hba).injOn.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [abs_of_pos (angleDeriv_pos hb hba θ)]

/-- If `0 ≤ b` and `b < a`, then `cos (angleMap a b θ)` equals `(a * cos θ + b) / √(a ^ 2 + 2 * a
* b * cos θ + b ^ 2)`. -/
private theorem cos_angleMap (hb : 0 ≤ b) (hba : b < a) (θ : ℝ) :
    cos (angleMap a b θ) = (a * cos θ + b) / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) := by
  have h := one_sub_sq_angle hb hba θ
  have h1 : ((a * cos θ + b) / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (a * sin θ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2))]
  obtain ⟨h2, h3⟩ := abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 h1)
  exact cos_arccos h2 h3

/-- Assume `0 ≤ b`, `b < a`, and `θ ∈ Ioo 0 π`. Then `sin (angleMap a b θ)` equals `a * sin θ /
√(a ^ 2 + 2 * a * b * cos θ + b ^ 2)`. -/
private theorem sin_angleMap (hb : 0 ≤ b) (hba : b < a) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    sin (angleMap a b θ) = a * sin θ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) := by
  rw [angleMap, sin_arccos, one_sub_sq_angle hb hba θ, Real.sqrt_sq]
  exact div_nonneg (mul_nonneg (hb.trans hba.le) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
    (Real.sqrt_nonneg _)


/-- **The `σ`-integral at a fixed image point** `w ≠ 0` (`n = dim E ≥ 2`, `0 ≤ b < a`): with
`u = u(σ)` the preimage of `w` under `u ↦ a u + b|u|σ` and `cos θ = ⟪û, σ⟫`,
`∫_{S^{n−1}} f(cos θ, |u|) dσ = |S^{n−2}| ∫_0^π J(θ) f(cos θ, |w|/q(θ)) dθ`, where
`q(θ) = √(a² + 2ab cos θ + b²)` (so that `|u| = |w|/q(θ)`) and
`J(θ) = (a sin θ/q)^{n−2} · a(a + b cos θ)/q²` is `sin^{n−2} θ̃ · dθ̃/dθ` for the angle `θ̃` between
`w` and `σ`. -/
theorem lintegral_toSphere_smulAddNormSmulInv (hn : 2 ≤ finrank ℝ E) (hb : 0 ≤ b) (hba : b < a)
    {w : E} (hw : w ≠ 0) {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ σ : Metric.sphere (0 : E) 1, f (⟪smulAddNormSmulInv a b (σ : E) w, (σ : E)⟫ /
        ‖smulAddNormSmulInv a b (σ : E) w‖) ‖smulAddNormSmulInv a b (σ : E) w‖
          ∂(volume : Measure E).toSphere =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (finrank ℝ E - 1)) *
        ∫⁻ θ in Ioo 0 π, ENNReal.ofReal
          ((a * sin θ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2)) ^ (finrank ℝ E - 2) *
            (a * (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2))) *
          f (cos θ) (‖w‖ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2)) := by
  have ha : 0 < a := hb.trans_lt hba
  have hN : 0 < ‖w‖ := norm_pos_iff.2 hw
  set N := ‖w‖
  set D := a ^ 2 - b ^ 2
  have hD : 0 < D := by nlinarith
  -- `|ũ|` as a function of `c = ⟪w, σ⟫`
  set R : ℝ → ℝ := fun c => (√((b * c) ^ 2 + D * N ^ 2) - b * c) / D
  set G : ℝ → ℝ≥0∞ := fun y => f ((N * y - b * R (N * y)) / a / R (N * y)) (R (N * y))
  have hR : Measurable R := by simp only [R]; fun_prop
  have hG : Measurable G := by
    change Measurable fun y => Function.uncurry f
      ((N * y - b * R (N * y)) / a / R (N * y), R (N * y))
    exact hf.comp (by fun_prop)
  have he : ‖N⁻¹ • w‖ = 1 := norm_smul_inv_norm hw
  have hpt : ∀ σ : Metric.sphere (0 : E) 1, f (⟪smulAddNormSmulInv a b (σ : E) w, (σ : E)⟫ /
      ‖smulAddNormSmulInv a b (σ : E) w‖) ‖smulAddNormSmulInv a b (σ : E) w‖ =
        G ⟪N⁻¹ • w, (σ : E)⟫ := by
    intro σ
    have hσ : ‖(σ : E)‖ = 1 := norm_eq_of_mem_sphere σ
    rw [inner_smulAddNormSmulInv hb hba hσ, norm_smulAddNormSmulInv hb hba hσ,
      real_inner_smul_left]
    simp only [G, R, D, N]
    rw [mul_inv_cancel_left₀ hN.ne']
  simp_rw [hpt]
  rw [lintegral_toSphere_comp_inner hn he hG, lintegral_Ioo_eq_angleMap hb hba]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hQ := quad_pos hb hba (neg_one_le_cos θ)
  have hac : 0 < a + b * cos θ := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hb]
  rw [sin_angleMap hb hba hθ, cos_angleMap hb hba θ, ← mul_assoc, ← ENNReal.ofReal_mul
    (angleDeriv_pos hb hba θ).le, mul_comm (a * (a + b * cos θ) / _)]
  congr 1
  have hS2 := Real.sq_sqrt hQ.le
  have hS := Real.sqrt_pos.2 hQ
  simp only [G, R, D]
  generalize √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) = S at hS hS2 ⊢
  generalize cos θ = c at hS2 hac ⊢
  have hrad : (b * (N * ((a * c + b) / S))) ^ 2 + (a ^ 2 - b ^ 2) * N ^ 2 =
      (N * a * (a + b * c) / S) ^ 2 := by
    field_simp
    linear_combination (a ^ 2 - b ^ 2) * hS2
  have hR' : (√((b * (N * ((a * c + b) / S))) ^ 2 + (a ^ 2 - b ^ 2) * N ^ 2) -
      b * (N * ((a * c + b) / S))) / (a ^ 2 - b ^ 2) = N / S := by
    have hD' : a ^ 2 - b ^ 2 ≠ 0 := hD.ne'
    rw [hrad, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  rw [hR']
  congr 1
  field_simp
  ring

/-- **The `σ`-integral at a fixed image point, forward-supported integrands**: if `f(t, ρ) = 0`
for `t ∈ (−1, 0)`, then for every unit vector `e`,
`∫ f(cos θ, |u|) dσ ≤ ∫ f(⟪e, σ⟫, |w|/√(a² + 2ab⟪e, σ⟫ + b²)) dσ`: on the forward hemisphere
`sin θ̃ ≤ sin θ` and `dθ̃/dθ ≤ 1`. The right-hand side no longer involves the preimage. -/
theorem lintegral_toSphere_smulAddNormSmulInv_le (hn : 2 ≤ finrank ℝ E) (hb : 0 ≤ b)
    (hba : b < a) {w : E} (hw : w ≠ 0) {e : E} (he : ‖e‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hf0 : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ ρ, f t ρ = 0) :
    ∫⁻ σ : Metric.sphere (0 : E) 1, f (⟪smulAddNormSmulInv a b (σ : E) w, (σ : E)⟫ /
        ‖smulAddNormSmulInv a b (σ : E) w‖) ‖smulAddNormSmulInv a b (σ : E) w‖
          ∂(volume : Measure E).toSphere ≤
      ∫⁻ σ : Metric.sphere (0 : E) 1, f ⟪e, (σ : E)⟫
        (‖w‖ / √(a ^ 2 + 2 * a * b * ⟪e, (σ : E)⟫ + b ^ 2)) ∂(volume : Measure E).toSphere := by
  have ha : 0 < a := hb.trans_lt hba
  rw [lintegral_toSphere_smulAddNormSmulInv hn hb hba hw hf, lintegral_toSphere_comp_inner hn he
    (F := fun t => f t (‖w‖ / √(a ^ 2 + 2 * a * b * t + b ^ 2)))
    (hf.comp (measurable_id.prodMk (by fun_prop)))]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_) _
  rcases lt_or_ge (cos θ) 0 with hc | hc
  · have h1 : -1 < cos θ := by
      simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    simp only [hf0 _ ⟨h1, hc⟩, mul_zero, le_refl]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
  have hQ := quad_pos hb hba (neg_one_le_cos θ)
  have haS : a ≤ √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (mul_nonneg ha.le hb) hc])
  have h1 : a * sin θ / √(a ^ 2 + 2 * a * b * cos θ + b ^ 2) ≤ sin θ :=
    div_le_of_le_mul₀ (Real.sqrt_nonneg _) hs
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left haS hs)
  have h2 : a * (a + b * cos θ) / (a ^ 2 + 2 * a * b * cos θ + b ^ 2) ≤ 1 :=
    (div_le_one hQ).2 (by nlinarith [mul_nonneg (mul_nonneg ha.le hb) hc])
  calc _ ≤ sin θ ^ (finrank ℝ E - 2) * 1 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2
          (angleDeriv_pos hb hba θ).le (pow_nonneg hs _)
    _ = _ := mul_one _

end SphereIntegral

end PDEResLib
