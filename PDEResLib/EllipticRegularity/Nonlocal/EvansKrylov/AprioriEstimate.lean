import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.UnitDecay

/-!
# The a priori estimate of the nonlocal Evans–Krylov theorem

Solutions `u` of concave nonlocal equations `inf_a (∫ δ(u, x, y) k_a(y) dy + f_a(x)) = 0` with rough
kernels, which are Hölder continuous on `ℝᵈ`, satisfy an interior estimate of order `σ + α`. The
qualitative hypothesis is that the increments of the second differences are of the order
`|x − x'|^α`; the constant of this hypothesis does not enter the estimate.

## Main results

* `IsPointwiseConcaveSol.comp_affine`: scaling of the equation.
* `exists_incrementSize_weighted_le`: the weighted estimate of the increments.
* `exists_evansKrylov_apriori`: the a priori estimate.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §9.
* J. Serra, *C^{σ+α} regularity for concave nonlocal fully nonlinear elliptic equations with rough
  kernels*, Calc. Var. Partial Differential Equations 54 (2015), Theorem 1.1.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {ι : Type*} {σ σ₀ lam Lam F A T α : ℝ} {k f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}

/-- **Scaling** of the size of the increments. -/
theorem incrementSize_comp_affine (σ : ℝ) (u : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r) (x x' : E) :
    incrementSize σ (fun z ↦ u (a + r • z)) x x' =
      r ^ σ * incrementSize σ u (a + r • x) (a + r • x') := by
  have h1 := Measure.integral_comp_smul_of_nonneg volume
    (fun y ↦ |secondDiff u (a + r • x) y - secondDiff u (a + r • x') y| * nlKernel d σ y) r
    (hR := hr.le)
  have e : ∀ y : E, |secondDiff u (a + r • x) (r • y) - secondDiff u (a + r • x') (r • y)| *
      nlKernel d σ y = r ^ ((d : ℝ) + σ) * (|secondDiff u (a + r • x) (r • y) -
        secondDiff u (a + r • x') (r • y)| * nlKernel d σ (r • y)) := fun y ↦ by
    rw [← rpow_mul_nlKernel_smul σ hr y]; ring
  simp only [incrementSize, secondDiff_comp_affine, e]
  rw [integral_const_mul, h1, finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_add hr,
    Real.rpow_natCast]
  field_simp

/-- The size of the increments is at most the sum of the sizes of the second differences. -/
theorem incrementSize_le_add (hσ : σ ≤ 2) {x x' : E}
    (hx : Integrable fun y ↦ secondDiff u x y * nlKernel d σ y)
    (hx' : Integrable fun y ↦ secondDiff u x' y * nlKernel d σ y) :
    incrementSize σ u x x' ≤ secondDiffSize σ u x + secondDiffSize σ u x' := by
  have habs : ∀ x : E, Integrable (fun y ↦ secondDiff u x y * nlKernel d σ y) →
      Integrable fun y ↦ |secondDiff u x y| * nlKernel d σ y := fun x h ↦
    h.abs.congr (.of_forall fun y ↦ by simp only [abs_mul, abs_of_nonneg (nlKernel_nonneg σ y)])
  rw [incrementSize, secondDiffSize, secondDiffSize, ← mul_add,
    ← integral_add (habs x hx) (habs x' hx')]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_abs_secondDiff_sub hx hx')
    ((habs x hx).add (habs x' hx')) fun y ↦ ?_) (by linarith)
  change _ ≤ |secondDiff u x y| * nlKernel d σ y + |secondDiff u x' y| * nlKernel d σ y
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (nlKernel_nonneg σ y)

/-- **Scaling of the class of kernels**. -/
theorem IsJumpKernel.comp_smul {k : E → ℝ} (hk : IsJumpKernel σ lam Lam k) {r : ℝ} (hr : 0 < r) :
    IsJumpKernel σ lam Lam fun y ↦ r ^ ((d : ℝ) + σ) * k (r • y) where
  measurable := (hk.measurable.comp (measurable_const_smul r)).const_mul _
  lower y := by
    have h1 := mul_le_mul_of_nonneg_left (hk.lower (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    calc _ = r ^ ((d : ℝ) + σ) * ((2 - σ) * lam * nlKernel d σ (r • y)) := by
          rw [← rpow_mul_nlKernel_smul σ hr y]; ring
      _ ≤ _ := h1
  upper y := by
    have h1 := mul_le_mul_of_nonneg_left (hk.upper (r • y))
      (by positivity : 0 ≤ r ^ ((d : ℝ) + σ))
    calc _ ≤ r ^ ((d : ℝ) + σ) * ((2 - σ) * Lam * nlKernel d σ (r • y)) := h1
      _ = _ := by rw [← rpow_mul_nlKernel_smul σ hr y]; ring

/-- **Scaling of the integrals of second differences** against a kernel. -/
theorem integral_secondDiff_comp_affine_mul (v : E → ℝ) (k : E → ℝ) (σ : ℝ) (a z : E) {r : ℝ}
    (hr : 0 < r) :
    ∫ y, secondDiff (fun z ↦ v (a + r • z)) z y * (r ^ ((d : ℝ) + σ) * k (r • y)) =
      r ^ σ * ∫ y, secondDiff v (a + r • z) y * k y := by
  have h1 := Measure.integral_comp_smul_of_nonneg volume
    (fun y ↦ secondDiff v (a + r • z) y * k y) r (hR := hr.le)
  simp only [secondDiff_comp_affine, mul_left_comm _ (r ^ ((d : ℝ) + σ))]
  rw [integral_const_mul, h1, finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_add hr,
    Real.rpow_natCast]
  field_simp

/-- **Scaling of concave nonlocal equations**. -/
theorem IsPointwiseConcaveSol.comp_affine (hu : IsPointwiseConcaveSol σ k f Ω u) {a : E} {r : ℝ}
    (hr : 0 < r) (hΩ : ∀ z ∈ Ω', a + r • z ∈ Ω) :
    IsPointwiseConcaveSol σ (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
      (fun i z ↦ r ^ σ * f i (a + r • z)) Ω' fun z ↦ u (a + r • z) := by
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have key : ∀ (z : E) (i : ι), (∫ y, secondDiff (fun z ↦ u (a + r • z)) z y *
      (r ^ ((d : ℝ) + σ) * k i (r • y))) + r ^ σ * f i (a + r • z) =
        r ^ σ * ((∫ y, secondDiff u (a + r • z) y * k i y) + f i (a + r • z)) := fun z i ↦ by
    rw [integral_secondDiff_comp_affine_mul u (k i) σ a z hr, mul_add]
  refine ⟨fun z hz ↦ ?_, fun z hz i ↦ ?_, fun z hz ε hε ↦ ?_⟩
  · have h1 := ((hu.integrable _ (hΩ z hz)).comp_smul hr.ne').const_mul (r ^ ((d : ℝ) + σ))
    refine h1.congr (.of_forall fun y ↦ ?_)
    simp only [secondDiff_comp_affine]
    rw [← rpow_mul_nlKernel_smul σ hr y]
    ring
  · rw [key]
    exact mul_nonneg hrσ.le (hu.nonneg _ (hΩ z hz) i)
  · obtain ⟨i, hi⟩ := hu.exists_le _ (hΩ z hz) (ε / r ^ σ) (by positivity)
    refine ⟨i, ?_⟩
    rw [key]
    calc _ ≤ r ^ σ * (ε / r ^ σ) := mul_le_mul_of_nonneg_left hi hrσ.le
      _ = ε := mul_div_cancel₀ _ hrσ.ne'

/-- **Scaling of concave nonlocal equations**, in the opposite direction. -/
theorem IsPointwiseConcaveSol.of_comp_affine {a : E} {r : ℝ} (hr : 0 < r)
    (hu : IsPointwiseConcaveSol σ (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
      (fun i z ↦ r ^ σ * f i (a + r • z)) Ω' fun z ↦ u (a + r • z))
    (hΩ : ∀ x ∈ Ω, r⁻¹ • (x - a) ∈ Ω') : IsPointwiseConcaveSol σ k f Ω u := by
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have hx : ∀ x : E, a + r • (r⁻¹ • (x - a)) = x := fun x ↦ by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have key : ∀ (x : E) (i : ι), (∫ y, secondDiff (fun z ↦ u (a + r • z)) (r⁻¹ • (x - a)) y *
      (r ^ ((d : ℝ) + σ) * k i (r • y))) + r ^ σ * f i (a + r • (r⁻¹ • (x - a))) =
        r ^ σ * ((∫ y, secondDiff u x y * k i y) + f i x) := fun x i ↦ by
    rw [integral_secondDiff_comp_affine_mul u (k i) σ a _ hr, hx, mul_add]
  refine ⟨fun x hxΩ ↦ ?_, fun x hxΩ i ↦ ?_, fun x hxΩ ε hε ↦ ?_⟩
  · have h1 := (hu.integrable _ (hΩ x hxΩ)).const_mul (r ^ ((d : ℝ) + σ))⁻¹
    have h2 := h1.comp_smul (inv_ne_zero hr.ne')
    refine h2.congr (.of_forall fun y ↦ ?_)
    have h3 := rpow_mul_nlKernel_smul σ hr (r⁻¹ • y)
    rw [smul_inv_smul₀ hr.ne'] at h3
    simp only [secondDiff_comp_affine, add_sub_cancel, smul_inv_smul₀ hr.ne', ← h3]
    field_simp
  · have h1 := hu.nonneg _ (hΩ x hxΩ) i
    rw [key] at h1
    exact nonneg_of_mul_nonneg_right h1 hrσ
  · obtain ⟨i, hi⟩ := hu.exists_le _ (hΩ x hxΩ) (r ^ σ * ε) (by positivity)
    rw [key] at hi
    exact ⟨i, le_of_mul_le_mul_left hi hrσ⟩

/-- **Scaling of the data** from a ball `B(a, r)`, `r ≤ 1`, to the unit ball: Hölder continuity,
Lipschitz bounds and semiconcavity keep their constants. -/
theorem concave_data_comp_affine {a : E} {r : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hr : 0 < r) (hr1 : r ≤ 1) (huh : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α)
    (hf1 : ∀ i, ∀ x ∈ ball a r, ∀ x' ∈ ball a r, |f i x - f i x'| ≤ F * ‖x - x'‖)
    (hf2 : ∀ i, ∀ x ∈ ball a r, ∀ y, x + y ∈ ball a r → x - y ∈ ball a r →
      secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) :
    (∀ x y, |u (a + r • x) - u (a + r • y)| ≤ A * ‖x - y‖ ^ α) ∧
    (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1,
      |r ^ σ * f i (a + r • x) - r ^ σ * f i (a + r • x')| ≤ F * ‖x - x'‖) ∧
    ∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
      secondDiff (fun z ↦ r ^ σ * f i (a + r • z)) x y ≤ F * ‖y‖ ^ 2 := by
  have hn : ∀ x y : E, ‖(a + r • x) - (a + r • y)‖ = r * ‖x - y‖ := fun x y ↦ by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  have hmem1 : ∀ z ∈ ball (0 : E) 1, a + r • z ∈ ball a r := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  have hrσ0 : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have hrσ1 : r ^ σ ≤ 1 := Real.rpow_le_one hr.le hr1 hσ
  refine ⟨fun x y ↦ ?_, fun i x hx x' hx' ↦ ?_, fun i x hx y hy hy' ↦ ?_⟩
  · refine (huh _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [hn, Real.mul_rpow hr.le (norm_nonneg _)]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hr.le hr1 hα)
  · have h1 := hf1 i _ (hmem1 x hx) _ (hmem1 x' hx')
    rw [hn] at h1
    rw [← mul_sub, abs_mul, abs_of_pos hrσ0]
    calc _ ≤ 1 * (F * (r * ‖x - x'‖)) := mul_le_mul hrσ1 h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * (F * (1 * ‖x - x'‖)) := by gcongr
      _ = _ := by ring
  · have e1 : a + r • (x + y) = a + r • x + r • y := by module
    have e2 : a + r • (x - y) = a + r • x - r • y := by module
    have h1 := hf2 i _ (hmem1 x hx) (r • y) (e1 ▸ hmem1 _ hy) (e2 ▸ hmem1 _ hy')
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h1
    have h2 : secondDiff (fun z ↦ r ^ σ * f i (a + r • z)) x y =
        r ^ σ * secondDiff (f i) (a + r • x) (r • y) := by
      simp only [secondDiff, e1, e2]
      ring
    have h3 : (r * ‖y‖) ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hr1) 2
    rw [h2]
    calc _ ≤ r ^ σ * (F * ‖y‖ ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hrσ1

/-- **Restriction and scaling of the data** in a ball `B(a, r)`, `r ≤ 1`: Hölder continuity,
bounds of the increments, and the hypotheses on the zeroth order terms. -/
private theorem scaled_data {a : E} {r : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hr : 0 < r) (hr1 : r ≤ 1) (hB : ball a r ⊆ ball 0 1)
    (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α)
    (hΘ : ∀ x ∈ ball a (r / 2), ∀ x' ∈ ball a (r / 2),
      r ^ (σ + α) * incrementSize σ u x x' ≤ T * ‖x - x'‖ ^ α)
    (hf1 : ∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖)
    (hf2 : ∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
      secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) :
    (∀ x y, |u (a + r • x) - u (a + r • y)| ≤ A * ‖x - y‖ ^ α) ∧
    (∀ x ∈ ball (0 : E) (1 / 2), ∀ x' ∈ ball (0 : E) (1 / 2),
      incrementSize σ (fun z ↦ u (a + r • z)) x x' ≤ T * ‖x - x'‖ ^ α) ∧
    (∀ i, ∀ x ∈ ball (0 : E) (1 / 8),
      |r ^ σ * f i (a + r • x) - r ^ σ * f i (a + r • (0 : E))| ≤ F * ‖x‖) ∧
    ∀ i, ∀ x ∈ ball (0 : E) (1 / 4), ∀ y ∈ ball (0 : E) (1 / 4),
      secondDiff (fun z ↦ r ^ σ * f i (a + r • z)) x y ≤ F * ‖y‖ ^ 2 := by
  have hrσ : r ^ σ ≤ 1 := Real.rpow_le_one hr.le hr1 hσ.le
  have hrσ0 : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have hrα0 : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hmem : ∀ (s : ℝ) (z : E), z ∈ ball (0 : E) s → a + r • z ∈ ball a (r * s) :=
    fun s z hz ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hr
  have hmem1 : ∀ z : E, ‖z‖ < 1 → a + r • z ∈ ball (0 : E) 1 := fun z hz ↦ hB (by
    simpa using hmem 1 z (mem_ball_zero_iff.2 hz))
  have hmem2 : ∀ z ∈ ball (0 : E) (1 / 2), a + r • z ∈ ball a (r / 2) := fun z hz ↦ by
    have := hmem (1 / 2) z hz
    rwa [mul_one_div] at this
  have hn : ∀ x y : E, ‖(a + r • x) - (a + r • y)‖ = r * ‖x - y‖ := fun x y ↦ by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  refine ⟨fun x y ↦ ?_, fun x hx x' hx' ↦ ?_, fun i x hx ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · refine (huA _ _).trans ?_
    rw [hn, Real.mul_rpow hr.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one hr.le hr1 hα.le)) hA
  · rw [incrementSize_comp_affine σ u a hr]
    have h1 := hΘ (a + r • x) (hmem2 x hx) (a + r • x') (hmem2 x' hx')
    rw [hn, Real.mul_rpow hr.le (norm_nonneg _), Real.rpow_add hr] at h1
    refine le_of_mul_le_mul_left ?_ hrα0
    linarith
  · rw [mem_ball_zero_iff] at hx
    rw [← mul_sub, abs_mul, abs_of_pos hrσ0]
    have h1 := hf1 i _ (hmem1 x (by linarith)) _ (hmem1 0 (by simp))
    rw [hn, sub_zero] at h1
    calc _ ≤ 1 * (F * (r * ‖x‖)) := mul_le_mul hrσ h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * (F * (1 * ‖x‖)) := by gcongr
      _ = _ := by ring
  · rw [mem_ball_zero_iff] at hx hy
    have h1 := hf2 i _ (hmem1 x (by linarith)) (r • y)
      (by rw [add_assoc, ← smul_add]; exact hmem1 _ (by linarith [norm_add_le x y]))
      (by rw [add_sub_assoc, ← smul_sub]; exact hmem1 _ (by linarith [norm_sub_le x y]))
    have h2 : secondDiff (fun z ↦ r ^ σ * f i (a + r • z)) x y =
        r ^ σ * secondDiff (f i) (a + r • x) (r • y) := by
      simp only [secondDiff, smul_add, smul_sub]
      rw [show a + r • x + r • y = a + (r • x + r • y) by abel,
        show a + r • x - r • y = a + (r • x - r • y) by abel]
      ring
    rw [h2]
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h1
    calc _ ≤ r ^ σ * (F * (r * ‖y‖) ^ 2) := mul_le_mul_of_nonneg_left h1 hrσ0.le
      _ ≤ 1 * (F * (1 * ‖y‖) ^ 2) := by gcongr
      _ = _ := by ring

/-- The bound of the increments at the scale `r` from the weighted bound. -/
private theorem rpow_mul_incrementSize_le {S β r : ℝ} {a x x' : E} (hσ2 : σ ≤ 2) (hβ : 0 ≤ β)
    (hr : 0 < r) (ha : ‖a‖ + 16 * r ≤ 3 / 4)
    (hS : ∀ x₀ ∈ ball (0 : E) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
      (3 / 4 - ‖x₀‖) ^ β * incrementSize σ u x x₀ ≤ S * ‖x - x₀‖ ^ α)
    (hx : x ∈ ball a (r / 2)) (hx' : x' ∈ ball a (r / 2)) :
    r ^ β * incrementSize σ u x x' ≤ S * ‖x - x'‖ ^ α := by
  rw [mem_ball, dist_eq_norm] at hx hx'
  have h1 : ‖x'‖ ≤ ‖a‖ + r / 2 := by linarith [norm_sub_norm_le x' a]
  have h2 : ‖x - x'‖ ≤ r := by
    have := norm_sub_le (x - a) (x' - a)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  refine le_trans ?_ (hS x' (mem_ball_zero_iff.2 (by linarith)) x (by linarith))
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le (by linarith) hβ)
    (incrementSize_nonneg hσ2 u x x')

/-- **The weighted estimate of the increments**: `s^{σ+α} Θ(x, x₀) ≤ C (A + F) |x − x₀|^α` with
`s = 3/4 − |x₀|`, for `|x − x₀| ≤ s/8`. -/
theorem exists_incrementSize_weighted_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → IsPointwiseConcaveSol σ k f (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
          incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α) →
        ∀ x₀ ∈ ball (0 : E) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
          (3 / 4 - ‖x₀‖) ^ (σ + α) * incrementSize σ u x x₀ ≤ C * (A + F) * ‖x - x₀‖ ^ α := by
  obtain ⟨γ, hγ, hunit⟩ := exists_incrementSize_le_unit (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨γ, hγ, fun α hα hα1 hαγ hασ₀ ↦ ?_⟩
  obtain ⟨C₁, κ₀, hC₁, hκ₀, hκ₀1, hunit⟩ := hunit α hα hα1 hαγ hασ₀ (1 / 16384) (by norm_num)
  obtain ⟨C₃, hC₃, hthird⟩ := exists_abs_fwdDiff_three_le_of_incrementSize_le (d := d) hd hσ₀ hα1
  set δ : ℝ := κ₀ / 81920 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C₄, hC₄, hint⟩ := exists_secondDiffSize_le (d := d) hd hσ₀ hα hα1
    (div_pos hδ0 hC₃) (by norm_num : (0 : ℝ) < 1 / 48)
  refine ⟨2 * (4096 * C₁ + 20480 / κ₀ * (δ + C₄)), by positivity,
    fun σ hσ hσ2 k f u A F hF hk hsol huA huh hf1 hf2 ⟨T₀, hT₀⟩ ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  have hsz := secondDiffSize_nonneg (d := d) hσ2.le u
  have hΘ0 := incrementSize_nonneg (d := d) hσ2.le u
  have hsub : ∀ (a : E) (r : ℝ), 0 < r → ‖a‖ + 16 * r ≤ 3 / 4 → ball a r ⊆ ball 0 1 :=
    fun a r hr h y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le y a]
  -- the scaled solution
  have hscale : ∀ (S : ℝ) (a : E) (r : ℝ), 0 < r → ‖a‖ + 16 * r ≤ 3 / 4 →
      (∀ x₀ ∈ ball (0 : E) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
        (3 / 4 - ‖x₀‖) ^ (σ + α) * incrementSize σ u x x₀ ≤ S * ‖x - x₀‖ ^ α) →
      IsPointwiseConcaveSol σ (fun i y ↦ r ^ ((d : ℝ) + σ) * k i (r • y))
        (fun i z ↦ r ^ σ * f i (a + r • z)) (ball 0 (1 / 2)) (fun z ↦ u (a + r • z)) ∧ _ :=
    fun S a r hr har hS ↦ ⟨hsol.comp_affine hr fun z hz ↦ hsub a r hr har (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have := mem_ball_zero_iff.1 hz
      nlinarith), scaled_data (T := S) hσ' hα hA hF hr (by linarith [norm_nonneg a])
        (hsub a r hr har) huh (fun x hx x' hx' ↦ rpow_mul_incrementSize_le hσ2.le (by linarith) hr
          har hS hx hx') hf1 hf2⟩
  have hcont : ∀ (a : E) (r : ℝ), Continuous fun z ↦ u (a + r • z) := fun a r ↦ by fun_prop
  -- the size of the second differences
  have hsize : ∀ (S : ℝ) (a : E) (r : ℝ), 0 ≤ S → 0 < r → ‖a‖ + 16 * r ≤ 3 / 4 →
      (∀ x₀ ∈ ball (0 : E) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
        (3 / 4 - ‖x₀‖) ^ (σ + α) * incrementSize σ u x x₀ ≤ S * ‖x - x₀‖ ^ α) →
      r ^ σ * secondDiffSize σ u a ≤ δ * (A + S) + C₄ * A := fun S a r hS0 hr har hS ↦ by
    obtain ⟨h1, h2, h3, -, -⟩ := hscale S a r hr har hS
    have h4 := hthird σ hσ hσ2 α A S _ hα.le le_rfl hA hS0 (hcont a r) h2 h1.integrable h3
    have h5 := (hint σ hσ hσ2 (fun z ↦ u (a + r • z)) 0 A (C₃ * (A + S)) hA (by positivity)
      (hcont a r).aestronglyMeasurable (fun y ↦ huA _) fun y hy z hz ↦
        h4 y (by linarith) z (ball_subset_ball (by norm_num) hz)).2
    rw [secondDiffSize_comp_affine σ u a hr, smul_zero, add_zero] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp
  -- absorption
  let X : Set (E × E) := {p | p.1 ∈ ball (0 : E) (3 / 4) ∧ p.2 ≠ p.1 ∧
    ‖p.2 - p.1‖ ≤ (3 / 4 - ‖p.1‖) / 8}
  let w : E × E → ℝ := fun p ↦
    (3 / 4 - ‖p.1‖) ^ (σ + α) * incrementSize σ u p.2 p.1 / ‖p.2 - p.1‖ ^ α
  have hpos : ∀ p ∈ X, 0 < ‖p.2 - p.1‖ ∧ 0 < ‖p.2 - p.1‖ ^ α ∧ 0 < 3 / 4 - ‖p.1‖ := fun p hp ↦
    have h1 : 0 < ‖p.2 - p.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hp.2.1)
    ⟨h1, Real.rpow_pos_of_pos h1 _, by linarith [mem_ball_zero_iff.1 hp.1]⟩
  have habs := le_div_of_forall_le_mul_add (s := X) (a := w) (θ := 1 / 2) (S₀ := |T₀|)
    (b := (4096 * C₁ + 20480 / κ₀ * (δ + C₄)) * (A + F)) (by norm_num) (fun p hp ↦ ?_)
    fun S hS p hp ↦ ?_
  · intro x₀ hx₀ x hx
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [incrementSize, Real.zero_rpow hα.ne']
    have hp : (x₀, x) ∈ X := ⟨hx₀, hne, hx⟩
    have h1 := habs _ hp
    rw [div_le_iff₀ (hpos _ hp).2.1] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  · obtain ⟨h1, h2, h3⟩ := hpos p hp
    have h4 := hp.2.2
    have hp1 := mem_ball_zero_iff.1 hp.1
    rw [div_le_iff₀ h2]
    have h5 : (3 / 4 - ‖p.1‖) ^ (σ + α) ≤ 1 :=
      Real.rpow_le_one h3.le (by linarith [norm_nonneg p.1]) (by linarith)
    calc _ ≤ 1 * incrementSize σ u p.2 p.1 := mul_le_mul_of_nonneg_right h5 (hΘ0 _ _)
      _ ≤ T₀ * ‖p.2 - p.1‖ ^ α := by
          rw [one_mul]
          refine hT₀ _ (mem_ball_zero_iff.2 ?_) _ hp.1
          linarith [norm_sub_norm_le p.2 p.1]
      _ ≤ |T₀| * ‖p.2 - p.1‖ ^ α := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
  · obtain ⟨h1, h2, h3⟩ := hpos p hp
    obtain ⟨a, x⟩ := p
    simp only at h1 h2 h3
    have hxa : ‖x - a‖ ≤ (3 / 4 - ‖a‖) / 8 := hp.2.2
    have hw0 : 0 ≤ w (a, x) := by
      have := hΘ0 x a
      simp only [w]
      positivity
    have hS0 : 0 ≤ S := hw0.trans (hS _ hp)
    have hS' : ∀ x₀ ∈ ball (0 : E) (3 / 4), ∀ x, ‖x - x₀‖ ≤ (3 / 4 - ‖x₀‖) / 8 →
        (3 / 4 - ‖x₀‖) ^ (σ + α) * incrementSize σ u x x₀ ≤ S * ‖x - x₀‖ ^ α := by
      intro x₀ hx₀ x hx
      rcases eq_or_ne x x₀ with rfl | hne
      · simp [incrementSize, Real.zero_rpow hα.ne']
      have hq : (x₀, x) ∈ X := ⟨hx₀, hne, hx⟩
      have h4 := hS _ hq
      rwa [div_le_iff₀ (hpos _ hq).2.1] at h4
    set r : ℝ := (3 / 4 - ‖a‖) / 16 with hr
    have hr0 : 0 < r := by positivity
    have hr16 : 3 / 4 - ‖a‖ = 16 * r := by rw [hr]; ring
    have hrσα : 0 < r ^ (σ + α) := Real.rpow_pos_of_pos hr0 _
    have hsr : (3 / 4 - ‖a‖) ^ (σ + α) ≤ 4096 * r ^ (σ + α) := by
      rw [hr16, Real.mul_rpow (by norm_num) hr0.le]
      refine mul_le_mul_of_nonneg_right ?_ hrσα.le
      calc (16 : ℝ) ^ (σ + α) ≤ 16 ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4096 := by norm_num
    -- it suffices to bound the increment at the scale `r`
    suffices h : r ^ (σ + α) * incrementSize σ u x a ≤
        (S / 8192 + (C₁ + 5 / κ₀ * (δ + C₄)) * (A + F)) * ‖x - a‖ ^ α by
      change (3 / 4 - ‖a‖) ^ (σ + α) * incrementSize σ u x a / ‖x - a‖ ^ α ≤ _
      rw [div_le_iff₀ h2]
      calc _ ≤ 4096 * r ^ (σ + α) * incrementSize σ u x a :=
            mul_le_mul_of_nonneg_right hsr (hΘ0 _ _)
        _ ≤ 4096 * ((S / 8192 + (C₁ + 5 / κ₀ * (δ + C₄)) * (A + F)) * ‖x - a‖ ^ α) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by ring
    rcases le_or_gt ‖x - a‖ (κ₀ * r) with hnear | hfar
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hscale S a r hr0 (by linarith) hS'
      have g6 := hunit σ hσ hσ2 _ _ _ A F S hA hF hS0 (fun i ↦ (hk i).comp_smul hr0) g1
        (hcont a r) ⟨A, fun y ↦ huA _⟩ g2 g3 g4 g5 (r⁻¹ • (x - a)) (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr0]
          linarith)
      rw [incrementSize_comp_affine σ u a hr0, smul_inv_smul₀ hr0.ne', add_sub_cancel, smul_zero,
        add_zero, norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
        (norm_nonneg _), Real.inv_rpow hr0.le] at g6
      have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr0 _
      have g7 := mul_le_mul_of_nonneg_left g6 hrα.le
      calc _ = r ^ α * (r ^ σ * incrementSize σ u x a) := by rw [Real.rpow_add hr0]; ring
        _ ≤ _ := g7
        _ = (1 / 16384 * S + C₁ * (A + F)) * ‖x - a‖ ^ α := by field_simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ h2.le
            have : 0 ≤ 5 / κ₀ * (δ + C₄) * (A + F) := by positivity
            linarith
    · set Y : ℝ := δ * (A + S) + C₄ * A
      have hY : 0 ≤ Y := by positivity
      have hx1 : ‖x‖ ≤ ‖a‖ + 2 * r := by linarith [norm_sub_norm_le x a]
      have g1 := hsize S a r hS0 hr0 (by linarith) hS'
      have g2 := hsize S x (r / 2) hS0 (by positivity) (by linarith) hS'
      have g3 : r ^ σ ≤ 4 * (r / 2) ^ σ := by
        rw [Real.div_rpow hr0.le two_pos.le, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
        calc (2 : ℝ) ^ σ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hσ2.le
          _ = 4 := by norm_num
      have g4 : r ^ σ * incrementSize σ u x a ≤ 5 * Y := by
        have g5 := incrementSize_le_add (u := u) hσ2.le
          (hsol.integrable x (mem_ball_zero_iff.2 (by linarith)))
          (hsol.integrable a (mem_ball_zero_iff.2 (by linarith)))
        have g6 := mul_le_mul_of_nonneg_left g5 (Real.rpow_nonneg hr0.le σ)
        have g7 := mul_le_mul_of_nonneg_right g3 (hsz x)
        linarith
      have g8 : r ^ α ≤ κ₀⁻¹ * ‖x - a‖ ^ α := by
        have g9 : κ₀ ≤ κ₀ ^ α := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hκ₀ (by linarith) hα1.le
        have g10 := Real.rpow_le_rpow (by positivity) hfar.le hα.le
        rw [Real.mul_rpow hκ₀.le hr0.le] at g10
        rw [le_inv_mul_iff₀ hκ₀]
        exact (mul_le_mul_of_nonneg_right g9 (Real.rpow_nonneg hr0.le _)).trans g10
      calc _ = r ^ α * (r ^ σ * incrementSize σ u x a) := by rw [Real.rpow_add hr0]; ring
        _ ≤ κ₀⁻¹ * ‖x - a‖ ^ α * (5 * Y) := mul_le_mul g8 g4
            (mul_nonneg (Real.rpow_nonneg hr0.le _) (hΘ0 _ _)) (by positivity)
        _ = (S / 16384 + 5 / κ₀ * (δ + C₄) * A) * ‖x - a‖ ^ α := by
            simp only [Y, hδ]
            field_simp
            ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ h2.le
            have g11 : 0 ≤ 5 / κ₀ * (δ + C₄) * F + C₁ * (A + F) := by positivity
            linarith

/-- **The a priori estimate of the nonlocal Evans–Krylov theorem.** Let `u` solve
`inf_i (∫ δ(u, x, y) k_i(y) dy + f_i(x)) = 0` in `B_1`, with kernels comparable to
`(2 − σ) |y|^{−d−σ}` and without any regularity, and `f_i` Lipschitz continuous and semiconcave with
the constant `F`. Let `|u| ≤ A` and `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ`. If the increments of the
second differences are of the order `|x − x'|^α` in `B_{3/4}`, with a constant which does not enter
the estimate, then `|Δ_h³ u| ≤ C (A + F) |h|^{σ+α}` in `B_{1/2}`, and the size of the second
differences is at most `C (A + F)` there. The constant is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_evansKrylov_apriori (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → IsPointwiseConcaveSol σ k f (ball 0 1) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ x' ∈ ball (0 : E) 1, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball (0 : E) 1, ∀ y, x + y ∈ ball (0 : E) 1 → x - y ∈ ball (0 : E) 1 →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
          incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α) →
        ∀ x ∈ ball (0 : E) (1 / 2), secondDiffSize σ u x ≤ C * (A + F) ∧
          ∀ h : E, |Δ_[h]^[3] u x| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ, hγ, hw⟩ := exists_incrementSize_weighted_le (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨γ, hγ, fun α hα hα1 hαγ hασ₀ ↦ ?_⟩
  obtain ⟨C₁, hC₁, hw⟩ := hw α hα hα1 hαγ hασ₀
  obtain ⟨C₃, hC₃, hthird⟩ := exists_abs_fwdDiff_three_le_of_incrementSize_le (d := d) hd hσ₀ hα1
  obtain ⟨C₄, hC₄, hint⟩ := exists_secondDiffSize_le (d := d) hd hσ₀ hα hα1 one_pos
    (by norm_num : (0 : ℝ) < 1 / 48)
  set C₅ : ℝ := C₃ * (1 + C₁)
  have hC₅ : 0 < C₅ := by positivity
  refine ⟨262144 * (C₅ + C₄) + 8 * (1 + (1 / 1536)⁻¹) ^ 3, by positivity,
    fun σ hσ hσ2 k f u A F hF hk hsol huA huh hf1 hf2 hT x hx ↦ ?_⟩
  have hw := hw σ hσ hσ2 k f u A F hF hk hsol huA huh hf1 hf2 hT
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hu : Continuous u := continuous_of_abs_sub_le_rpow hα huh
  have hr : (0 : ℝ) < 1 / 64 := by norm_num
  rw [mem_ball_zero_iff] at hx
  have hsub : ball x (1 / 64) ⊆ ball (0 : E) 1 := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    linarith [norm_sub_norm_le y x]
  obtain ⟨h2, h3, -, -⟩ := scaled_data (T := C₁ * (A + F)) hσ' hα hA hF hr (by norm_num) hsub huh
    (fun y hy y' hy' ↦ rpow_mul_incrementSize_le hσ2.le (by linarith) hr (by linarith) hw hy hy')
    hf1 hf2
  have hc : Continuous fun z ↦ u (x + (1 / 64 : ℝ) • z) := by fun_prop
  have h1 := hsol.comp_affine (Ω' := ball 0 (1 / 2)) hr fun z hz ↦ hsub (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    linarith [mem_ball_zero_iff.1 hz])
  have h4 := hthird σ hσ hσ2 α A (C₁ * (A + F)) _ hα.le le_rfl hA (by positivity) hc h2
    h1.integrable h3
  have h5 : C₃ * (A + C₁ * (A + F)) ≤ C₅ * (A + F) := by
    have : 0 ≤ C₃ * F := by positivity
    simp only [C₅]
    linarith
  replace h4 : ∀ h : E, ‖h‖ < 1 / 24 → ∀ y ∈ ball (0 : E) (1 / 4),
      |Δ_[h]^[3] (fun z ↦ u (x + (1 / 64 : ℝ) • z)) y| ≤ C₅ * (A + F) * ‖h‖ ^ (σ + α) :=
    fun h hh y hy ↦ (h4 h hh y hy).trans
      (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (norm_nonneg _) _))
  set c₆ : ℝ := (1 + (1 / 1536 : ℝ)⁻¹) ^ 3
  have hc₆ : 0 < c₆ := by positivity
  constructor
  · have h6 := (hint σ hσ hσ2 (fun z ↦ u (x + (1 / 64 : ℝ) • z)) 0 A (C₅ * (A + F)) hA
      (by positivity) hc.aestronglyMeasurable (fun y ↦ huA _) fun y hy z hz ↦
        h4 y (by linarith) z (ball_subset_ball (by norm_num) hz)).2
    rw [secondDiffSize_comp_affine σ u x hr, smul_zero, add_zero, one_mul] at h6
    have h7 : (1 / 4096 : ℝ) ≤ (1 / 64) ^ σ := by
      calc (1 / 4096 : ℝ) = (1 / 64) ^ (2 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr (by norm_num) hσ2.le
    have h8 := mul_le_mul_of_nonneg_right h7 (secondDiffSize_nonneg (d := d) hσ2.le u x)
    have h9 : 0 ≤ 4096 * C₄ * F + 8 * c₆ * (A + F) + 258048 * (C₅ + C₄) * (A + F) := by positivity
    linarith
  · intro h
    have hhσ := Real.rpow_nonneg (norm_nonneg h) (σ + α)
    rcases lt_or_ge ‖h‖ (1 / 1536) with hh | hh
    · have hn : ‖(64 : ℝ) • h‖ = 64 * ‖h‖ := by rw [norm_smul, Real.norm_ofNat]
      have h6 := h4 ((64 : ℝ) • h) (by rw [hn]; linarith) 0 (mem_ball_self (by norm_num))
      rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_smul, hn,
        show (1 / 64 : ℝ) * 64 = 1 by norm_num, one_smul] at h6
      have h7 : (64 * ‖h‖) ^ (σ + α) ≤ 262144 * ‖h‖ ^ (σ + α) := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg h)]
        refine mul_le_mul_of_nonneg_right ?_ hhσ
        calc (64 : ℝ) ^ (σ + α) ≤ 64 ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 262144 := by norm_num
      have h8 : 0 ≤ (262144 * C₄ + 8 * c₆) * (A + F) * ‖h‖ ^ (σ + α) := by positivity
      calc _ ≤ _ := h6
        _ ≤ C₅ * (A + F) * (262144 * ‖h‖ ^ (σ + α)) := by gcongr
        _ ≤ _ := by linarith
    · refine (abs_fwdDiff_three_le_of_le (β := σ + α) huA (by norm_num) (by linarith)
        (by linarith) hh x).trans ?_
      have h8 : 0 ≤ (262144 * (C₅ + C₄) * (A + F) + 8 * c₆ * F) * ‖h‖ ^ (σ + α) := by positivity
      change 8 * A * c₆ * _ ≤ _
      linarith

/-- **The a priori estimate at the centre of a ball** `B(a, r)`, `r ≤ 1`: the increments of the
second differences, the size of the second differences, and the third differences. -/
theorem exists_evansKrylov_apriori_ball (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ α : ℝ, 0 < α → α < 1 → α < γ → α ≤ σ₀ / 2 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      ∀ (k f : ι → E → ℝ) (u : E → ℝ) (A F : ℝ) (a : E), 0 ≤ F →
        (∀ i, IsJumpKernel σ lam Lam (k i)) → IsPointwiseConcaveSol σ k f (ball a r) u →
        (∀ x, |u x| ≤ A) → (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
        (∀ i, ∀ x ∈ ball a r, ∀ x' ∈ ball a r, |f i x - f i x'| ≤ F * ‖x - x'‖) →
        (∀ i, ∀ x ∈ ball a r, ∀ y, x + y ∈ ball a r → x - y ∈ ball a r →
          secondDiff (f i) x y ≤ F * ‖y‖ ^ 2) →
        (∃ T₀, ∀ x ∈ ball a (3 / 4 * r), ∀ x' ∈ ball a (3 / 4 * r),
          incrementSize σ u x x' ≤ T₀ * ‖x - x'‖ ^ α) →
        (∀ x, ‖x - a‖ ≤ 3 / 32 * r → incrementSize σ u x a ≤ C * (A + F) * ‖x - a‖ ^ α) ∧
          secondDiffSize σ u a ≤ C * (A + F) ∧
          ∀ h : E, |Δ_[h]^[3] u a| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_incrementSize_weighted_le (ι := ι) (d := d) hd hl hlL hσ₀
  obtain ⟨γ₂, hγ₂, hap⟩ := exists_evansKrylov_apriori (ι := ι) (d := d) hd hl hlL hσ₀
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun α hα hα1 hαγ hασ₀ r hr hr1 ↦ ?_⟩
  obtain ⟨C₁, hC₁, hw⟩ := hw α hα hα1 (hαγ.trans_le (min_le_left _ _)) hασ₀
  obtain ⟨C₂, hC₂, hap⟩ := hap α hα hα1 (hαγ.trans_le (min_le_right _ _)) hασ₀
  refine ⟨(4 * C₁ + C₂) * (r ^ 3)⁻¹, by positivity,
    fun σ hσ hσ2 k f u A F a hF hk hsol huA huh hf1 hf2 ⟨T₀, hT⟩ ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  have hmem : ∀ s : ℝ, ∀ z ∈ ball (0 : E) s, a + r • z ∈ ball a (s * r) := fun s z hz ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hz) hr
  have hmem1 : ∀ z ∈ ball (0 : E) 1, a + r • z ∈ ball a r := fun z hz ↦ by
    simpa using hmem 1 z hz
  have hn : ∀ x y : E, ‖(a + r • x) - (a + r • y)‖ = r * ‖x - y‖ := fun x y ↦ by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  have hrσ0 : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have hrα0 : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  -- the data in the unit ball
  have g1 := hsol.comp_affine (Ω' := ball 0 1) hr hmem1
  obtain ⟨g2, g3, g4⟩ := concave_data_comp_affine hσ0.le hα.le hA hF hr hr1 huh hf1 hf2
  have g5 : ∃ T₀, ∀ x ∈ ball (0 : E) (3 / 4), ∀ x' ∈ ball (0 : E) (3 / 4),
      incrementSize σ (fun z ↦ u (a + r • z)) x x' ≤ T₀ * ‖x - x'‖ ^ α := by
    refine ⟨r ^ σ * (T₀ * r ^ α), fun x hx x' hx' ↦ ?_⟩
    have h1 := hT _ (hmem _ x hx) _ (hmem _ x' hx')
    rw [hn, Real.mul_rpow hr.le (norm_nonneg _)] at h1
    rw [incrementSize_comp_affine σ u a hr]
    calc _ ≤ r ^ σ * (T₀ * (r ^ α * ‖x - x'‖ ^ α)) := by gcongr
      _ = _ := by ring
  have hk' := fun i ↦ (hk i).comp_smul hr
  have h1 := hw σ hσ hσ2 _ _ _ A F hF hk' g1 (fun x ↦ huA _) g2 g3 g4 g5 0
    (mem_ball_self (by norm_num))
  obtain ⟨h2, h3⟩ := hap σ hσ hσ2 _ _ _ A F hF hk' g1 (fun x ↦ huA _) g2 g3 g4 g5 0
    (mem_ball_self (by norm_num))
  -- back to the ball `B(a, r)`
  have hr3 : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → (r ^ s)⁻¹ ≤ (r ^ 3)⁻¹ := fun s _ hs3 ↦ by
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by exact_mod_cast hs3)
  have hAF : 0 ≤ A + F := by positivity
  refine ⟨fun x hx ↦ ?_, ?_, fun h ↦ ?_⟩
  · have hxa : a + r • (r⁻¹ • (x - a)) = x := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    have hnz : ‖r⁻¹ • (x - a)‖ = r⁻¹ * ‖x - a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h4 := h1 (r⁻¹ • (x - a)) (by
      rw [sub_zero, hnz, norm_zero, inv_mul_le_iff₀ hr]
      linarith)
    rw [incrementSize_comp_affine σ u a hr, hxa, smul_zero, add_zero, sub_zero, norm_zero, sub_zero,
      hnz, Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hr.le] at h4
    have h5 : (1 / 4 : ℝ) ≤ (3 / 4) ^ (σ + α) := by
      calc (1 / 4 : ℝ) ≤ (3 / 4) ^ (3 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hΘ := incrementSize_nonneg (d := d) hσ2.le u x a
    have h6 := (mul_le_mul_of_nonneg_right h5 (mul_nonneg hrσ0.le hΘ)).trans h4
    have h7 : incrementSize σ u x a ≤
        4 * C₁ * (A + F) * ‖x - a‖ ^ α * (r ^ (σ + α))⁻¹ := by
      rw [Real.rpow_add hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h10 := mul_le_mul_of_nonneg_left h6 hrα0.le
      have h11 : r ^ α * (C₁ * (A + F) * ((r ^ α)⁻¹ * ‖x - a‖ ^ α)) =
          C₁ * (A + F) * ‖x - a‖ ^ α := by field_simp
      rw [h11] at h10
      linarith
    have h8 := mul_le_mul_of_nonneg_left (hr3 (σ + α) (by linarith) (by linarith))
      (by positivity : 0 ≤ 4 * C₁ * (A + F) * ‖x - a‖ ^ α)
    have h9 : 0 ≤ C₂ * (r ^ 3)⁻¹ * (A + F) * ‖x - a‖ ^ α := by positivity
    linarith
  · rw [secondDiffSize_comp_affine σ u a hr, smul_zero, add_zero, ← le_inv_mul_iff₀ hrσ0] at h2
    have h4 := mul_le_mul_of_nonneg_right (hr3 σ hσ0.le (by linarith))
      (by positivity : 0 ≤ C₂ * (A + F))
    have h5 : 0 ≤ 4 * C₁ * (r ^ 3)⁻¹ * (A + F) := by positivity
    linarith
  · have h4 := h3 (r⁻¹ • h)
    rw [fwdDiff_iter_comp_affine, smul_zero, add_zero, smul_inv_smul₀ hr.ne', norm_smul,
      Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow hr.le] at h4
    have h5 := mul_le_mul_of_nonneg_right (hr3 (σ + α) (by linarith) (by linarith))
      (by positivity : 0 ≤ C₂ * (A + F) * ‖h‖ ^ (σ + α))
    have h6 : 0 ≤ 4 * C₁ * (r ^ 3)⁻¹ * (A + F) * ‖h‖ ^ (σ + α) := by positivity
    linarith

end EllipticRegularity
