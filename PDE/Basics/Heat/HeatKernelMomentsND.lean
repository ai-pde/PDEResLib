import PDE.Basics.Heat.HeatKernelConvolutionDecay
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Moments of the `n`-dimensional heat kernel

By the scaling `y = √t z`, `Φ(√t z, t) = t^{−n/2} Φ(z, 1)`, so for `p ≥ 0`
`∫_{ℝⁿ} Φ(y,t) |y|^p dy = t^{p/2} ∫_{ℝⁿ} Φ(z,1) |z|^p dz = C(n,p) t^{p/2}`,
with `C(n,p) < ∞` a Gaussian moment.
-/

open MeasureTheory Filter Topology Set

namespace Heat

variable {n : ℕ}

/-- The Gaussian moment `∫ Φ(z,1) |z|^p dz` is finite (integrability). -/
theorem integrable_heatKernelND_mul_norm_rpow {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) {p : ℝ}
    (hp : 0 ≤ p) : Integrable (fun z : E n => heatKernelND α z t * ‖z‖ ^ p) := by
  -- Factor out the constant prefactor
  have h_eq : (fun z : E n => heatKernelND α z t * ‖z‖ ^ p) =
      (1 / (Real.sqrt (4 * Real.pi * α * t)) ^ n) •
      (fun z : E n => ‖z‖ ^ p * Real.exp (-‖z‖ ^ 2 / (4 * α * t))) := by
    ext z; simp only [heatKernelND, Pi.smul_apply, smul_eq_mul]; ring
  rw [h_eq]; apply Integrable.smul
  -- Reduce to: Integrable (fun z : E n => ‖z‖^p * exp(-‖z‖²/(4αt)))
  by_cases hn : n = 0
  · -- E 0 is a subsingleton
    subst hn
    have h0 : ∀ z : E 0, z = 0 := fun z => Subsingleton.elim z 0
    have : (fun z : E 0 => ‖z‖ ^ p * Real.exp (-‖z‖ ^ 2 / (4 * α * t))) =
        fun _ => (0 : ℝ) ^ p * Real.exp 0 := by
      ext z; rw [h0 z, norm_zero, show (0 : ℝ) ^ 2 = 0 from by norm_num,
        show -(0 : ℝ) / (4 * α * t) = 0 from by ring]
    rw [this]; exact integrable_const _
  · -- n ≥ 1: use integrable_fun_norm_addHaar to reduce to 1D
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    -- Rewrite exponent to match integrable_rpow_mul_exp_neg_mul_sq form
    have h_rw : (fun z : E n => ‖z‖ ^ p * Real.exp (-‖z‖ ^ 2 / (4 * α * t))) =
        (fun r : ℝ => r ^ p * Real.exp (-(1 / (4 * α * t)) * r ^ 2)) ∘ (‖·‖) := by
      ext z; congr 1; congr 1
      have : (4 : ℝ) * α * t ≠ 0 := ne_of_gt (by positivity)
      field_simp
    rw [h_rw]
    apply (MeasureTheory.integrable_fun_norm_addHaar volume
      (f := fun r : ℝ => r ^ p * Real.exp (-(1 / (4 * α * t)) * r ^ 2))).mpr
    rw [show Module.finrank ℝ (E n) = n from finrank_euclideanSpace_fin]
    have hb : (0 : ℝ) < 1 / (4 * α * t) := by positivity
    have hs : (-1 : ℝ) < ((n - 1 : ℕ) : ℝ) + p := by
      calc (-1 : ℝ) < 0 := by norm_num
        _ ≤ ((n - 1 : ℕ) : ℝ) + p := by positivity
    exact (integrable_rpow_mul_exp_neg_mul_sq hb hs).integrableOn.congr_fun (fun y hy => by
      simp only [smul_eq_mul, mem_Ioi] at *
      rw [← mul_assoc]; congr 1
      rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy]
    ) measurableSet_Ioi

/-- Pointwise: `Φ(√t·z,t)·‖√t·z‖^p = t^{p/2}/√t^n · Φ(z,1)·‖z‖^p`. -/
private lemma heatKernelND_smul_norm_rpow {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) {p : ℝ}
    (hp : 0 ≤ p) (z : E n) :
    heatKernelND α (Real.sqrt t • z) t * ‖Real.sqrt t • z‖ ^ p =
      (t ^ (p / 2) / Real.sqrt t ^ n) * (heatKernelND α z 1 * ‖z‖ ^ p) := by
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsqrt_pos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h4pa_pos : (0 : ℝ) < 4 * Real.pi * α := by positivity
  simp only [heatKernelND, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn, mul_one]
  -- Key reductions
  have h_sq : (Real.sqrt t * ‖z‖) ^ 2 = t * ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  have h_exp : -(Real.sqrt t * ‖z‖) ^ 2 / (4 * α * t) = -‖z‖ ^ 2 / (4 * α) := by
    rw [h_sq]
    have : (4 : ℝ) * α * t ≠ 0 := by positivity
    field_simp
  have h_sqrt_prod : Real.sqrt (4 * Real.pi * α * t) =
      Real.sqrt (4 * Real.pi * α) * Real.sqrt t := by
    rw [show (4 : ℝ) * Real.pi * α * t = (4 * Real.pi * α) * t from by ring]
    exact Real.sqrt_mul h4pa_pos.le t
  have h_rpow : (Real.sqrt t * ‖z‖) ^ p = t ^ (p / 2) * ‖z‖ ^ p := by
    rw [Real.mul_rpow hsqrt_nn (norm_nonneg z), Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le]
    congr 1; ring
  rw [h_exp, h_sqrt_prod, mul_pow, h_rpow]
  have h1 : Real.sqrt (4 * Real.pi * α) ^ n ≠ 0 := by positivity
  have h2 : Real.sqrt t ^ n ≠ 0 := by positivity
  field_simp

/-- **Scaling of heat-kernel moments**: `∫ Φ(y,t)|y|^p dy = t^{p/2} ∫ Φ(z,1)|z|^p dz`. -/
theorem integral_heatKernelND_mul_norm_rpow (hn : 0 < n) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    {p : ℝ} (hp : 0 ≤ p) :
    ∫ y : E n, heatKernelND α y t * ‖y‖ ^ p
      = t ^ (p / 2) * ∫ z : E n, heatKernelND α z 1 * ‖z‖ ^ p := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt_ne : Real.sqrt t ≠ 0 := hsqrt_pos.ne'
  have hne : (Real.sqrt t ^ n : ℝ) ≠ 0 := pow_ne_zero n hsqrt_ne
  -- Step 1: Change of variables y = √t • z
  have h_smul := Measure.integral_comp_smul_of_nonneg (volume : Measure (E n))
    (fun y => heatKernelND α y t * ‖y‖ ^ p) (Real.sqrt t) (hR := hsqrt_pos.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h_smul
  -- h_smul : ∫ z, f(√t•z) = (√t^n)⁻¹ * ∫ y, f y
  -- Step 2: Apply pointwise identity to simplify the integrand
  simp_rw [heatKernelND_smul_norm_rpow hα ht hp, integral_const_mul] at h_smul
  -- h_smul : (t^(p/2)/√t^n) * I₁ = (√t^n)⁻¹ * I_t
  -- Step 3: Cancel (√t^n)⁻¹ from both sides
  rw [div_eq_mul_inv, mul_comm (t ^ (p / 2)), mul_assoc] at h_smul
  exact (mul_left_cancel₀ (inv_ne_zero hne) h_smul).symm

/-- **Moment bound**: `∫ Φ(y,t)|y|^p dy ≤ C t^{p/2}` with `C = C(n,p,α)`. -/
theorem integral_heatKernelND_mul_norm_rpow_le (hn : 0 < n) {α : ℝ} (hα : 0 < α) {p : ℝ}
    (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∫ y : E n, heatKernelND α y t * ‖y‖ ^ p ≤ C * t ^ (p / 2) :=
  ⟨∫ z : E n, heatKernelND α z 1 * ‖z‖ ^ p, fun t ht =>
    le_of_eq ((integral_heatKernelND_mul_norm_rpow hn hα ht hp).trans (mul_comm _ _))⟩

end Heat
