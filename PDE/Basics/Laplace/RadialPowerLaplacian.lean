import PDE.Basics.Laplace.LiouvilleHarmonic

/-!
# Laplacian of radial powers

`Δ ‖x‖^p = p (p + n − 2) ‖x‖^{p−2}` on `ℝⁿ \ {0}`. Consequently `‖x‖^p` is subharmonic on
`ℝⁿ \ {0}` iff `p (p + n − 2) ≥ 0` and superharmonic iff `p (p + n − 2) ≤ 0`.
-/

open Set Heat Real Filter
open scoped Topology

namespace Laplace

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- `Δ ‖x‖^p = p (p + n − 2) ‖x‖^{p−2}` for `x ≠ 0`. -/
theorem laplacian_norm_rpow (p : ℝ) {x : E n} (hx : x ≠ 0) :
    laplacian (fun y : E n => ‖y‖ ^ p) x = p * (p + n - 2) * ‖x‖ ^ (p - 2) := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  -- The radial coefficient g(r) = p * r^(p - 2)
  set g : ℝ → ℝ := fun r => p * r ^ (p - 2)
  -- Gradient of ‖·‖^p agrees with g(‖·‖) • (·) near x
  have hgrad_eq : gradient (fun y : E n => ‖y‖ ^ p) =ᶠ[𝓝 x]
      fun y : E n => g ‖y‖ • y := by
    filter_upwards [IsOpen.mem_nhds isOpen_ne hx] with y hy
    have hy' : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy
    rw [(hasGradientAt_comp_norm hy
      (hasDerivAt_rpow_const (Or.inl hy'.ne'))).gradient]
    show (p * ‖y‖ ^ (p - 1) / ‖y‖) • y = g ‖y‖ • y
    congr 1; simp only [g, mul_div_assoc]; congr 1
    have h := rpow_sub hy' (p - 1) 1; rw [rpow_one] at h; rw [← h]; congr 1; ring
  -- HasDerivAt for g at ‖x‖
  have hg_deriv : HasDerivAt g (p * ((p - 2) * ‖x‖ ^ ((p - 2) - 1))) ‖x‖ :=
    (hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul p
  -- FDeriv of the radial vector field
  have hF := hasFDerivAt_radial_field hx hg_deriv
  -- Compute the laplacian as trace
  unfold Heat.laplacian Heat.div_field
  rw [EventuallyEq.fderiv_eq hgrad_eq, hF.fderiv, trace_radial_field_deriv]
  -- Arithmetic simplification
  simp only [g]
  have h_rpow : ‖x‖ ^ ((p - 2) - 1) * ‖x‖ = ‖x‖ ^ (p - 2) := by
    rw [← rpow_add_one hr.ne']; congr 1; ring
  field_simp
  rw [show (p - 2) * ‖x‖ ^ (p - 2 - 1) * ‖x‖ = (p - 2) * (‖x‖ ^ (p - 2 - 1) * ‖x‖) from
    by ring]
  rw [h_rpow]
  ring

theorem contDiffAt_norm_rpow (p : ℝ) {x : E n} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E n => ‖y‖ ^ p) x :=
  ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).of_le le_top

/-- `‖x‖^p` is subharmonic on `ℝⁿ \ {0}` iff `p (p + n − 2) ≥ 0`. -/
theorem subharmonic_norm_rpow_iff (hn : 0 < n) (p : ℝ) :
    (∀ x : E n, x ≠ 0 → 0 ≤ laplacian (fun y : E n => ‖y‖ ^ p) x) ↔ 0 ≤ p * (p + n - 2) := by
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E n)
    have h1 := h x₀ hx₀
    rw [laplacian_norm_rpow p hx₀] at h1
    exact nonneg_of_mul_nonneg_left h1 (rpow_pos_of_pos (norm_pos_iff.mpr hx₀) _)
  · intro h x hx
    rw [laplacian_norm_rpow p hx]
    exact mul_nonneg h (rpow_nonneg (norm_nonneg x) _)

/-- `‖x‖^p` is superharmonic on `ℝⁿ \ {0}` iff `p (p + n − 2) ≤ 0`. -/
theorem superharmonic_norm_rpow_iff (hn : 0 < n) (p : ℝ) :
    (∀ x : E n, x ≠ 0 → laplacian (fun y : E n => ‖y‖ ^ p) x ≤ 0) ↔ p * (p + n - 2) ≤ 0 := by
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E n)
    have h1 := h x₀ hx₀
    rw [laplacian_norm_rpow p hx₀] at h1
    exact nonpos_of_mul_nonpos_left h1 (rpow_pos_of_pos (norm_pos_iff.mpr hx₀) _)
  · intro h x hx
    rw [laplacian_norm_rpow p hx]
    exact mul_nonpos_of_nonpos_of_nonneg h (rpow_nonneg (norm_nonneg x) _)

end Laplace
