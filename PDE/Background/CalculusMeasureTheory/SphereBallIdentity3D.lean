import PDE.Basics.Wave.WaveKirchhoff3D
import PDE.Basics.Laplace.GreensIdentities

/-!
# A surface-to-volume identity on spheres in `ℝ³`

For `h ∈ C²(ℝ³)`, a centre `x` and a radius `t > 0`,

  `∫_{∂B(x,t)} h dσ = (1/t) ( 3 ∫_{B(x,t)} h dy + ∫_{B(x,t)} ⟪∇h(y), y − x⟫ dy )`.

This is the divergence theorem for the vector field `y ↦ h(y)(y − x)` on the ball, whose divergence
is `3h + ⟪∇h, y − x⟫`, and whose flux through the sphere is `t · h` (the outward normal is `(y−x)/t`).
We prove it without the divergence theorem, by polar coordinates: with the spherical mean
`m(r) = ∫_{S²} h(x + rω) dσ(ω)` one has `∫_{∂B(x,r)} h = r² m(r)`,
`∫_{∂B(x,r)} ⟪∇h, y − x⟫ = r³ m'(r)`, and `(r³ m(r))' = 3r² m(r) + r³ m'(r)`; integrating over
`(0, t)` and using `∫_{B(x,t)} f = ∫_0^t ∫_{∂B(x,r)} f dσ dr` gives the identity.

Consequence (`SphereIntegral.abs_integral_sphere_le`):
`|∫_{∂B(x,t)} h dσ| ≤ (3/t) ∫_{B(x,t)} |h| + ∫_{B(x,t)} ‖∇h‖`, the surface-to-volume estimate used
for `L¹`-type decay bounds of Kirchhoff's formula.
-/

open Real MeasureTheory InnerProductSpace Metric Set
open scoped RealInnerProductSpace

namespace SphereIntegral

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The gradient of a `C¹` function on `ℝ³` is continuous. -/
lemma continuous_gradient_of_contDiff {h : E3 → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (gradient h) := by
  have hf : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  show Continuous fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ h y)
  exact (LinearIsometryEquiv.continuous _).comp hf

/-- **Sphere-to-ball identity**: for `h ∈ C²` and `t > 0`,
`∫_{∂B(x,t)} h dσ = (1/t) (3 ∫_{B(x,t)} h + ∫_{B(x,t)} ⟪∇h(y), y − x⟫ dy)`. -/
theorem integral_sphere_eq_ball {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (x : E3) {t : ℝ}
    (ht : 0 < t) :
    ∫ y in sphere x t, h y ∂surfaceArea
      = (1 / t) * (3 * (∫ y in closedBall x t, h y)
          + ∫ y in closedBall x t, ⟪gradient h y, y - x⟫) := by
  -- the spherical mean `m` and its derivative
  set m : ℝ → ℝ := fun r => ∫ ω in sphere (0 : E3) 1, h (x + r • ω) ∂surfaceArea with hm_def
  have hm_eq : ∀ r, m r = (4 * π) * Wave.meanData h x r := by
    intro r
    simp only [hm_def, Wave.meanData]
    field_simp
  have hmean : ContDiff ℝ 2 (fun r => Wave.meanData h x r) := Wave.contDiff_meanData hh x
  have hm_C2 : ContDiff ℝ 2 m := by
    have : m = fun r => (4 * π) * Wave.meanData h x r := funext hm_eq
    rw [this]
    exact contDiff_const.mul hmean
  have hm_diff : Differentiable ℝ m := hm_C2.differentiable (by norm_num)
  have hm'_C1 : ContDiff ℝ 1 (deriv m) := (contDiff_succ_iff_deriv (n := 1) |>.mp hm_C2).2.2
  have hm'_eq : ∀ r, deriv m r
      = ∫ ω in sphere (0 : E3) 1, ⟪gradient h (x + r • ω), ω⟫ ∂surfaceArea := by
    intro r
    have : m = fun r => (4 * π) * Wave.meanData h x r := funext hm_eq
    rw [this, deriv_const_mul _ (hmean.differentiable (by norm_num) r), Wave.deriv_meanData hh x r]
    field_simp
  -- the function `M(r) = r³ m(r)` and its derivative
  set M : ℝ → ℝ := fun r => r ^ 3 * m r with hM_def
  have hM : ∀ r, HasDerivAt M (3 * r ^ 2 * m r + r ^ 3 * deriv m r) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ 3) (↑(3 : ℕ) * r ^ (3 - 1)) r := hasDerivAt_pow 3 r
    have h2 : HasDerivAt m (deriv m r) r := (hm_diff r).hasDerivAt
    have h3 := h1.mul h2
    have hval : (↑(3 : ℕ) : ℝ) * r ^ (3 - 1) * m r + r ^ 3 * deriv m r
        = 3 * r ^ 2 * m r + r ^ 3 * deriv m r := by push_cast; ring
    rw [hval] at h3
    exact h3
  have hM'_cont : Continuous fun r => 3 * r ^ 2 * m r + r ^ 3 * deriv m r :=
    ((continuous_const.mul (continuous_pow 2)).mul hm_C2.continuous).add
      ((continuous_pow 3).mul hm'_C1.continuous)
  -- FTC: `M t = ∫₀ᵗ (3 r² m r + r³ m' r) dr`
  have hFTC : ∫ r in (0 : ℝ)..t, (3 * r ^ 2 * m r + r ^ 3 * deriv m r) = M t - M 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hM r)
      (hM'_cont.intervalIntegrable 0 t)
  have hM0 : M 0 = 0 := by simp [hM_def]
  -- sphere integrals in terms of `m`
  have hsph : ∀ r, 0 < r → ∫ y in sphere x r, h y ∂surfaceArea = r ^ 2 * m r := fun r hr =>
    integral_sphere_change_vars x r hr h
  have hgrad_cont : Continuous (gradient h) := continuous_gradient_of_contDiff (hh.of_le one_le_two)
  have hsph_grad : ∀ r, 0 < r →
      ∫ y in sphere x r, ⟪gradient h y, y - x⟫ ∂surfaceArea = r ^ 3 * deriv m r := by
    intro r hr
    rw [integral_sphere_change_vars x r hr (fun y => ⟪gradient h y, y - x⟫), hm'_eq r]
    have hpt : (fun ω : E3 => ⟪gradient h (x + r • ω), x + r • ω - x⟫)
        = fun ω => r * ⟪gradient h (x + r • ω), ω⟫ := by
      funext ω
      rw [add_sub_cancel_left, real_inner_smul_right]
    rw [hpt, integral_const_mul]
    ring
  -- ball integrals via polar coordinates
  have hint_h : IntegrableOn h (closedBall x t) :=
    hh.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x t)
  have hG_cont : Continuous fun y : E3 => ⟪gradient h y, y - x⟫ :=
    hgrad_cont.inner (continuous_id.sub continuous_const)
  have hint_G : IntegrableOn (fun y : E3 => ⟪gradient h y, y - x⟫) (closedBall x t) :=
    hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall x t)
  have hIoo : ∀ f : ℝ → ℝ, ∫ r in Ioo (0 : ℝ) t, f r = ∫ r in (0 : ℝ)..t, f r := by
    intro f
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  have hball_h : ∫ y in closedBall x t, h y = ∫ r in (0 : ℝ)..t, r ^ 2 * m r := by
    rw [integral_closedBall_polar h x t hint_h,
      setIntegral_congr_fun measurableSet_Ioo (fun r hr => hsph r hr.1), hIoo]
  have hball_G : ∫ y in closedBall x t, ⟪gradient h y, y - x⟫
      = ∫ r in (0 : ℝ)..t, r ^ 3 * deriv m r := by
    rw [integral_closedBall_polar _ x t hint_G,
      setIntegral_congr_fun measurableSet_Ioo (fun r hr => hsph_grad r hr.1), hIoo]
  -- split the FTC integral
  have hi1 : IntervalIntegrable (fun r : ℝ => 3 * r ^ 2 * m r) volume 0 t :=
    ((continuous_const.mul (continuous_pow 2)).mul hm_C2.continuous).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun r : ℝ => r ^ 3 * deriv m r) volume 0 t :=
    ((continuous_pow 3).mul hm'_C1.continuous).intervalIntegrable 0 t
  have hsplit : ∫ r in (0 : ℝ)..t, (3 * r ^ 2 * m r + r ^ 3 * deriv m r)
      = 3 * (∫ r in (0 : ℝ)..t, r ^ 2 * m r) + ∫ r in (0 : ℝ)..t, r ^ 3 * deriv m r := by
    rw [intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    ring
  -- assemble
  rw [hsph t ht, hball_h, hball_G, ← hsplit, hFTC, hM0, sub_zero]
  simp only [hM_def]
  field_simp

/-- **Surface-to-volume estimate**: for `h ∈ C²` and `t > 0`,
`|∫_{∂B(x,t)} h dσ| ≤ (3/t) ∫_{B(x,t)} |h| + ∫_{B(x,t)} ‖∇h‖`. -/
theorem abs_integral_sphere_le {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (x : E3) {t : ℝ}
    (ht : 0 < t) :
    |∫ y in sphere x t, h y ∂surfaceArea|
      ≤ (3 / t) * (∫ y in closedBall x t, |h y|) + ∫ y in closedBall x t, ‖gradient h y‖ := by
  rw [integral_sphere_eq_ball hh x ht]
  have hgrad_cont : Continuous (gradient h) := continuous_gradient_of_contDiff (hh.of_le one_le_two)
  have hG_cont : Continuous fun y : E3 => ⟪gradient h y, y - x⟫ :=
    hgrad_cont.inner (continuous_id.sub continuous_const)
  have h1 : |∫ y in closedBall x t, h y| ≤ ∫ y in closedBall x t, |h y| :=
    abs_integral_le_integral_abs
  have h2 : |∫ y in closedBall x t, ⟪gradient h y, y - x⟫|
      ≤ t * ∫ y in closedBall x t, ‖gradient h y‖ := by
    calc |∫ y in closedBall x t, ⟪gradient h y, y - x⟫|
        ≤ ∫ y in closedBall x t, |⟪gradient h y, y - x⟫| := abs_integral_le_integral_abs
      _ ≤ ∫ y in closedBall x t, ‖gradient h y‖ * t := by
          apply setIntegral_mono_on
          · exact (hG_cont.abs.continuousOn.integrableOn_compact (isCompact_closedBall x t))
          · exact ((hgrad_cont.norm.mul continuous_const).continuousOn.integrableOn_compact
              (isCompact_closedBall x t))
          · exact measurableSet_closedBall
          · intro y hy
            have hyx : ‖y - x‖ ≤ t := by
              rw [mem_closedBall, dist_eq_norm] at hy; exact hy
            calc |⟪gradient h y, y - x⟫| ≤ ‖gradient h y‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖gradient h y‖ * t := mul_le_mul_of_nonneg_left hyx (norm_nonneg _)
      _ = t * ∫ y in closedBall x t, ‖gradient h y‖ := by
          rw [integral_mul_const]; ring
  have hpos : 0 < 1 / t := by positivity
  calc |1 / t * (3 * (∫ y in closedBall x t, h y) + ∫ y in closedBall x t, ⟪gradient h y, y - x⟫)|
      = 1 / t * |3 * (∫ y in closedBall x t, h y) + ∫ y in closedBall x t, ⟪gradient h y, y - x⟫| := by
        rw [abs_mul, abs_of_pos hpos]
    _ ≤ 1 / t * (3 * |∫ y in closedBall x t, h y|
          + |∫ y in closedBall x t, ⟪gradient h y, y - x⟫|) := by
        gcongr
        calc |3 * (∫ y in closedBall x t, h y) + ∫ y in closedBall x t, ⟪gradient h y, y - x⟫|
            ≤ |3 * (∫ y in closedBall x t, h y)| + |∫ y in closedBall x t, ⟪gradient h y, y - x⟫| :=
              abs_add_le _ _
          _ = 3 * |∫ y in closedBall x t, h y| + |∫ y in closedBall x t, ⟪gradient h y, y - x⟫| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 1 / t * (3 * (∫ y in closedBall x t, |h y|) + t * ∫ y in closedBall x t, ‖gradient h y‖) := by
        gcongr
    _ = (3 / t) * (∫ y in closedBall x t, |h y|) + ∫ y in closedBall x t, ‖gradient h y‖ := by
        field_simp

end SphereIntegral
