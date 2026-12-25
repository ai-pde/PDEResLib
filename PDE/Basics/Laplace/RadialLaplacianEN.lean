import PDE.Basics.Laplace.RepresentationFormulaND
import PDE.Basics.Laplace.SubharmonicMeanValueND

/-!
# Radial functions on `EN m`: Laplacian formula and the planar logarithm

This module proves the radial Laplacian formula on the divergence-theorem model space
`EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` (Euclidean `ℝⁿ`, `n = m + 1`):

* `RadialEN.laplacian_comp_norm_sub`: `Δ[f(‖· − x₀‖)](x) = f''(ρ) + m f'(ρ)/ρ`, `ρ = ‖x − x₀‖ ≠ 0`
  (here `m = n − 1`);

and specialises it to the planar logarithm `x ↦ log ‖x − x₀‖` on `EN 1 = ℝ²`:

* `RadialEN.gradient_log_norm_sub`, `RadialEN.norm_gradient_log_norm_sub`:
  `∇ log‖x − x₀‖ = (x − x₀)/‖x − x₀‖²`, `‖∇ log‖x − x₀‖‖ = 1/‖x − x₀‖` (any `m`);
* `RadialEN.laplacian_log_norm_sub`: `Δ log‖x − x₀‖ = 0` for `x ≠ x₀` in `EN 1`;
* `RadialEN.contDiffOn_log_norm_sub`: `log‖· − x₀‖` is `C^∞` off `x₀`.
-/

namespace GeneralizedDivergenceStandalone

namespace RadialEN

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open Laplace.RepresentationND (hasGradientAt_comp_norm_sub)

variable {m : ℕ}

/-- **Radial Laplacian formula on `EN m`**: if `f` has derivative `f₁` near `ρ = ‖x − x₀‖` and
`f₁` has derivative `f₂` at `ρ`, then `Δ[f(‖· − x₀‖)](x) = f₂ + m f₁(ρ)/ρ` for `x ≠ x₀`
(`m = n − 1` where `n = m + 1` is the dimension). -/
theorem laplacian_comp_norm_sub {x₀ x : EN m} (hx : x ≠ x₀) {f f₁ : ℝ → ℝ} {f₂ : ℝ}
    (hf₁ : ∀ᶠ ρ in 𝓝 ‖x - x₀‖, HasDerivAt f (f₁ ρ) ρ) (hf₂ : HasDerivAt f₁ f₂ ‖x - x₀‖) :
    laplacian (fun y : EN m => f ‖y - x₀‖) x = f₂ + (m : ℝ) * f₁ ‖x - x₀‖ / ‖x - x₀‖ := by
  have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  set a : EN m → ℝ := fun y => f₁ ‖y - x₀‖ / ‖y - x₀‖ with ha
  have hnorm : Tendsto (fun y : EN m => ‖y - x₀‖) (𝓝 x) (𝓝 ‖x - x₀‖) :=
    ((continuous_id.sub continuous_const).norm.tendsto x)
  have hge : (fun y => gradient (fun z : EN m => f ‖z - x₀‖) y) =ᶠ[𝓝 x]
      (fun y => a y • (y - x₀)) := by
    filter_upwards [isOpen_ne.mem_nhds hx, hnorm.eventually hf₁] with y hy hy'
    rw [(hasGradientAt_comp_norm_sub hy hy').gradient]
  have hg : HasDerivAt (fun ρ : ℝ => f₁ ρ / ρ)
      ((f₂ * ‖x - x₀‖ - f₁ ‖x - x₀‖ * 1) / ‖x - x₀‖ ^ 2) ‖x - x₀‖ :=
    hf₂.div (hasDerivAt_id _) hr.ne'
  have hga := hasGradientAt_comp_norm_sub hx hg
  have hda : DifferentiableAt ℝ a x := hga.differentiableAt
  have hdF : DifferentiableAt ℝ (fun y : EN m => y - x₀) x := differentiableAt_id.sub_const x₀
  unfold laplacian
  rw [SubharmonicND.div_congr_of_eventuallyEq hge, div_smul_eq hda hdF,
    MeanValueND.div_sub_const, hga.gradient, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [ha]
  field_simp
  ring

/-- `∇ log‖x − x₀‖ = (x − x₀)/‖x − x₀‖²` for `x ≠ x₀`. -/
theorem hasGradientAt_log_norm_sub {x₀ x : EN m} (hx : x ≠ x₀) :
    HasGradientAt (fun y : EN m => Real.log ‖y - x₀‖) ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)) x := by
  have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h := hasGradientAt_comp_norm_sub hx (Real.hasDerivAt_log hr.ne')
  convert h using 2
  field_simp

theorem gradient_log_norm_sub {x₀ x : EN m} (hx : x ≠ x₀) :
    gradient (fun y : EN m => Real.log ‖y - x₀‖) x = (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀) :=
  (hasGradientAt_log_norm_sub hx).gradient

/-- `‖∇ log‖x − x₀‖‖ = 1/‖x − x₀‖`. -/
theorem norm_gradient_log_norm_sub {x₀ x : EN m} (hx : x ≠ x₀) :
    ‖gradient (fun y : EN m => Real.log ‖y - x₀‖) x‖ = ‖x - x₀‖⁻¹ := by
  have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [gradient_log_norm_sub hx, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- **The planar logarithm is harmonic off its pole**: `Δ log‖x − x₀‖ = 0` on `EN 1 = ℝ²`. -/
theorem laplacian_log_norm_sub {x₀ x : EN 1} (hx : x ≠ x₀) :
    laplacian (fun y : EN 1 => Real.log ‖y - x₀‖) x = 0 := by
  have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h := laplacian_comp_norm_sub hx (f := Real.log) (f₁ := fun ρ => ρ⁻¹)
    (f₂ := -(‖x - x₀‖ ^ 2)⁻¹) ?_ (hasDerivAt_inv hr.ne')
  · rw [h]
    field_simp
    ring
  · filter_upwards [isOpen_ne.mem_nhds hr.ne'] with ρ hρ
    exact Real.hasDerivAt_log hρ

/-- `log‖· − x₀‖` is `C^∞` away from `x₀`. -/
theorem contDiffAt_log_norm_sub {n : WithTop ℕ∞} {x₀ x : EN m} (hx : x ≠ x₀) :
    ContDiffAt ℝ n (fun y : EN m => Real.log ‖y - x₀‖) x := by
  have hr : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  exact (Real.contDiffAt_log.mpr hr).comp x
    ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const))

theorem contDiffOn_log_norm_sub {n : WithTop ℕ∞} (x₀ : EN m) :
    ContDiffOn ℝ n (fun y : EN m => Real.log ‖y - x₀‖) {x | x ≠ x₀} := fun _ hx =>
  (contDiffAt_log_norm_sub hx).contDiffWithinAt

end RadialEN

end GeneralizedDivergenceStandalone
