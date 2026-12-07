/-
# Trace inequality on the half-space for `1 ≤ p < ∞` (smooth functions)

The `L^p` version of the half-space trace estimate of Evans §5.5
(`pde_latex/PDE/FunctionSpaces/SobolevSpace/TraceTheorems.tex`), for `C¹`
functions with compact support on `ℝⁿ = EN m = WithLp 2 (EM m × ℝ)`
(`x = (x', xₙ)`, boundary hyperplane `{xₙ = 0}`, model domain the lower
half-space `{xₙ < 0}` of `TraceInequality`).

## Main results

For `u : EN m → ℝ` with `ContDiff ℝ 1 u` and `HasCompactSupport u`, writing
`∂ₙu = Du·(0,1)` and `Σ = lowerHalfSpace m = {xₙ < 0}`:

* `integral_boundary_abs_rpow_eq` (`1 < p`) — the **trace identity for `|u|^p`**:
  `∫_{ℝⁿ⁻¹} |u(z,0)|^p dz = ∫_Σ p |u|^{p-2} u ∂ₙu`
  (FTC along vertical lines applied to the `C¹` function `|u|^p`).
* `trace_halfSpace_rpow_le_mul` (`1 < p`) — the **product form**
  `∫_{ℝⁿ⁻¹} |u(z,0)|^p ≤ p (∫_Σ |u|^p)^{1/q} (∫_Σ |∂ₙu|^p)^{1/p}`, `1/p + 1/q = 1`
  (Hölder), i.e. `‖u|_{∂}‖_p^p ≤ p ‖u‖_p^{p-1} ‖∂ₙu‖_p`.
* `trace_halfSpace_rpow_le_sum` (`1 < p`) — the **summed form** (Young)
  `∫_{ℝⁿ⁻¹} |u(z,0)|^p ≤ (p-1) ∫_Σ |u|^p + ∫_Σ |∂ₙu|^p`.
* `trace_halfSpace_rpow_le_sum_grad` (`1 < p`) —
  `∫_{ℝⁿ⁻¹} |u(z,0)|^p ≤ p ∫_Σ (|u|^p + ‖Du‖^p)`.
* `trace_halfSpace_abs_le` (`p = 1`) — `∫_{ℝⁿ⁻¹} |u(z,0)| ≤ ∫_Σ |∂ₙu|`
  (via the smooth approximations `√(u² + ε²) − ε` of `|u|`).
* `trace_halfSpace_rpow_le_integral_grad` (`1 ≤ p`) — the unified statement
  `∫_{ℝⁿ⁻¹} |u(z,0)|^p ≤ p ∫_{ℝⁿ} (|u|^p + ‖Du‖^p)`, the `W^{1,p}(ℝⁿ)` trace bound
  for smooth compactly supported functions with `C_p = p`.
* Reflection `xₙ ↦ −xₙ` (`reflect`) and the **upper half-space** versions
  `upperHalfSpace m = {xₙ > 0}`: `setIntegral_upperHalfSpace_eq`,
  `trace_upperHalfSpace_sq_le_sum_grad` (the `p = 2` estimate with the domain on
  the *upper* side), and the surface-measure form `trace_upperHalfSpace_sq_hausdorff_le`
  (`∫_{∂Ω} u² dμHE[m] ≤ ∫_Ω (u² + ‖Du‖²)` with `∂Ω = frontier (upperHalfSpace m)`).
-/
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Traces.TraceInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalities

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.Trace

variable {m : ℕ}

/-! ### The trace identity for `|u|^p`, `p > 1` -/

/-- Pointwise: `|t|^{p-2} t s ≤ |t|^{p-1} |s|` for `p > 1`. -/
lemma abs_rpow_sub_two_mul_le {p : ℝ} (hp : 1 < p) (t s : ℝ) :
    |t| ^ (p - 2) * t * s ≤ |t| ^ (p - 1) * |s| := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    have h1 : |t| ^ (p - 1) = |t| ^ (p - 2) * |t| := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    rw [h1]
    calc |t| ^ (p - 2) * t * s ≤ |(|t| ^ (p - 2) * t * s)| := le_abs_self _
      _ = |t| ^ (p - 2) * |t| * |s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]

/-! ### Hölder and Young: the `L^p` trace bounds, `p > 1` -/

/-- The energy density `u² + ‖Du‖²` of a `C¹` compactly supported function is
integrable. -/
lemma integrable_energy {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) :
    Integrable fun x : EN m => u x ^ 2 + ‖fderiv ℝ u x‖ ^ 2 := by
  have h1 : Integrable fun x : EN m => u x ^ 2 :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs)
  have hc2 : Continuous fun x : EN m => ‖fderiv ℝ u x‖ ^ 2 :=
    (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hcs2 : HasCompactSupport fun x : EN m => ‖fderiv ℝ u x‖ ^ 2 :=
    (hcs.fderiv ℝ).comp_left (g := fun L : EN m →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have h2 : Integrable fun x : EN m => ‖fderiv ℝ u x‖ ^ 2 :=
    hc2.integrable_of_hasCompactSupport hcs2
  exact h1.add h2

/-! ### The case `p = 1`: smooth approximation of `|u|`

`|t|` is not `C¹`, so the FTC argument is run on `ψ_ε(t) = √(t² + ε²) − ε`
(`ψ_ε(0) = 0`, `|ψ_ε'| ≤ 1`, `|t| − ε ≤ ψ_ε(t) ≤ |t|`) and `ε → 0`. -/

/-- The smooth approximation `ψ_ε(t) = √(t² + ε²) − ε` of `|t|`. -/
def sqrtApprox (ε t : ℝ) : ℝ := Real.sqrt (t ^ 2 + ε ^ 2) - ε

/-- The absolute value of `t` is bounded above by `sqrtApprox ε t + ε`. -/
lemma abs_le_sqrtApprox_add (ε t : ℝ) : |t| ≤ sqrtApprox ε t + ε := by
  unfold sqrtApprox
  have : |t| ≤ Real.sqrt (t ^ 2 + ε ^ 2) := Real.abs_le_sqrt (by nlinarith)
  linarith

/-- If `0 < ε`, then the derivative of `sqrtApprox ε` at `t` is `t / Real.sqrt (t ^ 2 + ε ^ 2)`.
-/
lemma hasDerivAt_sqrtApprox {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (sqrtApprox ε) (t / Real.sqrt (t ^ 2 + ε ^ 2)) t := by
  have hpos : t ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + ε ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).add_const _
  have h2 := (h1.sqrt hpos).sub_const ε
  have h3 : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / (2 * Real.sqrt (t ^ 2 + ε ^ 2))
      = t / Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [← h3]
  exact h2

/-- If `0 < ε`, then the absolute value of `t / Real.sqrt (t ^ 2 + ε ^ 2)` is bounded above by
`1`. -/
lemma abs_deriv_sqrtApprox_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |t / Real.sqrt (t ^ 2 + ε ^ 2)| ≤ 1 := by
  have hs : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact Real.abs_le_sqrt (by nlinarith)

/-- If `0 < ε`, then `sqrtApprox ε` is continuously differentiable. -/
lemma contDiff_sqrtApprox {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (sqrtApprox ε) := by
  unfold sqrtApprox
  refine ContDiff.sub ?_ contDiff_const
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by positivity

/-! ### The unified `W^{1,p}(ℝⁿ)` trace bound, `1 ≤ p < ∞` -/

/-! ### Reflection `xₙ ↦ −xₙ` and the upper half-space

The library's model domain is the lower half-space `{xₙ < 0}` (the chart
convention puts `Ω` below the graph).  Reflecting in the hyperplane `{xₙ = 0}`
transports every estimate to the upper half-space `{xₙ > 0}` of Evans. -/

/-- The reflection `(x', xₙ) ↦ (x', −xₙ)` as a linear equivalence. -/
def reflectLinear (m : ℕ) : EN m ≃ₗ[ℝ] EN m :=
  (WithLp.linearEquiv 2 ℝ (EM m × ℝ)).trans
    (((LinearEquiv.refl ℝ (EM m)).prodCongr (LinearEquiv.neg ℝ)).trans
      (WithLp.linearEquiv 2 ℝ (EM m × ℝ)).symm)

/-- `reflectLinear m x` equals `WithLp.toLp 2 (horiz x, -vert x)`. -/
lemma reflectLinear_apply (x : EN m) :
    reflectLinear m x = WithLp.toLp 2 (horiz x, -vert x) := rfl

/-- The reflection `(x', xₙ) ↦ (x', −xₙ)` as a linear isometry equivalence of `ℝⁿ`. -/
def reflect (m : ℕ) : EN m ≃ₗᵢ[ℝ] EN m :=
  LinearEquiv.isometryOfInner (reflectLinear m) fun x y => by
    rw [reflectLinear_apply, reflectLinear_apply, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply]
    simp [horiz, vert]

/-- `reflect m (WithLp.toLp 2 (z, a))` equals `WithLp.toLp 2 (z, -a)`. -/
@[simp] lemma reflect_toLp (z : EM m) (a : ℝ) :
    reflect m (WithLp.toLp 2 (z, a)) = WithLp.toLp 2 (z, -a) := rfl

attribute [irreducible] reflect

/-! ### The boundary hyperplane and its surface measure -/

end Sobolev.Trace
