import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Basic

/-!
# The divergence theorem on balls

For a Euclidean ball `B = ball c r` (`r > 0`) in a finite-dimensional real inner product space,
the outward unit normal at `x ∈ ∂B = sphere c r` is `(x - c) / r`, and the divergence theorem
reads `∫_B div V dx = ∫_{∂B} ⟪V, (x - c) / r⟫ dσ`.

## Main results

* `isOutwardNormal_ball`, `outwardNormal_ball`: the outward normal of `ball c r`.
* `setIntegral_divergence_ball_eq`: the divergence theorem on balls;
  `setIntegral_divergence_ball_eq_zero`: `∫_B div V = 0` when `⟪V x, x - c⟫ = 0` on the sphere
  (the old layer assumed this vanishing to first order).

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d. Balls have `C^∞` boundary
  (`hasCkBoundary_ball`, `Domains/Examples/Basic.lean`); the normal is verified directly against the
  defining property `IsOutwardNormal`.
-/

open MeasureTheory Set Filter Metric Topology Bornology
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖x + t w - c‖² = ‖x - c‖² + t (2 ⟪x - c, w⟫ + t ‖w‖²)`. -/
private theorem norm_add_smul_sub_sq (x c w : E) (t : ℝ) :
    ‖x + t • w - c‖ ^ 2 = ‖x - c‖ ^ 2 + t * (2 * ⟪x - c, w⟫ + t * ‖w‖ ^ 2) := by
  rw [show x + t • w - c = (x - c) + t • w by abel, norm_add_sq_real, inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **The outward normal of a ball**: at `x ∈ sphere c r`, `r > 0`, the outward unit normal of
`ball c r` is `r⁻¹ • (x - c)`. -/
theorem isOutwardNormal_ball {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    IsOutwardNormal (ball c r) x (r⁻¹ • (x - c)) := by
  have hxc : ‖x - c‖ = r := by rwa [mem_sphere, dist_eq_norm] at hx
  have hinner : ∀ w, ⟪w, r⁻¹ • (x - c)⟫ = r⁻¹ * ⟪x - c, w⟫ := fun w ↦ by
    rw [inner_smul_right, real_inner_comm]
  have hpos : ∀ w : E, ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, 0 < p.1 := fun w ↦
    tendsto_fst.eventually self_mem_nhdsWithin
  refine ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hxc,
    inv_mul_cancel₀ hr.ne'], fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · rw [hinner] at hw
    have hw' : ⟪x - c, w⟫ < 0 := by
      by_contra h
      exact (mul_nonneg (inv_nonneg.2 hr.le) (not_lt.1 h)).not_gt hw
    set δ := -⟪x - c, w⟫ / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    have h1 : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, ⟪x - c, p.2⟫ < -δ := tendsto_snd.eventually
      (((continuous_const.inner continuous_id).tendsto w).eventually
        (gt_mem_nhds (show ⟪x - c, id w⟫ < -δ by simp only [id]; linarith)))
    have h2 : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, ‖p.2‖ < ‖w‖ + 1 := tendsto_snd.eventually
      ((continuous_norm.tendsto w).eventually (gt_mem_nhds (by linarith)))
    have h3 : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, p.1 < δ / (‖w‖ + 1) ^ 2 := by
      have : Tendsto (fun p : ℝ × E ↦ p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 0) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hpos w, h1, h2, h3] with p ht hp1 hp2 hp3
    rw [interior_eq_iff_isOpen.2 isOpen_ball, mem_ball, dist_eq_norm,
      ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_add_smul_sub_sq, hxc]
    have hw1 : 0 < ‖w‖ + 1 := by positivity
    have h4 : p.1 * ‖p.2‖ ^ 2 < δ := by
      calc p.1 * ‖p.2‖ ^ 2 ≤ p.1 * (‖w‖ + 1) ^ 2 := by gcongr
        _ < δ / (‖w‖ + 1) ^ 2 * (‖w‖ + 1) ^ 2 := by gcongr
        _ = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  · rw [hinner] at hw
    have hw' : 0 < ⟪x - c, w⟫ := by
      by_contra h
      exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hr.le) (not_lt.1 h)).not_gt hw
    have h1 : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, 0 < ⟪x - c, p.2⟫ := tendsto_snd.eventually
      (((continuous_const.inner continuous_id).tendsto w).eventually (lt_mem_nhds hw'))
    filter_upwards [hpos w, h1] with p ht hp1
    rw [closure_ball c hr.ne', mem_closedBall, dist_eq_norm, not_le,
      ← sq_lt_sq₀ hr.le (norm_nonneg _), norm_add_smul_sub_sq, hxc]
    have : 0 < p.1 * (2 * ⟪x - c, p.2⟫ + p.1 * ‖p.2‖ ^ 2) := mul_pos ht (by positivity)
    linarith

/-- **The outward normal field of a ball**: `outwardNormal (ball c r) x = r⁻¹ • (x - c)` on
`sphere c r`, `r > 0`. -/
theorem outwardNormal_ball {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    outwardNormal (ball c r) x = r⁻¹ • (x - c) :=
  (isOutwardNormal_ball hr hx).outwardNormal_eq

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The divergence theorem on a ball**: for a vector field `V` of class `C¹` on an open set
containing `closedBall c r`, `r > 0`, `∫_{ball c r} div V dx = ∫_{∂B} ⟪V, (x - c) / r⟫ dσ`. -/
theorem setIntegral_divergence_ball_eq {c : E} {r : ℝ} (hr : 0 < r) {O : Set E} (hO : IsOpen O)
    (hBO : closedBall c r ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O) :
    ∫ x in ball c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      ∫ x, ⟪V x, r⁻¹ • (x - c)⟫ ∂boundaryMeasure (ball c r) := by
  rw [(hasCkBoundary_ball c r 1).setIntegral_divergence_eq isBounded_ball hO
    (by rwa [closure_ball c hr.ne']) hV]
  refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
  rw [frontier_ball c hr.ne'] at hx
  simp only [outwardNormal_ball hr hx]

/-- On a ball, `∫_B div V = 0` for a vector field `V` of class `C¹` near `closedBall c r` with
`⟪V x, x - c⟫ = 0` on `sphere c r`. -/
theorem setIntegral_divergence_ball_eq_zero {c : E} {r : ℝ} (hr : 0 < r) {O : Set E}
    (hO : IsOpen O) (hBO : closedBall c r ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O)
    (hV0 : ∀ x ∈ sphere c r, ⟪V x, x - c⟫ = 0) :
    ∫ x in ball c r, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0 := by
  rw [setIntegral_divergence_ball_eq hr hO hBO hV]
  refine integral_eq_zero_of_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
  rw [frontier_ball c hr.ne'] at hx
  simp [inner_smul_right, hV0 x hx]

end PDEResLib
