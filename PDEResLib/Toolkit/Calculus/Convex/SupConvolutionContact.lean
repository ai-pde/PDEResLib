import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PDEResLib.Toolkit.Calculus.Convex.SecondDifferenceBounds
import PDEResLib.Toolkit.Calculus.Convex.Semiconvex
import PDEResLib.Toolkit.Calculus.Convex.SupConvolution

/-!
# Contact points of sup-convolutions

Let `u + v` be touched from above at `x₀` by a quadratic polynomial, where `u` and `v` are only
continuous. The sup-convolutions of `u` and `v` have second-order expansions almost everywhere. By
Jensen's lemma there is a point near `x₀` at which both have an expansion and their sum is touched
from above by a small perturbation of the polynomial. This is the doubling of variables for
viscosity solutions.

## Main results

* `exists_supConvolution_contact`: the contact point and the relations between the expansions.
* `HasTaylorTwoAt.eq_of_eventually_le`: the linear part of an expansion at a contact point.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 5.1.
* R. Jensen, *The maximum principle for viscosity solutions of fully nonlinear second order partial
  differential equations*, Arch. Rational Mech. Anal. 101, 1988.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function with a second-order expansion is differentiable. -/
theorem HasTaylorTwoAt.hasFDerivAt {f : E → ℝ} {L : E →L[ℝ] ℝ} {Q : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (h : HasTaylorTwoAt f L Q x) : HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO]
  have h0 : Tendsto (fun y : E ↦ ‖y - x‖) (𝓝 x) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h1 : (fun y ↦ ‖y - x‖ ^ 2) =o[𝓝 x] fun y ↦ y - x := by
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [h0.eventually (gt_mem_nhds hc)] with y hy
    rw [norm_pow, norm_norm, sq]
    gcongr
  have h2 : (fun y ↦ 1 / 2 * Q (y - x) (y - x)) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (1 / 2 * ‖Q‖) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_assoc]
    gcongr
    refine (Q.le_opNorm₂ _ _).trans (le_of_eq ?_)
    ring
  refine ((Asymptotics.IsLittleO.trans h h1).add (h2.trans_isLittleO h1)).congr_left fun y ↦ ?_
  ring

/-- If a function lies near `x` below an affine function with equality at `x`, then the linear part
of its second-order expansion is that of the affine function. -/
theorem HasTaylorTwoAt.eq_of_eventually_le {f : E → ℝ} {L ℓ : E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] ℝ} {x : E} (h : HasTaylorTwoAt f L Q x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ f x + ℓ (y - x)) : L = ℓ := by
  have h1 : ∀ᶠ y in 𝓝 x, f y - ℓ y ≤ f x - ℓ x := by
    filter_upwards [hle] with y hy
    rw [map_sub] at hy
    linarith
  have h2 : IsLocalMax (fun y ↦ f y - ℓ y) x := h1
  have h3 := h.hasFDerivAt.sub ℓ.hasFDerivAt
  rw [← sub_eq_zero, ← h3.fderiv]
  exact h2.fderiv_eq_zero

/-- The function `(b/2) ‖·‖²` minus a quadratic polynomial is convex if `b` is at least the norm of
the quadratic part. -/
theorem convexOn_sub_quadratic (c : ℝ) (L : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) (x₀ : E) :
    ConvexOn ℝ univ fun z ↦
      ‖Q‖ / 2 * ‖z‖ ^ 2 - (c + L (z - x₀) + 1 / 2 * Q (z - x₀) (z - x₀)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : Q (x - y) (x - y) ≤ ‖Q‖ * ‖x - y‖ ^ 2 := by
    refine (le_abs_self _).trans ((Q.le_opNorm₂ _ _).trans (le_of_eq ?_))
    ring
  have hb' : b = 1 - a := by linarith
  have h2 : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by rw [hb']; module
  have h3 : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      hb']
    ring
  have h4 : x - y = (x - x₀) - (y - x₀) := by abel
  have h5 : Q (a • (x - x₀) + b • (y - x₀)) (a • (x - x₀) + b • (y - x₀)) =
      a * Q (x - x₀) (x - x₀) + b * Q (y - x₀) (y - x₀) - a * b * Q (x - y) (x - y) := by
    rw [h4, hb']
    simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    ring
  dsimp only
  rw [h2, h3, h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h6 : 0 ≤ a * b * (‖Q‖ * ‖x - y‖ ^ 2 - Q (x - y) (x - y)) :=
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 h1)
  have h7 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

variable [FiniteDimensional ℝ E] {u v : E → ℝ}

/-- **A contact point of the sup-convolutions.** If `u + v` lies in the closed ball `B_R(x₀)` below
a quadratic polynomial minus `η ‖· - x₀‖²`, with equality at `x₀`, then there are `x`, `y₁`, `y₂`
near `x₀` and second-order expansions at `x` of the sup-convolutions of `u` and `v`, attained at
`y₁` and `y₂`, for which the sum of the quadratic parts is at most that of the polynomial, and the
sum of the linear parts is close to the derivative of the polynomial at `x`. -/
theorem exists_supConvolution_contact {x₀ : E} {R η δ c : ℝ} (hR : 0 < R) (hη : 0 < η)
    (hδ : 0 < δ)
    (hu : ContinuousOn u (closedBall x₀ R)) (hv : ContinuousOn v (closedBall x₀ R))
    {L : E →L[ℝ] ℝ} {Q : E →L[ℝ] E →L[ℝ] ℝ} (h0 : u x₀ + v x₀ = c)
    (hle : ∀ z ∈ closedBall x₀ R,
      u z + v z ≤ c + L (z - x₀) + 1 / 2 * Q (z - x₀) (z - x₀) - η * ‖z - x₀‖ ^ 2) :
    ∃ (ε : ℝ) (x y₁ y₂ : E) (L₁ L₂ : E →L[ℝ] ℝ) (Q₁ Q₂ : E →L[ℝ] E →L[ℝ] ℝ),
      x ∈ ball x₀ R ∧ y₁ ∈ ball x₀ R ∧ y₂ ∈ ball x₀ R ∧
      supConvolution (closedBall x₀ R) ε u x = u y₁ - ‖x - y₁‖ ^ 2 / (2 * ε) ∧
      supConvolution (closedBall x₀ R) ε v x = v y₂ - ‖x - y₂‖ ^ 2 / (2 * ε) ∧
      HasTaylorTwoAt (supConvolution (closedBall x₀ R) ε u) L₁ Q₁ x ∧
      HasTaylorTwoAt (supConvolution (closedBall x₀ R) ε v) L₂ Q₂ x ∧
      (∀ a, Q₁ a a + Q₂ a a ≤ Q a a) ∧
      ‖L₁ + L₂ - (L + (1 / 2 : ℝ) • (Q (x - x₀) + Q.flip (x - x₀)))‖ ≤ δ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set K := closedBall x₀ R with hKdef
  have hK : IsCompact K := isCompact_closedBall x₀ R
  have hx₀ : x₀ ∈ K := mem_closedBall_self hR.le
  set r := R / 2 with hr
  have hr0 : 0 < r := by positivity
  have hη' : 0 < η * r ^ 2 / 4 := by positivity
  obtain ⟨σ₁, hσ₁, hosc₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hu) _ hη'
  obtain ⟨σ₂, hσ₂, hosc₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hv) _ hη'
  set σ := min r (min σ₁ σ₂) with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨ε, hε, hclose⟩ := exists_supConvolution_close hK hu hv hσ0
  set U := supConvolution K ε u with hU
  set V := supConvolution K ε v with hV
  set P : E → ℝ := fun z ↦ c + L (z - x₀) + 1 / 2 * Q (z - x₀) (z - x₀) with hP
  set w : E → ℝ := fun z ↦ U z + V z - P z with hw
  have hUc := convexOn_supConvolution_add hK ⟨x₀, hx₀⟩ hu ε
  have hVc := convexOn_supConvolution_add hK ⟨x₀, hx₀⟩ hv ε
  have hwc : ConvexOn ℝ univ fun z ↦ w z + (ε⁻¹ + ε⁻¹ + ‖Q‖) / 2 * ‖z‖ ^ 2 := by
    refine ((hUc.add hVc).add (convexOn_sub_quadratic c L Q x₀)).congr fun z _ ↦ ?_
    simp only [Pi.add_apply, hw, hP]
    ring
  have hrR : closedBall x₀ r ⊆ K := closedBall_subset_closedBall (by linarith)
  have hsphere : ∀ z ∈ sphere x₀ r, w z ≤ -(η * r ^ 2 / 2) := by
    intro z hz
    have hzK : z ∈ K := hrR (sphere_subset_closedBall hz)
    have h1 := supConvolution_le_add hK hu hε hosc₁ hzK fun y hy h ↦
      ((hclose z hzK y hy).1 h).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := supConvolution_le_add hK hv hε hosc₂ hzK fun y hy h ↦
      ((hclose z hzK y hy).2 h).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := hle z hzK
    rw [← dist_eq_norm, mem_sphere.1 hz] at h3
    simp only [hw, hP]
    linarith
  have hcenter : -(η * r ^ 2 / 2) < w x₀ := by
    have h1 := self_le_supConvolution hK hu ε hx₀
    have h2 := self_le_supConvolution hK hv ε hx₀
    simp only [hw, hP, sub_self, map_zero, mul_zero, add_zero]
    linarith
  obtain ⟨x, hx, hxZ, p, hpδ, hp⟩ := exists_mem_ball_forall_le_add_inner μ (by positivity) hwc
    hr0 hcenter hsphere (ae_iff.1 ((ae_exists_hasTaylorTwoAt_of_semiconvex μ hUc).and
      (ae_exists_hasTaylorTwoAt_of_semiconvex μ hVc))) hδ
  rw [mem_ofPred_eq, not_not] at hxZ
  obtain ⟨⟨L₁, Q₁, h₁⟩, L₂, Q₂, h₂⟩ := hxZ
  have hxK : x ∈ K := hrR (ball_subset_closedBall hx)
  obtain ⟨y₁, hy₁, hm₁⟩ := exists_supConvolution_eq hK ⟨x₀, hx₀⟩ hu ε x
  obtain ⟨y₂, hy₂, hm₂⟩ := exists_supConvolution_eq hK ⟨x₀, hx₀⟩ hv ε x
  have hball : ∀ y, ‖x - y‖ < σ → y ∈ ball x₀ R := by
    intro y hy
    have h1 := hy.trans_le (min_le_left _ _)
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h2 := norm_sub_le_norm_sub_add_norm_sub y x x₀
    rw [norm_sub_rev y x] at h2
    linarith
  have h3 := (h₁.add h₂).sub (hasTaylorTwoAt_quadratic c L Q x₀ x)
  have h4 : ∀ᶠ z in 𝓝 x, w z ≤ w x + innerSL ℝ p (z - x) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz using hp z (ball_subset_closedBall hz)
  refine ⟨ε, x, y₁, y₂, L₁, L₂, Q₁, Q₂, ball_subset_ball (by linarith) hx,
    hball y₁ ((hclose x hxK y₁ hy₁).1 hm₁), hball y₂ ((hclose x hxK y₂ hy₂).2 hm₂), hm₁, hm₂, h₁,
    h₂, fun a ↦ ?_, ?_⟩
  · have h5 := h3.apply_self_nonpos h4 a
    simp only [_root_.sub_apply, _root_.add_apply] at h5
    linarith
  · rw [h3.eq_of_eventually_le h4, innerSL_apply_norm]
    exact hpδ.le

end PDEResLib
