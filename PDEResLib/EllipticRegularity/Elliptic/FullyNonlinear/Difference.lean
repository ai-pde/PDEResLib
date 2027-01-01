import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Operators
import PDEResLib.Toolkit.Calculus.Convex.SupConvolutionContact

/-!
# The difference of two viscosity solutions

Let `F` be uniformly elliptic. If `F(D²u) ≥ f` and `F(D²v) ≤ g` in the viscosity sense, then
`𝓜⁺(D²(u - v)) ≥ f - g` in the viscosity sense. A viscosity solution has no second derivatives, so
that the two inequalities cannot be subtracted directly. The proof replaces `u` and `-v` by their
sup-convolutions, which have second-order expansions almost everywhere, and finds with Jensen's
lemma a point at which both have such an expansion and the sum is touched from above.

## Main results

* `IsViscositySub.le_of_supConvolution`: the equation for a sup-convolution.
* `IsViscositySub.isPucciSub_sub`: the inequality for the difference.
* `IsViscositySub.isPucciSuper_sub`: the inequality from below, for a supersolution minus a
  subsolution.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Theorem 5.3.
* R. Jensen, *The maximum principle for viscosity solutions of fully nonlinear second order partial
  differential equations*, Arch. Rational Mech. Anal. 101, 1988.
-/

open Matrix Metric Filter Topology PDEResLib Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {f g u v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The equation for a sup-convolution.** If the sup-convolution of a viscosity subsolution has a
second-order expansion at `x`, and the supremum is attained at an interior point `y` of `K`, then
the inequality holds with the value of the right-hand side at `y`. -/
theorem IsViscositySub.le_of_supConvolution (hF : IsUniformlyElliptic lam Lam F) (hlL : lam ≤ Lam)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {ε : ℝ} {x y : E} (hy : K ∈ 𝓝 y)
    (hmax : supConvolution K ε u x = u y - ‖x - y‖ ^ 2 / (2 * ε)) {L : E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (h : HasTaylorTwoAt (supConvolution K ε u) L Q x) :
    f y ≤ F (symmMatrix Q) := by
  refine hu.le_of_eventually_le hF hlL (hKΩ (mem_of_mem_nhds hy)) (L := L) fun t ht ↦ ?_
  have hlim : Tendsto (fun z ↦ z + (x - y)) (𝓝 y) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by abel)
  filter_upwards [hlim.eventually (Asymptotics.isLittleO_iff.1 h ht), hy] with z hz hzK
  have h1 := le_supConvolution hK (hu.1.mono hKΩ) ε (z + (x - y)) hzK
  rw [show z + (x - y) - x = z - y by abel, norm_pow, norm_norm, Real.norm_eq_abs, hmax] at hz
  rw [add_sub_cancel_left] at h1
  linarith [(le_abs_self _).trans hz]

/-- **The theorem on sums.** Let `F₁(D²u) ≥ f` and `F₂(D²v) ≥ g` in the viscosity sense, and let
`u + v` be touched from above at `x₀` by a function `φ` of class `C²`. Then there are quadratic
forms `Q₁` and `Q₂` with `F₁(Q₁) ≥ f(x₀) - η` and `F₂(Q₂) ≥ g(x₀) - η`, the sum of which is at most
`D²φ(x₀) + 4η |·|²`. -/
theorem IsViscositySub.exists_forms_of_add_le {F₁ F₂ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hF₁ : IsUniformlyElliptic lam Lam F₁) (hF₂ : IsUniformlyElliptic lam Lam F₂)
    (hlL : lam ≤ Lam) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySub (fun M x ↦ F₁ M - f x) Ω u)
    (hv : IsViscositySub (fun M x ↦ F₂ M - g x) Ω v) {x₀ : E} (hx₀ : x₀ ∈ Ω) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) (he : u x₀ + v x₀ = φ x₀) (hle : ∀ᶠ x in 𝓝 x₀, u x + v x ≤ φ x)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q₁ Q₂ : E →L[ℝ] E →L[ℝ] ℝ, f x₀ - η ≤ F₁ (symmMatrix Q₁) ∧ g x₀ - η ≤ F₂ (symmMatrix Q₂) ∧
      ∀ a, Q₁ a a + Q₂ a a ≤ fderiv ℝ (fderiv ℝ φ) x₀ a a + 4 * η * ‖a‖ ^ 2 := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have hcf := (hf.continuousAt (hΩ.mem_nhds hx₀)).eventually_const_lt (sub_lt_self (f x₀) hη)
  have hcg := (hg.continuousAt (hΩ.mem_nhds hx₀)).eventually_const_lt (sub_lt_self (g x₀) hη)
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((((eventually_add_sq_le_quadratic hφ hJ hη).and hle).and (hΩ.mem_nhds hx₀)).and
      (hcf.and hcg))
  have hKΩ : closedBall x₀ R ⊆ Ω := fun z hz ↦ (hball hz).1.2
  obtain ⟨ε, x, y₁, y₂, L₁, L₂, Q₁, Q₂, -, hy₁, hy₂, hm₁, hm₂, h₁, h₂, hQ, -⟩ :=
    exists_supConvolution_contact (L := fderiv ℝ φ x₀)
      (Q := fderiv ℝ (fderiv ℝ φ) x₀ + (4 * η) • J) hR hη one_pos (hu.1.mono hKΩ) (hv.1.mono hKΩ)
      he fun z hz ↦ by linarith [(hball hz).1.1.1, (hball hz).1.1.2]
  have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  refine ⟨Q₁, Q₂, (hball (ball_subset_closedBall hy₁)).2.1.le.trans
      (hu.le_of_supConvolution hF₁ hlL hK hKΩ (closedBall_mem_nhds_of_mem hy₁) hm₁ h₁),
    (hball (ball_subset_closedBall hy₂)).2.2.le.trans
      (hv.le_of_supConvolution hF₂ hlL hK hKΩ (closedBall_mem_nhds_of_mem hy₂) hm₂ h₂),
    fun a ↦ (hQ a).trans_eq ?_⟩
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
    real_inner_self_eq_norm_sq]

/-- **The difference of a viscosity subsolution and a supersolution.** If `F(D²u) ≥ f` and
`F(D²v) ≤ g`, then `𝓜⁺(D²(u - v)) ≥ f - g`. -/
theorem IsViscositySub.isPucciSub_sub (hF : IsUniformlyElliptic lam Lam F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u)
    (hv : IsViscositySuper (fun M x ↦ F M - g x) Ω v) :
    IsPucciSub lam Lam (fun x ↦ f x - g x) Ω fun x ↦ u x - v x := by
  refine ⟨hu.1.sub hv.1, fun x₀ hx₀ φ hφ he hle ↦ sub_nonneg.2
    (le_of_forall_pos_le_add_const_mul (C := 2 + 4 * (Lam * d)) fun η hη ↦ ?_)⟩
  obtain ⟨Q₁, Q₂, h₁, h₂, hQ⟩ := hu.exists_forms_of_add_le (g := fun x ↦ -g x) hF hF.neg_comp_neg
    hlL hΩ hf hg.neg hv.neg hx₀ hφ (by linarith) (hle.mono fun x hx ↦ by linarith) hη
  have h3 := hF.sub_le_pucciPlus (isSymm_symmMatrix Q₁) (isSymm_symmMatrix Q₂).neg
  rw [sub_neg_eq_add, ← symmMatrix_add] at h3
  have h4 := (isUniformlyElliptic_pucciPlus hl hlL).symmMatrix_le hl hlL
    (by positivity : 0 ≤ 4 * η) (Q := Q₁ + Q₂) hQ
  dsimp only
  rw [hessian_eq_symmMatrix hφ]
  linarith

/-- **The difference of a viscosity supersolution and a subsolution.** If `F(D²u) ≥ f` and
`F(D²v) ≤ g`, then `𝓜⁻(D²(v - u)) ≤ g - f`. -/
theorem IsViscositySub.isPucciSuper_sub (hF : IsUniformlyElliptic lam Lam F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u)
    (hv : IsViscositySuper (fun M x ↦ F M - g x) Ω v) :
    IsPucciSuper lam Lam (fun x ↦ g x - f x) Ω fun x ↦ v x - u x := by
  rw [isPucciSuper_neg_iff]
  simpa only [neg_sub] using hu.isPucciSub_sub hF hl hlL hΩ hf hg hv

end EllipticRegularity
