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

/-- **The difference of a viscosity subsolution and a supersolution.** If `F(D²u) ≥ f` and
`F(D²v) ≤ g`, then `𝓜⁺(D²(u - v)) ≥ f - g`. -/
theorem IsViscositySub.isPucciSub_sub (hF : IsUniformlyElliptic lam Lam F) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u)
    (hv : IsViscositySuper (fun M x ↦ F M - g x) Ω v) :
    IsPucciSub lam Lam (fun x ↦ f x - g x) Ω fun x ↦ u x - v x := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  refine ⟨hu.1.sub hv.1, fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  set B := fderiv ℝ (fderiv ℝ φ) x₀ with hB
  have hv' := hv.neg
  dsimp only
  rw [hessian_eq_symmMatrix hφ, ← hB]
  have key : ∀ η : ℝ, 0 < η →
      f x₀ - g x₀ - 2 * η ≤ pucciPlus lam Lam (symmMatrix B) + Lam * d * (4 * η) := by
    intro η hη
    have hcf := (hf.continuousAt (hΩ.mem_nhds hx₀)).eventually (ball_mem_nhds (f x₀) hη)
    have hcg := (hg.continuousAt (hΩ.mem_nhds hx₀)).eventually (ball_mem_nhds (g x₀) hη)
    obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((((Asymptotics.isLittleO_iff.1 (isLittleO_taylor_two hφ) hη).and hle).and
        (hΩ.mem_nhds hx₀)).and (hcf.and hcg))
    have hKΩ : closedBall x₀ R ⊆ Ω := fun z hz ↦ (hball hz).1.2
    obtain ⟨ε, x, y₁, y₂, L₁, L₂, Q₁, Q₂, -, hy₁, hy₂, hm₁, hm₂, h₁, h₂, hQ, -⟩ :=
      exists_supConvolution_contact (v := fun x ↦ -v x) (L := fderiv ℝ φ x₀) (Q := B + (4 * η) • J)
        (c := φ x₀) hR hη one_pos (hu.1.mono hKΩ) (hv'.1.mono hKΩ) (by rw [← he]; ring) (by
          intro z hz
          have h1 := (hball hz).1.1.1
          have h2 := (hball hz).1.1.2
          rw [norm_pow, norm_norm, Real.norm_eq_abs] at h1
          simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
            real_inner_self_eq_norm_sq]
          linarith [(le_abs_self _).trans h1])
    have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
    have a1 := hu.le_of_supConvolution hF hlL hK hKΩ
      (mem_of_superset (isOpen_ball.mem_nhds hy₁) ball_subset_closedBall) hm₁ h₁
    have a2 := hv'.le_of_supConvolution hF.neg_comp_neg hlL hK hKΩ
      (mem_of_superset (isOpen_ball.mem_nhds hy₂) ball_subset_closedBall) hm₂ h₂
    have a3 := hF.sub_le_pucciPlus (isSymm_symmMatrix Q₁) (isSymm_symmMatrix Q₂).neg
    rw [sub_neg_eq_add] at a3
    have hN : (symmMatrix (B + (4 * η) • J - (Q₁ + Q₂))).PosSemidef := by
      refine posSemidef_symmMatrix fun a ↦ ?_
      have := hQ a
      simp only [_root_.sub_apply, _root_.add_apply] at this ⊢
      linarith
    have a4 := pucciPlus_mono (M := symmMatrix Q₁ + symmMatrix Q₂) hl hlL hN
    have hsum : Q₁ + Q₂ + (B + (4 * η) • J - (Q₁ + Q₂)) = B + (4 * η) • J := by
      ext a b
      simp only [_root_.sub_apply, _root_.add_apply]
      ring
    rw [← symmMatrix_add, ← symmMatrix_add, hsum, symmMatrix_add_smul hJ, symmMatrix_add] at a4
    have a5 := (isUniformlyElliptic_pucciPlus hl hlL).add_smul_one_le hlL (isSymm_symmMatrix B)
      (by positivity : 0 ≤ 4 * η)
    have b1 := (hball (ball_subset_closedBall hy₁)).2.1
    have b2 := (hball (ball_subset_closedBall hy₂)).2.2
    rw [Real.dist_eq] at b1 b2
    linarith [neg_abs_le (f y₁ - f x₀), le_abs_self (g y₂ - g x₀)]
  have h1 : Tendsto (fun η : ℝ ↦ f x₀ - g x₀ - 2 * η) (𝓝[>] 0) (𝓝 (f x₀ - g x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h2 : Tendsto (fun η : ℝ ↦ pucciPlus lam Lam (symmMatrix B) + Lam * d * (4 * η)) (𝓝[>] 0)
      (𝓝 (pucciPlus lam Lam (symmMatrix B))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h3 := le_of_tendsto_of_tendsto h1 h2
    (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)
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
