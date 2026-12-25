import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence
import PDE.Background.CalculusMeasureTheory.UnitBallEN2

/-!
# Green's identity for elliptic equations with drift; the weak Neumann form

For `u ∈ C²(Ω̄)` solving `Δu + ⟨B, ∇u⟩ + c u = f` in a bounded `C¹` domain `Ω ⊆ ℝⁿ` (`EN m`) and
every `ψ ∈ C¹(Ω̄)`, the divergence theorem (Green's first identity) gives

  `∫_{∂Ω} ψ ∂_ν u dS = ∫_Ω ∇u·∇ψ dx + ∫_Ω (f − ⟨B,∇u⟩ − c u) ψ dx`.

Under a Neumann condition `∂_ν u = g` this is the weak form of the boundary value problem, and
`ψ ≡ 1` gives the flux compatibility identity `∫_{∂Ω} g dS = ∫_Ω (f − ⟨B,∇u⟩ − c u) dx`.
Finally the interior equation alone does not determine `∂_ν u`: on the unit ball, `u₀ = 0` and
`u₁(x) = x₃` are both harmonic but have different normal derivatives.
-/

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Elliptic

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- **Green's identity for `Δu + ⟨B,∇u⟩ + cu = f`.** -/
theorem green_identity_drift (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {u ψ : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hψ : ContDiffOn ℝ 1 ψ O) {B : EN m → EN m} {c f : EN m → ℝ} (hB : ContinuousOn B O)
    (hc : ContinuousOn c O) (hf : ContinuousOn f O)
    (heq : ∀ x ∈ Ω, laplacian u x + ⟪B x, gradient u x⟫ + c x * u x = f x) :
    ∫ x in frontier Ω, ψ x * ⟪gradient u x, ν x⟫ ∂μHE[m] =
      (∫ x in Ω, ⟪gradient u x, gradient ψ x⟫) +
        ∫ x in Ω, (f x - ⟪B x, gradient u x⟫ - c x * u x) * ψ x := by
  have hG := green_first_identity hm hΩ hb hC1 hO hΩO hψ hu hν
  have hgradu : ContinuousOn (fun y => gradient u y) O := (contDiffOn_gradient hO hu).continuousOn
  have hgradψ : ContinuousOn (fun y => gradient ψ y) O := by
    have : ContinuousOn (fderiv ℝ ψ) O := hψ.continuousOn_fderiv_of_isOpen hO le_rfl
    exact (InnerProductSpace.toDual ℝ (EN m)).symm.continuous.comp_continuousOn this
  have h1 : IntegrableOn (fun x => ⟪gradient u x, gradient ψ x⟫) Ω :=
    integrableOn_of_continuousOn hb hΩO (hgradu.inner hgradψ)
  have h2 : IntegrableOn (fun x => (f x - ⟪B x, gradient u x⟫ - c x * u x) * ψ x) Ω :=
    integrableOn_of_continuousOn hb hΩO
      (((hf.sub (hB.inner hgradu)).sub (hc.mul hu.continuousOn)).mul hψ.continuousOn)
  rw [← hG, ← integral_add h1 h2]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  have h := heq x hx
  have hlap : laplacian u x = f x - ⟪B x, gradient u x⟫ - c x * u x := by linarith
  rw [hlap, real_inner_comm (gradient u x) (gradient ψ x)]
  ring

/-- **Weak form of the Neumann problem**: if `∂_ν u = g` on `∂Ω`, then for every `ψ ∈ C¹(Ω̄)`
`∫_Ω ∇u·∇ψ + ∫_Ω (f − ⟨B,∇u⟩ − cu) ψ = ∫_{∂Ω} g ψ dS`. -/
theorem neumann_weak_form (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {u ψ : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hψ : ContDiffOn ℝ 1 ψ O) {B : EN m → EN m} {c f g : EN m → ℝ} (hB : ContinuousOn B O)
    (hc : ContinuousOn c O) (hf : ContinuousOn f O)
    (heq : ∀ x ∈ Ω, laplacian u x + ⟪B x, gradient u x⟫ + c x * u x = f x)
    (hg : ∀ x ∈ frontier Ω, ⟪gradient u x, ν x⟫ = g x) :
    (∫ x in Ω, ⟪gradient u x, gradient ψ x⟫) +
        ∫ x in Ω, (f x - ⟪B x, gradient u x⟫ - c x * u x) * ψ x =
      ∫ x in frontier Ω, g x * ψ x ∂μHE[m] := by
  rw [← green_identity_drift hm hΩ hb hC1 hO hΩO hν hu hψ hB hc hf heq]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
  rw [hg x hx, mul_comm]

/-- **Flux compatibility**: `∫_{∂Ω} g dS = ∫_Ω (f − ⟨B,∇u⟩ − cu) dx` (the weak form with `ψ ≡ 1`). -/
theorem neumann_compatibility_general (hm : 0 < m) (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    (hν : IsOutwardNormal Ω ν) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O)
    {B : EN m → EN m} {c f g : EN m → ℝ} (hB : ContinuousOn B O)
    (hc : ContinuousOn c O) (hf : ContinuousOn f O)
    (heq : ∀ x ∈ Ω, laplacian u x + ⟪B x, gradient u x⟫ + c x * u x = f x)
    (hg : ∀ x ∈ frontier Ω, ⟪gradient u x, ν x⟫ = g x) :
    ∫ x in frontier Ω, g x ∂μHE[m] = ∫ x in Ω, (f x - ⟪B x, gradient u x⟫ - c x * u x) := by
  have h := neumann_weak_form hm hΩ hb hC1 hO hΩO hν hu (ψ := fun _ => (1 : ℝ)) contDiffOn_const
    hB hc hf heq hg
  have hgrad1 : ∀ x, gradient (fun _ : EN m => (1 : ℝ)) x = 0 := fun x => gradient_fun_const x 1
  simp only [hgrad1, inner_zero_right, integral_zero, zero_add, mul_one] at h
  exact h.symm

/-! ### The interior equation does not determine the normal derivative -/

/-- The vertical unit vector `(0, 1) ∈ EN 2`. -/
def northPole : EN 2 := WithLp.toLp 2 ((0 : EM 2), (1 : ℝ))

theorem gradient_inner_const (e x : EN m) : gradient (fun y => ⟪e, y⟫) x = e := by
  have hf : fderiv ℝ (fun y : EN m => ⟪e, y⟫) x = innerSL ℝ e := by
    have : (fun y : EN m => ⟪e, y⟫) = innerSL ℝ e := rfl
    rw [this, ContinuousLinearMap.fderiv]
  unfold gradient
  rw [hf]
  refine ext_inner_right ℝ fun v => ?_
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem laplacian_inner_const (e x : EN m) : laplacian (fun y => ⟪e, y⟫) x = 0 := by
  unfold laplacian div
  have : (fun y => gradient (fun y : EN m => ⟪e, y⟫) y) = fun _ => e :=
    funext fun y => gradient_inner_const e y
  rw [this, fderiv_fun_const]
  simp

theorem laplacian_zero_fun (x : EN m) : laplacian (fun _ : EN m => (0 : ℝ)) x = 0 := by
  unfold laplacian div
  have : (fun y => gradient (fun _ : EN m => (0 : ℝ)) y) = fun _ => (0 : EN m) :=
    funext fun y => gradient_fun_const y 0
  rw [this, fderiv_fun_const]
  simp

theorem norm_northPole : ‖northPole‖ = 1 := by
  have h : ‖northPole‖ ^ 2 = 1 := by
    unfold northPole
    rw [← real_inner_self_eq_norm_sq]
    simp
  nlinarith [norm_nonneg northPole]

/-- **The interior equation alone does not determine `∂_ν u`**: on the unit ball `B₁(0) ⊆ ℝ³`
(with `B = 0`, `c = 0`, `f = 0`), both `u₀ = 0` and `u₁(x) = x₃` are harmonic, yet their normal
derivatives at the north pole differ (`0 ≠ 1`). -/
theorem normalDerivative_not_determined :
    ∃ u₀ u₁ : EN 2 → ℝ, ContDiffOn ℝ 2 u₀ Set.univ ∧ ContDiffOn ℝ 2 u₁ Set.univ ∧
      (∀ x ∈ Metric.ball (0 : EN 2) 1, laplacian u₀ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EN 2) 1, laplacian u₁ x = 0) ∧
      ∃ x ∈ frontier (Metric.ball (0 : EN 2) 1),
        ⟪gradient u₀ x, x⟫ ≠ ⟪gradient u₁ x, x⟫ := by
  refine ⟨fun _ => 0, fun y => ⟪northPole, y⟫, contDiffOn_const,
    (innerSL ℝ northPole).contDiff.contDiffOn, fun x _ => laplacian_zero_fun x,
    fun x _ => laplacian_inner_const northPole x, northPole, ?_, ?_⟩
  · rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
    exact norm_northPole
  · rw [gradient_fun_const, gradient_inner_const, inner_zero_left, real_inner_self_eq_norm_sq,
      norm_northPole]
    norm_num

end Elliptic
