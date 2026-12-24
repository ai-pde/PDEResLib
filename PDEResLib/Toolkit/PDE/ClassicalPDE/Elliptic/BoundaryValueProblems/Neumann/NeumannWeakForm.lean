import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.DivergenceField
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Green's identity for elliptic equations with drift; the weak Neumann form

For `u ∈ C²(Ω̄)` solving `Δu + ⟨B, ∇u⟩ + c u = f` in a bounded `C¹` domain `Ω` of a
finite-dimensional real inner product space `E` (`Δ` Mathlib's Laplacian, surface measure
`PDEResLib.boundaryMeasure Ω`) and every `ψ ∈ C¹(Ω̄)`, the divergence theorem (Green's first
identity) gives

  `∫_{∂Ω} ψ ∂_ν u dS = ∫_Ω ∇u·∇ψ dx + ∫_Ω (f − ⟨B,∇u⟩ − c u) ψ dx`.

Under a Neumann condition `∂_ν u = g` this is the weak form of the boundary value problem, and
`ψ ≡ 1` gives the flux compatibility identity `∫_{∂Ω} g dS = ∫_Ω (f − ⟨B,∇u⟩ − c u) dx`.
Finally the interior equation alone does not determine `∂_ν u`: on the unit ball of `ℝ³`,
`u₀ = 0` and `u₁(x) = x₃` are both harmonic but have different normal derivatives.
-/

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal Laplacian

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **Green's identity for `Δu + ⟨B,∇u⟩ + cu = f`.** -/
theorem integral_boundaryMeasure_mul_inner_gradient_eq (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u ψ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hψ : ContDiffOn ℝ 1 ψ O) {B : E → E} {c f : E → ℝ} (hB : ContinuousOn B O)
    (hc : ContinuousOn c O) (hf : ContinuousOn f O)
    (heq : ∀ x ∈ Ω, Δ u x + ⟪B x, gradient u x⟫ + c x * u x = f x) :
    ∫ x, ψ x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω =
      (∫ x in Ω, ⟪gradient u x, gradient ψ x⟫) +
        ∫ x in Ω, (f x - ⟪B x, gradient u x⟫ - c x * u x) * ψ x := by
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO hψ hu
  have hgradu : ContinuousOn (gradient u) O :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hO (by norm_num))
  have hgradψ : ContinuousOn (gradient ψ) O :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hψ.continuousOn_fderiv_of_isOpen hO le_rfl)
  have hK := hb.isCompact_closure
  have h1 : IntegrableOn (fun x => ⟪gradient u x, gradient ψ x⟫) Ω :=
    (((hgradu.inner (𝕜 := ℝ) hgradψ).mono hΩO).integrableOn_compact hK).mono_set subset_closure
  have h2 : IntegrableOn (fun x => (f x - ⟪B x, gradient u x⟫ - c x * u x) * ψ x) Ω :=
    (((((hf.fun_sub (hB.inner (𝕜 := ℝ) hgradu)).fun_sub (hc.fun_mul hu.continuousOn)).fun_mul
      hψ.continuousOn).mono
      hΩO).integrableOn_compact hK).mono_set subset_closure
  rw [← hG, ← integral_add h1 h2]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  have h := heq x hx
  have hlap : Δ u x = f x - ⟪B x, gradient u x⟫ - c x * u x := by linarith
  rw [hlap, real_inner_comm (gradient u x) (gradient ψ x)]
  ring

/-- **Weak form of the Neumann problem**: if `∂_ν u = g` on `∂Ω`, then for every `ψ ∈ C¹(Ω̄)`
`∫_Ω ∇u·∇ψ + ∫_Ω (f − ⟨B,∇u⟩ − cu) ψ = ∫_{∂Ω} g ψ dS`. -/
theorem neumann_weak_form (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u ψ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hψ : ContDiffOn ℝ 1 ψ O) {B : E → E} {c f g : E → ℝ} (hB : ContinuousOn B O)
    (hc : ContinuousOn c O) (hf : ContinuousOn f O)
    (heq : ∀ x ∈ Ω, Δ u x + ⟪B x, gradient u x⟫ + c x * u x = f x)
    (hg : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = g x) :
    (∫ x in Ω, ⟪gradient u x, gradient ψ x⟫) +
        ∫ x in Ω, (f x - ⟪B x, gradient u x⟫ - c x * u x) * ψ x =
      ∫ x, g x * ψ x ∂PDEResLib.boundaryMeasure Ω := by
  rw [← integral_boundaryMeasure_mul_inner_gradient_eq hΩ hb hC1 hO hΩO hu hψ hB hc hf heq]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
  rw [hg x hx, mul_comm]

/-- **Flux compatibility**: `∫_{∂Ω} g dS = ∫_Ω (f − ⟨B,∇u⟩ − cu) dx` (the weak form with
`ψ ≡ 1`). -/
theorem neumann_compatibility_general (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    {B : E → E} {c f g : E → ℝ} (hB : ContinuousOn B O)
    (hc : ContinuousOn c O) (hf : ContinuousOn f O)
    (heq : ∀ x ∈ Ω, Δ u x + ⟪B x, gradient u x⟫ + c x * u x = f x)
    (hg : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = g x) :
    ∫ x, g x ∂PDEResLib.boundaryMeasure Ω = ∫ x in Ω, (f x - ⟪B x, gradient u x⟫ - c x * u x) := by
  have h := neumann_weak_form hΩ hb hC1 hO hΩO hu (ψ := fun _ => (1 : ℝ)) contDiffOn_const
    hB hc hf heq hg
  have hgrad1 : ∀ x, gradient (fun _ : E => (1 : ℝ)) x = 0 := fun x => gradient_fun_const x 1
  simp only [hgrad1, inner_zero_right, integral_zero, zero_add, mul_one] at h
  exact h.symm

/-! ### The interior equation does not determine the normal derivative -/

/-- The vertical unit vector `e₃ = (0, 0, 1) ∈ ℝ³`. -/
noncomputable def northPole : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ (fun y => ⟪e, y⟫) x` vanishes. -/
theorem laplacian_inner_const (e x : E) : Δ (fun y => ⟪e, y⟫) x = 0 := by
  rw [← PDEResLib.trace_fderiv_gradient_eq_laplacian (u := fun y : E => ⟪e, y⟫)
    (innerSL ℝ e).contDiff.contDiffAt]
  have : gradient (fun y : E => ⟪e, y⟫) = fun _ => e :=
    funext (PDEResLib.Laplace.gradient_inner_left e)
  rw [this, fderiv_fun_const]
  simp

/-- The norm of `northPole` equals one. -/
theorem norm_northPole : ‖northPole‖ = 1 := by
  simp [northPole]

/-- **The interior equation alone does not determine `∂_ν u`**: on the unit ball `B₁(0) ⊆ ℝ³`
(with `B = 0`, `c = 0`, `f = 0`), both `u₀ = 0` and `u₁(x) = x₃` are harmonic, yet their normal
derivatives at the north pole differ (`0 ≠ 1`). -/
theorem normalDerivative_not_determined :
    ∃ u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ 2 u₀ Set.univ ∧
      ContDiffOn ℝ 2 u₁ Set.univ ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Δ u₀ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Δ u₁ x = 0) ∧
      ∃ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
        ⟪gradient u₀ x, x⟫ ≠ ⟪gradient u₁ x, x⟫ := by
  refine ⟨fun _ => 0, fun y => ⟪northPole, y⟫, contDiffOn_const,
    (innerSL ℝ northPole).contDiff.contDiffOn, fun x _ => by simp,
    fun x _ => laplacian_inner_const northPole x, northPole, ?_, ?_⟩
  · rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
    exact norm_northPole
  · rw [gradient_fun_const, PDEResLib.Laplace.gradient_inner_left, inner_zero_left,
      real_inner_self_eq_norm_sq, norm_northPole]
    norm_num

end Elliptic
