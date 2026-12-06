import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Compatibility condition for the Neumann problem

By the divergence theorem, a `C²(Ω̄)` solution of `Δu = f` in `Ω`, `∂_νu = g` on `∂Ω` must satisfy
`∫_Ω f = ∫_∂Ω g dS`. In particular `Δu = f`, `∂_νu = 1` has no solution unless
`∫_Ω f = |∂Ω|`, so for suitable continuous `f` (e.g. a constant with the wrong integral) there is
no `C²` solution.

Here `Ω` is a bounded set with `C¹` boundary in a finite-dimensional real inner product space `E`,
`Δ` is Mathlib's Laplacian, the surface measure is `PDEResLib.boundaryMeasure Ω` and
`ν = PDEResLib.outwardNormal Ω` is the outward unit normal.
-/

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace Laplacian

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- **Gauss**: `∫_Ω Δu = ∫_∂Ω ∂_νu dS` for `u ∈ C²` on a neighbourhood of `Ω̄`. -/
theorem integral_laplacian_eq_boundary_flux (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in Ω, Δ u x = ∫ x, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
        ∂PDEResLib.boundaryMeasure Ω := by
  rw [hC1.setIntegral_laplacian_eq_inner_gradient hb hO hΩO hu]

/-- **Compatibility**: a solution of `Δu = f`, `∂_νu = g` forces `∫_Ω f = ∫_∂Ω g dS`. -/
theorem neumann_compatibility (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {f g : E → ℝ} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hpde : ∀ x ∈ Ω, Δ u x = f x)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = g x) :
    ∫ x in Ω, f x = ∫ x, g x ∂PDEResLib.boundaryMeasure Ω := by
  have h1 : ∫ x in Ω, f x = ∫ x in Ω, Δ u x :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx => (hpde x hx).symm
  have h2 : ∫ x, g x ∂PDEResLib.boundaryMeasure Ω =
      ∫ x, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => (hbc x hx).symm
  rw [h1, h2]
  exact integral_laplacian_eq_boundary_flux hb hC1 hO hΩO hu

/-- **Non-existence**: for some continuous `f` (a suitable constant), `Δu = f`, `∂_νu = 1` has no
`C²` solution on a neighbourhood of `Ω̄`. -/
theorem exists_continuous_no_neumann_solution (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) :
    ∃ f : E → ℝ, Continuous f ∧ ¬ ∃ u : E → ℝ, ContDiffOn ℝ 2 u O ∧
      (∀ x ∈ Ω, Δ u x = f x) ∧
        ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 1 := by
  -- Volume of Ω is positive and finite
  have hfin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hb.isCompact_closure.measure_lt_top
  have hV_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hΩ.measure_pos volume hne)) hfin.ne
  -- Argue by contradiction: suppose every continuous f admits a C² solution
  by_contra hall
  push Not at hall
  -- Apply to f = 0 and f = 1
  obtain ⟨u₀, hu₀, hpde₀, hbc₀⟩ := hall (fun _ => 0) continuous_const
  obtain ⟨u₁, hu₁, hpde₁, hbc₁⟩ := hall (fun _ => 1) continuous_const
  -- By neumann_compatibility, ∫_Ω f = ∫_∂Ω 1 for both
  have e₀ := neumann_compatibility hΩ hb hC1 hO hΩO hu₀ hpde₀ hbc₀
  have e₁ := neumann_compatibility hΩ hb hC1 hO hΩO hu₁ hpde₁ hbc₁
  -- Simplify the constant integrals
  simp only [integral_const, smul_eq_mul, mul_zero, mul_one, Measure.real,
    Measure.restrict_apply_univ] at e₀ e₁
  -- e₀ : 0 = ... , e₁ : V = ...  ⟹  V = 0, contradicting V > 0
  linarith

/-- **Compatibility for the Neumann problem `Δu − Ku = f`, `∂_νu = g`** (`K ∈ ℝ`): integrating
the equation over `Ω` and applying Gauss' theorem gives `∫_∂Ω g dS = ∫_Ω f + K ∫_Ω u`. For `K = 0`
this is the compatibility condition `∫_Ω f = ∫_∂Ω g dS`; for `K ≠ 0` it determines the mean of `u`
instead. -/
theorem neumann_compatibility_helmholtz (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {K : ℝ} {f g : E → ℝ} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hpde : ∀ x ∈ Ω, Δ u x - K * u x = f x)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = g x) :
    ∫ x, g x ∂PDEResLib.boundaryMeasure Ω = (∫ x in Ω, f x) + K * ∫ x in Ω, u x := by
  have hlap : ContinuousOn (Δ u) O := hu.continuousOn_laplacian hO
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hIu : IntegrableOn u Ω :=
    ((hu.continuousOn.mono hΩO).integrableOn_compact hK).mono_set subset_closure
  have hIlap : IntegrableOn (Δ u) Ω :=
    ((hlap.mono hΩO).integrableOn_compact hK).mono_set subset_closure
  have h1 : ∫ x in Ω, f x = ∫ x in Ω, (Δ u x - K * u x) :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx => (hpde x hx).symm
  have h2 : ∫ x, g x ∂PDEResLib.boundaryMeasure Ω =
      ∫ x, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => (hbc x hx).symm
  rw [h2, ← integral_laplacian_eq_boundary_flux hb hC1 hO hΩO hu, h1,
    integral_sub hIlap (hIu.const_mul K), integral_const_mul]
  ring

end Elliptic
