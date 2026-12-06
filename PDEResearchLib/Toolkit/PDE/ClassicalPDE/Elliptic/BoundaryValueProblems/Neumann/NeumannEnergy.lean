import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinUniqueness
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.NeumannCompatibility
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy identities and uniqueness for Laplace/Poisson problems on bounded `C¹` domains in `ℝⁿ`

Everything here lives on a finite-dimensional real inner product space `E` (with Mathlib's
Laplacian `Δ`), for `Ω` open, bounded, with `C¹` boundary (`PDEResLib.HasCkBoundary 1 Ω`) and
outward unit normal `ν = PDEResLib.outwardNormal Ω`; the boundary is `frontier Ω` with surface
measure `PDEResLib.boundaryMeasure Ω`, functions are `C²` on an open neighbourhood
`O ⊇ closure Ω`.

Main results (all consequences of Green's first identity,
`PDEResLib.HasCkBoundary.setIntegral_mul_laplacian_add_inner_gradient_eq`):

* `energy_identity` — `∫_Ω |∇u|² = ∫_{∂Ω} u ∂_νu − ∫_Ω u Δu`;
* `gradient_eq_zero_of_integral_sq_eq_zero`, `exists_eq_const_closure_of_gradient_eq_zero` —
  `∫_Ω |∇u|² = 0 ⇒ ∇u = 0 on Ω ⇒ u ≡ K on closure Ω` (`Ω` connected);
* `eq_zero_of_gradient_eq_zero_of_frontier_eq_zero` — `∇u = 0` on `Ω` and `u = 0` on `∂Ω` force
  `u = 0` on `closure Ω` for *every* bounded open `Ω` (componentwise argument, no connectedness);
* `exists_eq_const_of_neumann_harmonic`, `neumann_unique_up_to_const` — a harmonic function with
  `∂_νu = 0` on a connected domain is constant; two solutions of `Δu = f`, `∂_νu = g` differ by a
  constant;
* `eq_zero_of_dirichlet_harmonic`, `dirichlet_unique` — Dirichlet uniqueness by the energy method
  (no connectedness needed);
* `integral_eq_zero_of_neumann_zero`: `−Δu = f`, `∂_νu = 0 ⇒ ∫_Ω f = 0` (from the compatibility
  condition `Elliptic.neumann_compatibility`, `Δu = f`, `∂_νu = g ⇒ ∫_Ω f = ∫_{∂Ω} g dS`);
* `robin_energy_identity_var`, `eq_zero_of_robin_var`, `robin_unique_var` — the Robin problem
  `∂_νu + a(x) u = h` with a variable coefficient `a > 0` on `∂Ω` (no connectedness needed);
* `energy_identity_reaction`, `eq_zero_of_reaction_dirichlet`, `eq_zero_of_reaction_neumann`,
  `reaction_dirichlet_unique` — `−Δu + c u = f` with `c ≥ 0`.
-/

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal Laplacian

namespace Elliptic.Neumann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-! ### Pointwise/continuity helpers -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of a `C¹` function on an open set is continuous there. -/
lemma continuousOn_gradient {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) : ContinuousOn (fun y => gradient u y) O := by
  have h : ContinuousOn (fderiv ℝ u) O := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn h

/-! ### (i) The energy identity -/

/-- **Energy identity**: `∫_Ω |∇u|² = ∫_{∂Ω} u ∂_νu dS − ∫_Ω u Δu` for `u ∈ C²(O)`, `O ⊇ Ω̄`. -/
theorem energy_identity (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : PDEResLib.HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in Ω, ‖gradient u x‖ ^ 2 =
      (∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
          ∂PDEResLib.boundaryMeasure Ω) - ∫ x in Ω, u x * Δ u x := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO hu1 hu
  have hgrad : ContinuousOn (fun y => gradient u y) O := continuousOn_gradient hO hu1
  have h1 : IntegrableOn (fun x => u x * Δ u x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO
      (hu1.continuousOn.mul (hu.continuousOn_laplacian hO))
  have h2 : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hgrad.norm.pow 2)
  have hsplit : ∫ x in Ω, (u x * Δ u x + ⟪gradient u x, gradient u x⟫) =
      (∫ x in Ω, u x * Δ u x) + ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    rw [real_inner_self_eq_norm_sq]
  linarith [hG, hsplit]

/-! ### From vanishing Dirichlet energy to constancy -/

/-- If `∫_Ω |∇u|² = 0` for a `C¹` function on a neighbourhood of `Ω̄`, then `∇u = 0` on `Ω`. -/
theorem gradient_eq_zero_of_integral_sq_eq_zero (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hE : ∫ x in Ω, ‖gradient u x‖ ^ 2 = 0) :
    ∀ x ∈ Ω, gradient u x = 0 := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hsq : ContinuousOn (fun y => ‖gradient u y‖ ^ 2) O :=
    (continuousOn_gradient hO hu).norm.pow 2
  intro x hx
  have h := PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hsq.mono hΩsub)
    (fun y _ => sq_nonneg _) (integrableOn_of_continuousOn_closure hb hΩO hsq) hE x hx
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous function on `O ⊇ closure Ω` that vanishes on `Ω` vanishes on `closure Ω`. -/
theorem eq_zero_closure_of_eq_zero {O : Set E} (hΩO : closure Ω ⊆ O) {F : E → E}
    (hF : ContinuousOn F O) (h : ∀ x ∈ Ω, F x = 0) : ∀ x ∈ closure Ω, F x = 0 :=
  Set.EqOn.of_subset_closure (f := F) (g := fun _ => 0) (fun y hy => h y hy)
    (hF.mono hΩO) continuousOn_const subset_closure subset_rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `∇u = 0` on the connected open set `Ω` and `u` is `C¹` near `closure Ω`, then `u` is a
constant `K` on `closure Ω`. -/
theorem exists_eq_const_closure_of_gradient_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {O : Set E} (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hgrad : ∀ x ∈ Ω, gradient u x = 0) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, u x = K := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hdf0 : Set.EqOn (fderiv ℝ u) 0 Ω := fun x hx =>
    ContinuousLinearMap.ext fun v => by
      rw [← InnerProductSpace.toDual_symm_apply, ← gradient, hgrad x hx, inner_zero_left]
      simp
  have hdiff : DifferentiableOn ℝ u Ω := (hu.mono hΩsub).differentiableOn one_ne_zero
  obtain ⟨K, hK⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn hdiff hdf0
  refine ⟨K, fun x hx => ?_⟩
  exact (Set.EqOn.of_subset_closure (f := u) (g := fun _ => K) (fun y hy => hK y hy)
    (hu.continuousOn.mono hΩO) continuousOn_const subset_closure subset_rfl) hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Vanishing from the boundary, without connectedness**: if `∇u = 0` on the bounded open set
`Ω`, `u` is `C¹` near `closure Ω`, and `u = 0` on `∂Ω`, then `u = 0` on `closure Ω`.  Each connected
component `C` of `Ω` is open and bounded, so `∂C ≠ ∅`, and `∂C ⊆ ∂Ω`; `u` is a constant on
`closure C`, namely its value `0` at a point of `∂C`. -/
theorem eq_zero_of_gradient_eq_zero_of_frontier_eq_zero [Nontrivial E] (hΩ : IsOpen Ω)
    (hb : IsBounded Ω)
    {O : Set E} (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hgrad : ∀ x ∈ Ω, gradient u x = 0)
    (hbc : ∀ x ∈ frontier Ω, u x = 0) : ∀ x ∈ closure Ω, u x = 0 := by
  suffices hΩ0 : ∀ x ∈ Ω, u x = 0 from
    Set.EqOn.of_subset_closure (f := u) (g := fun _ => 0) (fun y hy => hΩ0 y hy)
      (hu.continuousOn.mono hΩO) continuousOn_const subset_closure subset_rfl
  intro x hx
  set C := connectedComponentIn Ω x with hC
  have hCopen : IsOpen C := hΩ.connectedComponentIn
  have hCsub : C ⊆ Ω := connectedComponentIn_subset Ω x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCconn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCb : IsBounded C := hb.subset hCsub
  have hCO : closure C ⊆ O := (closure_mono hCsub).trans hΩO
  obtain ⟨K, hK⟩ := exists_eq_const_closure_of_gradient_eq_zero hCopen hCconn hCO hu
    (fun y hy => hgrad y (hCsub hy))
  obtain ⟨x₀, hx₀⟩ : (frontier C).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x, hxC⟩, fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hCb)⟩
  have hx₀cl : x₀ ∈ closure Ω := closure_mono hCsub (frontier_subset_closure hx₀)
  have hx₀nΩ : x₀ ∉ Ω := by
    intro hx₀Ω
    have hnhds : connectedComponentIn Ω x₀ ∈ nhds x₀ :=
      hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx₀Ω)
    obtain ⟨y, hy₁, hy₂⟩ :=
      mem_closure_iff_nhds.mp (frontier_subset_closure hx₀) _ hnhds
    have heq : connectedComponentIn Ω x₀ = C :=
      (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
    have hx₀C : x₀ ∈ C := heq ▸ mem_connectedComponentIn hx₀Ω
    rw [hCopen.frontier_eq] at hx₀
    exact hx₀.2 hx₀C
  have hx₀fr : x₀ ∈ frontier Ω := by
    rw [frontier, hΩ.interior_eq]
    exact ⟨hx₀cl, hx₀nΩ⟩
  have hK0 : K = 0 := by rw [← hK x₀ (frontier_subset_closure hx₀), hbc x₀ hx₀fr]
  rw [hK x (subset_closure hxC), hK0]

/-! ### (ii) Neumann and Dirichlet uniqueness by the energy method -/

/-- **Neumann uniqueness**: a `C²` function harmonic in the bounded connected `C¹` domain `Ω`
with `∂_νu = 0` on `∂Ω` is constant on `closure Ω`. -/
theorem exists_eq_const_of_neumann_harmonic (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hlap : ∀ x ∈ Ω, Δ u x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, u x = K := by
  have hE := energy_identity hΩ hb hC1 hO hΩO hu
  have hbd : ∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hbc x hx, mul_zero]
  have hint : ∫ x in Ω, u x * Δ u x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hlap x hx, mul_zero]
  rw [hbd, hint, sub_zero] at hE
  exact exists_eq_const_closure_of_gradient_eq_zero hΩ hconn hΩO (hu.of_le one_le_two)
    (gradient_eq_zero_of_integral_sq_eq_zero hΩ hb hO hΩO (hu.of_le one_le_two) hE)

/-- **Neumann data determine the solution up to a constant**: two `C²` solutions of `Δu = f` in
`Ω`, `∂_νu = g` on `∂Ω` (`Ω` bounded, connected, `C¹`) differ by a constant on `closure Ω`. -/
theorem neumann_unique_up_to_const (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O)
    {f g u₁ u₂ : E → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ O) (hu₂ : ContDiffOn ℝ 2 u₂ O)
    (hpde₁ : ∀ x ∈ Ω, Δ u₁ x = f x) (hpde₂ : ∀ x ∈ Ω, Δ u₂ x = f x)
    (hbc₁ : ∀ x ∈ frontier Ω, ⟪gradient u₁ x, PDEResLib.outwardNormal Ω x⟫ = g x)
    (hbc₂ : ∀ x ∈ frontier Ω, ⟪gradient u₂ x, PDEResLib.outwardNormal Ω x⟫ = g x) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, u₁ x = u₂ x + K := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw : ContDiffOn ℝ 2 (fun y => u₁ y - u₂ y) O := hu₁.sub hu₂
  have hlap : ∀ x ∈ Ω, Δ (fun y => u₁ y - u₂ y) x = 0 := fun x hx => by
    rw [show Δ (fun y => u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx))), hpde₁ x hx,
        hpde₂ x hx, sub_self]
  have hbc : ∀ x ∈ frontier Ω,
      ⟪gradient (fun y => u₁ y - u₂ y) x, PDEResLib.outwardNormal Ω x⟫ = 0 := fun x hx => by
    rw [PDEResLib.Laplace.gradient_sub
        (((hu₁.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero)
        (((hu₂.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero),
      inner_sub_left, hbc₁ x hx, hbc₂ x hx, sub_self]
  obtain ⟨K, hK⟩ := exists_eq_const_of_neumann_harmonic hΩ hb hC1 hconn hO hΩO hw hlap hbc
  exact ⟨K, fun x hx => by have := hK x hx; linarith⟩

/-- **Dirichlet uniqueness (energy method)**: a `C²` function harmonic in the bounded `C¹` domain
`Ω` and vanishing on `∂Ω` vanishes on `closure Ω` (no connectedness needed). -/
theorem eq_zero_of_dirichlet_harmonic [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hlap : ∀ x ∈ Ω, Δ u x = 0) (hbc : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ x ∈ closure Ω, u x = 0 := by
  have hE := energy_identity hΩ hb hC1 hO hΩO hu
  have hbd : ∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hbc x hx, zero_mul]
  have hint : ∫ x in Ω, u x * Δ u x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hlap x hx, mul_zero]
  rw [hbd, hint, sub_zero] at hE
  exact eq_zero_of_gradient_eq_zero_of_frontier_eq_zero hΩ hb hΩO (hu.of_le one_le_two)
    (gradient_eq_zero_of_integral_sq_eq_zero hΩ hb hO hΩO (hu.of_le one_le_two) hE) hbc

/-- **Uniqueness for the Dirichlet problem** `Δu = f` in `Ω`, `u = g` on `∂Ω`. -/
theorem dirichlet_unique [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O)
    {f g u₁ u₂ : E → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ O) (hu₂ : ContDiffOn ℝ 2 u₂ O)
    (hpde₁ : ∀ x ∈ Ω, Δ u₁ x = f x) (hpde₂ : ∀ x ∈ Ω, Δ u₂ x = f x)
    (hbc₁ : ∀ x ∈ frontier Ω, u₁ x = g x) (hbc₂ : ∀ x ∈ frontier Ω, u₂ x = g x) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw : ContDiffOn ℝ 2 (fun y => u₁ y - u₂ y) O := hu₁.sub hu₂
  have hlap : ∀ x ∈ Ω, Δ (fun y => u₁ y - u₂ y) x = 0 := fun x hx => by
    rw [show Δ (fun y => u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx))), hpde₁ x hx,
        hpde₂ x hx, sub_self]
  have hbc : ∀ x ∈ frontier Ω, u₁ x - u₂ x = 0 := fun x hx => by
    rw [hbc₁ x hx, hbc₂ x hx, sub_self]
  have h := eq_zero_of_dirichlet_harmonic hΩ hb hC1 hO hΩO hw hlap hbc
  intro x hx
  have := h x hx
  linarith

/-! ### (iii) The Neumann compatibility condition -/

/-- **Homogeneous Neumann compatibility**: a `C²` solution of `−Δu = f` in `Ω`, `∂_νu = 0` on `∂Ω`
forces `∫_Ω f = 0`. -/
theorem integral_eq_zero_of_neumann_zero (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {f u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hpde : ∀ x ∈ Ω, -Δ u x = f x)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∫ x in Ω, f x = 0 := by
  have h := Elliptic.neumann_compatibility hΩ hb hC1 hO hΩO hu (f := fun x => Δ u x)
    (g := fun _ => 0) (fun x _ => rfl) hbc
  have hf : ∫ x in Ω, f x = -∫ x in Ω, Δ u x := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ.measurableSet fun x hx => (hpde x hx).symm
  rw [hf, h]
  simp

/-! ### (iv) The Robin problem with a variable coefficient `a(x) > 0` -/

/-- **Robin energy identity** for a harmonic `w` with `∂_νw + a w = 0` on `∂Ω`:
`∫_Ω |∇w|² + ∫_{∂Ω} a w² dS = 0`. -/
theorem robin_energy_identity_var (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {a w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w O)
    (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ + a x * w x = 0) :
    (∫ x in Ω, ‖gradient w x‖ ^ 2) + ∫ x, a x * w x ^ 2 ∂PDEResLib.boundaryMeasure Ω = 0 := by
  have hE := energy_identity hΩ hb hC1 hO hΩO hw
  have hint : ∫ x in Ω, w x * Δ w x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hlap x hx, mul_zero]
  have hbd : ∫ x, w x * ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω =
      ∫ x, -(a x * w x ^ 2) ∂PDEResLib.boundaryMeasure Ω := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    have h := hbc x hx
    have : ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ = -(a x * w x) := by linarith
    rw [this]; ring
  rw [hbd, integral_neg, hint, sub_zero] at hE
  linarith

/-- **Robin vanishing**: a harmonic `w ∈ C²(O)` with `∂_νw + a w = 0` on `∂Ω`, where `a > 0` on
`∂Ω`, vanishes on `closure Ω` (`Ω` bounded, `C¹`; no connectedness needed). -/
theorem eq_zero_of_robin_var [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {a w : E → ℝ}
    (ha : ∀ x ∈ frontier Ω, 0 < a x) (hw : ContDiffOn ℝ 2 w O)
    (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ + a x * w x = 0) :
    ∀ x ∈ closure Ω, w x = 0 := by
  have hw1 : ContDiffOn ℝ 1 w O := hw.of_le one_le_two
  have hE := robin_energy_identity_var hΩ hb hC1 hO hΩO hw hlap hbc
  have h1 : 0 ≤ ∫ x in Ω, ‖gradient w x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x, a x * w x ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx =>
      mul_nonneg (ha x hx).le (sq_nonneg _)
  have hE1 : ∫ x in Ω, ‖gradient w x‖ ^ 2 = 0 := by linarith
  have hgrad0 := gradient_eq_zero_of_integral_sq_eq_zero hΩ hb hO hΩO hw1 hE1
  have hgradcl : ∀ x ∈ closure Ω, gradient w x = 0 :=
    eq_zero_closure_of_eq_zero hΩO (continuousOn_gradient hO hw1) hgrad0
  -- on `∂Ω` the Robin condition reduces to `a w = 0`, so `w = 0` there
  have hbc0 : ∀ x ∈ frontier Ω, w x = 0 := by
    intro x hx
    have h := hbc x hx
    rw [hgradcl x (frontier_subset_closure hx), inner_zero_left, zero_add] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 (ha x hx).ne'
    · exact h0
  exact eq_zero_of_gradient_eq_zero_of_frontier_eq_zero hΩ hb hΩO hw1 hgrad0 hbc0

/-- **Uniqueness for the Poisson–Robin problem with variable coefficient**: two `C²` solutions of
`Δu = F` in `Ω`, `∂_νu + a u = h` on `∂Ω` with `a > 0` on `∂Ω` coincide on `closure Ω`. -/
theorem robin_unique_var [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O)
    {a F h u₁ u₂ : E → ℝ}
    (ha : ∀ x ∈ frontier Ω, 0 < a x) (hu₁ : ContDiffOn ℝ 2 u₁ O) (hu₂ : ContDiffOn ℝ 2 u₂ O)
    (hpde₁ : ∀ x ∈ Ω, Δ u₁ x = F x) (hpde₂ : ∀ x ∈ Ω, Δ u₂ x = F x)
    (hbc₁ : ∀ x ∈ frontier Ω, ⟪gradient u₁ x, PDEResLib.outwardNormal Ω x⟫ + a x * u₁ x = h x)
    (hbc₂ : ∀ x ∈ frontier Ω, ⟪gradient u₂ x, PDEResLib.outwardNormal Ω x⟫ + a x * u₂ x = h x) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw : ContDiffOn ℝ 2 (fun y => u₁ y - u₂ y) O := hu₁.sub hu₂
  have hlap : ∀ x ∈ Ω, Δ (fun y => u₁ y - u₂ y) x = 0 := fun x hx => by
    rw [show Δ (fun y => u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx))), hpde₁ x hx,
        hpde₂ x hx, sub_self]
  have hbc : ∀ x ∈ frontier Ω,
      ⟪gradient (fun y => u₁ y - u₂ y) x, PDEResLib.outwardNormal Ω x⟫ +
        a x * (u₁ x - u₂ x) = 0 := by
    intro x hx
    rw [PDEResLib.Laplace.gradient_sub
        (((hu₁.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero)
        (((hu₂.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero),
      inner_sub_left]
    have e1 := hbc₁ x hx
    have e2 := hbc₂ x hx
    linarith
  have key := eq_zero_of_robin_var hΩ hb hC1 hO hΩO ha hw hlap hbc
  intro x hx
  have := key x hx
  linarith

/-! ### (v) The reaction–diffusion operator `−Δu + c u` with `c ≥ 0` -/

/-- **Energy identity for `−Δu + c u = f`**:
`∫_Ω (|∇u|² + c u²) = ∫_{∂Ω} u ∂_νu dS + ∫_Ω f u`. -/
theorem energy_identity_reaction (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {c f u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hc : ContinuousOn c O) (heq : ∀ x ∈ Ω, -Δ u x + c x * u x = f x) :
    ∫ x in Ω, (‖gradient u x‖ ^ 2 + c x * u x ^ 2) =
      (∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
          ∂PDEResLib.boundaryMeasure Ω) + ∫ x in Ω, f x * u x := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hE := energy_identity hΩ hb hC1 hO hΩO hu
  have h1 : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO ((continuousOn_gradient hO hu1).norm.pow 2)
  have h2 : IntegrableOn (fun x => c x * u x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hc.mul (hu1.continuousOn.pow 2))
  have hsplit : ∫ x in Ω, (‖gradient u x‖ ^ 2 + c x * u x ^ 2) =
      (∫ x in Ω, ‖gradient u x‖ ^ 2) + ∫ x in Ω, c x * u x ^ 2 := integral_add h1 h2
  have hfu : ∫ x in Ω, f x * u x = (∫ x in Ω, c x * u x ^ 2) - ∫ x in Ω, u x * Δ u x := by
    have h3 : IntegrableOn (fun x => u x * Δ u x) Ω :=
      integrableOn_of_continuousOn_closure hb hΩO
      (hu1.continuousOn.mul (hu.continuousOn_laplacian hO))
    rw [← integral_sub h2 h3]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    have h := heq x hx
    rw [← h]; ring
  rw [hsplit, hfu]
  linarith

/-- **Dirichlet uniqueness for `−Δu + c u = f`, `c ≥ 0`**: a `C²` solution of `−Δu + c u = 0` in
the bounded `C¹` domain `Ω` with `u = 0` on `∂Ω` vanishes on `closure Ω`. -/
theorem eq_zero_of_reaction_dirichlet [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {c u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hc : ContinuousOn c O) (hc0 : ∀ x ∈ Ω, 0 ≤ c x)
    (heq : ∀ x ∈ Ω, -Δ u x + c x * u x = 0) (hbc : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ x ∈ closure Ω, u x = 0 := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hE := energy_identity_reaction hΩ hb hC1 hO hΩO hu hc (f := fun _ => 0) heq
  have hbd : ∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hbc x hx, zero_mul]
  simp only [zero_mul, integral_zero, hbd, add_zero] at hE
  have h1 : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO ((continuousOn_gradient hO hu1).norm.pow 2)
  have h2 : IntegrableOn (fun x => c x * u x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hc.mul (hu1.continuousOn.pow 2))
  rw [integral_add h1 h2] at hE
  have hA : 0 ≤ ∫ x in Ω, ‖gradient u x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have hB : 0 ≤ ∫ x in Ω, c x * u x ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x hx => mul_nonneg (hc0 x hx) (sq_nonneg _)
  have hE1 : ∫ x in Ω, ‖gradient u x‖ ^ 2 = 0 := by linarith
  exact eq_zero_of_gradient_eq_zero_of_frontier_eq_zero hΩ hb hΩO hu1
    (gradient_eq_zero_of_integral_sq_eq_zero hΩ hb hO hΩO hu1 hE1) hbc

/-- **Neumann uniqueness for `−Δu + c u = f`, `c ≥ 0`, `c ≢ 0`**: a `C²` solution of
`−Δu + c u = 0` in the bounded connected `C¹` domain `Ω` with `∂_νu = 0` on `∂Ω`, where `c ≥ 0`
on `Ω` and `c(x₀) > 0` at some `x₀ ∈ Ω`, vanishes on `closure Ω`. -/
theorem eq_zero_of_reaction_neumann (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {c u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hc : ContinuousOn c O) (hc0 : ∀ x ∈ Ω, 0 ≤ c x) (hcpos : ∃ x₀ ∈ Ω, 0 < c x₀)
    (heq : ∀ x ∈ Ω, -Δ u x + c x * u x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∀ x ∈ closure Ω, u x = 0 := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hE := energy_identity_reaction hΩ hb hC1 hO hΩO hu hc (f := fun _ => 0) heq
  have hbd : ∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hbc x hx, mul_zero]
  simp only [zero_mul, integral_zero, hbd, add_zero] at hE
  have h1 : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO ((continuousOn_gradient hO hu1).norm.pow 2)
  have h2 : IntegrableOn (fun x => c x * u x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hc.mul (hu1.continuousOn.pow 2))
  rw [integral_add h1 h2] at hE
  have hA : 0 ≤ ∫ x in Ω, ‖gradient u x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have hB : 0 ≤ ∫ x in Ω, c x * u x ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x hx => mul_nonneg (hc0 x hx) (sq_nonneg _)
  have hE1 : ∫ x in Ω, ‖gradient u x‖ ^ 2 = 0 := by linarith
  have hE2 : ∫ x in Ω, c x * u x ^ 2 = 0 := by linarith
  obtain ⟨K, hK⟩ := exists_eq_const_closure_of_gradient_eq_zero hΩ hconn hΩO hu1
    (gradient_eq_zero_of_integral_sq_eq_zero hΩ hb hO hΩO hu1 hE1)
  -- `c u² = 0` on `Ω`, so at `x₀` (where `c > 0`) `u = 0`, i.e. `K = 0`
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hcu : ∀ x ∈ Ω, c x * u x ^ 2 = 0 :=
    PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
      ((hc.mul (hu1.continuousOn.pow 2)).mono hΩsub)
      (fun x hx => mul_nonneg (hc0 x hx) (sq_nonneg _)) h2 hE2
  obtain ⟨x₀, hx₀, hcx₀⟩ := hcpos
  have hK0 : K = 0 := by
    have h := hcu x₀ hx₀
    rw [hK x₀ (subset_closure hx₀)] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hcx₀.ne'
    · exact pow_eq_zero_iff two_ne_zero |>.mp h0
  intro x hx
  rw [hK x hx, hK0]

/-- **Uniqueness for the Dirichlet problem for `−Δu + c u = f`** with `c ≥ 0`. -/
theorem reaction_dirichlet_unique [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O)
    {c f g u₁ u₂ : E → ℝ}
    (hc : ContinuousOn c O) (hc0 : ∀ x ∈ Ω, 0 ≤ c x)
    (hu₁ : ContDiffOn ℝ 2 u₁ O) (hu₂ : ContDiffOn ℝ 2 u₂ O)
    (hpde₁ : ∀ x ∈ Ω, -Δ u₁ x + c x * u₁ x = f x)
    (hpde₂ : ∀ x ∈ Ω, -Δ u₂ x + c x * u₂ x = f x)
    (hbc₁ : ∀ x ∈ frontier Ω, u₁ x = g x) (hbc₂ : ∀ x ∈ frontier Ω, u₂ x = g x) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw : ContDiffOn ℝ 2 (fun y => u₁ y - u₂ y) O := hu₁.sub hu₂
  have heq : ∀ x ∈ Ω, -Δ (fun y => u₁ y - u₂ y) x + c x * (u₁ x - u₂ x) = 0 :=
    fun x hx => by
      rw [show Δ (fun y => u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx)))]
      have e1 := hpde₁ x hx
      have e2 := hpde₂ x hx
      linarith
  have hbc : ∀ x ∈ frontier Ω, u₁ x - u₂ x = 0 := fun x hx => by
    rw [hbc₁ x hx, hbc₂ x hx, sub_self]
  have h := eq_zero_of_reaction_dirichlet hΩ hb hC1 hO hΩO hw hc hc0 heq hbc
  intro x hx
  have := h x hx
  linarith

/-! ### (vi) The Neumann problem and the Poincaré–Wirtinger inequality -/

/-- **Cauchy–Schwarz on `Ω`** for functions continuous on a neighbourhood `O ⊇ closure Ω` of the
bounded set `Ω`: `∫_Ω f g ≤ √(∫_Ω f²) √(∫_Ω g²)`. -/
theorem setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn (hb : IsBounded Ω) {O : Set E}
    (hΩO : closure Ω ⊆ O) {f g : E → ℝ} (hf : ContinuousOn f O) (hg : ContinuousOn g O) :
    ∫ x in Ω, f x * g x ≤ Real.sqrt (∫ x in Ω, f x ^ 2) * Real.sqrt (∫ x in Ω, g x ^ 2) := by
  set μ := volume.restrict Ω with hμ
  have hfi : IntegrableOn f Ω := integrableOn_of_continuousOn_closure hb hΩO hf
  have hgi : IntegrableOn g Ω := integrableOn_of_continuousOn_closure hb hΩO hg
  have hf2 : IntegrableOn (fun x => f x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hf.pow 2)
  have hg2 : IntegrableOn (fun x => g x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hg.pow 2)
  have hfLp : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hfi.aestronglyMeasurable).mpr hf2
  have hgLp : MemLp g (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hgi.aestronglyMeasurable).mpr hg2
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfLp hgLp
  have h1 : ∫ x, f x * g x ∂μ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    have hint : Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
      integrableOn_of_continuousOn_closure hb hΩO (hf.norm.mul hg.norm)
    have habs : Integrable (fun x => f x * g x) μ :=
      integrableOn_of_continuousOn_closure hb hΩO (hf.mul hg)
    refine integral_mono habs hint fun x => ?_
    calc f x * g x ≤ |f x * g x| := le_abs_self _
      _ = ‖f x‖ * ‖g x‖ := by rw [abs_mul]; rfl
  have h2 : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x in Ω, f x ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by simp [Real.norm_eq_abs, sq_abs])
  have h3 : (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x in Ω, g x ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by simp [Real.norm_eq_abs, sq_abs])
  calc ∫ x in Ω, f x * g x
      ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := h1
    _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hCS
    _ = Real.sqrt (∫ x in Ω, f x ^ 2) * Real.sqrt (∫ x in Ω, g x ^ 2) := by rw [h2, h3]

/-- **Energy identity for the homogeneous Neumann problem**: if `∂_νu = 0` on `∂Ω`, then
`∫_Ω |∇u|² = −∫_Ω (u − (u)_Ω) Δu`, where `(u)_Ω = ⨍_Ω u` is the mean of `u` (the mean may be
subtracted because `∫_Ω Δu = ∫_{∂Ω} ∂_νu = 0`). -/
theorem energy_identity_neumann_mean (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∫ x in Ω, ‖gradient u x‖ ^ 2 = -∫ x in Ω, (u x - ⨍ y in Ω, u y) * Δ u x := by
  have hE := energy_identity hΩ hb hC1 hO hΩO hu
  have hbdry : ∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hbc x hx, mul_zero]
  have hΔ0 : ∫ x in Ω, Δ u x = 0 := by
    have h := integral_eq_zero_of_neumann_zero hΩ hb hC1 hO hΩO hu
      (f := fun x => -Δ u x) (fun x _ => rfl) hbc
    rw [integral_neg, neg_eq_zero] at h
    exact h
  have hΔi : IntegrableOn (Δ u) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn_laplacian hO)
  have huΔi : IntegrableOn (fun x => u x * Δ u x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn.mul (hu.continuousOn_laplacian hO))
  have hsplit : ∫ x in Ω, (u x - ⨍ y in Ω, u y) * Δ u x =
      (∫ x in Ω, u x * Δ u x) - (⨍ y in Ω, u y) * ∫ x in Ω, Δ u x := by
    rw [← integral_const_mul, ← integral_sub huΔi (hΔi.const_mul _)]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
  rw [hsplit, hΔ0, mul_zero, sub_zero, hE, hbdry, zero_sub]

/-- **Gradient bound for the homogeneous Neumann problem from the Poincaré–Wirtinger
inequality**: if `u ∈ C²(O)`, `O ⊇ closure Ω`, satisfies `∂_νu = 0` on `∂Ω`, and the mean-zero
Poincaré inequality `‖u − (u)_Ω‖_{L²(Ω)} ≤ C ‖∇u‖_{L²(Ω)}` holds for `u` (squared form), then
`‖∇u‖_{L²(Ω)} ≤ C ‖Δu‖_{L²(Ω)}` (squared form) with the same constant. -/
theorem integral_gradient_sq_le_of_neumann_of_integral_sub_setAverage_sq_le (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) {C : ℝ} (hC : 0 ≤ C)
    (hPW : ∫ x in Ω, (u x - ⨍ y in Ω, u y) ^ 2 ≤ C ^ 2 * ∫ x in Ω, ‖gradient u x‖ ^ 2) :
    ∫ x in Ω, ‖gradient u x‖ ^ 2 ≤ C ^ 2 * ∫ x in Ω, Δ u x ^ 2 := by
  set E := ∫ x in Ω, ‖gradient u x‖ ^ 2 with hEdef
  set D := ∫ x in Ω, Δ u x ^ 2 with hDdef
  set mu := ⨍ y in Ω, u y with hmu
  have hE0 : 0 ≤ E := setIntegral_nonneg hΩ.measurableSet fun x _ => by positivity
  have hD0 : 0 ≤ D := setIntegral_nonneg hΩ.measurableSet fun x _ => by positivity
  have hid := energy_identity_neumann_mean hΩ hb hC1 hO hΩO hu hbc
  -- Cauchy–Schwarz with `f = −(u − mu)`, `g = Δu`
  have hCS := setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn hb hΩO
    (f := fun x => -(u x - mu)) (g := Δ u)
    ((hu.continuousOn.sub continuousOn_const).neg) (hu.continuousOn_laplacian hO)
  have hneg : ∫ x in Ω, -(u x - mu) * Δ u x = -∫ x in Ω, (u x - mu) * Δ u x := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
  have hsq : ∫ x in Ω, (-(u x - mu)) ^ 2 = ∫ x in Ω, (u x - mu) ^ 2 :=
    setIntegral_congr_fun hΩ.measurableSet fun x _ => by ring
  rw [hneg, hsq] at hCS
  have hkey : E ≤ C * Real.sqrt E * Real.sqrt D := by
    calc E = -∫ x in Ω, (u x - mu) * Δ u x := hid
      _ ≤ Real.sqrt (∫ x in Ω, (u x - mu) ^ 2) * Real.sqrt D := hCS
      _ ≤ Real.sqrt (C ^ 2 * E) * Real.sqrt D := by
          gcongr
      _ = C * Real.sqrt E * Real.sqrt D := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC]
  by_cases hE : E = 0
  · rw [hE]; positivity
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE)
    have hsE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hEpos
    have h1 : Real.sqrt E * Real.sqrt E ≤ (C * Real.sqrt D) * Real.sqrt E := by
      rw [Real.mul_self_sqrt hE0]
      calc E ≤ C * Real.sqrt E * Real.sqrt D := hkey
        _ = C * Real.sqrt D * Real.sqrt E := by ring
    have h2 : Real.sqrt E ≤ C * Real.sqrt D := le_of_mul_le_mul_right h1 hsE
    have h3 : Real.sqrt E ^ 2 ≤ (C * Real.sqrt D) ^ 2 := by
      gcongr
    rw [Real.sq_sqrt hE0, mul_pow, Real.sq_sqrt hD0] at h3
    exact h3

/-! ### (viii) The Robin problem for `u − Δu` with a variable coefficient `a ≥ 0` -/

/-- **Vanishing for `w − Δw = 0`, `∂_νw + a w = 0`, `a ≥ 0`**: the energy identity gives
`∫_Ω |∇w|² + ∫_Ω w² + ∫_{∂Ω} a w² dS = 0`, so `∫_Ω w² = 0` and `w ≡ 0` on `closure Ω`
(no connectedness and no positivity of `a` needed). -/
theorem eq_zero_of_reaction_robin_var (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {a w : E → ℝ}
    (ha : ∀ x ∈ frontier Ω, 0 ≤ a x) (hw : ContDiffOn ℝ 2 w O)
    (heq : ∀ x ∈ Ω, w x - Δ w x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ + a x * w x = 0) :
    ∀ x ∈ closure Ω, w x = 0 := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw1 : ContDiffOn ℝ 1 w O := hw.of_le one_le_two
  have hE := energy_identity hΩ hb hC1 hO hΩO hw
  have hint : ∫ x in Ω, w x * Δ w x = ∫ x in Ω, w x ^ 2 :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx => by
      have h := heq x hx
      have h' : Δ w x = w x := by linarith
      rw [h']; ring
  have hbd : ∫ x, w x * ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω =
      ∫ x, -(a x * w x ^ 2) ∂PDEResLib.boundaryMeasure Ω := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
    have h := hbc x hx
    have : ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ = -(a x * w x) := by linarith
    rw [this]; ring
  rw [hbd, integral_neg, hint] at hE
  have h1 : 0 ≤ ∫ x in Ω, ‖gradient w x‖ ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x, a x * w x ^ 2 ∂PDEResLib.boundaryMeasure Ω :=
    setIntegral_nonneg isClosed_frontier.measurableSet fun x hx =>
      mul_nonneg (ha x hx) (sq_nonneg _)
  have h3 : 0 ≤ ∫ x in Ω, w x ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ => sq_nonneg _
  have hE1 : ∫ x in Ω, w x ^ 2 = 0 := by linarith
  have hsq : ContinuousOn (fun y => w y ^ 2) O := hw1.continuousOn.pow 2
  have hzero : ∀ x ∈ Ω, w x = 0 := fun x hx => by
    have h := PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hsq.mono hΩsub)
      (fun y _ => sq_nonneg _) (integrableOn_of_continuousOn_closure hb hΩO hsq) hE1 x hx
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  exact Set.EqOn.of_subset_closure (f := w) (g := fun _ => 0) (fun y hy => hzero y hy)
    (hw1.continuousOn.mono hΩO) continuousOn_const subset_closure subset_rfl

/-- **Uniqueness for `u − Δu = f`, `∂_νu + a u = h` with `a ≥ 0` on `∂Ω`**: two `C²` solutions
coincide on `closure Ω`. -/
theorem reaction_robin_unique_var (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O)
    {a f h u₁ u₂ : E → ℝ}
    (ha : ∀ x ∈ frontier Ω, 0 ≤ a x) (hu₁ : ContDiffOn ℝ 2 u₁ O) (hu₂ : ContDiffOn ℝ 2 u₂ O)
    (hpde₁ : ∀ x ∈ Ω, u₁ x - Δ u₁ x = f x) (hpde₂ : ∀ x ∈ Ω, u₂ x - Δ u₂ x = f x)
    (hbc₁ : ∀ x ∈ frontier Ω, ⟪gradient u₁ x, PDEResLib.outwardNormal Ω x⟫ + a x * u₁ x = h x)
    (hbc₂ : ∀ x ∈ frontier Ω, ⟪gradient u₂ x, PDEResLib.outwardNormal Ω x⟫ + a x * u₂ x = h x) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hw : ContDiffOn ℝ 2 (fun y => u₁ y - u₂ y) O := hu₁.sub hu₂
  have heq : ∀ x ∈ Ω, (fun y => u₁ y - u₂ y) x - Δ (fun y => u₁ y - u₂ y) x = 0 :=
    fun x hx => by
      rw [show Δ (fun y => u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx)))]
      have e1 := hpde₁ x hx
      have e2 := hpde₂ x hx
      simp only
      linarith
  have hbc : ∀ x ∈ frontier Ω,
      ⟪gradient (fun y => u₁ y - u₂ y) x, PDEResLib.outwardNormal Ω x⟫ +
        a x * (u₁ x - u₂ x) = 0 := by
    intro x hx
    rw [PDEResLib.Laplace.gradient_sub
        (((hu₁.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero)
        (((hu₂.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero),
      inner_sub_left]
    have e1 := hbc₁ x hx
    have e2 := hbc₂ x hx
    linarith
  have key := eq_zero_of_reaction_robin_var hΩ hb hC1 hO hΩO ha hw heq hbc
  intro x hx
  have := key x hx
  linarith

end Elliptic.Neumann
