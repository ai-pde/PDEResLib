import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Robin.RobinUniqueness
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.NeumannCompatibility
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
  `u = 0` on `closure Ω` for *every* bounded open `Ω` (the level sets of `u` are clopen;
  no connectedness);
* `exists_eq_const_of_neumann_harmonic`, `neumann_unique_up_to_const` — a harmonic function with
  `∂_νu = 0` on a connected domain is constant; two solutions of `Δu = f`, `∂_νu = g` differ by a
  constant;
* `eq_zero_of_dirichlet_harmonic`, `dirichlet_unique` — Dirichlet uniqueness by the energy method
  (no connectedness needed);
* `integral_eq_zero_of_neumann_zero`: `−Δu = f`, `∂_νu = 0 ⇒ ∫_Ω f = 0` (from the compatibility
  condition `Elliptic.neumann_compatibility`, `Δu = f`, `∂_νu = g ⇒ ∫_Ω f = ∫_{∂Ω} g dS`);
* `robin_energy_identity_var`, `eq_zero_of_robin_var`, `robin_unique_var` — the Robin problem
  `∂_νu + a(x) u = h` with a variable coefficient `a > 0` on `∂Ω` (no connectedness needed);
* `energy_identity_reaction`, `gradient_eq_zero_and_mul_sq_eq_zero_of_reaction`,
  `eq_zero_of_reaction_dirichlet`, `eq_zero_of_reaction_neumann`,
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
    (hu : ContDiffOn ℝ 1 u O) : ContinuousOn (fun y ↦ gradient u y) O := by
  have h : ContinuousOn (fderiv ℝ u) O := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn h

/-! ### (i) The energy identity -/

/-- **Energy identity**: `∫_Ω |∇u|² = ∫_{∂Ω} u ∂_νu dS − ∫_Ω u Δu` for `u ∈ C²(O)`, `O ⊇ Ω̄`. -/
theorem energy_identity (hΩ : MeasurableSet Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in Ω, ‖gradient u x‖ ^ 2 =
      (∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
          ∂PDEResLib.boundaryMeasure Ω) - ∫ x in Ω, u x * Δ u x := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO hu1 hu
  have hgrad : ContinuousOn (fun y ↦ gradient u y) O := continuousOn_gradient hO hu1
  have h1 : IntegrableOn (fun x ↦ u x * Δ u x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO
      (hu1.continuousOn.mul (hu.continuousOn_laplacian hO))
  have h2 : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hgrad.norm.pow 2)
  have hsplit : ∫ x in Ω, (u x * Δ u x + ⟪gradient u x, gradient u x⟫) =
      (∫ x in Ω, u x * Δ u x) + ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
  linarith [hG, hsplit]

/-- **Energy identity for `−Δu + c u = f`**:
`∫_Ω (|∇u|² + c u²) = ∫_{∂Ω} u ∂_νu dS + ∫_Ω f u`. -/
theorem energy_identity_reaction (hΩ : MeasurableSet Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {c f u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hc : ContinuousOn c O) (heq : ∀ x ∈ Ω, -Δ u x + c x * u x = f x) :
    ∫ x in Ω, (‖gradient u x‖ ^ 2 + c x * u x ^ 2) =
      (∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
          ∂PDEResLib.boundaryMeasure Ω) + ∫ x in Ω, f x * u x := by
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le one_le_two
  have hE := energy_identity hΩ hb hC1 hO hΩO hu
  have h1 : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO ((continuousOn_gradient hO hu1).norm.pow 2)
  have h2 : IntegrableOn (fun x ↦ c x * u x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hc.mul (hu1.continuousOn.pow 2))
  have hsplit : ∫ x in Ω, (‖gradient u x‖ ^ 2 + c x * u x ^ 2) =
      (∫ x in Ω, ‖gradient u x‖ ^ 2) + ∫ x in Ω, c x * u x ^ 2 := integral_add h1 h2
  have hfu : ∫ x in Ω, f x * u x = (∫ x in Ω, c x * u x ^ 2) - ∫ x in Ω, u x * Δ u x := by
    have h3 : IntegrableOn (fun x ↦ u x * Δ u x) Ω :=
      integrableOn_of_continuousOn_closure hb hΩO
      (hu1.continuousOn.mul (hu.continuousOn_laplacian hO))
    rw [← integral_sub h2 h3]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have h := heq x hx
    rw [← h]; ring
  rw [hsplit, hfu]
  linarith

/-- **Vanishing of the energy.** If `−Δu + c u = 0` in `Ω` with `c ≥ 0`, and `u ∂_νu ≤ 0` on `∂Ω`
(as for homogeneous Dirichlet, Neumann and Robin conditions), then `∇u = 0` and `c u² = 0` on
`Ω`. -/
theorem gradient_eq_zero_and_mul_sq_eq_zero_of_reaction (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {c u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) (hc : ContinuousOn c O) (hc0 : ∀ x ∈ Ω, 0 ≤ c x)
    (heq : ∀ x ∈ Ω, -Δ u x + c x * u x = 0)
    (hbc : ∀ x ∈ frontier Ω, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ ≤ 0) :
    (∀ x ∈ Ω, gradient u x = 0) ∧ ∀ x ∈ Ω, c x * u x ^ 2 = 0 := by
  have hE := energy_identity_reaction hΩ.measurableSet hb hC1 hO hΩO hu hc (f := fun _ ↦ 0) heq
  have hcont : ContinuousOn (fun x ↦ ‖gradient u x‖ ^ 2 + c x * u x ^ 2) O :=
    ((continuousOn_gradient hO (hu.of_le one_le_two)).norm.pow 2).add
      (hc.mul (hu.continuousOn.pow 2))
  have hnn : ∀ x ∈ Ω, 0 ≤ ‖gradient u x‖ ^ 2 + c x * u x ^ 2 := fun x hx ↦
    add_nonneg (sq_nonneg _) (mul_nonneg (hc0 x hx) (sq_nonneg _))
  simp only [zero_mul, integral_zero, add_zero] at hE
  have h0 := PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ
    (hcont.mono (subset_closure.trans hΩO)) hnn (integrableOn_of_continuousOn_closure hb hΩO hcont)
    (le_antisymm (hE.trans_le (setIntegral_nonpos isClosed_frontier.measurableSet hbc))
      (setIntegral_nonneg hΩ.measurableSet hnn))
  have h (x : E) (hx : x ∈ Ω) := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg (hc0 x hx) (sq_nonneg _))).1 (h0 x hx)
  exact ⟨fun x hx ↦ norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h x hx).1),
    fun x hx ↦ (h x hx).2⟩

/-! ### From vanishing Dirichlet energy to constancy -/

/-- If `∫_Ω |∇u|² = 0` for a `C¹` function on a neighbourhood of `Ω̄`, then `∇u = 0` on `Ω`. -/
theorem gradient_eq_zero_of_integral_sq_eq_zero (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hE : ∫ x in Ω, ‖gradient u x‖ ^ 2 = 0) :
    ∀ x ∈ Ω, gradient u x = 0 := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hsq : ContinuousOn (fun y ↦ ‖gradient u y‖ ^ 2) O :=
    (continuousOn_gradient hO hu).norm.pow 2
  intro x hx
  have h := PDEResLib.eq_zero_of_nonneg_of_setIntegral_eq_zero hΩ (hsq.mono hΩsub)
    (fun y _ ↦ sq_nonneg _) (integrableOn_of_continuousOn_closure hb hΩO hsq) hE x hx
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous function on `O ⊇ closure Ω` that vanishes on `Ω` vanishes on `closure Ω`. -/
theorem eq_zero_closure_of_eq_zero {O : Set E} (hΩO : closure Ω ⊆ O) {F : E → E}
    (hF : ContinuousOn F O) (h : ∀ x ∈ Ω, F x = 0) : ∀ x ∈ closure Ω, F x = 0 :=
  Set.EqOn.of_subset_closure (f := F) (g := fun _ ↦ 0) (fun y hy ↦ h y hy)
    (hF.mono hΩO) continuousOn_const subset_closure subset_rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `∇u = 0` on the connected open set `Ω` and `u` is `C¹` near `closure Ω`, then `u` is a
constant `K` on `closure Ω`. -/
theorem exists_eq_const_closure_of_gradient_eq_zero (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {O : Set E} (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u O) (hgrad : ∀ x ∈ Ω, gradient u x = 0) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, u x = K := by
  obtain ⟨K, hK⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hconn
    ((hu.mono (subset_closure.trans hΩO)).differentiableOn one_ne_zero)
    fun x hx ↦ (InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff.1 (hgrad x hx)
  exact ⟨K, Set.EqOn.of_subset_closure (f := u) (g := fun _ ↦ K) hK
    (hu.continuousOn.mono hΩO) continuousOn_const subset_closure subset_rfl⟩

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
  have hcont := hu.continuousOn.mono hΩO
  intro x hx
  by_contra hne
  -- the level set of `u x ≠ 0` is clopen and bounded
  have hsub : closure Ω ∩ u ⁻¹' {u x} = Ω ∩ u ⁻¹' {u x} := by
    refine subset_antisymm (fun y hy ↦ ⟨?_, hy.2⟩) (inter_subset_inter_left _ subset_closure)
    by_contra hyΩ
    exact hne (hy.2.symm.trans (hbc y ⟨hy.1, by rwa [hΩ.interior_eq]⟩))
  have hclopen : IsClopen (closure Ω ∩ u ⁻¹' {u x}) := by
    refine ⟨hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton, ?_⟩
    rw [hsub]
    exact hΩ.isOpen_inter_preimage_of_fderiv_eq_zero
      ((hu.mono (subset_closure.trans hΩO)).differentiableOn one_ne_zero)
      (fun y hy ↦ (InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff.1 (hgrad y hy)) _
  exact NormedSpace.unbounded_univ ℝ E
    (hclopen.eq_univ ⟨x, hx, rfl⟩ ▸ hb.closure.subset inter_subset_left)

/-! ### (ii) Neumann and Dirichlet uniqueness by the energy method -/

/-- **Neumann uniqueness**: a `C²` function harmonic in the bounded connected `C¹` domain `Ω`
with `∂_νu = 0` on `∂Ω` is constant on `closure Ω`. -/
theorem exists_eq_const_of_neumann_harmonic (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hlap : ∀ x ∈ Ω, Δ u x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, u x = K :=
  exists_eq_const_closure_of_gradient_eq_zero hΩ hconn hΩO (hu.of_le one_le_two)
    (gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hu (c := fun _ ↦ 0)
      continuousOn_const (fun _ _ ↦ le_rfl) (fun x hx ↦ by simp [hlap x hx])
      fun x hx ↦ by rw [hbc x hx, mul_zero]).1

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
  have hw : ContDiffOn ℝ 2 (fun y ↦ u₁ y - u₂ y) O := hu₁.sub hu₂
  have hlap : ∀ x ∈ Ω, Δ (fun y ↦ u₁ y - u₂ y) x = 0 := fun x hx ↦ by
    rw [show Δ (fun y ↦ u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx))), hpde₁ x hx,
        hpde₂ x hx, sub_self]
  have hbc : ∀ x ∈ frontier Ω,
      ⟪gradient (fun y ↦ u₁ y - u₂ y) x, PDEResLib.outwardNormal Ω x⟫ = 0 := fun x hx ↦ by
    rw [PDEResLib.Laplace.gradient_sub
        (((hu₁.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero)
        (((hu₂.of_le one_le_two).contDiffAt
          (hO.mem_nhds (hΩO (frontier_subset_closure hx)))).differentiableAt one_ne_zero),
      inner_sub_left, hbc₁ x hx, hbc₂ x hx, sub_self]
  obtain ⟨K, hK⟩ := exists_eq_const_of_neumann_harmonic hΩ hb hC1 hconn hO hΩO hw hlap hbc
  exact ⟨K, fun x hx ↦ by have := hK x hx; linarith⟩

/-- **Dirichlet uniqueness (energy method)**: a `C²` function harmonic in the bounded `C¹` domain
`Ω` and vanishing on `∂Ω` vanishes on `closure Ω` (no connectedness needed). -/
theorem eq_zero_of_dirichlet_harmonic [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hlap : ∀ x ∈ Ω, Δ u x = 0) (hbc : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ x ∈ closure Ω, u x = 0 :=
  eq_zero_of_gradient_eq_zero_of_frontier_eq_zero hΩ hb hΩO (hu.of_le one_le_two)
    (gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hu (c := fun _ ↦ 0)
      continuousOn_const (fun _ _ ↦ le_rfl) (fun x hx ↦ by simp [hlap x hx])
      fun x hx ↦ by rw [hbc x hx, zero_mul]).1 hbc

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
  have hw : ContDiffOn ℝ 2 (fun y ↦ u₁ y - u₂ y) O := hu₁.sub hu₂
  have hlap : ∀ x ∈ Ω, Δ (fun y ↦ u₁ y - u₂ y) x = 0 := fun x hx ↦ by
    rw [show Δ (fun y ↦ u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx))), hpde₁ x hx,
        hpde₂ x hx, sub_self]
  have hbc : ∀ x ∈ frontier Ω, u₁ x - u₂ x = 0 := fun x hx ↦ by
    rw [hbc₁ x hx, hbc₂ x hx, sub_self]
  have h := eq_zero_of_dirichlet_harmonic hΩ hb hC1 hO hΩO hw hlap hbc
  intro x hx
  have := h x hx
  linarith

/-! ### (iii) The Neumann compatibility condition -/

/-- **Homogeneous Neumann compatibility**: a `C²` solution of `−Δu = f` in `Ω`, `∂_νu = 0` on `∂Ω`
forces `∫_Ω f = 0`. -/
theorem integral_eq_zero_of_neumann_zero (hΩ : MeasurableSet Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {f u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hpde : ∀ x ∈ Ω, -Δ u x = f x)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∫ x in Ω, f x = 0 := by
  have h := Elliptic.neumann_compatibility hΩ hb hC1 hO hΩO hu (f := fun x ↦ Δ u x)
    (g := fun _ ↦ 0) (fun x _ ↦ rfl) hbc
  have hf : ∫ x in Ω, f x = -∫ x in Ω, Δ u x := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ fun x hx ↦ (hpde x hx).symm
  rw [hf, h]
  simp

/-! ### (iv) The Robin problem with a variable coefficient `a(x) > 0` -/

/-- **Robin energy identity** for a harmonic `w` with `∂_νw + a w = 0` on `∂Ω`:
`∫_Ω |∇w|² + ∫_{∂Ω} a w² dS = 0`. -/
theorem robin_energy_identity_var (hΩ : MeasurableSet Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {a w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w O)
    (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ + a x * w x = 0) :
    (∫ x in Ω, ‖gradient w x‖ ^ 2) + ∫ x, a x * w x ^ 2 ∂PDEResLib.boundaryMeasure Ω = 0 := by
  have hE := energy_identity hΩ hb hC1 hO hΩO hw
  have hint : ∫ x in Ω, w x * Δ w x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hlap x hx, mul_zero]
  have hbd : ∫ x, w x * ⟪gradient w x, PDEResLib.outwardNormal Ω x⟫ ∂PDEResLib.boundaryMeasure Ω =
      ∫ x, -(a x * w x ^ 2) ∂PDEResLib.boundaryMeasure Ω := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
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
  have hgrad0 := (gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hw
    (c := fun _ ↦ 0) continuousOn_const (fun _ _ ↦ le_rfl) (fun x hx ↦ by simp [hlap x hx])
    fun x hx ↦ by
      rw [eq_neg_of_add_eq_zero_left (hbc x hx)]
      linarith [mul_nonneg (ha x hx).le (mul_self_nonneg (w x))]).1
  -- on `∂Ω` the Robin condition reduces to `a w = 0`, so `w = 0` there
  refine eq_zero_of_gradient_eq_zero_of_frontier_eq_zero hΩ hb hΩO hw1 hgrad0 fun x hx ↦ ?_
  have h := hbc x hx
  rw [eq_zero_closure_of_eq_zero hΩO (continuousOn_gradient hO hw1) hgrad0 x
    (frontier_subset_closure hx), inner_zero_left, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_left (ha x hx).ne'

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
  have hd {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E} (hx : x ∈ closure Ω) :
      ContDiffAt ℝ 2 u x := hu.contDiffAt (hO.mem_nhds (hΩO hx))
  refine fun x hx ↦ sub_eq_zero.1 (eq_zero_of_robin_var hΩ hb hC1 hO hΩO ha (hu₁.sub hu₂)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) x hx)
  · change Δ (u₁ - u₂) x = 0
    rw [(hd hu₁ (subset_closure hx)).laplacian_sub (hd hu₂ (subset_closure hx)), hpde₁ x hx,
      hpde₂ x hx, sub_self]
  · have hx' := frontier_subset_closure hx
    change ⟪gradient (fun y ↦ u₁ y - u₂ y) x, _⟫ + a x * (u₁ x - u₂ x) = 0
    rw [PDEResLib.Laplace.gradient_sub ((hd hu₁ hx').differentiableAt two_ne_zero)
      ((hd hu₂ hx').differentiableAt two_ne_zero), inner_sub_left]
    linear_combination hbc₁ x hx - hbc₂ x hx

/-! ### (v) The reaction–diffusion operator `−Δu + c u` with `c ≥ 0` -/

/-- **Dirichlet uniqueness for `−Δu + c u = f`, `c ≥ 0`**: a `C²` solution of `−Δu + c u = 0` in
the bounded `C¹` domain `Ω` with `u = 0` on `∂Ω` vanishes on `closure Ω`. -/
theorem eq_zero_of_reaction_dirichlet [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {c u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hc : ContinuousOn c O) (hc0 : ∀ x ∈ Ω, 0 ≤ c x)
    (heq : ∀ x ∈ Ω, -Δ u x + c x * u x = 0) (hbc : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ x ∈ closure Ω, u x = 0 :=
  eq_zero_of_gradient_eq_zero_of_frontier_eq_zero hΩ hb hΩO (hu.of_le one_le_two)
    (gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hu hc hc0 heq
      fun x hx ↦ by rw [hbc x hx, zero_mul]).1 hbc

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
  obtain ⟨hgrad, hcu⟩ := gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hu hc
    hc0 heq fun x hx ↦ by rw [hbc x hx, mul_zero]
  obtain ⟨K, hK⟩ := exists_eq_const_closure_of_gradient_eq_zero hΩ hconn hΩO
    (hu.of_le one_le_two) hgrad
  obtain ⟨x₀, hx₀, hcx₀⟩ := hcpos
  have hK0 := (mul_eq_zero.1 (hcu x₀ hx₀)).resolve_left hcx₀.ne'
  rw [hK x₀ (subset_closure hx₀), pow_eq_zero_iff two_ne_zero] at hK0
  exact fun x hx ↦ (hK x hx).trans hK0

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
  have hw : ContDiffOn ℝ 2 (fun y ↦ u₁ y - u₂ y) O := hu₁.sub hu₂
  have heq : ∀ x ∈ Ω, -Δ (fun y ↦ u₁ y - u₂ y) x + c x * (u₁ x - u₂ x) = 0 :=
    fun x hx ↦ by
      rw [show Δ (fun y ↦ u₁ y - u₂ y) x = Δ u₁ x - Δ u₂ x from
        (hu₁.contDiffAt (hO.mem_nhds (hΩsub hx))).laplacian_sub
          (hu₂.contDiffAt (hO.mem_nhds (hΩsub hx)))]
      have e1 := hpde₁ x hx
      have e2 := hpde₂ x hx
      linarith
  have hbc : ∀ x ∈ frontier Ω, u₁ x - u₂ x = 0 := fun x hx ↦ by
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
  have hL {h : E → ℝ} (hh : ContinuousOn h O) :
      MemLp h (ENNReal.ofReal 2) (volume.restrict Ω) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (integrableOn_of_continuousOn_closure hb hΩO
      hh).aestronglyMeasurable).2 (integrableOn_of_continuousOn_closure hb hΩO (hh.pow 2))
  refine (integral_mono (integrableOn_of_continuousOn_closure hb hΩO (hf.mul hg))
    (integrableOn_of_continuousOn_closure hb hΩO (hf.norm.mul hg.norm)) fun x ↦
      (le_abs_self _).trans_eq (abs_mul _ _)).trans ?_
  simpa [Real.sqrt_eq_rpow] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hL hf) (hL hg)

/-- **Energy identity for the homogeneous Neumann problem**: if `∂_νu = 0` on `∂Ω`, then
`∫_Ω |∇u|² = −∫_Ω (u − (u)_Ω) Δu`, where `(u)_Ω = ⨍_Ω u` is the mean of `u` (the mean may be
subtracted because `∫_Ω Δu = ∫_{∂Ω} ∂_νu = 0`). -/
theorem energy_identity_neumann_mean (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : PDEResLib.HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫ = 0) :
    ∫ x in Ω, ‖gradient u x‖ ^ 2 = -∫ x in Ω, (u x - ⨍ y in Ω, u y) * Δ u x := by
  have hE := energy_identity hΩ.measurableSet hb hC1 hO hΩO hu
  have hbdry : ∫ x, u x * ⟪gradient u x, PDEResLib.outwardNormal Ω x⟫
      ∂PDEResLib.boundaryMeasure Ω = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbc x hx, mul_zero]
  have hΔ0 : ∫ x in Ω, Δ u x = 0 := by
    have h := integral_eq_zero_of_neumann_zero hΩ.measurableSet hb hC1 hO hΩO hu
      (f := fun x ↦ -Δ u x) (fun x _ ↦ rfl) hbc
    rw [integral_neg, neg_eq_zero] at h
    exact h
  have hΔi : IntegrableOn (Δ u) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn_laplacian hO)
  have huΔi : IntegrableOn (fun x ↦ u x * Δ u x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn.mul (hu.continuousOn_laplacian hO))
  have hsplit : ∫ x in Ω, (u x - ⨍ y in Ω, u y) * Δ u x =
      (∫ x in Ω, u x * Δ u x) - (⨍ y in Ω, u y) * ∫ x in Ω, Δ u x := by
    rw [← integral_const_mul, ← integral_sub huΔi (hΔi.const_mul _)]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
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
  have _ := hC
  have hE := energy_identity_neumann_mean hΩ hb hC1 hO hΩO hu hbc
  have hCS := setIntegral_mul_le_sqrt_mul_sqrt_of_continuousOn hb hΩO
    (f := fun x ↦ -(u x - ⨍ y in Ω, u y)) (g := Δ u)
    (hu.continuousOn.sub continuousOn_const).neg (hu.continuousOn_laplacian hO)
  simp only [neg_mul, integral_neg, neg_sq] at hCS
  rw [← hE, ← Real.sqrt_mul (integral_nonneg fun x ↦ sq_nonneg _)] at hCS
  set D := ∫ x in Ω, Δ u x ^ 2
  have hD : 0 ≤ D := integral_nonneg fun x ↦ sq_nonneg _
  rcases (integral_nonneg fun x ↦ sq_nonneg _ :
    0 ≤ ∫ x in Ω, ‖gradient u x‖ ^ 2).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq]
    exact ((Real.le_sqrt' h0).1 hCS).trans ((mul_le_mul_of_nonneg_right hPW hD).trans_eq (by ring))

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
  have h := (gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hw (c := fun _ ↦ 1)
    continuousOn_const (fun _ _ ↦ zero_le_one) (fun x hx ↦ by linarith [heq x hx])
    fun x hx ↦ by
      rw [eq_neg_of_add_eq_zero_left (hbc x hx)]
      linarith [mul_nonneg (ha x hx) (mul_self_nonneg (w x))]).2
  exact Set.EqOn.of_subset_closure (f := w) (g := fun _ ↦ 0) (fun y hy ↦ by simpa using h y hy)
    (hw.continuousOn.mono hΩO) continuousOn_const subset_closure subset_rfl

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
  have hd {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E} (hx : x ∈ closure Ω) :
      ContDiffAt ℝ 2 u x := hu.contDiffAt (hO.mem_nhds (hΩO hx))
  refine fun x hx ↦ sub_eq_zero.1 (eq_zero_of_reaction_robin_var hΩ hb hC1 hO hΩO ha (hu₁.sub hu₂)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) x hx)
  · change u₁ x - u₂ x - Δ (u₁ - u₂) x = 0
    rw [(hd hu₁ (subset_closure hx)).laplacian_sub (hd hu₂ (subset_closure hx))]
    linear_combination hpde₁ x hx - hpde₂ x hx
  · have hx' := frontier_subset_closure hx
    change ⟪gradient (fun y ↦ u₁ y - u₂ y) x, _⟫ + a x * (u₁ x - u₂ x) = 0
    rw [PDEResLib.Laplace.gradient_sub ((hd hu₁ hx').differentiableAt two_ne_zero)
      ((hd hu₂ hx').differentiableAt two_ne_zero), inner_sub_left]
    linear_combination hbc₁ x hx - hbc₂ x hx

end Elliptic.Neumann
