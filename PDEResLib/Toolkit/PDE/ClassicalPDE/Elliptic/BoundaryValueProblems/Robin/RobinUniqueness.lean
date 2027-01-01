import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.NeumannEnergy

/-!
# Uniqueness for the Robin problem for the Laplacian

Let `E` be a finite-dimensional real inner product space, `Δ` Mathlib's Laplacian and `Ω ⊆ E` a
bounded open set with `C¹` boundary (`PDEResLib.HasCkBoundary 1 Ω`), outward unit normal
`ν = outwardNormal Ω` and surface measure `σ = boundaryMeasure Ω`. We prove the energy-method
uniqueness for the Robin boundary-value problem

  `Δu = f` in `Ω`,   `∂_ν u + β u = g` on `∂Ω`,   `β > 0`,

and the basic spectral facts for the Robin eigenvalue problem `−Δu = λu`, `∂_ν u + βu = 0`.

## Main results

* `Elliptic.robin_energy_identity`: if `Δw = 0` on `Ω` and `⟪∇w, ν⟫ = −β w` on `∂Ω`, then
  `∫_Ω |∇w|² + β ∫_{∂Ω} w² dσ = 0` (Green's first identity with `u = v = w`).
* `Elliptic.robin_eq_zero`: under the same hypotheses with `β > 0` and `Ω` connected, `w ≡ 0`
  on `closure Ω`.
* `Elliptic.IsPoissonRobinSolution`, `Elliptic.IsPoissonRobinSolution.unique`: classical
  solutions of `Δu = f`, `a u + ∂_ν u = g` (`a > 0`) are unique on `closure Ω`.
* `Elliptic.robin_eigen_identity`, `Elliptic.robin_eigenvalue_pos`,
  `Elliptic.robin_eigenfunctions_orthogonal`: Robin eigenvalues are positive and eigenfunctions
  for distinct eigenvalues are `L²(Ω)`-orthogonal.

## Implementation notes

The energy identity and the uniqueness theorems are the case of a constant coefficient of the
results for a variable coefficient `a(x)` in `Elliptic.Neumann` (`robin_energy_identity_var`,
`eq_zero_of_robin_var`, `robin_unique_var`), which do not need `Ω` to be connected.
-/

open MeasureTheory Set Bornology Filter Topology PDEResLib
open scoped RealInnerProductSpace Laplacian

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-! ### The energy identity and uniqueness -/

/-- **Robin energy identity**: if `w` is `C²` on a neighbourhood of `closure Ω`, harmonic on `Ω`,
and satisfies the homogeneous Robin condition `⟪∇w, ν⟫ = −β w` on `∂Ω`, then
`∫_Ω |∇w|² + β ∫_{∂Ω} w² dσ = 0`. Green's first identity with `u = v = w`: the cross term `w Δw`
dies on `Ω`, and the Robin condition rewrites the boundary flux as `−β w²`. -/
theorem robin_energy_identity (hΩ : MeasurableSet Ω) (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : E → ℝ} (hw : ContDiffOn ℝ 2 w O)
    {β : ℝ} (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient w x, outwardNormal Ω x⟫ = -(β * w x)) :
    (∫ x in Ω, ‖gradient w x‖ ^ 2) + β * ∫ x, w x ^ 2 ∂boundaryMeasure Ω = 0 := by
  simpa [integral_const_mul] using Neumann.robin_energy_identity_var (a := fun _ ↦ β) hΩ hb hC1
    hO hΩO hw hlap fun x hx ↦ by rw [hRobin x hx, neg_add_cancel]

/-- **Uniqueness engine for the Robin problem**: a function `w`, `C²` on a neighbourhood of
`closure Ω`, harmonic on the bounded connected open `C¹` domain `Ω`, and satisfying
`⟪∇w, ν⟫ = −β w` on `∂Ω` with `β > 0`, vanishes identically on `closure Ω`.

Both terms of the energy identity are nonnegative, so `∫_Ω |∇w|² = 0` and `∇w ≡ 0` on `Ω`; `w` is
a constant `K` on the connected `Ω` and, by continuity, on `closure Ω`. If `Ω` is nonempty its
frontier is nonempty; there `∇w = 0` (continuity of `∇w` up to the closure), so the Robin
condition reads `0 = −β K`, forcing `K = 0`. -/
theorem robin_eq_zero [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω)
    (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w O) {β : ℝ} (hβ : 0 < β) (hlap : ∀ x ∈ Ω, Δ w x = 0)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient w x, outwardNormal Ω x⟫ = -(β * w x)) :
    ∀ x ∈ closure Ω, w x = 0 := by
  have _ := hconn
  exact Neumann.eq_zero_of_robin_var (a := fun _ ↦ β) hΩ hb hC1 hO hΩO (fun _ _ ↦ hβ) hw hlap
    fun x hx ↦ by rw [hRobin x hx, neg_add_cancel]

/-- **Classical solution of the Poisson–Robin problem** `Δu = f` in `Ω`, `a u + ∂_ν u = g` on
`∂Ω`, with `u ∈ C²` on a neighbourhood `O` of `Ω̄`. -/
structure IsPoissonRobinSolution (Ω O : Set E) (a : ℝ) (f g u : E → ℝ) : Prop where
  /-- `u` is `C²` on `O`. -/
  smooth : ContDiffOn ℝ 2 u O
  /-- The equation `Δu = f` holds in `Ω`. -/
  pde : ∀ x ∈ Ω, Δ u x = f x
  /-- The boundary condition `a u + ∂_ν u = g` holds on the boundary. -/
  bc : ∀ x ∈ frontier Ω, a * u x + ⟪gradient u x, outwardNormal Ω x⟫ = g x

/-- **Uniqueness for the Poisson–Robin problem** (`a > 0`) on a bounded connected open `C¹`
domain: two classical solutions coincide on `closure Ω`. -/
theorem IsPoissonRobinSolution.unique [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hconn : IsPreconnected Ω) (hC1 : HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {a : ℝ} (ha : 0 < a) {f g : E → ℝ} {u₁ u₂ : E → ℝ}
    (h₁ : IsPoissonRobinSolution Ω O a f g u₁) (h₂ : IsPoissonRobinSolution Ω O a f g u₂) :
    ∀ x ∈ closure Ω, u₁ x = u₂ x := by
  have _ := hconn
  exact Neumann.robin_unique_var (a := fun _ ↦ a) hΩ hb hC1 hO hΩO (fun _ _ ↦ ha) h₁.smooth
    h₂.smooth h₁.pde h₂.pde (fun x hx ↦ (add_comm _ _).trans (h₁.bc x hx))
    fun x hx ↦ (add_comm _ _).trans (h₂.bc x hx)

/-! ### The Robin eigenvalue problem

`−Δu = λu` in `Ω`, `∂_ν u + βu = 0` on `∂Ω`: all eigenvalues are positive and eigenfunctions
with distinct eigenvalues are `L²(Ω)`-orthogonal. -/

/-- **Robin eigenvalue identity**: if `−Δu = λu` on `Ω` and `⟪∇u, ν⟫ = −βu` on `∂Ω`, then for
every `C²` function `v`,
`λ ∫_Ω u v = ∫_Ω ⟪∇u, ∇v⟫ + β ∫_{∂Ω} u v dσ`
(Green's first identity with the pair `(v, u)`; the Robin condition rewrites the boundary flux).
-/
theorem robin_eigen_identity (hΩ : MeasurableSet Ω) (hb : IsBounded Ω) (hC1 : HasCkBoundary 1 Ω)
    {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hv : ContDiffOn ℝ 2 v O) {β lam : ℝ} (heig : ∀ x ∈ Ω, -Δ u x = lam * u x)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient u x, outwardNormal Ω x⟫ = -(β * u x)) :
    lam * ∫ x in Ω, u x * v x =
      (∫ x in Ω, ⟪gradient u x, gradient v x⟫) + β * ∫ x, u x * v x ∂boundaryMeasure Ω := by
  have hG := hC1.setIntegral_mul_laplacian_add_inner_gradient_eq hb hO hΩO (hv.of_le one_le_two) hu
  have huv_int : IntegrableOn (fun x ↦ u x * v x) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO (hu.continuousOn.mul hv.continuousOn)
  have hgrad_int : IntegrableOn (fun x ↦ ⟪gradient u x, gradient v x⟫) Ω :=
    integrableOn_of_continuousOn_closure hb hΩO
      ((Neumann.continuousOn_gradient hO (hu.of_le one_le_two)).inner
        (Neumann.continuousOn_gradient hO (hv.of_le one_le_two)))
  have hL : ∫ x in Ω, (v x * Δ u x + ⟪gradient v x, gradient u x⟫) =
      -lam * (∫ x in Ω, u x * v x) + ∫ x in Ω, ⟪gradient u x, gradient v x⟫ := by
    rw [← integral_const_mul, ← integral_add (huv_int.const_mul _) hgrad_int]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    simp only [real_inner_comm (gradient u x) (gradient v x)]
    linear_combination -v x * heig x hx
  have hR : ∫ x, v x * ⟪gradient u x, outwardNormal Ω x⟫ ∂boundaryMeasure Ω =
      -(β * ∫ x, u x * v x ∂boundaryMeasure Ω) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx ↦ ?_)
    linear_combination v x * hRobin x hx
  linarith

/-- **Positivity of Robin eigenvalues** (`β > 0`): a nontrivial `C²` eigenfunction
(`−Δu = λu` in `Ω`, `⟪∇u, ν⟫ = −βu` on `∂Ω`) has `λ > 0`. From the eigenvalue identity with
`v = u`, `λ ∫_Ω u² = ∫_Ω |∇u|² + β ∫_{∂Ω} u² ≥ 0` and `∫_Ω u² > 0`, so `λ ≥ 0`; and `λ = 0`
would make `u` a harmonic function with the homogeneous Robin condition, hence `u ≡ 0`
(`robin_eq_zero`). -/
theorem robin_eigenvalue_pos [Nontrivial E] (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasCkBoundary 1 Ω) (hconn : IsPreconnected Ω) {O : Set E} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) {β lam : ℝ} (hβ : 0 < β) (heig : ∀ x ∈ Ω, -Δ u x = lam * u x)
    (hRobin : ∀ x ∈ frontier Ω, ⟪gradient u x, outwardNormal Ω x⟫ = -(β * u x))
    (hne : ∃ x ∈ Ω, u x ≠ 0) : 0 < lam := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  by_contra! hlam
  have h := (Neumann.gradient_eq_zero_and_mul_sq_eq_zero_of_reaction hΩ hb hC1 hO hΩO hu
    (c := fun _ ↦ -lam) continuousOn_const (fun _ _ ↦ neg_nonneg.2 hlam)
    (fun x hx ↦ by linarith [heig x hx]) fun x hx ↦ by
      rw [hRobin x hx]
      linarith [mul_nonneg hβ.le (mul_self_nonneg (u x))]).2 x₀ hx₀
  have h0 : lam = 0 := by simpa [hux₀] using h
  exact hux₀ (robin_eq_zero hΩ hb hC1 hconn hO hΩO hu hβ (fun x hx ↦ by simpa [h0] using heig x hx)
    hRobin x₀ (subset_closure hx₀))

/-- **Orthogonality of Robin eigenfunctions**: eigenfunctions for distinct eigenvalues are
orthogonal in `L²(Ω)`. The eigenvalue identity is applied to `(u, v)` and to `(v, u)`; the
right-hand sides agree (the Robin energy form is symmetric), so `(λ − μ) ∫_Ω u v = 0`. -/
theorem robin_eigenfunctions_orthogonal (hΩ : MeasurableSet Ω) (hb : IsBounded Ω)
    (hC1 : HasCkBoundary 1 Ω) {O : Set E} (hO : IsOpen O) (hΩO : closure Ω ⊆ O) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O) {β lam mu : ℝ}
    (heig_u : ∀ x ∈ Ω, -Δ u x = lam * u x)
    (hRobin_u : ∀ x ∈ frontier Ω, ⟪gradient u x, outwardNormal Ω x⟫ = -(β * u x))
    (heig_v : ∀ x ∈ Ω, -Δ v x = mu * v x)
    (hRobin_v : ∀ x ∈ frontier Ω, ⟪gradient v x, outwardNormal Ω x⟫ = -(β * v x))
    (hne : lam ≠ mu) : ∫ x in Ω, u x * v x = 0 := by
  have h1 := robin_eigen_identity hΩ hb hC1 hO hΩO hu hv heig_u hRobin_u
  have h2 := robin_eigen_identity hΩ hb hC1 hO hΩO hv hu heig_v hRobin_v
  have hvu : ∫ x in Ω, v x * u x = ∫ x in Ω, u x * v x :=
    setIntegral_congr_fun hΩ fun x _ ↦ mul_comm _ _
  have hvu' : ∫ x, v x * u x ∂boundaryMeasure Ω = ∫ x, u x * v x ∂boundaryMeasure Ω :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hgrad : ∫ x in Ω, ⟪gradient v x, gradient u x⟫ = ∫ x in Ω, ⟪gradient u x, gradient v x⟫ :=
    setIntegral_congr_fun hΩ fun x _ ↦ real_inner_comm _ _
  rw [hvu, hvu', hgrad] at h2
  have : (lam - mu) * ∫ x in Ω, u x * v x = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

end Elliptic
