import PDEResLib.EllipticRegularity.Parabolic.Boundary.FlatAbsorption

/-!
# The `C^{2+α,1+α/2}` estimate up to a flat lateral boundary

Let `u` be of class `C^{2,1}` in `Q_R(z₀) ∩ H`, where `H` is a half-space in the space variables,
with zero boundary values at the hyperplane, and let `u` solve `∂ₜu = tr(A D²u) + b·∇u + c u + f`
with Hölder continuous coefficients and data. If `D²u` is bounded, then `D²u` and `∂ₜu` are Hölder
continuous for the parabolic distance in `Q_{R/2}(z₀) ∩ H`, up to the hyperplane and up to the top,
with a bound by the maximum of `|u|` and the Hölder norm of `f`. The bound does not depend on the
assumed bound of `D²u`.

## Main results

* `exists_derivative_bounds_halfSpace`: the bounds of all derivatives.
* `exists_hessian_holder_estimate_halfSpace`: the **`C^{2+α,1+α/2}` estimate**.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter IV.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter IV.
-/

open TopologicalSpace Set Metric Module Filter
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The bound of the second derivatives on `Q̄_{5R/8}(z₀) ∩ H`, without a weight. -/
private theorem exists_unweighted_hessian_bound_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S K a : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a ⊆ U → 0 < R → ℓ ≠ 0 →
      IsSchauderCoeff (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ ξ η, inner ℝ (A y ξ) η = inner ℝ ξ (A y η)) → IsC21On u U →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ K) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      IsSchauderData (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α Φ R f →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      ∀ y ∈ closedCylinder z₀ (5 / 8 * R) ∩ halfSpace (spaceForm ℓ) a,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_hessian_bound_halfSpace d hα hα1 hlam Lam hκ
  refine ⟨8 * C₁, by positivity,
    fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf h0 hbv y hy ↦ ?_⟩
  have hyR : y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a :=
    ⟨closedCylinder_subset_cylinder z₀ (by positivity) (by linarith) hy.1, hy.2⟩
  have h2 := parabolicDist_le_of_mem_closedCylinder (by positivity : 0 ≤ 5 / 8 * R) hy.1
  have h3 : (3 / 8 * R) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₁ * (S + Φ) :=
    le_trans (by gcongr; linarith)
      (hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf h0 hbv y hyR)
  have h4 : 0 ≤ C₁ * (S + Φ) := le_trans (by positivity) h3
  linarith

/-- **The bounds of all derivatives up to a flat lateral boundary.** With `N = sup |u| + Φ`, where
`Φ` is the size of `f`, `R |Du|`, `R² |D²u|` and `R² |∂ₜu|` are at most `C N` on
`Q̄_{9R/16}(z₀) ∩ H`. -/
theorem exists_derivative_bounds_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S K a : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a ⊆ U → 0 < R → ℓ ≠ 0 → 0 ≤ S → 0 ≤ Φ →
      IsSchauderCoeff (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ ξ η, inner ℝ (A y ξ) η = inner ℝ ξ (A y η)) → IsC21On u U →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ K) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      IsSchauderData (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α Φ R f →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      ∀ y ∈ closedCylinder z₀ (9 / 16 * R) ∩ halfSpace (spaceForm ℓ) a,
        R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
            R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_unweighted_hessian_bound_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := exists_derivative_bounds_of_hessian_bound d hκ hC₂ Lam
  exact ⟨C, hC, fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ _ _ hco hsym hu hK heq hf h0 hbv ↦
    h (halfSpace ℓ a) U z₀ R Φ S α lam A b c f u (convex_coe_halfSpace ℓ a)
      (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) hRU hR hco hu heq hf h0
      (hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf h0 hbv)⟩

/-- **The `C^{2+α,1+α/2}` estimate up to a flat lateral boundary.** Let `u` be of class `C^{2,1}`
and solve `∂ₜu = tr(A D²u) + b·∇u + c u + f` in `Q_R(z₀) ∩ H`, with zero boundary values at the
hyperplane, where the coefficients are elliptic and Hölder continuous for the parabolic distance `d`
with the exponent `α ∈ (0, 1)`, and `A` is symmetric. Suppose that `D²u` is bounded, `|u| ≤ S`,
`R² |f| ≤ Φ` and `R² |f(y) − f(z)| ≤ Φ (d(y, z)/R)^α`. Then in `Q_{R/2}(z₀) ∩ H`

`R |Du| ≤ C (S + Φ)`, `R² |D²u| ≤ C (S + Φ)`, `R² |∂ₜu| ≤ C (S + Φ)`,
`R² |D²u(y) − D²u(z)| ≤ C (S + Φ) (d(y, z)/R)^α`, `R² |∂ₜu(y) − ∂ₜu(z)| ≤ C (S + Φ) (d(y, z)/R)^α`.

The constant depends only on the dimension, `α`, the ellipticity constants and the bound `κ` of the
coefficients, and not on the bound `K` of `D²u`. -/
theorem exists_hessian_holder_estimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S K a : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a ⊆ U → 0 < R → ℓ ≠ 0 → 0 ≤ S → 0 ≤ Φ →
      IsSchauderCoeff (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ ξ η, inner ℝ (A y ξ) η = inner ℝ ξ (A y η)) → IsC21On u U →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ K) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      IsSchauderData (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α Φ R f →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      (∀ y ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a, R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ)) ∧
      ∀ y ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a,
        ∀ z ∈ cylinder z₀ (R / 2) ∩ halfSpace (spaceForm ℓ) a,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α ∧
        R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤
          C * (S + Φ) * (parabolicDist y z / R) ^ α := by
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, hloc⟩ := exists_hasHessianEstimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hbd⟩ := exists_unweighted_hessian_bound_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_holder_estimate d hα hα1 hκ hσ₀ hσ₀1 hC₁ hC₂ Lam
  exact ⟨C, hC, fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf h0 hbv ↦
    h (halfSpace ℓ a) U z₀ R Φ S lam A b c f u (convex_coe_halfSpace ℓ a)
      (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) hU hRU hR hS hΦ hco hu heq hf h0
      (hloc U z₀ R Φ S a ℓ A b c f u hU hRU hℓ hco hsym hu heq hf h0 hbv)
      (hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf h0 hbv)⟩

end EllipticRegularity.Parabolic
