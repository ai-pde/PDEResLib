import PDEResLib.EllipticRegularity.Parabolic.Boundary.QuadraticApprox
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SecondOrder

/-!
# The bound of the second derivatives up to a flat lateral boundary

Let `u` be a classical solution of a parabolic equation with Hölder continuous coefficients in
`Q_R(z₀) ∩ H`, for a half-space `H`, with zero boundary values at the hyperplane. The coefficients
are frozen at a point `z`, and `u` is approximated by polynomials of parabolic degree two on the
sets `Q_r(z) ∩ H`, uniformly up to the hyperplane. The terms with the highest derivatives are
absorbed, which gives a bound of `D²u` by `sup |u|` and the size of the data.

## Main results

* `exists_local_hessian_estimate_halfSpace`: the estimate at one point.
* `exists_hasHessianEstimate_halfSpace`: the same at every point and every scale.
* `exists_hessian_bound_halfSpace`: the bound of `D²u`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996, Chapter
  IV.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **The estimate at one point** in a half-space. Let `|u| ≤ S`, `R |Du| ≤ P₁` and `R² |D²u| ≤ P₂`
on `Q̄_{σR}(z) ∩ H`, `σ ≤ 1`, and let `u` have zero boundary values at the hyperplane. Then a
polynomial of parabolic degree two with the coefficients `u(z)`, `Du(z)`, `D²u(z)` approximates `u`
on `Q_r(z) ∩ H`, for `r ≤ σ₀ σ R`, with an error of the order `2 + α`. The size contains `P₂` only
with the factor `σ^{2+α}`. -/
theorem exists_local_hessian_estimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z : ℝ × 𝔼 d)
      (R σ Φ S P₁ P₂ a : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
      (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a ⊆ U → ℓ ≠ 0 → a < ℓ z.2 → 0 < R →
      0 < σ → σ ≤ 1 →
      IsSchauderCoeff (closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → IsC21On u U →
      (∀ y ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      (∀ y ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a,
        R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ y ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a,
        R * ‖spaceFDeriv u y‖ ≤ P₁) →
      (∀ y ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a,
        R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂) →
      (∀ t ∈ Ioo (z.1 - (σ * R) ^ 2) z.1, ∀ x ∈ ball z.2 (σ * R), ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      σ ^ 2 * (R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖) ≤
        C * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) ∧
      ∃ a₀, ∀ r, 0 < r → r ≤ σ₀ * (σ * R) →
        ∀ y ∈ cylinder z r ∩ halfSpace (spaceForm ℓ) a,
          |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a₀ y| ≤
            C * (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) * (r / (σ * R)) ^ (2 + α) := by
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, happ⟩ :=
    exists_parabolic_approximation_halfSpace d hα hα1 hlam Lam
  obtain ⟨C, hC, h⟩ := exists_local_hessian_estimate_of_approx d (Lam := Lam) hα hα1 hσ₀ hσ₀1 hC₁ hκ
  refine ⟨σ₀, C, hσ₀, hσ₀1, hC, fun U z R σ Φ S P₁ P₂ a ℓ A b c f u hU hsub hℓ hzH hR hσ hσ1 hco
    hsym hu heq hf0 hf h0 h1 h2 hbd ↦ ?_⟩
  have hz : z ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a :=
    ⟨mem_closedCylinder_self z (by positivity), hzH⟩
  refine h (halfSpace ℓ a) U z R σ Φ S P₁ P₂ lam A b c f u (convex_coe_halfSpace ℓ a)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) (halfSpace ℓ a).isOpen hU hsub hzH hR hσ
    hσ1 hco hu heq hf0 hf h0 h1 h2 fun G hG M hM _ hosc ↦ ?_
  subst hG
  exact happ U z (σ * R) M S (P₁ / R) a ℓ (A z) u hU hsub (by positivity) hM hℓ hzH (hco.lower z hz)
    (hco.upper z hz) hsym hu hosc h0 (fun y hy ↦ (le_div_iff₀' hR).2 (h1 y hy)) hbd

/-- The estimate at every point of `Q_R(z₀) ∩ H` and at every scale, for solutions with zero
boundary values and Hölder continuous coefficients. -/
theorem exists_hasHessianEstimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z₀ : ℝ × 𝔼 d) (R Φ S a : ℝ)
      (ℓ : (𝔼 d) →L[ℝ] ℝ) (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d)
      (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U → cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a ⊆ U → ℓ ≠ 0 →
      IsSchauderCoeff (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ ξ η, inner ℝ (A y ξ) η = inner ℝ ξ (A y η)) → IsC21On u U →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      IsSchauderData (cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a) α Φ R f →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      ∀ z ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, ∀ δ, 0 < δ → δ ≤ R →
        closedCylinder z δ ⊆ cylinder z₀ R →
          HasHessianEstimate (halfSpace ℓ a : Set (𝔼 d)) α Φ S σ₀ C δ u z := by
  obtain ⟨σ₀, C, hσ₀, hσ₀1, hC, h⟩ := exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam hκ
  refine ⟨σ₀, C, hσ₀, hσ₀1, hC, fun U z₀ R Φ S a ℓ A b c f u hU hRU hℓ hco hsym hu heq hf h0 hbd z
    hz δ hδ hδR hsub σ P₁ P₂ hσ hσ1 h1 h2 ↦ ?_⟩
  have hσδ : closedCylinder z (σ * δ) ⊆ closedCylinder z δ :=
    closedCylinder_subset_closedCylinder z (by positivity) (mul_le_of_le_one_left hδ.le hσ1)
  have hV := inter_subset_inter_left (halfSpace (spaceForm ℓ) a : Set (ℝ × 𝔼 d)) (hσδ.trans hsub)
  have hf' := hf.mono hα.le (inter_subset_inter_left _ hsub) hδ hδR
  refine h U z δ σ Φ S P₁ P₂ a ℓ A b c f u hU (hV.trans hRU) hℓ hz.2 hδ hσ hσ1
    (hco.mono hα.le hκ hV hδ hδR) (hsym z hz) hu (fun y hy ↦ heq y (hV hy))
    (fun y hy ↦ hf'.abs_le y ⟨hσδ hy.1, hy.2⟩)
    (fun y hy ↦ hf'.abs_sub_le y ⟨hσδ hy.1, hy.2⟩ z ⟨mem_closedCylinder_self z hδ.le, hz.2⟩)
    (fun y hy ↦ h0 y (hV hy)) h1 h2 fun t ht x hx ↦ ?_
  have h3 : (t, x) ∈ cylinder z₀ R :=
    hsub (hσδ (cylinder_subset_closedCylinder z _ ⟨Ioo_subset_Ioc_self ht, hx⟩))
  exact hbd t ⟨h3.1.1, ht.2.trans_le hz.1.1.2⟩ x h3.2

/-- **The bound of the second derivatives up to a flat lateral boundary.** The assumed bound `K` of
`D²u` does not enter the estimate. -/
theorem exists_hessian_bound_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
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
      ∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        (R - parabolicDist y z₀) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) := by
  obtain ⟨σ₀, C₁, -, -, hC₁, hloc⟩ := exists_hasHessianEstimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_bound d (σ₀ := σ₀) hα hC₁
  exact ⟨C, hC, fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf h0 hbd y hy ↦
    h (halfSpace ℓ a) U z₀ R Φ S K u (convex_coe_halfSpace ℓ a)
      (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) hRU hR (hf.nonneg hy) hu
      (hloc U z₀ R Φ S a ℓ A b c f u hU hRU hℓ hco hsym hu heq hf h0 hbd) h0 hK y hy⟩

end EllipticRegularity.Parabolic
