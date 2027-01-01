import PDEResLib.EllipticRegularity.Elliptic.Boundary.FlatEstimate
import PDEResLib.EllipticRegularity.Elliptic.Boundary.QuadraticApprox
import PDEResLib.EllipticRegularity.Elliptic.Schauder.SecondOrder

/-!
# The `C^{2,α}` estimate up to a flat boundary

Let `u ∈ C²(B_R(x₀) ∩ H)` solve `tr(A D²u) + b·∇u + c u = f` in `B_R(x₀) ∩ H`, where `H` is a
half-space, with zero boundary values on `B_R(x₀) ∩ ∂H` and Hölder continuous coefficients and data.
If `D²u` is bounded, then the second derivatives are Hölder continuous in `B_{R/2}(x₀) ∩ H`, with
bounds by the maximum of `|u|` and the Hölder norm of `f`. The bound of `D²u` which is assumed does
not enter the estimates.

The matrix is frozen at each point of `B_R(x₀) ∩ H`, and the solution is approximated by polynomials
of degree two, uniformly up to `∂H`. The terms with `|D²u|` are absorbed with a weight which
vanishes on the curved part of the boundary only.

## Main results

* `mul_norm_fderiv_le_halfSpace`: interpolation of the gradient up to a flat boundary.
* `exists_local_hessian_estimate_halfSpace`: the estimate at one point.
* `exists_hessian_absorption_halfSpace`: the bound of `D²u` at one point with a small multiple of
  its supremum.
* `exists_hessian_holder_estimate_halfSpace`: the **`C^{2,α}` estimate up to a flat boundary**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The half-space `H` is convex. -/
theorem convex_coe_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) : Convex ℝ (halfSpace ℓ c : Set E) :=
  convex_halfSpace_gt ℓ.isLinear c

/-- The convex sets `B̄_r(z) ∩ H`. -/
theorem convex_closedBall_inter_halfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (z : E) (r : ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ) : Convex ℝ (closedBall z r ∩ (halfSpace ℓ c : Set E)) :=
  (convex_closedBall z r).inter (convex_coe_halfSpace ℓ c)

/-- The interpolation of the gradient on `B_r(x) ∩ H`. -/
theorem norm_fderiv_le_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {c : ℝ} {u : E → ℝ} {x : E} {t S K : ℝ}
    (ht : 0 < t) (hx : c < ℓ x)
    (hd : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, DifferentiableAt ℝ u y)
    (hd2 : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, DifferentiableAt ℝ (fderiv ℝ u) y)
    (hS : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, |u y| ≤ S)
    (hK : ∀ y ∈ closedBall x t ∩ halfSpace ℓ c, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K) :
    ‖fderiv ℝ u x‖ ≤ 8 * S / t + 2 * K * t := by
  have h := mul_norm_fderiv_le_within (convex_coe_halfSpace ℓ c)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ c ρ Subset.rfl) ht one_pos hx (by rwa [mul_one])
    (by rwa [mul_one]) (by rwa [mul_one]) (by simpa only [mul_one, one_pow, one_mul] using hK)
  linarith

/-- The interpolation of the gradient on `B_{τδ}(x) ∩ H`, normalized at the scale `δ`. -/
theorem mul_norm_fderiv_le_halfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {c : ℝ} {u : E → ℝ} {x : E}
    {τ δ S P : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hx : c < ℓ x)
    (hd : ∀ y ∈ closedBall x (τ * δ) ∩ halfSpace ℓ c, DifferentiableAt ℝ u y)
    (hd2 : ∀ y ∈ closedBall x (τ * δ) ∩ halfSpace ℓ c, DifferentiableAt ℝ (fderiv ℝ u) y)
    (hS : ∀ y ∈ closedBall x (τ * δ) ∩ halfSpace ℓ c, |u y| ≤ S)
    (hP : ∀ y ∈ closedBall x (τ * δ) ∩ halfSpace ℓ c,
      δ ^ 2 * ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ P) :
    δ * ‖fderiv ℝ u x‖ ≤ 8 * S / τ + 2 * τ * P :=
  mul_norm_fderiv_le_within (convex_coe_halfSpace ℓ c)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ c ρ Subset.rfl) hτ hδ hx hd hd2 hS hP

/-- **The estimate at one point** in a half-space. Let `|u| ≤ S`, `R |∇u| ≤ P₁` and `R² |D²u| ≤ P₂`
on `B̄_{σR}(z) ∩ H`, `σ ≤ 1`, and let `u` have zero boundary values. Then the Taylor polynomial of
degree two at `z` approximates `u` with an averaged error of the order `2 + α`. The size `Q`
contains `P₂` only with the factor `σ^{2+α}`. -/
theorem exists_local_hessian_estimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 0 < C ∧ ∀ (U : Set (𝔼 d)) (z : 𝔼 d) (R σ κ Φ S P₁ P₂ : ℝ)
      (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), IsOpen U → closedBall z (σ * R) ∩ halfSpace ℓ a ⊆ U → ℓ ≠ 0 → a < ℓ z →
      0 < R → 0 < σ → σ ≤ 1 → 0 ≤ κ →
      IsSchauderCoeff (closedBall z (σ * R) ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → ContDiffOn ℝ 2 u U →
      MemWkp volume ⟨ball z (σ * R), isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, ∀ y ∈ closedBall z (σ * R) ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, |u x| ≤ S) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, R * ‖fderiv ℝ u x‖ ≤ P₁) →
      (∀ x ∈ closedBall z (σ * R) ∩ halfSpace ℓ a, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) →
      σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) ≤ C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
        2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) ∧
      ∀ r, 0 < r → r ≤ σ₀ * (σ * R) →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
          (((euclidean d).avgMeasure z r).restrict (halfSpace ℓ a)) ≤
            ENNReal.ofReal (C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) +
              σ ^ (2 + α) * ((d + 1) * κ * P₂)) * (r / (σ * R)) ^ (2 + α)) := by
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, happ⟩ := exists_quadratic_approx_halfSpace d hα hα1 hlam Lam
  obtain ⟨C, hC, h⟩ := exists_local_hessian_estimate_of_approx d hα hα1 hσ₀ hσ₀1 hC₁
  refine ⟨σ₀, C, hσ₀, hσ₀1, hC, fun U z R σ κ Φ S P₁ P₂ ℓ a A b c f u hU hsub hℓ hz hR hσ hσ1 hκ hco
    hsym hu hu0 heq hf0 hf h0 h1 h2 ↦ h (halfSpace ℓ a) U z R σ κ Φ S P₁ P₂ lam Lam A b c f u
      (convex_coe_halfSpace ℓ a) (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) hU
      hsub hz hR hσ hσ1 hκ hco hu heq hf0 hf h0 h1 h2 fun g hg M hM hS hgM huS ↦ ?_⟩
  subst hg
  have hzV : z ∈ closedBall z (σ * R) ∩ halfSpace ℓ a := ⟨mem_closedBall_self (by positivity), hz⟩
  have hbU := (inter_subset_inter_left _ ball_subset_closedBall).trans hsub
  have hbm : MeasurableSet (ball z (σ * R) ∩ (halfSpace ℓ a : Set (𝔼 d))) :=
    measurableSet_ball.inter (halfSpace ℓ a).isOpen.measurableSet
  have hum : MemWkp volume (⟨ball z (σ * R), isOpen_ball⟩ ⊓ halfSpace ℓ a) 2 1 u :=
    (hu0.mono_set (Ω' := ⟨ball z (σ * R), isOpen_ball⟩ ⊓ halfSpace ℓ a) inter_subset_left).congr_ae
      (ae_restrict_of_forall_mem hbm fun x hx ↦ indicator_of_mem hx.2 u)
  have h3 := happ z _ M S ℓ a (A z) _ u (by positivity) hM hS hℓ hz (hco.lower z hzV)
    (hco.upper z hzV) hsym (isWeakSolution_of_contDiffOn (A z) (hu.mono hbU) hum) hu0
    (((continuousOn_hessianTrace (A z) hU hu).mono hbU).neg.aestronglyMeasurable hbm) hgM huS
  exact h3

/-- The estimate at one point `z` of `H` at the scale `δ`, for a solution whose coefficients and
data are given on a set `V` which contains `B̄_δ(z) ∩ H`, with bounds at a larger scale `R`. -/
theorem exists_hasHessianEstimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ 0 < C ∧ ∀ (U V : Set (𝔼 d)) (z : 𝔼 d) (R δ Φ S : ℝ)
      (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), IsOpen U → V ⊆ U → closedBall z δ ∩ halfSpace ℓ a ⊆ V → ℓ ≠ 0 →
      a < ℓ z → 0 < δ → δ ≤ R → IsSchauderCoeff V α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → ContDiffOn ℝ 2 u U →
      MemWkp volume ⟨ball z δ, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ V, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
        c x * u x = f x) →
      (∀ x ∈ V, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ V, ∀ y ∈ V, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ V, |u x| ≤ S) → HasHessianEstimate (halfSpace ℓ a) α κ Φ S σ₀ C δ u z := by
  obtain ⟨σ₀, C, hσ₀, -, hC, h⟩ := exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam
  refine ⟨σ₀, C, hσ₀, hC, fun U V z R δ Φ S ℓ a A b c f u hU hVU hsub hℓ hz hδ hδR hco hsym hu hu0
    heq hf0 hf h0 σ P₁ P₂ hσ hσ1 ↦ ?_⟩
  have hσδ : σ * δ ≤ δ := mul_le_of_le_one_left hδ.le hσ1
  have hV : closedBall z (σ * δ) ∩ halfSpace ℓ a ⊆ V :=
    (inter_subset_inter_left _ (closedBall_subset_closedBall hσδ)).trans hsub
  have hR : 0 < R := hδ.trans_le hδR
  have hΦ : 0 ≤ Φ := (by positivity : 0 ≤ R ^ 2 * |f z|).trans
    (hf0 z (hsub ⟨mem_closedBall_self hδ.le, hz⟩))
  exact h U z δ σ κ Φ S P₁ P₂ ℓ a A b c f u hU (hV.trans hVU) hℓ hz hδ hσ hσ1 hκ
    (hco.mono hα.le hκ hV hδ hδR) hsym hu (hu0.mono_set (ball_subset_ball hσδ))
    (fun x hx ↦ heq x (hV hx)) (fun x hx ↦ le_trans (by gcongr) (hf0 x (hV hx)))
    (fun x hx y hy ↦ le_trans (by gcongr) ((hf x (hV hx) y (hV hy)).trans (by gcongr)))
    fun x hx ↦ h0 x (hV hx)

/-- **The absorption estimate.** For every `θ > 0` there is a constant `C` such that
`R² |D²u(z)| ≤ C (S + Φ) + θ R² sup |D²u|`, where the supremum is over `B̄_R(z) ∩ H`, for solutions
with zero boundary values and `|u| ≤ S`. -/
theorem exists_hessian_absorption_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (𝔼 d)) (z : 𝔼 d) (R Φ S P : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), IsOpen U →
      closedBall z R ∩ halfSpace ℓ a ⊆ U → ℓ ≠ 0 → a < ℓ z → 0 < R →
      IsSchauderCoeff (closedBall z R ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → ContDiffOn ℝ 2 u U →
      MemWkp volume ⟨ball z R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, ∀ y ∈ closedBall z R ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, |u x| ≤ S) →
      (∀ x ∈ closedBall z R ∩ halfSpace ℓ a, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P) →
      R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C * (S + Φ) + θ * (R ^ 2 * P) := by
  obtain ⟨σ₀, C₁, -, hC₁, hloc⟩ := exists_hasHessianEstimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_absorption (d : ℕ) (σ₀ := σ₀) hα hκ hC₁ hθ
  refine ⟨C, hC, fun U z R Φ S P ℓ a A b c f u hU hsub hℓ hz hR hco hsym hu hu0 heq hf0 hf h0 ↦ ?_⟩
  have hΦ : 0 ≤ Φ := (by positivity : 0 ≤ R ^ 2 * |f z|).trans
    (hf0 z ⟨mem_closedBall_self hR.le, hz⟩)
  exact h _ U z R Φ S P u (convex_coe_halfSpace ℓ a)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) hU hsub hz hR hΦ hu
    (hloc U _ z R R Φ S ℓ a A b c f u hU hsub Subset.rfl hℓ hz hR le_rfl hco hsym hu hu0 heq hf0 hf
      h0) h0

/-- **The bound of the second derivatives up to a flat boundary.** The assumed bound `K` of `D²u`
does not enter the estimate. -/
theorem exists_hessian_bound_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S K : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), 0 < R → ℓ ≠ 0 →
      IsSchauderCoeff (ball x₀ R ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ a) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ y ∈ ball x₀ R ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, |u x| ≤ S) →
      ∀ x ∈ ball x₀ R ∩ halfSpace ℓ a,
        (R - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ) := by
  obtain ⟨σ₀, C₁, -, hC₁, hloc⟩ := exists_hasHessianEstimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_bound (d : ℕ) (σ₀ := σ₀) hα hκ hC₁
  refine ⟨C, hC, fun x₀ R Φ S K ℓ a A b c f u hR hℓ hco hsym hu hK hu0 heq hf0 hf h0 x hx ↦ ?_⟩
  have hΦ : 0 ≤ Φ := (by positivity : 0 ≤ R ^ 2 * |f x|).trans (hf0 x hx)
  have hopen : IsOpen (ball x₀ R ∩ (halfSpace ℓ a : Set (𝔼 d))) :=
    isOpen_ball.inter (halfSpace ℓ a).isOpen
  exact h _ x₀ R Φ S K u (convex_coe_halfSpace ℓ a)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) (halfSpace ℓ a).isOpen hΦ hu
    (fun z hz δ hδ hδR hsub ↦ hloc _ _ z R δ Φ S ℓ a A b c f u hopen Subset.rfl
      (inter_subset_inter_left _ hsub) hℓ hz.2 hδ hδR hco (hsym z hz) hu
      (hu0.mono_set (ball_subset_closedBall.trans hsub)) heq hf0 hf h0) h0 hK x hx

/-- **`C^{2,α}` estimate up to a flat boundary.** Let `u ∈ C²` solve `tr(A D²u) + b·∇u + c u = f` in
`B_R(x₀) ∩ H`, where the coefficients are elliptic and Hölder continuous with the exponent
`α ∈ (0, 1)` and `A` is symmetric. Suppose that `D²u` is bounded, that the extension of `u` by zero
is in `H¹(B_R(x₀))`, and that `|u| ≤ S`, `R² |f| ≤ Φ` and `R² |f(x) − f(y)| ≤ Φ (|x − y|/R)^α`.
Then in `B_{R/2}(x₀) ∩ H`

`R |∇u| ≤ C (S + Φ)`, `R² |D²u| ≤ C (S + Φ)`, `R² |D²u(x) − D²u(y)| ≤ C (S + Φ) (|x − y|/R)^α`.

The constant depends only on `d`, `α`, the ellipticity constants and the bound `κ` of the
coefficients, and not on the bound `K` of `D²u`. -/
theorem exists_hessian_holder_estimate_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S K : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ) (a : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), 0 < R → ℓ ≠ 0 →
      0 ≤ S → 0 ≤ Φ → IsSchauderCoeff (ball x₀ R ∩ halfSpace ℓ a) α lam Lam κ R A b c →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ ξ η, inner ℝ (A x ξ) η = inner ℝ ξ (A x η)) →
      ContDiffOn ℝ 2 u (ball x₀ R ∩ halfSpace ℓ a) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      MemWkp volume ⟨ball x₀ R, isOpen_ball⟩ 2 1 ((halfSpace ℓ a : Set (𝔼 d)).indicator u) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, ∀ y ∈ ball x₀ R ∩ halfSpace ℓ a,
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ ball x₀ R ∩ halfSpace ℓ a, |u x| ≤ S) →
      (∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a, R * ‖fderiv ℝ u x‖ ≤ C * (S + Φ)) ∧
      (∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a,
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ)) ∧
      ∀ x ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a, ∀ y ∈ ball x₀ (R / 2) ∩ halfSpace ℓ a,
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (S + Φ) * (‖x - y‖ / R) ^ α := by
  obtain ⟨σ₀, C₁, hσ₀, hC₁, hloc⟩ := exists_hasHessianEstimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C, hC, h⟩ := HasHessianEstimate.exists_holder_estimate (d : ℕ) hα hκ hσ₀ hC₁
    (by positivity : 0 < 8 * C₂)
  refine ⟨C, hC, fun x₀ R Φ S K ℓ a A b c f u hR hℓ hS hΦ hco hsym hu hK hu0 heq hf0 hf h0 ↦ ?_⟩
  have hopen : IsOpen (ball x₀ R ∩ (halfSpace ℓ a : Set (𝔼 d))) :=
    isOpen_ball.inter (halfSpace ℓ a).isOpen
  refine h _ x₀ R Φ S u (convex_coe_halfSpace ℓ a)
    (fun ρ ↦ hasInteriorBalls_halfSpace hℓ a ρ Subset.rfl) (halfSpace ℓ a).isOpen hR hS hΦ hu
    (fun z hz δ hδ hδR hsub ↦ hloc _ _ z R δ Φ S ℓ a A b c f u hopen Subset.rfl
      (inter_subset_inter_left _ hsub) hℓ hz.2 hδ hδR hco (hsym z hz) hu
      (hu0.mono_set (ball_subset_closedBall.trans hsub)) heq hf0 hf h0) h0 fun x hx ↦ ?_
  have h1 := mem_closedBall.1 hx.1
  have h3 : (3 / 8 * R) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂ * (S + Φ) :=
    le_trans (by gcongr; linarith) (hbd x₀ R Φ S K ℓ a A b c f u hR hℓ hco hsym hu hK hu0 heq hf0
      hf h0 x ⟨mem_ball.2 (by linarith), hx.2⟩)
  have h4 : 0 ≤ C₂ * (S + Φ) := by positivity
  linarith

end EllipticRegularity
