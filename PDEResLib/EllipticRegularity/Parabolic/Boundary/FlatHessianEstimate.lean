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
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ z ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
          R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      ∀ y ∈ closedCylinder z₀ (9 / 16 * R) ∩ halfSpace (spaceForm ℓ) a,
        R * ‖spaceFDeriv u y‖ ≤ C * (S + Φ) ∧
          R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) ∧
            R ^ 2 * |timeDeriv u y| ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_hessian_bound_halfSpace d hα hα1 hlam Lam hκ
  have hΛ0 : 0 ≤ max Lam 0 := le_max_right _ _
  set C₄ := 128 + 8 * C₁ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨C₄ + (d * max Lam 0 * C₄ + κ * C₄ + κ + 1), by positivity,
    fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf0 hf h0 hbv y hy ↦ ?_⟩
  have hVR : closedCylinder z₀ (5 / 8 * R) ∩ halfSpace (spaceForm ℓ) a ⊆
      cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a := inter_subset_inter_left _
    (closedCylinder_subset_cylinder z₀ (by positivity) (by linarith))
  have h4 : 0 ≤ C₁ * (S + Φ) := by positivity
  have hH : ∀ y ∈ closedCylinder z₀ (5 / 8 * R) ∩ halfSpace (spaceForm ℓ) a,
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ 8 * C₁ * (S + Φ) := fun y hy ↦ by
    have h2 := parabolicDist_le_of_mem_closedCylinder (by positivity : 0 ≤ 5 / 8 * R) hy.1
    have h3 : (3 / 8 * R) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₁ * (S + Φ) :=
      le_trans (by gcongr; linarith)
        (hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf0 hf h0 hbv y (hVR hy))
    linarith
  have h1 : ∀ x ∈ closedBall y.2 (1 / 16 * R) ∩ halfSpace ℓ a,
      (y.1, x) ∈ closedCylinder z₀ (5 / 8 * R) ∩ halfSpace (spaceForm ℓ) a := fun x hx ↦
    ⟨mk_mem_closedCylinder_of_mem_closedBall hy.1 hx.1 (by linarith) (by positivity) (by linarith),
      hx.2⟩
  have hy5 := h1 y.2 ⟨mem_closedBall_self (by positivity), hy.2⟩
  refine derivative_bounds_of_gradient_hessian hR hκ hC₄0.le hS hΦ hco (hVR hy5) (heq y (hVR hy5))
    (hf0 y (hVR hy5)) (h0 y (hVR hy5)) ?_ ((hH y hy5).trans (by gcongr; linarith))
  have h3 := hu.mul_norm_spaceFDeriv_le_halfSpace hℓ (by norm_num) hR hy.2
    (fun x hx ↦ hRU (hVR (h1 x hx))) (fun x hx ↦ h0 _ (hVR (h1 x hx))) fun x hx ↦ hH _ (h1 x hx)
  rw [hC₄, add_mul]
  linarith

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
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ z ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
          R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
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
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, hloc⟩ :=
    exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C₄, hC₄, hbd⟩ := exists_derivative_bounds_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_quadratic_part_sub_le_of_approx_halfSpace d α
  obtain ⟨C, hC, hnear⟩ := exists_holder_estimate_of_near d (s := σ₀ / 16)
    (C₈ := 1 + 2 * κ * C₄ + κ + (d + 5) * κ * C₄ + 9 * κ * C₄) (M := C₃ * (C₁ * (1 + 2 * C₄))) hα.le
    (by positivity) hC₄ (by positivity) (by positivity) (le_max_right Lam 0)
  refine ⟨C, hC,
    fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf0 hf h0 hbv ↦ ?_⟩
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  have hVR : closedCylinder z₀ (9 / 16 * R) ∩ H ⊆ cylinder z₀ R ∩ H := inter_subset_inter_left _
    (closedCylinder_subset_cylinder z₀ (by positivity) (by linarith))
  have hbds := hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf0 hf h0 hbv
  have hhalf : cylinder z₀ (R / 2) ∩ H ⊆ closedCylinder z₀ (9 / 16 * R) ∩ H :=
    inter_subset_inter_left _ ((cylinder_subset_closedCylinder z₀ _).trans
      (closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith)))
  -- small cylinders around the points
  have hsmall : ∀ z ∈ cylinder z₀ (R / 2) ∩ H,
      closedCylinder z (1 / 16 * R) ∩ H ⊆ closedCylinder z₀ (9 / 16 * R) ∩ H :=
    fun z hz ↦ inter_subset_inter_left _ (closedCylinder_subset_of_mem hz.1)
  have hσR : σ₀ / 16 * R ≤ 1 / 16 * R := by
    gcongr
  -- the approximation by the Taylor polynomials
  have happ : ∀ z ∈ cylinder z₀ (R / 2) ∩ H, ∃ a₀, ∀ r, 0 < r → r ≤ σ₀ / 16 * R →
      ∀ y ∈ cylinder z r ∩ H,
      |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a₀ y| ≤
        C₁ * (1 + 2 * C₄) * (S + Φ) * (r / (σ₀ / 16 * R)) ^ (2 + α) := fun z hz ↦ by
    have hzV := hsmall z hz
    have hzR := hzV.trans hVR
    obtain ⟨-, a₀, ha⟩ := hloc U z R (1 / 16) Φ S (C₄ * (S + Φ)) (C₄ * (S + Φ)) a ℓ A b c f u hU
      (hzR.trans hRU) hℓ hz.2 hR (by norm_num) (by norm_num) (hco.mono hα.le hκ hzR hR le_rfl)
      (hsym z (hVR (hhalf hz))) hu
      (fun x hx ↦ heq x (hzR hx)) (fun x hx ↦ hf0 x (hzR hx))
      (fun x hx ↦ hf x (hzR hx) z (hVR (hhalf hz))) (fun x hx ↦ h0 x (hzR hx))
      (fun x hx ↦ (hbds x (hzV hx)).1) (fun x hx ↦ (hbds x (hzV hx)).2.1) fun t ht x hx ↦ by
        have h1 : (t, x) ∈ cylinder z₀ R := closedCylinder_subset_cylinder z₀ (by positivity)
          (by linarith) (closedCylinder_subset_of_mem hz.1
            (cylinder_subset_closedCylinder z _ ⟨Ioo_subset_Ioc_self ht, hx⟩))
        exact hbv t ⟨h1.1.1, ht.2.trans_le hz.1.1.2⟩ x h1.2
    refine ⟨a₀, fun r hr hrρ y hy ↦ (ha r hr (hrρ.trans_eq (by ring)) y hy).trans ?_⟩
    rw [mul_assoc C₁ (1 + 2 * C₄)]
    gcongr
    exact local_size_le hS hΦ hC₄.le (by norm_num) (by norm_num) hα.le
  refine hnear (cylinder z₀ (R / 2) ∩ H) R (S + Φ) A u hR (by positivity)
    (fun z hz ↦ (hco.upper z (hVR (hhalf hz))).trans (le_max_left Lam 0))
    (fun y hy ↦ hbds y (hhalf hy)) fun y hy z hz hyz hd0 h ↦ ?_
  obtain ⟨a₀, ha⟩ := happ z hz
  obtain ⟨a₀', ha'⟩ := happ y hy
  refine ⟨(hcomp z y (σ₀ / 16 * R) (C₁ * (1 + 2 * C₄) * (S + Φ)) _ _ _ _ _ _ _ _ _ _ u
    (by positivity) (by positivity) hℓ hy.2 (hu.spaceFDeriv_symm hU (hRU (hVR (hhalf hz))))
    (hu.spaceFDeriv_symm hU (hRU (hVR (hhalf hy)))) ha ha' hyz hd0 h).trans_eq (by ring), ?_⟩
  have hzV := hsmall z hz
  have hzR := hzV.trans hVR
  refine (abs_frozen_sub_le_halfSpace hα.le hα1.le hR hκ (by positivity) (by linarith) hU hℓ
    hz.2 (hzR.trans hRU) (hco.mono hα.le hκ hzR hR le_rfl) hu (fun x hx ↦ heq x (hzR hx))
    (fun x hx ↦ hf x (hzR hx) z (hVR (hhalf hz))) (fun x hx ↦ h0 x (hzR hx))
    (fun x hx ↦ (hbds x (hzV hx)).1) (fun x hx ↦ (hbds x (hzV hx)).2.1)
    (fun x hx ↦ (hbds x (hzV hx)).2.2)
    ⟨mem_closedCylinder_of_parabolicDist_le hyz (by linarith : _ ≤ 1 / 16 * R), hy.2⟩).trans
      (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg y z) hR.le) _))
  linarith [mul_nonneg hκ hΦ]

end EllipticRegularity.Parabolic
