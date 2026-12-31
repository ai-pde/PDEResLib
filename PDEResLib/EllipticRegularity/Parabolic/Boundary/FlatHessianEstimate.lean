import PDEResLib.EllipticRegularity.Parabolic.Boundary.FlatAbsorption
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SecondOrder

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
  set Λ := max Lam 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  set C₂ := 8 * C₁ with hC₂
  set C₄ := 128 + C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₆ := d * Λ * C₄ + κ * C₄ + κ + 1 with hC₆
  have hC₆0 : 0 < C₆ := by positivity
  refine ⟨C₄ + C₆, by positivity,
    fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf0 hf h0 hbv ↦ ?_⟩
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  set N := S + Φ with hN
  have hN0 : 0 ≤ N := by positivity
  have hSN : S ≤ N := le_add_of_nonneg_right hΦ
  have hΦN : Φ ≤ N := le_add_of_nonneg_left hS
  have hVR : ∀ {s}, 0 ≤ s → s < 1 → closedCylinder z₀ (s * R) ∩ H ⊆ cylinder z₀ R ∩ H :=
    fun hs0 hs ↦ inter_subset_inter_left _
      (closedCylinder_subset_cylinder z₀ (by positivity) (by nlinarith))
  have hH : ∀ y ∈ closedCylinder z₀ (5 / 8 * R) ∩ H,
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₂ * N := fun y hy ↦ by
    have h1 := hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hco hsym hu hK heq hf0 hf h0 hbv y
      (hVR (by norm_num) (by norm_num) hy)
    have h2 := parabolicDist_le_of_mem_closedCylinder (by positivity : 0 ≤ 5 / 8 * R) hy.1
    have h3 : (3 / 8 * R) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₁ * N :=
      le_trans (by gcongr; linarith) h1
    have h4 : 0 ≤ C₁ * N := by positivity
    rw [hC₂]
    linarith
  set V := closedCylinder z₀ (9 / 16 * R) ∩ H with hV
  have hVR' : V ⊆ cylinder z₀ R ∩ H := hVR (by norm_num) (by norm_num)
  have hV8 : V ⊆ closedCylinder z₀ (5 / 8 * R) ∩ H := inter_subset_inter_left _
    (closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith))
  have hH' : ∀ y ∈ V, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₄ * N := fun y hy ↦
    (hH y (hV8 hy)).trans (by
      gcongr
      linarith)
  have hG : ∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ C₄ * N := fun y hy ↦ by
    have h1 : ∀ x ∈ closedBall y.2 (R / 16) ∩ halfSpace ℓ a,
        (y.1, x) ∈ closedCylinder z₀ (5 / 8 * R) ∩ H := fun x hx ↦ by
      refine ⟨⟨(hV8 hy).1.1, ?_⟩, hx.2⟩
      have h3 := dist_triangle x y.2 z₀.2
      exact mem_closedBall.2 (by linarith [mem_closedBall.1 hx.1, mem_closedBall.1 hy.1.2])
    have h2 : ∀ x ∈ closedBall y.2 (R / 16) ∩ halfSpace ℓ a, (y.1, x) ∈ cylinder z₀ R ∩ H :=
      fun x hx ↦ hVR (by norm_num) (by norm_num) (h1 x hx)
    have h3 := hu.norm_spaceFDeriv_le_halfSpace (K := C₂ * N / R ^ 2) hℓ
      (by positivity : 0 < R / 16) hy.2 (fun x hx ↦ hRU (h2 x hx)) (fun x hx ↦ h0 _ (h2 x hx))
      fun x hx ↦ (le_div_iff₀' (by positivity)).2 (hH _ (h1 x hx))
    calc R * ‖spaceFDeriv u y‖ ≤ R * (8 * S / (R / 16) + 2 * (C₂ * N / R ^ 2) * (R / 16)) := by
          gcongr
      _ = 128 * S + C₂ * N / 8 := by
          field_simp
          ring
      _ ≤ _ := by
          have h4 : 0 ≤ C₂ * N := by positivity
          rw [hC₄, add_mul]
          linarith
  have hT : ∀ y ∈ V, R ^ 2 * |timeDeriv u y| ≤ C₆ * N := fun y hy ↦ by
    refine (abs_timeDeriv_le hR hκ hco (hVR' hy) (heq y (hVR' hy)) (hf0 y (hVR' hy))
      (h0 y (hVR' hy)) (hG y hy) (hH' y hy)).2.trans ?_
    calc d * Lam * (C₄ * N) + κ * (C₄ * N) + κ * S + Φ ≤
          d * Λ * (C₄ * N) + κ * (C₄ * N) + κ * N + N := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [hC₆]; ring
  refine fun y hy ↦ ⟨(hG y hy).trans ?_, (hH' y hy).trans ?_, (hT y hy).trans ?_⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith

/-- The Hölder bound for points which are not close to each other. -/
private theorem le_of_le_two_mul {X C C' T N δ : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hC' : 0 ≤ C' * N * δ)
    (h1 : 1 ≤ T * δ) (hX : X ≤ 2 * C * N) : X ≤ (C' + 2 * C * T) * N * δ := by
  have h2 : 2 * C * N * 1 ≤ 2 * C * N * (T * δ) := by gcongr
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
  obtain ⟨C₄, hC₄0, hbd⟩ := exists_derivative_bounds_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_quadratic_part_sub_le_of_approx_halfSpace d α
  set Λ := max Lam 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  set C₅ := 1 + 2 * C₄ with hC₅
  set s := σ₀ / 16 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 16 := by rw [hs]; linarith
  set C₇ := (1 / s) ^ 2 * (C₃ * (C₁ * C₅) * (1 / s) ^ α) + 2 * C₄ * (2 / s) ^ α with hC₇
  have hC₇0 : 0 < C₇ := by positivity
  set C₈ := 1 + 2 * κ * C₄ + κ + (d + 5) * κ * C₄ + 9 * κ * C₄ with hC₈
  set C₉ := C₈ + d * Λ * C₇ + 2 * C₄ * (2 / s) ^ α with hC₉
  have hC₉0 : 0 < C₉ := by positivity
  refine ⟨C₄ + C₇ + C₉, by positivity,
    fun U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf0 hf h0 hbv ↦ ?_⟩
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  set N := S + Φ with hN
  have hN0 : 0 ≤ N := by positivity
  have hSN : S ≤ N := le_add_of_nonneg_right hΦ
  have hΦN : Φ ≤ N := le_add_of_nonneg_left hS
  set V := closedCylinder z₀ (9 / 16 * R) ∩ H with hV
  have hVR : V ⊆ cylinder z₀ R ∩ H := inter_subset_inter_left _
    (closedCylinder_subset_cylinder z₀ (by positivity) (by linarith))
  have hbds := hbd U z₀ R Φ S K a ℓ A b c f u hU hRU hR hℓ hS hΦ hco hsym hu hK heq hf0 hf h0 hbv
  have hG : ∀ y ∈ V, R * ‖spaceFDeriv u y‖ ≤ C₄ * N := fun y hy ↦ (hbds y hy).1
  have hH' : ∀ y ∈ V, R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C₄ * N := fun y hy ↦
    (hbds y hy).2.1
  have hT : ∀ y ∈ V, R ^ 2 * |timeDeriv u y| ≤ C₄ * N := fun y hy ↦ (hbds y hy).2.2
  have hhalf : cylinder z₀ (R / 2) ∩ H ⊆ V := inter_subset_inter_left _
    ((cylinder_subset_closedCylinder z₀ _).trans
      (closedCylinder_subset_closedCylinder z₀ (by positivity) (by linarith)))
  -- small cylinders around the points
  have hsmall : ∀ z ∈ cylinder z₀ (R / 2) ∩ H, closedCylinder z (1 / 16 * R) ∩ H ⊆ V :=
    fun z hz ↦ inter_subset_inter_left _ (closedCylinder_subset_of_mem hz.1)
  -- the approximation by the Taylor polynomials
  have happ : ∀ z ∈ cylinder z₀ (R / 2) ∩ H, ∃ a₀, ∀ r, 0 < r → r ≤ s * R →
      ∀ y ∈ cylinder z r ∩ H,
      |u y - parabPoly z (u z) (spaceFDeriv u z) (spaceFDeriv (spaceFDeriv u) z) a₀ y| ≤
        C₁ * C₅ * N * (r / (s * R)) ^ (2 + α) := fun z hz ↦ by
    have hzV := hsmall z hz
    have hzR := hzV.trans hVR
    obtain ⟨-, a₀, ha⟩ := hloc U z R (1 / 16) Φ S (C₄ * N) (C₄ * N) a ℓ A b c f u hU
      (hzR.trans hRU) hℓ hz.2 hR (by norm_num) (by norm_num) (hco.mono hα.le hκ hzR hR le_rfl)
      (hsym z (hVR (hhalf hz))) hu
      (fun x hx ↦ heq x (hzR hx)) (fun x hx ↦ hf0 x (hzR hx))
      (fun x hx ↦ hf x (hzR hx) z (hVR (hhalf hz))) (fun x hx ↦ h0 x (hzR hx))
      (fun x hx ↦ hG x (hzV hx)) (fun x hx ↦ hH' x (hzV hx)) fun t ht x hx ↦ by
        have h4 := hz.1.1.1
        have h5 := mem_ball.1 hz.1.2
        exact hbv t ⟨by nlinarith [ht.1, sq_nonneg R], ht.2.trans_le hz.1.1.2⟩ x
          (ball_subset_ball' (by linarith) hx)
    refine ⟨a₀, fun r hr hrρ y hy ↦ (ha r hr (hrρ.trans_eq (by rw [hs]; ring)) y hy).trans ?_⟩
    have h6 : r / (1 / 16 * R) ≤ r / (s * R) := by gcongr
    rw [mul_assoc C₁ C₅]
    gcongr
    have h1 : ((1 : ℝ) / 16) ^ (2 + α) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    calc S + Φ + (1 / 16) ^ 2 * (C₄ * N) + (1 / 16) ^ (2 + α) * (C₄ * N) ≤
          N + 1 * (C₄ * N) + 1 * (C₄ * N) := by
          gcongr
          norm_num
      _ = _ := by rw [hC₅]; ring
  have hle : C₄ * N ≤ (C₄ + C₇ + C₉) * N := by
    gcongr
    linarith
  refine ⟨fun y hy ↦ ⟨(hG y (hhalf hy)).trans hle, (hH' y (hhalf hy)).trans hle,
    (hT y (hhalf hy)).trans hle⟩, ?_⟩
  -- the Hölder estimates for ordered times
  have key : ∀ y ∈ cylinder z₀ (R / 2) ∩ H, ∀ z ∈ cylinder z₀ (R / 2) ∩ H, y.1 ≤ z.1 →
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
        C₇ * N * (parabolicDist y z / R) ^ α ∧
      R ^ 2 * |timeDeriv u y - timeDeriv u z| ≤ C₉ * N * (parabolicDist y z / R) ^ α := by
    intro y hy z hz hyz
    have hp0 := parabolicDist_nonneg y z
    set δ := (parabolicDist y z / R) ^ α with hδ
    have hδ0 : 0 ≤ δ := by positivity
    rcases hp0.eq_or_lt with hd0 | hd0
    · have h1 := eq_of_parabolicDist_eq_zero hd0.symm
      subst h1
      rw [_root_.sub_self, sub_self, abs_zero, mul_zero]
      refine ⟨?_, by positivity⟩
      rw [show ‖(0 : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ)‖ = 0 from ContinuousLinearMap.opNorm_zero, mul_zero]
      positivity
    rcases le_or_gt (parabolicDist y z) (s * R / 2) with h | h
    · obtain ⟨a₀, ha⟩ := happ z hz
      obtain ⟨a₀', ha'⟩ := happ y hy
      have hyU := hRU (hVR (hhalf hy))
      have hzU := hRU (hVR (hhalf hz))
      have h1 := hcomp z y (s * R) (C₁ * C₅ * N) _ _ _ _ _ _ _ _ _ _ u (by positivity)
        (by positivity) hℓ hy.2 (hu.spaceFDeriv_symm hU hzU)
        (hu.spaceFDeriv_symm hU hyU) ha ha' hyz hd0 h
      have h2 : (parabolicDist y z / (s * R)) ^ α = (1 / s) ^ α * δ := by
        rw [hδ, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
      rw [h2, norm_bilin_sub_rev] at h1
      have h3 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖ ≤
          C₇ * N * δ := by
        calc _ = (1 / s) ^ 2 * ((s * R) ^ 2 *
              ‖spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z‖) := by field_simp
          _ ≤ (1 / s) ^ 2 * (C₃ * (C₁ * C₅ * N) * ((1 / s) ^ α * δ)) := by gcongr
          _ = (1 / s) ^ 2 * (C₃ * (C₁ * C₅) * (1 / s) ^ α) * N * δ := by ring
          _ ≤ _ := by
              gcongr
              exact le_add_of_nonneg_right (by positivity)
      refine ⟨h3, ?_⟩
      -- the time derivative by the frozen equation
      have hzV := hsmall z hz
      have hzR := hzV.trans hVR
      have h4 := abs_frozen_sub_le_halfSpace hα.le hα1.le hR hκ (by positivity) (by linarith) hU hℓ
        hz.2 (hzR.trans hRU) (hco.mono hα.le hκ hzR hR le_rfl) hu (fun x hx ↦ heq x (hzR hx))
        (fun x hx ↦ hf x (hzR hx) z (hVR (hhalf hz))) (fun x hx ↦ h0 x (hzR hx))
        (fun x hx ↦ hG x (hzV hx)) (fun x hx ↦ hH' x (hzV hx)) (fun x hx ↦ hT x (hzV hx))
        ⟨mem_closedCylinder_of_parabolicDist_le hyz (h.trans (by nlinarith) : _ ≤ 1 / 16 * R), hy.2⟩
      rw [← hδ] at h4
      have h5 := mul_abs_hessianTrace_sub_le (sq_nonneg R)
        ((hco.upper z (hVR (hhalf hz))).trans (le_max_left Lam 0)) h3
      have h6 : (Φ + 2 * κ * (C₄ * N) + κ * S + (d + 5) * κ * (C₄ * N) + 9 * κ * (C₄ * N)) * δ ≤
          C₈ * N * δ := by
        gcongr
        calc _ ≤ N + 2 * κ * (C₄ * N) + κ * N + (d + 5) * κ * (C₄ * N) + 9 * κ * (C₄ * N) := by
              gcongr
          _ = _ := by rw [hC₈]; ring
      have h7 : timeDeriv u y - timeDeriv u z =
          ((timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
            (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))) +
          hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y - spaceFDeriv (spaceFDeriv u) z) := by
        rw [hessianTrace_sub]
        ring
      rw [h7]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      refine (add_le_add (h4.trans h6) h5).trans ?_
      calc C₈ * N * δ + d * Λ * (C₇ * N * δ) = (C₈ + d * Λ * C₇) * N * δ := by ring
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_right (by positivity)
    · have h1 : 1 ≤ (2 / s) ^ α * δ := by
        rw [hδ, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.one_le_rpow ?_ hα.le
        rw [div_mul_div_comm, one_le_div (by positivity)]
        linarith
      constructor
      · refine le_of_le_two_mul hC₄0.le hN0 (by positivity) h1 ?_
        have h2 := norm_sub_le (spaceFDeriv (spaceFDeriv u) y) (spaceFDeriv (spaceFDeriv u) z)
        refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg R)).trans ?_
        linarith [hH' y (hhalf hy), hH' z (hhalf hz)]
      · refine le_of_le_two_mul hC₄0.le hN0 (by positivity) h1 ?_
        refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg R)).trans ?_
        linarith [hT y (hhalf hy), hT z (hhalf hz)]
  have h7 : C₇ * N ≤ (C₄ + C₇ + C₉) * N :=
    mul_le_mul_of_nonneg_right (by linarith) hN0
  have h9 : C₉ * N ≤ (C₄ + C₇ + C₉) * N :=
    mul_le_mul_of_nonneg_right (by linarith) hN0
  intro y hy z hz
  have hδ : 0 ≤ (parabolicDist y z / R) ^ α :=
    Real.rpow_nonneg (div_nonneg (parabolicDist_nonneg y z) hR.le) _
  rcases le_total y.1 z.1 with h | h
  · obtain ⟨h1, h2⟩ := key y hy z hz h
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h7 hδ),
      h2.trans (mul_le_mul_of_nonneg_right h9 hδ)⟩
  · obtain ⟨h1, h2⟩ := key z hz y hy h
    rw [parabolicDist_comm, norm_bilin_sub_rev] at h1
    rw [parabolicDist_comm, abs_sub_comm] at h2
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h7 hδ),
      h2.trans (mul_le_mul_of_nonneg_right h9 hδ)⟩

end EllipticRegularity.Parabolic
