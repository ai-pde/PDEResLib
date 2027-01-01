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

* `abs_frozen_sub_le_halfSpace`: the error made by freezing the coefficients.
* `exists_local_hessian_estimate_halfSpace`: the estimate at one point.
* `exists_hessian_absorption_halfSpace`: the bound of `D²u` with a small multiple of its maximum.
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

section Freezing

variable {U : Set (ℝ × 𝔼 d)} {α lam Lam κ R ρ Φ S P₁ P₂ P₃ a : ℝ} {ℓ : (𝔼 d) →L[ℝ] ℝ}
  {A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : ℝ × (𝔼 d) → 𝔼 d} {c f u : ℝ × (𝔼 d) → ℝ} {z : ℝ × 𝔼 d}

/-- **The error of freezing the coefficients** on `Q̄_ρ(z) ∩ H`, with a constant that does not
depend on the distance of `z` to the hyperplane. -/
theorem abs_frozen_sub_le_halfSpace (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hU : IsOpen U) (hℓ : ℓ ≠ 0) (hzH : a < ℓ z.2)
    (hVU : closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a ⊆ U)
    (hco : IsSchauderCoeff (closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c)
    (hu : IsC21On u U)
    (heq : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
      hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y + f y)
    (hf : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a,
      R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α)
    (h0 : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S)
    (h1 : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a, R * ‖spaceFDeriv u y‖ ≤ P₁)
    (h2 : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a,
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P₂)
    (h3 : ∀ y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a, R ^ 2 * |timeDeriv u y| ≤ P₃)
    {y : ℝ × 𝔼 d} (hy : y ∈ closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a) :
    R ^ 2 * |(timeDeriv u y - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) y)) -
      (timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z))| ≤
        (Φ + 2 * κ * P₁ + κ * S + (d + 5) * κ * P₂ + 9 * κ * P₃) *
          (parabolicDist y z / R) ^ α := by
  set V : Set (ℝ × 𝔼 d) := closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) a with hV
  have hz : z ∈ V := ⟨mem_closedCylinder_self z hρ, hzH⟩
  have hP₃ : 0 ≤ P₃ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |timeDeriv u z|).trans (h3 z hz)
  have h1' : ∀ w ∈ V, ‖spaceFDeriv u w‖ ≤ P₁ / R := fun w hw ↦ (le_div_iff₀' hR).2 (h1 w hw)
  have h2' : ∀ w ∈ V, ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ P₂ / R ^ 2 := fun w hw ↦
    (le_div_iff₀' (by positivity)).2 (h2 w hw)
  have h3' : ∀ w ∈ V, |timeDeriv u w| ≤ P₃ / R ^ 2 := fun w hw ↦
    (le_div_iff₀' (by positivity)).2 (h3 w hw)
  have hosc0 : |u y - u z| ≤ P₃ / R ^ 2 * |y.1 - z.1| + P₁ / R * dist y.2 z.2 := by
    have e1 := closedCylinder_inter_halfSpace z ρ ℓ a
    rw [hV, e1] at hy hz h1' h3' hVU
    exact hu.norm_sub_le (convex_Icc _ _) (convex_closedBall_inter_halfSpace z.2 ρ ℓ a) hVU h1'
      h3' hy hz
  refine (abs_frozen_sub_le_of_gradient_variation hα hα1 hR hκ hP₃ (m := 5) (n := 8) (by norm_num)
    (by norm_num) hy hz hco heq (hf y hy) (h0 z hz) (h1 y hy) (h2 y hy)
    ((parabolicDist_le_of_mem_closedCylinder hρ hy.1).trans hρR) hosc0
    (hu.norm_spaceFDeriv_sub_le_halfSpace hU hℓ hρ hzH hVU h2' h3' hy)).trans_eq ?_
  ring

end Freezing

/-- **Uniqueness of the approximating polynomial** in a half-space. If a polynomial of parabolic
degree two approximates `u` on `Q_r(z) ∩ H` with an error `O(r^{2+α})`, then its space part is the
Taylor polynomial of `u(t₀, ·)` at `x₀`. -/
private theorem eq_taylor_of_parabPoly_approx_halfSpace {α : ℝ} (hα : 0 < α) {U : Set (ℝ × 𝔼 d)}
    (hU : IsOpen U) {u : ℝ × (𝔼 d) → ℝ} (hu : IsC21On u U) {z : ℝ × 𝔼 d} {ρ σ M c a b : ℝ}
    {l ℓ : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hM : 0 ≤ M) (hz : b < ℓ z.2) (hsub : closedCylinder z ρ ∩ halfSpace (spaceForm ℓ) b ⊆ U)
    (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ σ → ∀ y ∈ cylinder z r ∩ halfSpace (spaceForm ℓ) b,
      |u y - parabPoly z c l B a y| ≤ M * (r / ρ) ^ (2 + α)) :
    c = u z ∧ l = spaceFDeriv u z ∧ B = spaceFDeriv (spaceFDeriv u) z := by
  obtain ⟨ε, hε, hεH⟩ := Metric.isOpen_iff.1 (halfSpace ℓ b).isOpen z.2 hz
  have hρ₁ : 0 < min ε σ := lt_min hε hσ
  have h4 : ∀ {r}, r ≤ min ε σ → cylinder z r ⊆ cylinder z r ∩ halfSpace (spaceForm ℓ) b :=
    fun hr y hy ↦ ⟨hy, hεH (ball_subset_ball (hr.trans (min_le_left _ _)) hy.2)⟩
  refine eq_taylor_of_parabPoly_approx (M := M * (min ε σ / ρ) ^ (2 + α)) hα hU hu hρ₁
    (by positivity) ((h4 le_rfl).trans ((inter_subset_inter_left _
      ((cylinder_subset_closedCylinder z _).trans (closedCylinder_subset_closedCylinder z hρ₁.le
        ((min_le_right _ _).trans hσρ)))).trans hsub)) hB
    fun r hr hrρ y hy ↦ (h r hr (hrρ.trans (min_le_right _ _)) y (h4 hrρ hy)).trans_eq ?_
  rw [mul_assoc M, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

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
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_part_le_halfSpace d
  set K₂ := 2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * max Lam 0 + 2 * κ + 1)) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨σ₀, C₁ * K₂ + K * (1 + C₁ * K₂) / σ₀ ^ 2, hσ₀, hσ₀1, by positivity,
    fun U z R σ Φ S P₁ P₂ a ℓ A b c f u hU hsub hℓ hzH hR hσ hσ1 hco hsym hu heq hf0 hf h0 h1 h2
      hbd ↦ ?_⟩
  have hρ0 : 0 < σ * R := by positivity
  have hρR : σ * R ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hz : z ∈ closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a :=
    ⟨mem_closedCylinder_self z hρ0.le, hzH⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = Φ + 2 * κ * P₁ + κ * S + (d + 5) * κ * P₂ +
    9 * κ * (d * max Lam 0 * P₂ + κ * P₁ + κ * S + Φ) := ⟨_, rfl⟩
  obtain ⟨hS, hSQ, hM'0, h3, hN⟩ := frozen_data_bounds hα hκ hR hσ hσ1 (by norm_num) le_rfl
    (by norm_num) le_rfl hz hco heq hf0 h0 h1 h2 rfl hM'
  set Q := S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ with hQ
  have hQ0 : 0 ≤ Q := hS.trans hSQ
  obtain ⟨e₀, l₀, B₀, a₀, hB₀, hp⟩ := happ U z (σ * R) (σ ^ α * M' / R ^ 2) S (P₁ / R) a ℓ (A z)
    u hU hsub hρ0 (by positivity) hℓ hzH (hco.lower z hz) (hco.upper z hz) hsym hu (fun y hy ↦ by
      exact le_mul_rpow_of_sq_mul_le hσ hR hα.le hM'0 (parabolicDist_nonneg y z) le_rfl
        (hM' ▸ abs_frozen_sub_le_halfSpace hα.le hα1.le hR hκ hρ0.le hρR hU hℓ hzH hsub hco hu heq
          hf h0 h1 h2 h3 hy)) h0 (fun y hy ↦ (le_div_iff₀' hR).2 (h1 y hy)) hbd
  have hp' : ∀ r, 0 < r → r ≤ σ₀ * (σ * R) → ∀ y ∈ cylinder z r ∩ halfSpace (spaceForm ℓ) a,
      |u y - parabPoly z e₀ l₀ B₀ a₀ y| ≤ C₁ * K₂ * Q * (r / (σ * R)) ^ (2 + α) :=
    fun r hr hrρ y hy ↦ by
      refine (hp r hr hrρ y hy).trans ?_
      rw [mul_assoc C₁ K₂]
      gcongr
  have hσρ : 0 < σ₀ * (σ * R) := by positivity
  have hσρ1 : σ₀ * (σ * R) ≤ σ * R := mul_le_of_le_one_left hρ0.le hσ₀1
  obtain ⟨rfl, rfl, rfl⟩ := eq_taylor_of_parabPoly_approx_halfSpace hα hU hu hρ0 hσρ hσρ1
    (by positivity) hzH hsub hB₀ hp'
  refine ⟨?_, a₀, fun r hr hrρ y hy ↦ (hp' r hr hrρ y hy).trans ?_⟩
  · have h7 := hcoeff z z (σ₀ * (σ * R)) (S + C₁ * K₂ * Q) _ a₀ a _ ℓ _ hσρ hℓ hzH hB₀ fun y hy ↦ by
      have h5 := (hp' _ hσρ le_rfl y hy).trans (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (by positivity) ((div_le_one hρ0).2 hσρ1) (by positivity)))
      rw [← sub_sub_cancel (u y) (parabPoly _ _ _ _ _ _)]
      exact (abs_sub _ _).trans (add_le_add (h0 y ⟨closedCylinder_subset_closedCylinder z hσρ.le
        hσρ1 (cylinder_subset_closedCylinder z _ hy.1), hy.2⟩) h5)
    calc _ = (σ₀ * (σ * R)) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖ / σ₀ ^ 2 := by field_simp
      _ ≤ K * (Q + C₁ * K₂ * Q) / σ₀ ^ 2 := by
          refine div_le_div_of_nonneg_right (h7.trans ?_) (sq_nonneg σ₀)
          gcongr
      _ ≤ K * (Q + C₁ * K₂ * Q) / σ₀ ^ 2 + C₁ * K₂ * Q := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · gcongr
    exact le_add_of_nonneg_right (by positivity)

/-- **The absorption estimate.** For every `θ > 0` there is a constant `C` such that
`R² |D²u(z)| ≤ C (S + Φ) + θ R² sup |D²u|`, where the supremum is over `Q̄_R(z) ∩ H`, for solutions
with zero boundary values and `|u| ≤ S`. -/
theorem exists_hessian_absorption_halfSpace (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (ℝ × 𝔼 d)) (z : ℝ × 𝔼 d) (R Φ S P a : ℝ) (ℓ : (𝔼 d) →L[ℝ] ℝ)
      (A : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : ℝ × (𝔼 d) → 𝔼 d) (c f u : ℝ × (𝔼 d) → ℝ), IsOpen U →
      closedCylinder z R ∩ halfSpace (spaceForm ℓ) a ⊆ U → ℓ ≠ 0 → a < ℓ z.2 → 0 < R →
      IsSchauderCoeff (closedCylinder z R ∩ halfSpace (spaceForm ℓ) a) α lam Lam κ R A b c →
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) → IsC21On u U →
      (∀ y ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a, timeDeriv u y =
        hessianTrace (A y) (spaceFDeriv (spaceFDeriv u) y) + spaceFDeriv u y (b y) + c y * u y +
          f y) →
      (∀ y ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a,
        R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ y ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a,
        ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ P) →
      (∀ t ∈ Ioo (z.1 - R ^ 2) z.1, ∀ x ∈ ball z.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖ ≤ C * (S + Φ) + θ * (R ^ 2 * P) := by
  obtain ⟨σ₀, C₁, -, -, hC₁, hloc⟩ :=
    exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨τ, σ, C, hτ, hτ1, hσ, hσ1, hC, habs⟩ := exists_absorption_scale hα hC₁ hθ
  refine ⟨C, hC, fun U z R Φ S P a ℓ A b c f u hU hsub hℓ hz hR hco hsym hu heq hf0 hf h0 h2 hbd ↦
    ?_⟩
  have hzV : z ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a :=
    ⟨mem_closedCylinder_self z hR.le, hz⟩
  have hP : 0 ≤ P := (norm_nonneg (spaceFDeriv (spaceFDeriv u) z)).trans (h2 z hzV)
  have hσR : σ * R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
  have hV : closedCylinder z (σ * R) ∩ halfSpace (spaceForm ℓ) a ⊆
      closedCylinder z R ∩ halfSpace (spaceForm ℓ) a :=
    inter_subset_inter_left _ (closedCylinder_subset_closedCylinder z (by positivity) hσR)
  refine habs ((abs_nonneg _).trans (h0 z hzV))
    ((by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hzV)) (by positivity)
    (hloc U z R σ Φ S (8 * S / τ + 2 * τ * (R ^ 2 * P)) (R ^ 2 * P) a ℓ A b c f u hU
    (hV.trans hsub) hℓ hz hR hσ (by linarith) (hco.mono hα.le hκ hV hR le_rfl) hsym hu
    (fun x hx ↦ heq x (hV hx)) (fun x hx ↦ hf0 x (hV hx)) (fun x hx ↦ hf x (hV hx))
    (fun x hx ↦ h0 x (hV hx)) (fun y hy ↦ ?_)
    (fun x hx ↦ mul_le_mul_of_nonneg_left (h2 x (hV hx)) (by positivity))
    fun t ht x hx ↦ hbd t ⟨lt_of_le_of_lt (by gcongr) ht.1, ht.2⟩ x (ball_subset_ball hσR hx)).1
  have h1 : ∀ x ∈ closedBall y.2 (τ * R) ∩ halfSpace ℓ a,
      (y.1, x) ∈ closedCylinder z R ∩ halfSpace (spaceForm ℓ) a := fun x hx ↦
    ⟨mk_mem_closedCylinder_of_mem_closedBall hy.1 hx.1 (by
      linarith [mul_le_mul_of_nonneg_right hτ1 hR.le, mul_le_mul_of_nonneg_right hσ1 hR.le])
      (by positivity) hσR, hx.2⟩
  exact hu.mul_norm_spaceFDeriv_le_halfSpace hℓ hτ hR hy.2 (fun x hx ↦ hsub (h1 x hx))
    (fun x hx ↦ h0 _ (h1 x hx))
    fun x hx ↦ mul_le_mul_of_nonneg_left (h2 _ (h1 x hx)) (by positivity)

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
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, R ^ 2 * |f y| ≤ Φ) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        ∀ z ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
          R ^ 2 * |f y - f z| ≤ Φ * (parabolicDist y z / R) ^ α) →
      (∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a, |u y| ≤ S) →
      (∀ t ∈ Ioo (z₀.1 - R ^ 2) z₀.1, ∀ x ∈ ball z₀.2 R, ℓ x = a →
        Tendsto (fun x ↦ u (t, x)) (𝓝[halfSpace ℓ a] x) (𝓝 0)) →
      ∀ y ∈ cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a,
        (R - parabolicDist y z₀) ^ 2 * ‖spaceFDeriv (spaceFDeriv u) y‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, habs⟩ := exists_hessian_absorption_halfSpace d hα hα1 hlam Lam hκ
    (θ := (1 / 2) ^ (2 + 1)) (by positivity)
  refine ⟨2 ^ (2 + 1) * C₁, by positivity,
    fun U z₀ R Φ S K a ℓ A b c f u hU hsubU hR hℓ hco hsym hu hK heq hf0 hf h0 hbd ↦ ?_⟩
  rw [mul_assoc]
  refine le_of_local_absorption_cylinder (V := halfSpace (spaceForm ℓ) a) (K := K)
    (g := fun x ↦ ‖spaceFDeriv (spaceFDeriv u) x‖) hR
    (fun x _ ↦ ContinuousLinearMap.opNorm_nonneg (spaceFDeriv (spaceFDeriv u) x)) hK
    fun z hz δ M hδ hδR hsub' hM ↦ ?_
  have hsub : closedCylinder z δ ∩ halfSpace (spaceForm ℓ) a ⊆
    cylinder z₀ R ∩ halfSpace (spaceForm ℓ) a := inter_subset_inter_left _ hsub'
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hz)
  refine habs U z δ Φ S M a ℓ A b c f u hU (hsub.trans hsubU) hℓ hz.2 hδ
    (hco.mono hα.le hκ hsub hδ hδR) (hsym z hz) hu
    (fun x hx ↦ heq x (hsub hx)) (fun x hx ↦ le_trans (by gcongr) (hf0 x (hsub hx)))
    (fun x hx ↦ by
      have := parabolicDist_nonneg x z
      exact le_trans (by gcongr) ((hf x (hsub hx) z hz).trans (by gcongr)))
    (fun x hx ↦ h0 x (hsub hx)) hM fun t ht x hx ↦ ?_
  have h1 : (t, x) ∈ cylinder z₀ R :=
    hsub' (cylinder_subset_closedCylinder z δ ⟨Ioo_subset_Ioc_self ht, hx⟩)
  exact hbd t ⟨h1.1.1, ht.2.trans_le hz.1.1.2⟩ x h1.2

end EllipticRegularity.Parabolic
