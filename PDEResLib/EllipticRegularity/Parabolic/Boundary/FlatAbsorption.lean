import PDEResLib.EllipticRegularity.Foundations.Mechanisms.WeightedAbsorption
import PDEResLib.EllipticRegularity.Parabolic.Boundary.QuadraticApprox
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace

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
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖spaceFDeriv u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖).trans (h2 z hz)
  have hP₃ : 0 ≤ P₃ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |timeDeriv u z|).trans (h3 z hz)
  have hp0 := parabolicDist_nonneg y z
  set δ := parabolicDist y z / R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 :=
    (div_le_one hR).2 ((parabolicDist_le_of_mem_closedCylinder hρ hy.1).trans hρR)
  have hδα : δ ≤ δ ^ α := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 hα hα1
  have hδR : parabolicDist y z = δ * R := by
    rw [hδ]
    field_simp
  have h1' : ∀ w ∈ V, ‖spaceFDeriv u w‖ ≤ P₁ / R := fun w hw ↦ (le_div_iff₀' hR).2 (h1 w hw)
  have h2' : ∀ w ∈ V, ‖spaceFDeriv (spaceFDeriv u) w‖ ≤ P₂ / R ^ 2 := fun w hw ↦
    (le_div_iff₀' (by positivity)).2 (h2 w hw)
  have h3' : ∀ w ∈ V, |timeDeriv u w| ≤ P₃ / R ^ 2 := fun w hw ↦
    (le_div_iff₀' (by positivity)).2 (h3 w hw)
  -- the oscillation of `u` and of its gradient
  have hosc0 : |u y - u z| ≤ (P₁ + P₃) * δ := by
    have h4 : |u y - u z| ≤ P₃ / R ^ 2 * |y.1 - z.1| + P₁ / R * dist y.2 z.2 := by
      have e1 := closedCylinder_inter_halfSpace z ρ ℓ a
      rw [hV, e1] at hy hz h1' h3' hVU
      exact hu.norm_sub_le (convex_Icc _ _) (convex_closedBall_inter_halfSpace z.2 ρ ℓ a) hVU h1'
        h3' hy hz
    have h5 : |y.1 - z.1| ≤ (δ * R) ^ 2 := hδR ▸ abs_sub_le_sq_parabolicDist y z
    have h6 : dist y.2 z.2 ≤ δ * R := hδR ▸ le_max_right _ _
    calc |u y - u z| ≤ P₃ / R ^ 2 * |y.1 - z.1| + P₁ / R * dist y.2 z.2 := h4
      _ ≤ P₃ / R ^ 2 * (δ * R) ^ 2 + P₁ / R * (δ * R) := by gcongr
      _ = P₃ * (δ * δ) + P₁ * δ := by field_simp
      _ ≤ P₃ * (δ * 1) + P₁ * δ := by gcongr
      _ = _ := by ring
  have hosc1 : R * ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (5 * P₂ + 8 * P₃) * δ := by
    have h4 := hu.norm_spaceFDeriv_sub_le_halfSpace hU hℓ hρ hzH hVU h2' h3' hy
    rw [hδR] at h4
    calc R * ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤
          R * ((5 * (P₂ / R ^ 2) + 8 * (P₃ / R ^ 2)) * (δ * R)) := by gcongr
      _ = _ := by field_simp
  have hosc0' : |u y - u z| ≤ (P₁ + P₃) * δ ^ α := hosc0.trans (by gcongr)
  have hosc1' : R * ‖spaceFDeriv u y - spaceFDeriv u z‖ ≤ (5 * P₂ + 8 * P₃) * δ ^ α :=
    hosc1.trans (by gcongr)
  refine (abs_frozen_sub_le_of_variation hR hκ (by positivity) hP₁ hy hz hco (heq y hy) (heq z hz)
    (hf y hy) (h0 z hz) (h1 y hy) (h2 y hy) hosc0' hosc1').trans_eq ?_
  ring

/-- **The size of the frozen data.** With `Q = S + Φ + σ² P₁ + σ^{2+α} P₂`, the constants in the
frozen equation at the scale `σR` are bounded by multiples of `Q`. -/
private theorem frozen_size_le {σ Λ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hS : 0 ≤ S) (hΦ : 0 ≤ Φ) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {G M' : ℝ}
    (hG : R ^ 2 * G ≤ κ * P₁ + κ * S + Φ)
    (hM' : M' = Φ + 2 * κ * P₁ + κ * S + (d + 5) * κ * P₂ +
      9 * κ * (d * Λ * P₂ + κ * P₁ + κ * S + Φ)) :
    S + σ ^ 2 * (R ^ 2 * G) + σ ^ (2 + α) * M' ≤
      (2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * Λ + 2 * κ + 1))) *
        (S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
  set K₁ := 1 + (d + 8) * κ + 9 * κ * (d * Λ + 2 * κ + 1) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set Q := S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ with hQ
  have hM'K : M' ≤ K₁ * (S + Φ + P₁ + P₂) := by
    have h4 : 0 ≤ (1 + (d + 7) * κ + 9 * κ * (d * Λ + κ + 1)) * S +
        ((d + 8) * κ + 9 * κ * (d * Λ + 2 * κ)) * Φ +
        (1 + (d + 6) * κ + 9 * κ * (d * Λ + κ + 1)) * P₁ + (1 + 3 * κ + 9 * κ * (2 * κ + 1)) * P₂ :=
      by positivity
    rw [hM', hK₁]
    linarith
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hσα : σ ^ (2 + α) ≤ σ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
  have hM'Q : σ ^ (2 + α) * M' ≤ K₁ * Q := by
    calc σ ^ (2 + α) * M' ≤ σ ^ (2 + α) * (K₁ * (S + Φ + P₁ + P₂)) := by gcongr
      _ = K₁ * (σ ^ (2 + α) * S + σ ^ (2 + α) * Φ + σ ^ (2 + α) * P₁ + σ ^ (2 + α) * P₂) := by ring
      _ ≤ K₁ * (1 * S + 1 * Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂) := by
          have := hσα.trans hσ2
          gcongr
      _ = _ := by rw [hQ, one_mul, one_mul]
  have hSQ : S ≤ Q := by
    have : 0 ≤ Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ := by positivity
    linarith
  have h4 : σ ^ 2 * (R ^ 2 * G) ≤ (1 + κ) * Q := by
    calc σ ^ 2 * (R ^ 2 * G) ≤ σ ^ 2 * (κ * P₁ + κ * S + Φ) := by gcongr
      _ = κ * (σ ^ 2 * P₁) + σ ^ 2 * (κ * S) + σ ^ 2 * Φ := by ring
      _ ≤ κ * (σ ^ 2 * P₁) + 1 * (κ * S) + 1 * Φ := by gcongr
      _ ≤ κ * (σ ^ 2 * P₁) + 1 * (κ * S) + 1 * Φ + (S + κ * Φ + σ ^ 2 * P₁ +
            (1 + κ) * (σ ^ (2 + α) * P₂)) := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [hQ]; ring
  linarith

end Freezing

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
  set Λ := max Lam 0 with hΛ
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  set K₂ := 2 + κ + (1 + (d + 8) * κ + 9 * κ * (d * Λ + 2 * κ + 1)) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨σ₀, C₁ * K₂ + K * (1 + C₁ * K₂) / σ₀ ^ 2, hσ₀, hσ₀1, by positivity,
    fun U z R σ Φ S P₁ P₂ a ℓ A b c f u hU hsub hℓ hzH hR hσ hσ1 hco hsym hu heq hf0 hf h0 h1 h2
      hbd ↦ ?_⟩
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hz : z ∈ closedCylinder z ρ ∩ H := ⟨mem_closedCylinder_self z hρ0.le, hzH⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hz)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖spaceFDeriv u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖).trans (h2 z hz)
  set Q := S + Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hSQ : S ≤ Q := by
    have : 0 ≤ Φ + σ ^ 2 * P₁ + σ ^ (2 + α) * P₂ := by positivity
    linarith
  set G := timeDeriv u z - hessianTrace (A z) (spaceFDeriv (spaceFDeriv u) z) with hG
  set P₃ := d * Λ * P₂ + κ * P₁ + κ * S + Φ with hP₃
  have h3 : ∀ y ∈ closedCylinder z ρ ∩ H, R ^ 2 * |timeDeriv u y| ≤ P₃ := fun y hy ↦ by
    refine (abs_timeDeriv_le hR hκ hco hy (heq y hy) (hf0 y hy) (h0 y hy) (h1 y hy)
      (h2 y hy)).2.trans ?_
    rw [hP₃]
    gcongr
    exact le_max_left _ _
  set M' := Φ + 2 * κ * P₁ + κ * S + (d + 5) * κ * P₂ + 9 * κ * P₃ with hM'
  have hM'0 : 0 ≤ M' := by positivity
  have hGz : R ^ 2 * |G| ≤ κ * P₁ + κ * S + Φ :=
    (abs_timeDeriv_le hR hκ hco hz (heq z hz) (hf0 z hz) (h0 z hz) (h1 z hz) (h2 z hz)).1
  have hN : S + ρ ^ 2 * |G| + ρ ^ 2 * (σ ^ α * M' / R ^ 2) ≤ K₂ * Q := by
    have h5 : ρ ^ 2 * (σ ^ α * M' / R ^ 2) = σ ^ (2 + α) * M' := by
      rw [hρ, Real.rpow_add hσ, Real.rpow_two]
      field_simp
    have h6 : ρ ^ 2 * |G| = σ ^ 2 * (R ^ 2 * |G|) := by rw [hρ]; ring
    rw [h5, h6]
    exact frozen_size_le hα hκ hΛ0 hσ hσ1 hS hΦ hP₁ hP₂ hGz hM'
  obtain ⟨e₀, l₀, B₀, a₀, hB₀, hp⟩ := happ U z ρ (σ ^ α * M' / R ^ 2) S (P₁ / R) a ℓ (A z) u hU hsub
    hρ0 (by positivity) hℓ hzH (hco.lower z hz) (hco.upper z hz) hsym hu (fun y hy ↦ by
      have h4 := abs_frozen_sub_le_halfSpace hα.le hα1.le hR hκ hρ0.le hρR hU hℓ hzH hsub hco hu heq
        hf h0 h1 h2 h3 hy
      have h5 : (parabolicDist y z / R) ^ α = σ ^ α * (parabolicDist y z / ρ) ^ α := by
        rw [← Real.mul_rpow hσ.le (div_nonneg (parabolicDist_nonneg y z) hρ0.le)]
        congr 1
        rw [hρ]
        field_simp
      rw [h5] at h4
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
      exact h4.trans_eq (by ring)) h0 (fun y hy ↦ (le_div_iff₀' hR).2 (h1 y hy)) hbd
  have hp' : ∀ r, 0 < r → r ≤ σ₀ * ρ → ∀ y ∈ cylinder z r ∩ H,
      |u y - parabPoly z e₀ l₀ B₀ a₀ y| ≤ C₁ * K₂ * Q * (r / ρ) ^ (2 + α) := fun r hr hrρ y hy ↦ by
    refine (hp r hr hrρ y hy).trans ?_
    rw [mul_assoc C₁ K₂]
    gcongr
  -- the coefficients of the polynomial, by a small cylinder inside the half-space
  obtain ⟨he₀, hl₀, hBz⟩ : e₀ = u z ∧ l₀ = spaceFDeriv u z ∧
      B₀ = spaceFDeriv (spaceFDeriv u) z := by
    obtain ⟨ε, hε, hεH⟩ := Metric.isOpen_iff.1 (halfSpace ℓ a).isOpen z.2 hzH
    set ρ₁ := min ε (σ₀ * ρ) with hρ₁
    have hρ₁0 : 0 < ρ₁ := lt_min hε (by positivity)
    have h4 : ∀ {r}, 0 < r → r ≤ ρ₁ → cylinder z r ⊆ cylinder z r ∩ H := fun _ hr y hy ↦
      ⟨hy, hεH (ball_subset_ball (hr.trans (min_le_left _ _)) hy.2)⟩
    have h5 : ρ₁ ≤ ρ := (min_le_right _ _).trans (mul_le_of_le_one_left hρ0.le hσ₀1)
    refine eq_taylor_of_parabPoly_approx (M := C₁ * K₂ * Q * (ρ₁ / ρ) ^ (2 + α)) hα hU hu hρ₁0
      (by positivity) ((h4 hρ₁0 le_rfl).trans ((inter_subset_inter_left _
        ((cylinder_subset_closedCylinder z ρ₁).trans
          (closedCylinder_subset_closedCylinder z hρ₁0.le h5))).trans hsub)) hB₀
      fun r hr hrρ y hy ↦ (hp' r hr (hrρ.trans (min_le_right _ _)) y (h4 hr hrρ hy)).trans_eq ?_
    rw [mul_assoc (C₁ * K₂ * Q), ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  constructor
  · have hσρ : 0 < σ₀ * ρ := by positivity
    have h4 : ∀ y ∈ cylinder z (σ₀ * ρ) ∩ H, |parabPoly z e₀ l₀ B₀ a₀ y| ≤ S + C₁ * K₂ * Q :=
      fun y hy ↦ by
        have h5 := hp' _ hσρ le_rfl y hy
        have h7 : (σ₀ * ρ / ρ) ^ (2 + α) ≤ 1 := Real.rpow_le_one (by positivity) (by
          rwa [mul_div_cancel_right₀ _ hρ0.ne']) (by positivity)
        have h6 := abs_sub (u y) (u y - parabPoly z e₀ l₀ B₀ a₀ y)
        rw [sub_sub_cancel] at h6
        refine h6.trans (add_le_add (h0 y ⟨closedCylinder_subset_closedCylinder z hσρ.le
          (mul_le_of_le_one_left hρ0.le hσ₀1) (cylinder_subset_closedCylinder z _ hy.1), hy.2⟩)
          (h5.trans (mul_le_of_le_one_right (by positivity) h7)))
    have h7 := hcoeff z z (σ₀ * ρ) _ e₀ a₀ a l₀ ℓ B₀ hσρ hℓ hzH hB₀ h4
    rw [← hBz]
    calc σ ^ 2 * (R ^ 2 * ‖B₀‖) = (σ₀ * ρ) ^ 2 * ‖B₀‖ / σ₀ ^ 2 := by rw [hρ]; field_simp
      _ ≤ K * (S + C₁ * K₂ * Q) / σ₀ ^ 2 := by gcongr
      _ ≤ K * (Q + C₁ * K₂ * Q) / σ₀ ^ 2 := by gcongr
      _ ≤ K * (Q + C₁ * K₂ * Q) / σ₀ ^ 2 + C₁ * K₂ * Q := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · refine ⟨a₀, fun r hr hrρ y hy ↦ ?_⟩
    rw [← he₀, ← hl₀, ← hBz]
    refine (hp' r hr hrρ y hy).trans ?_
    gcongr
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
  obtain ⟨σ₀, C₁, hσ₀, hσ₀1, hC₁, hloc⟩ :=
    exists_local_hessian_estimate_halfSpace d hα hα1 hlam Lam hκ
  obtain ⟨σ, hσ, hσ4, hσκ⟩ := exists_mul_rpow_le (a := C₁ / θ) hα (by positivity)
  obtain ⟨τ, hτ, hτ4, hτκ⟩ := exists_mul_rpow_le (a := 2 * C₁ / θ) one_pos (by positivity)
  rw [Real.rpow_one] at hτκ
  refine ⟨C₁ * (1 / σ ^ 2 + 8 / τ), by positivity,
    fun U z R Φ S P a ℓ A b c f u hU hsub hℓ hz hR hco hsym hu heq hf0 hf h0 h2 hbd ↦ ?_⟩
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  have hzV : z ∈ closedCylinder z R ∩ H := ⟨mem_closedCylinder_self z hR.le, hz⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hzV)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hzV)
  have hP : 0 ≤ P := (norm_nonneg (spaceFDeriv (spaceFDeriv u) z)).trans (h2 z hzV)
  have hσR : σ * R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
  have hV : closedCylinder z (σ * R) ∩ H ⊆ closedCylinder z R ∩ H :=
    inter_subset_inter_left _ (closedCylinder_subset_closedCylinder z (by positivity) hσR)
  have hG : ∀ y ∈ closedCylinder z (σ * R) ∩ H,
      R * ‖spaceFDeriv u y‖ ≤ 8 * S / τ + 2 * τ * (R ^ 2 * P) := fun y hy ↦ by
    have h1 : ∀ x ∈ closedBall y.2 (τ * R) ∩ halfSpace ℓ a, (y.1, x) ∈ closedCylinder z R ∩ H :=
      fun x hx ↦ by
        refine ⟨⟨(hV hy).1.1, mem_closedBall.2 ?_⟩, hx.2⟩
        have h3 : τ * R ≤ 1 / 4 * R := by gcongr
        have h4 : σ * R ≤ 1 / 4 * R := by gcongr
        have h5 := dist_triangle x y.2 z.2
        linarith [mem_closedBall.1 hy.1.2, mem_closedBall.1 hx.1]
    have h3 := hu.norm_spaceFDeriv_le_halfSpace hℓ (by positivity : 0 < τ * R) hy.2
      (fun x hx ↦ hsub (h1 x hx)) (fun x hx ↦ h0 _ (h1 x hx)) fun x hx ↦ h2 _ (h1 x hx)
    calc R * ‖spaceFDeriv u y‖ ≤ R * (8 * S / (τ * R) + 2 * P * (τ * R)) := by gcongr
      _ = _ := by field_simp
  have hest := (hloc U z R σ Φ S (8 * S / τ + 2 * τ * (R ^ 2 * P)) (R ^ 2 * P) a ℓ A b c f u hU
    (hV.trans hsub) hℓ hz hR hσ (by linarith) (hco.mono hα.le hκ hV hR le_rfl) hsym hu
    (fun x hx ↦ heq x (hV hx)) (fun x hx ↦ hf0 x (hV hx)) (fun x hx ↦ hf x (hV hx))
    (fun x hx ↦ h0 x (hV hx)) hG
    (fun x hx ↦ mul_le_mul_of_nonneg_left (h2 x (hV hx)) (by positivity))
    fun t ht x hx ↦ hbd t ⟨lt_of_le_of_lt (by gcongr) ht.1, ht.2⟩ x (ball_subset_ball hσR hx)).1
  set P₂ := R ^ 2 * P with hP₂
  have hP₂0 : 0 ≤ P₂ := by positivity
  have h1 : σ ^ (2 + α) = σ ^ 2 * σ ^ α := by rw [Real.rpow_add hσ, Real.rpow_two]
  have h3 : R ^ 2 * ‖spaceFDeriv (spaceFDeriv u) z‖ ≤ C₁ * ((S + Φ) / σ ^ 2 + 8 * S / τ) +
      2 * C₁ * τ * P₂ + C₁ * σ ^ α * P₂ := by
    refine le_of_mul_le_mul_left (hest.trans_eq ?_) (by positivity : 0 < σ ^ 2)
    rw [h1]
    field_simp
    ring
  have h4 : 2 * C₁ * τ * P₂ ≤ 1 / 4 * θ * P₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at hτκ
    gcongr
  have h5 : C₁ * σ ^ α * P₂ ≤ 1 / 4 * θ * P₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at hσκ
    gcongr
  have h6 : C₁ * ((S + Φ) / σ ^ 2 + 8 * S / τ) ≤ C₁ * (1 / σ ^ 2 + 8 / τ) * (S + Φ) := by
    rw [mul_assoc C₁ _ (S + Φ)]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    calc (S + Φ) / σ ^ 2 + 8 * S / τ ≤ (S + Φ) / σ ^ 2 + 8 * S / τ + 8 / τ * Φ :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have h8 : 0 ≤ θ * P₂ := by positivity
  linarith

/-- The part of a backward cylinder in a half-space as a ball for the parabolic distance,
intersected with a set. -/
theorem cylinder_inter_eq_ball {E : Type*} [NormedAddCommGroup E]
    (z : ℝ × E) {R : ℝ} (hR : 0 < R) (V : Set (ℝ × E)) :
    cylinder z R ∩ V = ball (α := ParabolicSpace E) z R ∩ {y : ℝ × E | y.1 ≤ z.1 ∧ y ∈ V} := by
  ext y
  change y ∈ cylinder z R ∧ y ∈ V ↔ parabolicDist y z < R ∧ y.1 ≤ z.1 ∧ y ∈ V
  rw [parabolicDist, max_lt_iff, Real.sqrt_lt' hR, abs_lt]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨by linarith, by nlinarith⟩, h3⟩, h2, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨⟨by linarith, h4⟩, h3⟩, h5⟩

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
  set H : Set (ℝ × 𝔼 d) := ((halfSpace (spaceForm ℓ) a : Opens (ℝ × 𝔼 d)) :
    Set (ℝ × 𝔼 d)) with hH
  have hball := cylinder_inter_eq_ball z₀ hR H
  have h1 := le_of_local_absorption (X := ParabolicSpace (𝔼 d))
    (Ω := {y : ℝ × 𝔼 d | y.1 ≤ z₀.1 ∧ y ∈ H}) (x₀ := z₀) (R := R)
    (a := C₁ * (S + Φ)) (k := 2) (K := K) (g := fun x ↦ ‖spaceFDeriv (spaceFDeriv u) x‖)
    (fun x _ ↦ ContinuousLinearMap.opNorm_nonneg (spaceFDeriv (spaceFDeriv u) x))
    (fun x hx ↦ hK x (hball ▸ hx)) fun z hz δ M hδ hδR hM ↦ by
      have hzc : z ∈ cylinder z₀ R ∩ H := hball ▸ hz
      have hdz : dist (α := ParabolicSpace (𝔼 d)) z z₀ = parabolicDist z z₀ := rfl
      rw [hdz] at hδR
      have hz0 := parabolicDist_nonneg z z₀
      have hδ' : δ ≤ R := by linarith
      have hsub : closedCylinder z δ ∩ H ⊆ cylinder z₀ R ∩ H := fun y hy ↦ by
        rw [hball]
        have h2 := parabolicDist_le_of_mem_closedCylinder hδ.le hy.1
        have h3 := parabolicDist_triangle y z z₀
        exact ⟨show parabolicDist y z₀ < R by linarith, hy.1.1.2.trans hzc.1.1.2, hy.2⟩
      have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hzc)
      refine habs U z δ Φ S M a ℓ A b c f u hU (hsub.trans hsubU) hℓ hzc.2 hδ
        (hco.mono hα.le hκ hsub hδ hδ') (hsym z hzc) hu
        (fun x hx ↦ heq x (hsub hx)) (fun x hx ↦ le_trans (by gcongr) (hf0 x (hsub hx)))
        (fun x hx ↦ by
          have := parabolicDist_nonneg x z
          exact le_trans (by gcongr) ((hf x (hsub hx) z hzc).trans (by gcongr)))
        (fun x hx ↦ h0 x (hsub hx)) (fun x hx ↦ hM x ⟨?_, hx.1.1.2.trans hzc.1.1.2, hx.2⟩)
        fun t ht x hx ↦ ?_
      · exact parabolicDist_le_of_mem_closedCylinder hδ.le hx.1
      · have h4 : δ ^ 2 ≤ z.1 - (z₀.1 - R ^ 2) := by
          have h5 : |z.1 - z₀.1| ≤ parabolicDist z z₀ ^ 2 := abs_sub_le_sq_parabolicDist z z₀
          have h6 := neg_abs_le (z.1 - z₀.1)
          nlinarith
        refine hbd t ⟨by linarith [ht.1], ht.2.trans_le hzc.1.1.2⟩ x (ball_subset_ball' ?_ hx)
        have h5 : dist z.2 z₀.2 ≤ parabolicDist z z₀ := le_max_right _ _
        linarith
  intro x hx
  rw [mul_assoc]
  exact h1 x (hball ▸ hx)

end EllipticRegularity.Parabolic
