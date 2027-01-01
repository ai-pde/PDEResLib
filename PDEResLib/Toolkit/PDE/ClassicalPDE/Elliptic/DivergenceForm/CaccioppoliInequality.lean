import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Positivity.Finset

/-!
# The Caccioppoli Inequality

For a weak solution `v ∈ W^{1,2}(B(0,1))` of the homogeneous divergence-form
equation `−div(A Dv) = 0` with symmetric measurable coefficients satisfying
the ellipticity bounds `λ|ξ|² ≤ ξᵀA(x)ξ ≤ Λ|ξ|²`, the interior gradient
estimate

  `∫_{B(0,1/2)} |Dv|² dx ≤ c ∫_{B(0,1)} v² dx`,  `c = max 1 (16 C₀² Λ²/λ²)`

(with `C₀` the gradient bound of the cutoff). Proof: test the weak
formulation with `ζ = η²v` for a cutoff `η` (`η ≡ 1` on `B(0,1/2)`,
`|∇η| ≤ C₀`), apply the ellipticity bounds and the Cauchy–Schwarz inequality
of the coefficient form, absorb by Young's inequality with parameter, and
restrict to the half ball.

## Formalization design

The weak solution enters through its data: the weak partial derivatives
`p i : (Fin d → ℝ) → ℝ` of `v` (with `MemLp` integrability) and the weak
formulation **already tested against `η²v`**, with the product rule for the
weak derivative of `η²v` applied:

  `∫ Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη v + η² pⱼ) = 0`.

The admissibility of `η²v` as a test function (density of `C_c^∞` in
`W^{1,2}₀`) and the product rule for weak derivatives are routine
(the source calls both standard) but not yet in the library — they are
recorded as gaps and taken as part of the hypothesis. The formalized
content is the quantitative chain: the Cauchy–Schwarz inequality for the
positive-semidefinite coefficient form, the ellipticity bounds, Young's
inequality with parameter, and the cutoff restriction.
-/

open MeasureTheory Real

namespace Elliptic

/-- **Cauchy–Schwarz for a positive-semidefinite bilinear form** (pointwise,
finite-dimensional): if `0 ≤ Σᵢⱼ aᵢⱼ ξᵢ ξⱼ` for all `ξ`, and `a` is
symmetric, then `(Σᵢⱼ aᵢⱼ ξᵢ ζⱼ)² ≤ (Σᵢⱼ aᵢⱼ ξᵢ ξⱼ)(Σᵢⱼ aᵢⱼ ζᵢ ζⱼ)`. -/
theorem sq_sum_bilin_le {d : ℕ} {a : Fin d → Fin d → ℝ}
    (hsymm : ∀ i j, a i j = a j i)
    (hpsd : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (ξ ζ : Fin d → ℝ) :
    (∑ i, ∑ j, a i j * ξ i * ζ j) ^ 2 ≤
      (∑ i, ∑ j, a i j * ξ i * ξ j) * (∑ i, ∑ j, a i j * ζ i * ζ j) := by
  have hB (x y : Fin d → ℝ) : Matrix.toBilin' (.of a) x y = ∑ i, ∑ j, a i j * x i * y j := by
    simp [Matrix.toBilin'_apply, mul_comm]
  simp only [← hB] at hpsd ⊢
  refine LinearMap.BilinForm.apply_sq_le_of_symm _ hpsd ⟨fun x y ↦ ?_⟩ ξ ζ
  rw [RingHom.id_apply, hB, hB, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]; ring

/-! ### The Caccioppoli inequality: abstract form on a pair of sets -/

/-- Young's inequality: `0 ≤ x + (a + b)` if `x² ≤ 4ab`, `a, b ≥ 0`. -/
private theorem add_nonneg_of_sq_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ 4 * (a * b)) : 0 ≤ x + (a + b) := by
  linarith [(abs_le_of_sq_le_sq' (h.trans (by nlinarith [sq_nonneg (a - b)]) :
    x ^ 2 ≤ (a + b) ^ 2) (add_nonneg ha hb)).1]

/-- If `λ ∑ᵢ ξᵢ² ≤ ∑ᵢⱼ aᵢⱼ ξᵢ ξⱼ ≤ Λ ∑ᵢ ξᵢ²`, then `(∑ᵢⱼ aᵢⱼ pᵢ Dⱼ)² ≤ Λ² |p|² C₀²` for
`|D| ≤ C₀`. -/
private theorem sq_sum_bilin_le_of_elliptic {d : ℕ} {a : Fin d → Fin d → ℝ}
    (hsymm : ∀ i j, a i j = a j i) {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hlow : ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (hup : ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    (p D : Fin d → ℝ) (hD : ∑ i, D i ^ 2 ≤ C₀ ^ 2) :
    (∑ i, ∑ j, a i j * p i * D j) ^ 2 ≤ Lam ^ 2 * (∑ i, p i ^ 2) * C₀ ^ 2 := by
  have hpsd (ξ : Fin d → ℝ) : 0 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j :=
    (by positivity : 0 ≤ lam * ∑ i, ξ i ^ 2).trans (hlow ξ)
  calc _ ≤ (∑ i, ∑ j, a i j * p i * p j) * (∑ i, ∑ j, a i j * D i * D j) :=
        sq_sum_bilin_le hsymm hpsd p D
    _ ≤ (Lam * ∑ i, p i ^ 2) * (Lam * C₀ ^ 2) := mul_le_mul (hup p)
        ((hup D).trans (by gcongr)) (hpsd D) (by positivity)
    _ = _ := by ring

/-- `λ s² |p|² ≤ ∑ᵢⱼ aᵢⱼ pᵢ (s² pⱼ)` for an elliptic form. -/
private theorem mul_sq_mul_sum_sq_le {d : ℕ} {a : Fin d → Fin d → ℝ} {lam : ℝ}
    (hlow : ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (p : Fin d → ℝ) (s : ℝ) :
    lam * (s ^ 2 * ∑ i, p i ^ 2) ≤ ∑ i, ∑ j, a i j * p i * (s ^ 2 * p j) := by
  simpa only [Finset.mul_sum, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (hlow p) (sq_nonneg s)

/-- **Absorption.** Let `S ⊆ T`, `∫_T q = 0` and `κ P ≤ q + h` on `T`, where `P ≥ 0` and `κ ≥ 0`.
Then `κ ∫_S P ≤ ∫_T h`. -/
theorem mul_setIntegral_le_of_integral_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hT : MeasurableSet T) (hST : S ⊆ T) {P q h : α → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hP0 : ∀ x, 0 ≤ P x) (hP : IntegrableOn P T μ) (hq : IntegrableOn q T μ)
    (hh : IntegrableOn h T μ) (hq0 : ∫ x in T, q x ∂μ = 0)
    (hle : ∀ x ∈ T, κ * P x ≤ q x + h x) : κ * ∫ x in S, P x ∂μ ≤ ∫ x in T, h x ∂μ := calc
  _ ≤ κ * ∫ x in T, P x ∂μ := mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hP (ae_of_all _ hP0) (ae_of_all _ hST)) hκ
  _ = ∫ x in T, κ * P x ∂μ := (integral_const_mul _ _).symm
  _ ≤ ∫ x in T, (q x + h x) ∂μ := setIntegral_mono_on (hP.const_mul _) (hq.add hh) hT hle
  _ = _ := by rw [integral_add hq hh, hq0, zero_add]

/-- Young-type inequality for the cross term: from `c² ≤ Λ²C₀² s`,
`0 ≤ 2ηwc + (λ/4)η²s + (4Λ²C₀²/λ) w²`. -/
theorem young_cross_term {lam Lam C₀ η w c s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hc : c ^ 2 ≤ Lam ^ 2 * s * C₀ ^ 2) :
    0 ≤ 2 * η * w * c + (lam / 4 * (η ^ 2 * s) + 4 * Lam ^ 2 * C₀ ^ 2 / lam * w ^ 2) := by
  refine add_nonneg_of_sq_le (by positivity) (by positivity) ?_
  calc (2 * η * w * c) ^ 2 = 4 * (η * w) ^ 2 * c ^ 2 := by ring
    _ ≤ 4 * (η * w) ^ 2 * (Lam ^ 2 * s * C₀ ^ 2) := by gcongr
    _ = _ := by field_simp

/-- **Pointwise absorption** of the cross term, by Cauchy–Schwarz for the form `a` and Young's
inequality: `0 ≤ Σᵢⱼ aᵢⱼ pᵢ (2 s Dⱼ t) + (λ/2) s² |p|² + (2 Λ² C₀²/λ) t²` if `|D| ≤ C₀`. -/
private theorem cross_term_add_nonneg {d : ℕ} {a : Fin d → Fin d → ℝ} (hsymm : ∀ i j, a i j = a j i)
    {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlow : ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (hup : ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    (p D : Fin d → ℝ) (hD : ∑ i, D i ^ 2 ≤ C₀ ^ 2) (s t : ℝ) :
    0 ≤ (∑ i, ∑ j, a i j * p i * (2 * s * D j * t)) +
      (lam / 2 * (s ^ 2 * ∑ i, p i ^ 2) + 2 * Lam ^ 2 * C₀ ^ 2 / lam * t ^ 2) := by
  have h := young_cross_term (η := s) (w := t) (mul_pos two_pos hlam) (by positivity)
    (sq_sum_bilin_le_of_elliptic hsymm hlam hLam.le hlow hup p D hD)
  convert h using 2
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · field_simp
    ring

/-- **Caccioppoli inequality, abstract form.** On an arbitrary measure space, for measurable
`S ⊆ T`: if the coefficient field `a` is symmetric and uniformly elliptic on `T`, the cutoff `η`
satisfies `η ≡ 1` on `S` and `|Dη| ≤ C₀`, and the weak formulation tested against `η² v`
(product rule applied) holds,

  `∫_T Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη v + η² pⱼ) = 0`,

then `∫_S |p|² ≤ max 1 (4C₀²Λ²/λ²) ∫_T v²`. The quantitative chain (ellipticity, Cauchy–Schwarz
for the coefficient form, Young's inequality with parameter `ε = 1/2`, restriction to `S`) only
uses the measure structure, so it is stated for a general measure `μ`. -/
theorem setIntegral_sum_sq_le_of_tested_identity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hT : MeasurableSet T) (hS : MeasurableSet S) (hST : S ⊆ T) {d : ℕ}
    -- coefficients
    (a : α → Fin d → Fin d → ℝ)
    (hsymm : ∀ x ∈ T, ∀ i j, a x i j = a x j i)
    -- ellipticity
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : 0 < Lam)
    (hell_lower : ∀ x ∈ T, ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hell_upper : ∀ x ∈ T, ∀ ξ : Fin d → ℝ,
      ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    -- solution data
    (v : α → ℝ) (p : α → Fin d → ℝ)
    (hv2 : Integrable (fun x ↦ v x ^ 2) (μ.restrict T))
    -- cutoff
    (η : α → ℝ) (Dη : α → Fin d → ℝ) (C₀ : ℝ)
    (hη1 : ∀ x ∈ S, η x = 1)
    (hDη_bd : ∀ x, ∑ i, (Dη x i) ^ 2 ≤ C₀ ^ 2)
    -- integrability of the two pieces of the tested identity
    (hint_eta2_quad : Integrable
      (fun x ↦ ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) (μ.restrict T))
    (hint_eta_cross : Integrable
      (fun x ↦ ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) (μ.restrict T))
    -- integrability of `η² |p|²`
    (hint_eta2p2 : Integrable (fun x ↦ η x ^ 2 * ∑ i, (p x i) ^ 2) (μ.restrict T))
    -- the tested identity
    (htested : ∫ x in T,
      (∑ i, ∑ j, a x i j * p x i *
        (2 * η x * Dη x j * v x + η x ^ 2 * p x j)) ∂μ = 0) :
    ∫ x in S, (∑ i, (p x i) ^ 2) ∂μ ≤
      max 1 (4 * C₀ ^ 2 * Lam ^ 2 / lam ^ 2) *
        ∫ x in T, v x ^ 2 ∂μ := by
  have hq : IntegrableOn (fun x ↦ ∑ i, ∑ j, a x i j * p x i *
      (2 * η x * Dη x j * v x + η x ^ 2 * p x j)) T μ := by
    simp only [mul_add, Finset.sum_add_distrib]
    exact hint_eta_cross.add hint_eta2_quad
  have h := mul_setIntegral_le_of_integral_eq_zero hT hST (half_pos hlam).le
    (fun x ↦ by positivity) hint_eta2p2 hq (hv2.const_mul (2 * Lam ^ 2 * C₀ ^ 2 / lam)) htested
    fun x hx ↦ by
      have h1 := cross_term_add_nonneg (hsymm x hx) hlam hLam (hell_lower x hx) (hell_upper x hx)
        (p x) (Dη x) (hDη_bd x) (η x) (v x)
      have h2 := mul_sq_mul_sum_sq_le (hell_lower x hx) (p x) (η x)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith
  rw [integral_const_mul, setIntegral_congr_fun hS (g := fun x ↦ ∑ i, p x i ^ 2)
    fun x hx ↦ by simp [hη1 x hx]] at h
  have hv0 : 0 ≤ ∫ x in T, v x ^ 2 ∂μ := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hv0)
  calc _ = 2 / lam * (lam / 2 * ∫ x in S, ∑ i, p x i ^ 2 ∂μ) := by field_simp
    _ ≤ 2 / lam * (2 * Lam ^ 2 * C₀ ^ 2 / lam * ∫ x in T, v x ^ 2 ∂μ) := by gcongr
    _ = _ := by field_simp; ring

/-! ### The Caccioppoli inequality -/

variable {d : ℕ}

-- Abbreviation for the Euclidean space we work on.
local notation "E" => EuclideanSpace ℝ (Fin d)

-- The two concentric balls.
local notation "B₁" => Metric.ball (0 : E) 1
local notation "B½" => Metric.ball (0 : E) (1 / 2)

/-- **Caccioppoli inequality** (interior gradient estimate for divergence-form
elliptic equations). -/
theorem setIntegral_ball_half_sum_sq_le
    -- coefficients
    (a : E → Fin d → Fin d → ℝ)
    (hsymm : ∀ x i j, a x i j = a x j i)
    -- ellipticity
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : 0 < Lam)
    (hell_lower : ∀ x ∈ B₁, ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hell_upper : ∀ x ∈ B₁, ∀ ξ : Fin d → ℝ,
      ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    -- solution data
    (v : E → ℝ) (p : E → Fin d → ℝ)
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) B₁)
    -- cutoff
    (η : E → ℝ) (Dη : E → Fin d → ℝ) (C₀ : ℝ)
    (hη1 : ∀ x ∈ B½, η x = 1)
    (hDη_bd : ∀ x, ∑ i, (Dη x i) ^ 2 ≤ C₀ ^ 2)
    -- integrability of the two pieces of the tested identity
    (hint_eta2_quad : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) B₁)
    (hint_eta_cross : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) B₁)
    -- integrability of η² |p|² (derived from hp2 + bounded η in practice,
    -- hypothesized to keep the proof focused on the PDE argument)
    (hint_eta2p2 : IntegrableOn (fun x ↦ η x ^ 2 * ∑ i, (p x i) ^ 2) B₁)
    -- THE TESTED IDENTITY (tested weak formulation with product rule)
    (htested : ∫ x in B₁,
      (∑ i, ∑ j, a x i j * p x i *
        (2 * η x * Dη x j * v x + η x ^ 2 * p x j)) ∂volume = 0) :
    -- CONCLUSION
    ∫ x in B½, (∑ i, (p x i) ^ 2) ∂volume ≤
      max 1 (4 * C₀ ^ 2 * Lam ^ 2 / lam ^ 2) *
        ∫ x in B₁, v x ^ 2 ∂volume := by
  exact setIntegral_sum_sq_le_of_tested_identity Metric.isOpen_ball.measurableSet
    Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (by norm_num)) a
    (fun x _ i j ↦ hsymm x i j) lam Lam hlam hLam hell_lower hell_upper v p hv2 η Dη C₀ hη1
    hDη_bd hint_eta2_quad hint_eta_cross hint_eta2p2 htested

/-! ### The Caccioppoli inequality with a source term

For `−div(A Dw) = div G` (weakly), tested against `η² w` on `B(y, R)` with a cutoff `η ≡ 1` on
`B(y, r)`, one gets

  `∫_{B(y,r)} |Dw|² ≤ (2/λ) [ (4Λ²C₀²/λ + C₀) ∫_{B(y,R)} w² + (C₀ + 1/λ) ∫_{B(y,R)} |G|² ]`.

This is the estimate behind interior `H²` regularity: apply it to `w = ∂_k u` and
`G = (∂_k A) Du`. -/

/-- Young-type inequality for the source cross term: from `g² ≤ C₀² t` and `0 ≤ η ≤ 1`,
`0 ≤ 2ηwg + C₀ (w² + t)`. -/
theorem young_source_cross {C₀ η w g t : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hg : g ^ 2 ≤ C₀ ^ 2 * t) :
    0 ≤ 2 * η * w * g + C₀ * (w ^ 2 + t) := by
  rw [mul_add]
  refine add_nonneg_of_sq_le (by positivity) (by positivity) ?_
  calc (2 * η * w * g) ^ 2 = 4 * η ^ 2 * w ^ 2 * g ^ 2 := by ring
    _ ≤ 4 * 1 * w ^ 2 * (C₀ ^ 2 * t) := by gcongr; exact pow_le_one₀ hη0 hη1
    _ = _ := by ring

/-- Young-type inequality for the source quadratic term: from `h² ≤ s t` and `0 ≤ η ≤ 1`,
`0 ≤ η²h + (λ/4)η²s + (1/λ) t`. -/
theorem young_source_quad {lam η h s t : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hh : h ^ 2 ≤ s * t) :
    0 ≤ η ^ 2 * h + (lam / 4 * (η ^ 2 * s) + 1 / lam * t) := by
  refine add_nonneg_of_sq_le (by positivity) (by positivity) ?_
  calc (η ^ 2 * h) ^ 2 = η ^ 2 * η ^ 2 * h ^ 2 := by ring
    _ ≤ η ^ 2 * 1 * (s * t) := by gcongr; exact pow_le_one₀ hη0 hη1
    _ = _ := by field_simp

/-- **Pointwise inequality behind the Caccioppoli inequality with source**: at a point where the
coefficient form is symmetric with ellipticity bounds `λ, Λ`, `|Dη|² ≤ C₀²`, `0 ≤ η ≤ 1`,

`0 ≤ Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη w) + Σⱼ Gⱼ (2η ∂ⱼη w) + Σⱼ Gⱼ (η² pⱼ)
      + (λ/2) η² |p|² + (4Λ²C₀²/λ + C₀) w² + (C₀ + 1/λ) |G|²`. -/
theorem tested_source_integrand_nonneg {d : ℕ} {a : Fin d → Fin d → ℝ}
    (hsymm : ∀ i j, a i j = a j i) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hell_lower : ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (hell_upper : ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    {p G Dη : Fin d → ℝ} {η w C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hDη : ∑ i, Dη i ^ 2 ≤ C₀ ^ 2) :
    0 ≤ (∑ i, ∑ j, a i j * p i * (2 * η * Dη j * w)) + (∑ j, G j * (2 * η * Dη j * w)) +
        (∑ j, G j * (η ^ 2 * p j)) +
        (lam / 2 * (η ^ 2 * ∑ i, p i ^ 2) + (4 * Lam ^ 2 * C₀ ^ 2 / lam + C₀) * w ^ 2 +
          (C₀ + 1 / lam) * ∑ j, G j ^ 2) := by
  have e1 := young_cross_term (η := η) (w := w) hlam (by positivity)
    (sq_sum_bilin_le_of_elliptic hsymm hlam hLam hell_lower hell_upper p Dη hDη)
  have e2 := young_source_cross (w := w) (g := ∑ j, G j * Dη j) (t := ∑ j, G j ^ 2) hC₀
    (by positivity) hη.1 hη.2 ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (by rw [mul_comm (C₀ ^ 2)]; gcongr))
  have e3 := young_source_quad (h := ∑ j, G j * p j) (s := ∑ j, p j ^ 2) (t := ∑ j, G j ^ 2) hlam
    (by positivity) (by positivity) hη.1 hη.2
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (mul_comm _ _))
  have hc : ∑ i, ∑ j, a i j * p i * (2 * η * Dη j * w) =
      2 * η * w * ∑ i, ∑ j, a i j * p i * Dη j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hg : ∑ j, G j * (2 * η * Dη j * w) = 2 * η * w * ∑ j, G j * Dη j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hh : ∑ j, G j * (η ^ 2 * p j) = η ^ 2 * ∑ j, G j * p j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hc, hg, hh]
  linarith

/-- **Caccioppoli inequality with a source term.**  If `w` (with weak gradient `p`) satisfies
`−div(A Dw) = div G` weakly on `B(y, R)`, tested against `η² w` for a cutoff `η` with
`η ≡ 1` on `B(y, r)`, `0 ≤ η ≤ 1`, `|Dη| ≤ C₀`, then

`∫_{B(y,r)} |p|² ≤ (2/λ) [ (4Λ²C₀²/λ + C₀) ∫_{B(y,R)} w² + (C₀ + 1/λ) ∫_{B(y,R)} |G|² ]`. -/
theorem setIntegral_ball_sum_sq_le_of_tested_source (y : E) {r R : ℝ} (hrR : r ≤ R)
    (a : E → Fin d → Fin d → ℝ) (hsymm : ∀ x ∈ Metric.ball y R, ∀ i j, a x i j = a x j i)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hell_lower : ∀ x ∈ Metric.ball y R, ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hell_upper : ∀ x ∈ Metric.ball y R, ∀ ξ : Fin d → ℝ,
      ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    (w : E → ℝ) (p : E → Fin d → ℝ) (G : E → Fin d → ℝ)
    (hw2 : IntegrableOn (fun x ↦ w x ^ 2) (Metric.ball y R))
    (hG2 : IntegrableOn (fun x ↦ ∑ j, G x j ^ 2) (Metric.ball y R))
    (η : E → ℝ) (Dη : E → Fin d → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hη01 : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hη1 : ∀ x ∈ Metric.ball y r, η x = 1)
    (hDη_bd : ∀ x, ∑ i, Dη x i ^ 2 ≤ C₀ ^ 2)
    (hint_quad : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) (Metric.ball y R))
    (hint_cross : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) (Metric.ball y R))
    (hint_Gcross : IntegrableOn
      (fun x ↦ ∑ j, G x j * (2 * η x * Dη x j * w x)) (Metric.ball y R))
    (hint_Gquad : IntegrableOn (fun x ↦ ∑ j, G x j * (η x ^ 2 * p x j)) (Metric.ball y R))
    (hint_eta2p2 : IntegrableOn (fun x ↦ η x ^ 2 * ∑ i, p x i ^ 2) (Metric.ball y R))
    (htested : ∫ x in Metric.ball y R,
      ∑ j, (2 * η x * Dη x j * w x + η x ^ 2 * p x j) * (∑ i, a x i j * p x i + G x j) = 0) :
    ∫ x in Metric.ball y r, ∑ i, p x i ^ 2 ≤
      2 / lam * ((4 * Lam ^ 2 * C₀ ^ 2 / lam + C₀) * (∫ x in Metric.ball y R, w x ^ 2) +
        (C₀ + 1 / lam) * (∫ x in Metric.ball y R, ∑ j, G x j ^ 2)) := by
  have hexp (x) : ∑ j, (2 * η x * Dη x j * w x + η x ^ 2 * p x j) * (∑ i, a x i j * p x i + G x j) =
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) +
      (∑ j, G x j * (2 * η x * Dη x j * w x)) + (∑ j, G x j * (η x ^ 2 * p x j)) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ a x i j * p x i * (η x ^ 2 * p x j)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Finset.sum_mul]
    ring
  have hmeas : MeasurableSet (Metric.ball y R) := Metric.isOpen_ball.measurableSet
  simp only [hexp] at htested
  have h := mul_setIntegral_le_of_integral_eq_zero hmeas (Metric.ball_subset_ball hrR)
    (half_pos hlam).le (fun x ↦ by positivity) hint_eta2p2
    (((hint_cross.add hint_quad).add hint_Gcross).add hint_Gquad)
    ((hw2.const_mul (4 * Lam ^ 2 * C₀ ^ 2 / lam + C₀)).add (hG2.const_mul (C₀ + 1 / lam))) htested
    fun x hx ↦ by
      have h1 := tested_source_integrand_nonneg (hsymm x hx) hlam hLam (hell_lower x hx)
        (hell_upper x hx) (G := G x) (w := w x) (p := p x) hC₀ (hη01 x) (hDη_bd x)
      have h2 := mul_sq_mul_sum_sq_le (hell_lower x hx) (p x) (η x)
      simp only [Pi.add_apply]
      linarith
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (g := fun x ↦ ∑ i, p x i ^ 2)
    fun x hx ↦ by simp [hη1 x hx]] at h
  simp only [Pi.add_apply] at h
  rw [integral_add (hw2.const_mul _) (hG2.const_mul _), integral_const_mul, integral_const_mul] at h
  calc _ = 2 / lam * (lam / 2 * ∫ x in Metric.ball y r, ∑ i, p x i ^ 2) := by field_simp
    _ ≤ _ := by gcongr

end Elliptic
