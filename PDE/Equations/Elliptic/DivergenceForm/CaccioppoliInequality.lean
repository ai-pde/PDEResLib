import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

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
  -- Abbreviations for the three bilinear form values
  set Bξξ := ∑ i, ∑ j, a i j * ξ i * ξ j
  set Bξζ := ∑ i, ∑ j, a i j * ξ i * ζ j
  set Bζζ := ∑ i, ∑ j, a i j * ζ i * ζ j
  -- Symmetry of the cross term: B(ζ,ξ) = B(ξ,ζ)
  have hcross : ∑ i, ∑ j, a i j * ζ i * ξ j = Bξζ := by
    trans ∑ j, ∑ i, a i j * ζ i * ξ j
    · exact Finset.sum_comm
    · congr 1; ext j; congr 1; ext i; rw [hsymm i j]; ring
  -- Nonneg quadratic: for all t, B(ξ + tζ, ξ + tζ) = Bξξ + 2t Bξζ + t^2 Bζζ ≥ 0
  have hquad : ∀ t : ℝ, 0 ≤ Bξξ + 2 * t * Bξζ + t ^ 2 * Bζζ := by
    intro t
    have pw : ∀ (i j : Fin d), a i j * (ξ i + t * ζ i) * (ξ j + t * ζ j) =
      a i j * ξ i * ξ j + t * (a i j * ξ i * ζ j) +
      t * (a i j * ζ i * ξ j) + t ^ 2 * (a i j * ζ i * ζ j) :=
      fun i j ↦ by ring
    have hexp : ∑ i, ∑ j, a i j * (ξ i + t * ζ i) * (ξ j + t * ζ j) =
        Bξξ + 2 * t * Bξζ + t ^ 2 * Bζζ := by
      simp_rw [pw]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
      ring
    rw [← hexp]; exact hpsd _
  -- Discriminant argument
  have hBζζ_nn : 0 ≤ Bζζ := hpsd ζ
  by_cases hBζζ : Bζζ = 0
  · -- Case Bζζ = 0: then Bξζ must be 0
    have hBξζ_eq : Bξζ = 0 := by
      by_contra hne
      have h1 := hquad (-(Bξξ + 1) / (2 * Bξζ))
      simp only [hBζζ, mul_zero, add_zero] at h1
      have h3 : 2 * (-(Bξξ + 1) / (2 * Bξζ)) * Bξζ = -(Bξξ + 1) := by
        field_simp
      linarith
    simp [hBξζ_eq, hBζζ]
  · -- Case Bζζ > 0: substitute t = -Bξζ/Bζζ
    have hBζζ_pos : 0 < Bζζ := lt_of_le_of_ne hBζζ_nn (Ne.symm hBζζ)
    have h1 := hquad (-Bξζ / Bζζ)
    rw [← sub_nonneg]
    have key : 0 ≤ (Bξξ + 2 * (-Bξζ / Bζζ) * Bξζ + (-Bξζ / Bζζ) ^ 2 * Bζζ) * Bζζ :=
      mul_nonneg h1 hBζζ_pos.le
    have halg : (Bξξ + 2 * (-Bξζ / Bζζ) * Bξζ + (-Bξζ / Bζζ) ^ 2 * Bζζ) * Bζζ =
        Bξξ * Bζζ - Bξζ ^ 2 := by
      have := hBζζ_pos.ne'
      field_simp
      ring
    linarith

/-! ### The Caccioppoli inequality: abstract form on a pair of sets -/

/-- **Caccioppoli inequality, abstract form.** On an arbitrary measure space, for measurable
`S ⊆ T`: if the coefficient field `a` is symmetric and uniformly elliptic on `T`, the cutoff `η`
satisfies `η ≡ 1` on `S` and `|Dη| ≤ C₀`, and the weak formulation tested against `η² v`
(product rule applied) holds,

  `∫_T Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη v + η² pⱼ) = 0`,

then `∫_S |p|² ≤ max 1 (4C₀²Λ²/λ²) ∫_T v²`. The quantitative chain (ellipticity, Cauchy–Schwarz
for the coefficient form, Young's inequality with parameter `ε = 1/2`, restriction to `S`) only
uses the measure structure, so it is stated for a general measure `μ`. -/
theorem caccioppoli_of_tested_identity {α : Type*} [MeasurableSpace α] {μ : Measure α}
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
  /-  Abbreviations  -/
  set Ip := ∫ x in T, (η x ^ 2 * ∑ i, (p x i) ^ 2) ∂μ with hIp_def
  set Iv := ∫ x in T, v x ^ 2 ∂μ with hIv_def
  /-  (1) Split the tested identity:
      ∫ η²(aᵢⱼ pᵢ pⱼ) = −∫ 2ηv(aᵢⱼ pᵢ Dηⱼ)  -/
  have hsplit : ∫ x in T,
      (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) ∂μ =
    -(∫ x in T,
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) ∂μ) := by
    have heq : ∫ x in T,
        (∑ i, ∑ j, a x i j * p x i *
          (2 * η x * Dη x j * v x + η x ^ 2 * p x j)) ∂μ =
      ∫ x in T,
        (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) ∂μ +
      ∫ x in T,
        (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) ∂μ := by
      rw [← integral_add hint_eta_cross hint_eta2_quad]
      congr 1; ext x
      simp only [← Finset.sum_add_distrib, ← mul_add]
    linarith [htested]
  /-  (2) Lower bound: λ · Ip ≤ ∫ η²(aᵢⱼ pᵢ pⱼ)  -/
  have hlower_int : lam * Ip ≤ ∫ x in T,
      (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) ∂μ := by
    -- First express lam * Ip as an integral
    have hlam_Ip : lam * Ip = ∫ x in T, lam * (η x ^ 2 * ∑ i, (p x i) ^ 2) ∂μ := by
      rw [hIp_def, integral_const_mul]
    rw [hlam_Ip]
    apply setIntegral_mono_on (hint_eta2p2.const_mul _) hint_eta2_quad
      (hT)
    intro x hx
    have hfact : ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j) =
        η x ^ 2 * ∑ i, ∑ j, a x i j * p x i * p x j := by
      trans ∑ i, ∑ j, (η x ^ 2 * (a x i j * p x i * p x j))
      · congr 1; ext i; congr 1; ext j; ring
      · simp only [← Finset.mul_sum]
    rw [hfact]
    calc lam * (η x ^ 2 * ∑ i, (p x i) ^ 2)
        = η x ^ 2 * (lam * ∑ i, (p x i) ^ 2) := by ring
      _ ≤ η x ^ 2 * ∑ i, ∑ j, a x i j * p x i * p x j :=
          mul_le_mul_of_nonneg_left (hell_lower x hx (p x)) (sq_nonneg _)
  /-  (3) Young / Cauchy–Schwarz upper bound on the RHS:
      −∫ 2ηv(aᵢⱼ pᵢ Dηⱼ) ≤ (λ/2) Ip + (2Λ²C₀²/λ) Iv  -/
  have hRHS_bd : -(∫ x in T,
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) ∂μ) ≤
    lam / 2 * Ip + 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv := by
    -- Rewrite as: integral of (cross + lam/2 η²|p|² + 2Λ²C₀²/λ v²) ≥ 0
    rw [show -(∫ x in T,
        (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) ∂μ) ≤
      lam / 2 * Ip + 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv ↔
      0 ≤ (∫ x in T,
        (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) ∂μ) +
      (lam / 2 * Ip + 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv)
      from by constructor <;> intro h <;> linarith]
    -- Pointwise nonnegativity via AM-GM
    have hpw_nn : ∀ x ∈ T,
        0 ≤ (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) +
          (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) +
           2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2)) := by
      intro x hx
      -- PSD from ellipticity lower bound
      have hpsd : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j := by
        intro ξ
        have h1 := hell_lower x hx ξ
        have h2 : 0 ≤ ∑ i : Fin d, ξ i ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have h3 : 0 ≤ lam * ∑ i : Fin d, ξ i ^ 2 := mul_nonneg hlam.le h2
        linarith
      -- CS: c² ≤ (Σaᵢⱼpᵢpⱼ)(Σaᵢⱼ(Dη)ᵢ(Dη)ⱼ) ≤ Λ²|p|²|Dη|² ≤ Λ²|p|²C₀²
      set sp2 := ∑ i, (p x i) ^ 2
      have hsp2_nn : 0 ≤ sp2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hcross_sq : (∑ i, ∑ j, a x i j * p x i * Dη x j) ^ 2 ≤
          Lam ^ 2 * sp2 * C₀ ^ 2 := by
        calc (∑ i, ∑ j, a x i j * p x i * Dη x j) ^ 2
            ≤ (∑ i, ∑ j, a x i j * p x i * p x j) *
              (∑ i, ∑ j, a x i j * Dη x i * Dη x j) :=
              sq_sum_bilin_le (hsymm x hx) hpsd (p x) (Dη x)
          _ ≤ (Lam * sp2) * (Lam * ∑ i, (Dη x i) ^ 2) :=
              mul_le_mul (hell_upper x hx _) (hell_upper x hx _) (hpsd _) (by positivity)
          _ ≤ (Lam * sp2) * (Lam * C₀ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hDη_bd x) hLam.le) (by positivity)
          _ = Lam ^ 2 * sp2 * C₀ ^ 2 := by ring
      -- Factor out the cross term: Σᵢⱼ aᵢⱼ pᵢ(2η(Dη)ⱼv) = 2ηv · c
      have hcross_rw : ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x) =
          2 * η x * v x * ∑ i, ∑ j, a x i j * p x i * Dη x j := by
        trans ∑ i, ∑ j, (2 * η x * v x * (a x i j * p x i * Dη x j))
        · congr 1; ext i; congr 1; ext j; ring
        · simp only [← Finset.mul_sum]
      rw [hcross_rw]
      set c := ∑ i, ∑ j, a x i j * p x i * Dη x j
      -- Now reduce to a pure algebra fact
      -- Multiply through by 2λsp2 (if sp2 = 0, cross = 0 and result is clear)
      rcases eq_or_lt_of_le hsp2_nn with hsp2_zero | hsp2_pos
      · -- sp2 = 0 => c = 0
        have hc0 : c = 0 := by
          have hle : c ^ 2 ≤ Lam ^ 2 * 0 * C₀ ^ 2 := hsp2_zero ▸ hcross_sq
          have : Lam ^ 2 * 0 * C₀ ^ 2 = 0 := by ring
          rw [this] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg c))
        rw [hc0, hsp2_zero.symm]; simp; positivity
      · -- sp2 > 0: discriminant argument
        suffices h : 0 ≤ (2 * η x * v x * c +
            (lam / 2 * (η x ^ 2 * sp2) + 2 * Lam ^ 2 * C₀ ^ 2 / lam * v x ^ 2)) *
            (2 * lam * sp2) from
          nonneg_of_mul_nonneg_left h (by positivity)
        have halg : (2 * η x * v x * c +
            (lam / 2 * (η x ^ 2 * sp2) + 2 * Lam ^ 2 * C₀ ^ 2 / lam * v x ^ 2)) *
            (2 * lam * sp2) =
          (lam * η x * sp2 + 2 * v x * c) ^ 2 +
          4 * v x ^ 2 * (Lam ^ 2 * C₀ ^ 2 * sp2 - c ^ 2) := by
          field_simp; ring
        rw [halg]
        have h1 := sq_nonneg (lam * η x * sp2 + 2 * v x * c)
        have h2 : 0 ≤ 4 * v x ^ 2 * (Lam ^ 2 * C₀ ^ 2 * sp2 - c ^ 2) :=
          mul_nonneg (by positivity) (by nlinarith)
        linarith
    -- Integrate: combine cross + Young terms into single nonneg integral
    have hint_combo : IntegrableOn
        (fun x ↦ (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) +
          (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) +
           2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2))) T μ :=
      hint_eta_cross.add ((hint_eta2p2.const_mul _).add (hv2.const_mul _))
    have hnn : (0 : ℝ) ≤ ∫ x in T,
        ((∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) +
         (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) +
          2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2))) ∂μ :=
      setIntegral_nonneg (hT) hpw_nn
    -- Split the combined integral back
    -- ∫ (f + (c₁g + c₂h)) = ∫ f + c₁ ∫ g + c₂ ∫ h
    have hint_c1 : IntegrableOn (fun x ↦ lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2)) T μ :=
      hint_eta2p2.const_mul _
    have hint_c2 : IntegrableOn (fun x ↦ 2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2)) T μ :=
      hv2.const_mul _
    have hint_c12 : IntegrableOn (fun x ↦ lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) +
        2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2)) T μ := hint_c1.add hint_c2
    have h_split1 : ∫ x in T, ((∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) +
          (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) + 2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2))) ∂μ =
        (∫ x in T, (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) ∂μ) +
          ∫ x in T, (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) + 2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2)) ∂μ :=
      integral_add hint_eta_cross hint_c12
    have h_split2 : ∫ x in T, (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) + 2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2)) ∂μ =
        (∫ x in T, lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) ∂μ) + ∫ x in T, 2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2) ∂μ :=
      integral_add hint_c1 hint_c2
    have h_const1 : ∫ x in T, lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) ∂μ =
        lam / 2 * Ip := integral_const_mul _ _
    have h_const2 : ∫ x in T, 2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2) ∂μ =
        2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv := integral_const_mul _ _
    -- Chain: 0 ≤ ∫(f+g) = ∫f + ∫g = ∫f + (c₁Ip + c₂Iv)
    calc 0 ≤ ∫ x in T,
          ((∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * v x)) +
           (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) +
            2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2))) ∂μ := hnn
      _ = (∫ x in T, (∑ i, ∑ j, a x i j * p x i *
            (2 * η x * Dη x j * v x)) ∂μ) +
          ∫ x in T, (lam / 2 * (η x ^ 2 * ∑ i, (p x i) ^ 2) +
            2 * Lam ^ 2 * C₀ ^ 2 / lam * (v x ^ 2)) ∂μ := h_split1
      _ = (∫ x in T, (∑ i, ∑ j, a x i j * p x i *
            (2 * η x * Dη x j * v x)) ∂μ) +
          (lam / 2 * Ip + 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv) := by
          rw [h_split2, h_const1, h_const2]
  /-  (4) Absorb: λIp ≤ (λ/2)Ip + (2Λ²C₀²/λ)Iv  ⟹  Ip ≤ (4Λ²C₀²/λ²)Iv  -/
  have hIv_nn : 0 ≤ Iv :=
    setIntegral_nonneg (hT) (fun x _ ↦ sq_nonneg _)
  have hIp_bd : Ip ≤ 4 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * Iv := by
    have hcombine : lam * Ip ≤ lam / 2 * Ip + 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv :=
      hlower_int.trans (hsplit ▸ hRHS_bd)
    have habsorb : lam / 2 * Ip ≤ 2 * Lam ^ 2 * C₀ ^ 2 / lam * Iv := by linarith
    have h2lam : 0 < lam / 2 := by linarith
    have hIp_le : Ip ≤ 2 * Lam ^ 2 * C₀ ^ 2 / lam / (lam / 2) * Iv := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2lam]
      linarith
    calc Ip ≤ 2 * Lam ^ 2 * C₀ ^ 2 / lam / (lam / 2) * Iv := hIp_le
      _ = 4 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * Iv := by field_simp; ring
  /-  (5) Restrict: ∫_{S} |p|² ≤ Ip ≤ (4Λ²C₀²/λ²) Iv  -/
  have hrestrict : ∫ x in S, (∑ i, (p x i) ^ 2) ∂μ ≤ Ip := by
    rw [show Ip = ∫ x in T, (η x ^ 2 * ∑ i, (p x i) ^ 2) ∂μ from rfl]
    have heq : ∀ x ∈ S, (∑ i, (p x i) ^ 2) = η x ^ 2 * ∑ i, (p x i) ^ 2 := by
      intro x hx; rw [hη1 x hx]; ring
    rw [setIntegral_congr_fun hS heq]
    exact setIntegral_mono_set hint_eta2p2
      (ae_of_all _ fun x ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall hST)
  /-  (6) Package: ≤ max 1 (4C₀²Λ²/λ²) · Iv  -/
  calc ∫ x in S, (∑ i, (p x i) ^ 2) ∂μ
      ≤ Ip := hrestrict
    _ ≤ 4 * Lam ^ 2 * C₀ ^ 2 / lam ^ 2 * Iv := hIp_bd
    _ = 4 * C₀ ^ 2 * Lam ^ 2 / lam ^ 2 * Iv := by ring
    _ ≤ max 1 (4 * C₀ ^ 2 * Lam ^ 2 / lam ^ 2) * Iv :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hIv_nn

/-! ### The Caccioppoli inequality -/

variable {d : ℕ}

-- Abbreviation for the Euclidean space we work on.
local notation "E" => EuclideanSpace ℝ (Fin d)

-- The two concentric balls.
local notation "B₁" => Metric.ball (0 : E) 1
local notation "B½" => Metric.ball (0 : E) (1 / 2)

/-- **Caccioppoli inequality** (interior gradient estimate for divergence-form
elliptic equations). -/
theorem caccioppoli
    -- coefficients
    (a : E → Fin d → Fin d → ℝ)
    (hmeas : ∀ i j, Measurable (fun x ↦ a x i j))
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
    (hp2 : IntegrableOn (fun x ↦ ∑ i, (p x i) ^ 2) B₁)
    -- cutoff
    (η : E → ℝ) (Dη : E → Fin d → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hη01 : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hη1 : ∀ x ∈ B½, η x = 1)
    (hη_supp : ∀ x, x ∉ B₁ → η x = 0)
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
  exact caccioppoli_of_tested_identity Metric.isOpen_ball.measurableSet
    Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (by norm_num)) a
    (fun x _ i j ↦ hsymm x i j) lam Lam hlam hLam hell_lower hell_upper v p hv2 η Dη C₀ hη1
    hDη_bd hint_eta2_quad hint_eta_cross hint_eta2p2 htested

/-! ### The Caccioppoli inequality with a source term

For `−div(A Dw) = div G` (weakly), tested against `η² w` on `B(y, R)` with a cutoff `η ≡ 1` on
`B(y, r)`, one gets

  `∫_{B(y,r)} |Dw|² ≤ (2/λ) [ (4Λ²C₀²/λ + C₀) ∫_{B(y,R)} w² + (C₀ + 1/λ) ∫_{B(y,R)} |G|² ]`.

This is the estimate behind interior `H²` regularity: apply it to `w = ∂_k u` and
`G = (∂_k A) Du`. -/

/-- Young-type inequality for the cross term: from `c² ≤ Λ²C₀² s`,
`0 ≤ 2ηwc + (λ/4)η²s + (4Λ²C₀²/λ) w²`. -/
theorem young_cross_term {lam Lam C₀ η w c s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hc : c ^ 2 ≤ Lam ^ 2 * s * C₀ ^ 2) :
    0 ≤ 2 * η * w * c + (lam / 4 * (η ^ 2 * s) + 4 * Lam ^ 2 * C₀ ^ 2 / lam * w ^ 2) := by
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · have hc0 : c = 0 := by
      have : c ^ 2 ≤ 0 := by rw [← hs0] at hc; linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg c))
    rw [hc0, ← hs0]; simp; positivity
  · suffices h : 0 ≤ (2 * η * w * c + (lam / 4 * (η ^ 2 * s) + 4 * Lam ^ 2 * C₀ ^ 2 / lam * w ^ 2))
        * (lam * s) from nonneg_of_mul_nonneg_left h (by positivity)
    have halg : (2 * η * w * c + (lam / 4 * (η ^ 2 * s) + 4 * Lam ^ 2 * C₀ ^ 2 / lam * w ^ 2))
        * (lam * s) = (lam / 2 * η * s + 2 * w * c) ^ 2 + 4 * w ^ 2 * (Lam ^ 2 * C₀ ^ 2 * s - c ^ 2) := by
      field_simp
      ring
    rw [halg]
    have h2 : 0 ≤ 4 * w ^ 2 * (Lam ^ 2 * C₀ ^ 2 * s - c ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    nlinarith [sq_nonneg (lam / 2 * η * s + 2 * w * c)]

/-- Young-type inequality for the source cross term: from `g² ≤ C₀² t` and `0 ≤ η ≤ 1`,
`0 ≤ 2ηwg + C₀ (w² + t)`. -/
theorem young_source_cross {C₀ η w g t : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hg : g ^ 2 ≤ C₀ ^ 2 * t) :
    0 ≤ 2 * η * w * g + C₀ * (w ^ 2 + t) := by
  have hbound : |2 * w * g| ≤ C₀ * (w ^ 2 + t) := by
    have hsq : (2 * w * g) ^ 2 ≤ (C₀ * (w ^ 2 + t)) ^ 2 := by
      have : (2 * w * g) ^ 2 ≤ 4 * w ^ 2 * (C₀ ^ 2 * t) := by nlinarith [sq_nonneg w]
      nlinarith [sq_nonneg (C₀ * (w ^ 2 - t))]
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2 |> fun h ↦
      abs_le.mpr ⟨(abs_le_of_sq_le_sq' hsq (by positivity)).1, h⟩
  have h1 : -(C₀ * (w ^ 2 + t)) ≤ 2 * w * g := (abs_le.mp hbound).1
  have h2 : 2 * w * g ≤ C₀ * (w ^ 2 + t) := (abs_le.mp hbound).2
  have hηwg : 2 * η * w * g = η * (2 * w * g) := by ring
  rw [hηwg]
  nlinarith [mul_le_mul_of_nonneg_left h1 hη0, mul_le_mul_of_nonneg_left h2 hη0]

/-- Young-type inequality for the source quadratic term: from `h² ≤ s t` and `0 ≤ η ≤ 1`,
`0 ≤ η²h + (λ/4)η²s + (1/λ) t`. -/
theorem young_source_quad {lam η h s t : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hh : h ^ 2 ≤ s * t) :
    0 ≤ η ^ 2 * h + (lam / 4 * (η ^ 2 * s) + 1 / lam * t) := by
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hkey : |h| ≤ lam / 4 * s + 1 / lam * t := by
    have hsq : h ^ 2 ≤ (lam / 4 * s + 1 / lam * t) ^ 2 := by
      have : (lam / 4 * s + 1 / lam * t) ^ 2 = (lam / 4 * s - 1 / lam * t) ^ 2 + s * t := by
        field_simp; ring
      nlinarith [sq_nonneg (lam / 4 * s - 1 / lam * t)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  have h1 : -(lam / 4 * s + 1 / lam * t) ≤ h := (abs_le.mp hkey).1
  have h3 : η ^ 2 * (1 / lam * t) ≤ 1 / lam * t :=
    mul_le_of_le_one_left (by positivity) hη2
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg η)]

/-- **Pointwise inequality behind the Caccioppoli inequality with source**: at a point where the
coefficient form is symmetric with ellipticity bounds `λ, Λ`, `|Dη|² ≤ C₀²`, `0 ≤ η ≤ 1`,

`0 ≤ Σᵢⱼ aᵢⱼ pᵢ (2η ∂ⱼη w) + Σⱼ Gⱼ (2η ∂ⱼη w) + Σⱼ Gⱼ (η² pⱼ)
      + (λ/2) η² |p|² + (4Λ²C₀²/λ + C₀) w² + (C₀ + 1/λ) |G|²`. -/
theorem caccioppoli_source_pointwise {d : ℕ} {a : Fin d → Fin d → ℝ}
    (hsymm : ∀ i j, a i j = a j i) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hell_lower : ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (hell_upper : ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2)
    {p G Dη : Fin d → ℝ} {η w C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hDη : ∑ i, Dη i ^ 2 ≤ C₀ ^ 2) :
    0 ≤ (∑ i, ∑ j, a i j * p i * (2 * η * Dη j * w)) + (∑ j, G j * (2 * η * Dη j * w)) +
        (∑ j, G j * (η ^ 2 * p j)) +
        (lam / 2 * (η ^ 2 * ∑ i, p i ^ 2) + (4 * Lam ^ 2 * C₀ ^ 2 / lam + C₀) * w ^ 2 +
          (C₀ + 1 / lam) * ∑ j, G j ^ 2) := by
  have hpsd : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j := fun ξ ↦ by
    have h1 := hell_lower ξ
    have h2 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [mul_nonneg hlam.le h2]
  set s := ∑ i, p i ^ 2 with hs_def
  set t := ∑ j, G j ^ 2 with ht_def
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- the three scalar quantities
  set c := ∑ i, ∑ j, a i j * p i * Dη j with hc_def
  set g := ∑ j, G j * Dη j with hg_def
  set h := ∑ j, G j * p j with hh_def
  have hcross : ∑ i, ∑ j, a i j * p i * (2 * η * Dη j * w) = 2 * η * w * c := by
    rw [hc_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hGcross : ∑ j, G j * (2 * η * Dη j * w) = 2 * η * w * g := by
    rw [hg_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hGquad : ∑ j, G j * (η ^ 2 * p j) = η ^ 2 * h := by
    rw [hh_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- the three Cauchy–Schwarz bounds
  have hc2 : c ^ 2 ≤ Lam ^ 2 * s * C₀ ^ 2 := by
    calc c ^ 2 ≤ (∑ i, ∑ j, a i j * p i * p j) * (∑ i, ∑ j, a i j * Dη i * Dη j) :=
          sq_sum_bilin_le hsymm hpsd p Dη
      _ ≤ (Lam * s) * (Lam * ∑ i, Dη i ^ 2) :=
          mul_le_mul (hell_upper _) (hell_upper _) (hpsd _) (by positivity)
      _ ≤ (Lam * s) * (Lam * C₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDη hLam.le) (by positivity)
      _ = Lam ^ 2 * s * C₀ ^ 2 := by ring
  have hg2 : g ^ 2 ≤ C₀ ^ 2 * t := by
    calc g ^ 2 ≤ (∑ j, G j ^ 2) * (∑ j, Dη j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ t * C₀ ^ 2 := mul_le_mul_of_nonneg_left hDη ht
      _ = C₀ ^ 2 * t := by ring
  have hh2 : h ^ 2 ≤ s * t := by
    calc h ^ 2 ≤ (∑ j, G j ^ 2) * (∑ j, p j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = s * t := by ring
  rw [hcross, hGcross, hGquad]
  have e1 := young_cross_term (η := η) (w := w) hlam hs hc2
  have e2 := young_source_cross (w := w) hC₀ ht hη.1 hη.2 hg2
  have e3 := young_source_quad hlam hs ht hη.1 hη.2 hh2
  nlinarith [e1, e2, e3]

/-- **Caccioppoli inequality with a source term.**  If `w` (with weak gradient `p`) satisfies
`−div(A Dw) = div G` weakly on `B(y, R)`, tested against `η² w` for a cutoff `η` with
`η ≡ 1` on `B(y, r)`, `0 ≤ η ≤ 1`, `|Dη| ≤ C₀`, then

`∫_{B(y,r)} |p|² ≤ (2/λ) [ (4Λ²C₀²/λ + C₀) ∫_{B(y,R)} w² + (C₀ + 1/λ) ∫_{B(y,R)} |G|² ]`. -/
theorem caccioppoli_source (y : E) {r R : ℝ} (hrR : r ≤ R)
    (a : E → Fin d → Fin d → ℝ) (hsymm : ∀ x ∈ Metric.ball y R, ∀ i j, a x i j = a x j i)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : 0 < Lam)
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
  set BR := Metric.ball y R with hBR
  have hmeas : MeasurableSet BR := Metric.isOpen_ball.measurableSet
  set Ip := ∫ x in BR, η x ^ 2 * ∑ i, p x i ^ 2 with hIp_def
  set Iw := ∫ x in BR, w x ^ 2 with hIw_def
  set IG := ∫ x in BR, ∑ j, G x j ^ 2 with hIG_def
  set A := 4 * Lam ^ 2 * C₀ ^ 2 / lam + C₀ with hA_def
  set B := C₀ + 1 / lam with hB_def
  /- (1) expand the tested identity into its four pieces -/
  have hexpand : ∀ x, ∑ j, (2 * η x * Dη x j * w x + η x ^ 2 * p x j) *
      (∑ i, a x i j * p x i + G x j) =
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) +
      (∑ j, G x j * (2 * η x * Dη x j * w x)) + (∑ j, G x j * (η x ^ 2 * p x j)) := by
    intro x
    rw [Finset.sum_comm (f := fun i j ↦ a x i j * p x i * (2 * η x * Dη x j * w x)),
      Finset.sum_comm (f := fun i j ↦ a x i j * p x i * (η x ^ 2 * p x j)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∑ i, a x i j * p x i * (2 * η x * Dη x j * w x) =
        ∑ i, 2 * η x * Dη x j * w x * (a x i j * p x i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i, a x i j * p x i * (η x ^ 2 * p x j) =
        ∑ i, η x ^ 2 * p x j * (a x i j * p x i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2]
    ring
  have i1 : IntegrableOn (fun x ↦
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j))) BR := hint_cross.add hint_quad
  have i2 : IntegrableOn (fun x ↦
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j)) +
      (∑ j, G x j * (2 * η x * Dη x j * w x))) BR := i1.add hint_Gcross
  have hsplit : ∫ x in BR, ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j) =
      -((∫ x in BR, ∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
        (∫ x in BR, ∑ j, G x j * (2 * η x * Dη x j * w x)) +
        (∫ x in BR, ∑ j, G x j * (η x ^ 2 * p x j))) := by
    have h := htested
    simp_rw [hexpand] at h
    rw [integral_add i2 hint_Gquad, integral_add i1 hint_Gcross,
      integral_add hint_cross hint_quad] at h
    linarith
  /- (2) lower bound `λ Ip ≤ ∫ η² Σ a p p` -/
  have hlower : lam * Ip ≤ ∫ x in BR, ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j) := by
    rw [hIp_def, ← integral_const_mul]
    refine setIntegral_mono_on (hint_eta2p2.const_mul _) hint_quad hmeas fun x hx ↦ ?_
    have hfact : ∑ i, ∑ j, a x i j * p x i * (η x ^ 2 * p x j) =
        η x ^ 2 * ∑ i, ∑ j, a x i j * p x i * p x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact]
    calc lam * (η x ^ 2 * ∑ i, p x i ^ 2) = η x ^ 2 * (lam * ∑ i, p x i ^ 2) := by ring
      _ ≤ η x ^ 2 * ∑ i, ∑ j, a x i j * p x i * p x j :=
          mul_le_mul_of_nonneg_left (hell_lower x hx (p x)) (sq_nonneg _)
  /- (3) the pointwise Young bound, integrated -/
  have i3 : IntegrableOn (fun x ↦
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ j, G x j * (2 * η x * Dη x j * w x))) BR := hint_cross.add hint_Gcross
  have i4 : IntegrableOn (fun x ↦
      (∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ j, G x j * (2 * η x * Dη x j * w x)) + (∑ j, G x j * (η x ^ 2 * p x j))) BR :=
    i3.add hint_Gquad
  have i5 : IntegrableOn (fun x ↦
      lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + A * w x ^ 2) BR :=
    (hint_eta2p2.const_mul _).add (hw2.const_mul _)
  have i6 : IntegrableOn (fun x ↦
      lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + A * w x ^ 2 + B * ∑ j, G x j ^ 2) BR :=
    i5.add (hG2.const_mul _)
  have hnn : 0 ≤ ∫ x in BR,
      ((∑ i, ∑ j, a x i j * p x i * (2 * η x * Dη x j * w x)) +
      (∑ j, G x j * (2 * η x * Dη x j * w x)) + (∑ j, G x j * (η x ^ 2 * p x j)) +
      (lam / 2 * (η x ^ 2 * ∑ i, p x i ^ 2) + A * w x ^ 2 + B * ∑ j, G x j ^ 2)) :=
    setIntegral_nonneg hmeas fun x hx ↦
      caccioppoli_source_pointwise (hsymm x hx) hlam hLam (hell_lower x hx) (hell_upper x hx)
        hC₀ (hη01 x) (hDη_bd x)
  rw [integral_add i4 i6, integral_add i3 hint_Gquad, integral_add hint_cross hint_Gcross,
    integral_add i5 (hG2.const_mul _), integral_add (hint_eta2p2.const_mul _) (hw2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hnn
  /- (4) absorb -/
  have hIp_bd : Ip ≤ 2 / lam * (A * Iw + B * IG) := by
    have h1 : lam * Ip ≤ lam / 2 * Ip + A * Iw + B * IG := by
      have := hlower
      rw [hsplit] at this
      linarith
    have h2 : lam / 2 * Ip ≤ A * Iw + B * IG := by linarith
    rw [show 2 / lam * (A * Iw + B * IG) = (A * Iw + B * IG) / (lam / 2) by field_simp,
      le_div_iff₀ (by positivity)]
    linarith
  /- (5) restrict to the small ball -/
  have hrestrict : ∫ x in Metric.ball y r, ∑ i, p x i ^ 2 ≤ Ip := by
    have heq : ∀ x ∈ Metric.ball y r, ∑ i, p x i ^ 2 = η x ^ 2 * ∑ i, p x i ^ 2 := by
      intro x hx; rw [hη1 x hx]; ring
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet heq]
    exact setIntegral_mono_set hint_eta2p2
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall (Metric.ball_subset_ball hrR))
  exact hrestrict.trans hIp_bd

end Elliptic
