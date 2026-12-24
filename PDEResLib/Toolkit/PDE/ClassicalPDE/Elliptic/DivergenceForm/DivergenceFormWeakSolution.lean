import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.DirichletPrinciple

/-!
# Weak solutions of `−div(A Dv) = 0` with bounded measurable symmetric coefficients

For a bounded, measurable, symmetric, uniformly elliptic coefficient matrix `A` on an open set
`Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` (`λ|ξ|² ≤ A ξ·ξ ≤ Λ|ξ|²`), the coefficient form
`a(u,v) = ∫_Ω A Du·Dv` on `H¹(Ω)` (`WkpSpace volume Ω 2 1 ℝ`),
weak solutions with boundary value `g` (`v − g ∈ H¹₀(Ω)`, `a(v,φ) = 0` for `φ ∈ H¹₀`), the energy
estimate `∫|Dv|² ≤ (Λ/λ)² ∫|Dg|²`, and the Dirichlet principle: minimisers of `I(f) = a(f,f)` over
`{f : f − g ∈ H¹₀}` are weak solutions.
-/

open MeasureTheory Set Filter Topology TopologicalSpace PDEResLib
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Bounded measurable symmetric uniformly elliptic coefficients** `A = (a_{ij})`:
`λ Σξᵢ² ≤ Σ a_{ij} ξᵢ ξⱼ ≤ Λ Σξᵢ²`. -/
structure EllipticCoeffs (d : ℕ) (lam Lam : ℝ) where
  /-- The matrix of coefficients of the principal second-order part. -/
  a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  /-- For every `i j`, `a i j` is measurable. -/
  measurable : ∀ i j, Measurable (a i j)
  /-- For every `i j x`, `a i j x` equals `a j i x`. -/
  symm : ∀ i j x, a i j x = a j i x
  /-- For every `x (ξ : Fin d → ℝ)`, `lam * ∑ i, ξ i ^ 2` is bounded above by `∑ i, ∑ j, a i j x *
  ξ i * ξ j`. -/
  lower : ∀ x (ξ : Fin d → ℝ), lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j
  /-- For every `x (ξ : Fin d → ℝ)`, `∑ i, ∑ j, a i j x * ξ i * ξ j` is bounded above by `Lam * ∑
  i, ξ i ^ 2`. -/
  upper : ∀ x (ξ : Fin d → ℝ), ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2

variable {lam Lam : ℝ} (A : EllipticCoeffs d lam Lam)

/-- `∑ k : Fin d, (Pi.single p (1 : ℝ) : Fin d → ℝ) k * f k` equals `f p`. -/
private lemma sum_single_mul (p : Fin d) (f : Fin d → ℝ) :
    ∑ k : Fin d, (Pi.single p (1 : ℝ) : Fin d → ℝ) k * f k = f p := by
  rw [Finset.sum_eq_single p
    (fun b _ hb => by rw [Pi.single_apply]; simp [hb])
    (fun h => absurd (Finset.mem_univ p) h),
    Pi.single_eq_same, one_mul]

/-- `∑ k : Fin d, f k * (Pi.single p (1 : ℝ) : Fin d → ℝ) k` equals `f p`. -/
private lemma mul_sum_single (p : Fin d) (f : Fin d → ℝ) :
    ∑ k : Fin d, f k * (Pi.single p (1 : ℝ) : Fin d → ℝ) k = f p := by
  simp_rw [mul_comm (f _)]; exact sum_single_mul p f

/-- `∑ k : Fin d, ∑ l : Fin d, a k l * (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (Pi.single p (1 : ℝ)
: Fin d → ℝ) l` equals `a p p`. -/
private lemma eval_quad (a : Fin d → Fin d → ℝ) (p : Fin d) :
    ∑ k : Fin d, ∑ l : Fin d, a k l *
      (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (Pi.single p (1 : ℝ) : Fin d → ℝ) l = a p p := by
  simp_rw [show ∀ (k l : Fin d),
    a k l * (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (Pi.single p (1 : ℝ) : Fin d → ℝ) l =
    (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (a k l * (Pi.single p (1 : ℝ) : Fin d → ℝ) l) from
    fun k l => by ring]
  simp_rw [← Finset.mul_sum, mul_sum_single p]
  exact sum_single_mul p (fun k => a k p)

/-- `∑ k : Fin d, ((Pi.single p (1 : ℝ) : Fin d → ℝ) k) ^ 2` equals `(1 : ℝ)`. -/
private lemma eval_sq (p : Fin d) :
    ∑ k : Fin d, ((Pi.single p (1 : ℝ) : Fin d → ℝ) k) ^ 2 = (1 : ℝ) := by
  simp_rw [sq]; rw [sum_single_mul, Pi.single_eq_same]

/-- `∑ k : Fin d, ∑ l : Fin d, a k l * (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (Pi.single q (1 : ℝ)
: Fin d → ℝ) l` equals `a p q`. -/
private lemma eval_bilin (a : Fin d → Fin d → ℝ) (p q : Fin d) :
    ∑ k : Fin d, ∑ l : Fin d, a k l *
      (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (Pi.single q (1 : ℝ) : Fin d → ℝ) l = a p q := by
  simp_rw [show ∀ (k l : Fin d),
    a k l * (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (Pi.single q (1 : ℝ) : Fin d → ℝ) l =
    (Pi.single p (1 : ℝ) : Fin d → ℝ) k * (a k l * (Pi.single q (1 : ℝ) : Fin d → ℝ) l) from
    fun k l => by ring]
  simp_rw [← Finset.mul_sum, mul_sum_single q]
  exact sum_single_mul p (fun k => a k q)

/-- `∑ k : Fin d, ∑ l : Fin d, a k l * ((Pi.single i (1:ℝ) : Fin d → ℝ) k + (Pi.single j (1:ℝ) :
Fin d → ℝ) k) * ((Pi.single i (1:ℝ) : Fin d → ℝ) l + (Pi.single j (1:ℝ) : Fin d → ℝ) l)` equals `a
i i + a i j + a j i + a j j`. -/
private lemma expand_plus (a : Fin d → Fin d → ℝ) (i j : Fin d) :
    ∑ k : Fin d, ∑ l : Fin d, a k l *
      ((Pi.single i (1:ℝ) : Fin d → ℝ) k + (Pi.single j (1:ℝ) : Fin d → ℝ) k) *
      ((Pi.single i (1:ℝ) : Fin d → ℝ) l + (Pi.single j (1:ℝ) : Fin d → ℝ) l) =
    a i i + a i j + a j i + a j j := by
  simp_rw [show ∀ (k l : Fin d),
    a k l * ((Pi.single i (1:ℝ) : Fin d → ℝ) k + (Pi.single j (1:ℝ) : Fin d → ℝ) k) *
      ((Pi.single i (1:ℝ) : Fin d → ℝ) l + (Pi.single j (1:ℝ) : Fin d → ℝ) l) =
    (a k l * (Pi.single i (1:ℝ) : Fin d → ℝ) k * (Pi.single i (1:ℝ) : Fin d → ℝ) l) +
    (a k l * (Pi.single i (1:ℝ) : Fin d → ℝ) k * (Pi.single j (1:ℝ) : Fin d → ℝ) l) +
    (a k l * (Pi.single j (1:ℝ) : Fin d → ℝ) k * (Pi.single i (1:ℝ) : Fin d → ℝ) l) +
    (a k l * (Pi.single j (1:ℝ) : Fin d → ℝ) k * (Pi.single j (1:ℝ) : Fin d → ℝ) l) from
    fun k l => by ring]
  simp_rw [Finset.sum_add_distrib, eval_quad a i, eval_bilin a i j, eval_bilin a j i, eval_quad a j]

/-- `∑ k : Fin d, ∑ l : Fin d, a k l * ((Pi.single i (1:ℝ) : Fin d → ℝ) k - (Pi.single j (1:ℝ) :
Fin d → ℝ) k) * ((Pi.single i (1:ℝ) : Fin d → ℝ) l - (Pi.single j (1:ℝ) : Fin d → ℝ) l)` equals `a
i i - a i j - a j i + a j j`. -/
private lemma expand_minus (a : Fin d → Fin d → ℝ) (i j : Fin d) :
    ∑ k : Fin d, ∑ l : Fin d, a k l *
      ((Pi.single i (1:ℝ) : Fin d → ℝ) k - (Pi.single j (1:ℝ) : Fin d → ℝ) k) *
      ((Pi.single i (1:ℝ) : Fin d → ℝ) l - (Pi.single j (1:ℝ) : Fin d → ℝ) l) =
    a i i - a i j - a j i + a j j := by
  simp_rw [show ∀ (k l : Fin d),
    a k l * ((Pi.single i (1:ℝ) : Fin d → ℝ) k - (Pi.single j (1:ℝ) : Fin d → ℝ) k) *
      ((Pi.single i (1:ℝ) : Fin d → ℝ) l - (Pi.single j (1:ℝ) : Fin d → ℝ) l) =
    (a k l * (Pi.single i (1:ℝ) : Fin d → ℝ) k * (Pi.single i (1:ℝ) : Fin d → ℝ) l) -
    (a k l * (Pi.single i (1:ℝ) : Fin d → ℝ) k * (Pi.single j (1:ℝ) : Fin d → ℝ) l) -
    (a k l * (Pi.single j (1:ℝ) : Fin d → ℝ) k * (Pi.single i (1:ℝ) : Fin d → ℝ) l) +
    (a k l * (Pi.single j (1:ℝ) : Fin d → ℝ) k * (Pi.single j (1:ℝ) : Fin d → ℝ) l) from
    fun k l => by ring]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    eval_quad a i, eval_bilin a i j, eval_bilin a j i, eval_quad a j]

/-- If `i ≠ j`, then `∑ k : Fin d, ((Pi.single i (1:ℝ) : Fin d → ℝ) k + (Pi.single j (1:ℝ) : Fin d
→ ℝ) k) ^ 2` equals `(2 : ℝ)`. -/
private lemma sq_plus (i j : Fin d) (hij : i ≠ j) :
    ∑ k : Fin d, ((Pi.single i (1:ℝ) : Fin d → ℝ) k + (Pi.single j (1:ℝ) : Fin d → ℝ) k) ^ 2 =
    (2 : ℝ) := by
  simp_rw [show ∀ k : Fin d,
    ((Pi.single i (1:ℝ) : Fin d → ℝ) k + (Pi.single j (1:ℝ) : Fin d → ℝ) k) ^ 2 =
    ((Pi.single i (1:ℝ) : Fin d → ℝ) k) ^ 2 +
    2 * ((Pi.single i (1:ℝ) : Fin d → ℝ) k * (Pi.single j (1:ℝ) : Fin d → ℝ) k) +
    ((Pi.single j (1:ℝ) : Fin d → ℝ) k) ^ 2 from fun k => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, eval_sq i, eval_sq j]
  suffices h : ∑ k : Fin d, 2 * ((Pi.single i (1:ℝ) : Fin d → ℝ) k *
      (Pi.single j (1:ℝ) : Fin d → ℝ) k) = 0 by linarith
  simp_rw [show ∀ k : Fin d, 2 * ((Pi.single i (1:ℝ) : Fin d → ℝ) k *
    (Pi.single j (1:ℝ) : Fin d → ℝ) k) =
    (Pi.single i (1:ℝ) : Fin d → ℝ) k * (2 * (Pi.single j (1:ℝ) : Fin d → ℝ) k) from
    fun k => by ring]
  rw [sum_single_mul, Pi.single_apply, if_neg hij, mul_zero]

/-- If `i ≠ j`, then `∑ k : Fin d, ((Pi.single i (1:ℝ) : Fin d → ℝ) k - (Pi.single j (1:ℝ) : Fin d
→ ℝ) k) ^ 2` equals `(2 : ℝ)`. -/
private lemma sq_minus (i j : Fin d) (hij : i ≠ j) :
    ∑ k : Fin d, ((Pi.single i (1:ℝ) : Fin d → ℝ) k - (Pi.single j (1:ℝ) : Fin d → ℝ) k) ^ 2 =
    (2 : ℝ) := by
  simp_rw [show ∀ k : Fin d,
    ((Pi.single i (1:ℝ) : Fin d → ℝ) k - (Pi.single j (1:ℝ) : Fin d → ℝ) k) ^ 2 =
    ((Pi.single i (1:ℝ) : Fin d → ℝ) k) ^ 2 -
    2 * ((Pi.single i (1:ℝ) : Fin d → ℝ) k * (Pi.single j (1:ℝ) : Fin d → ℝ) k) +
    ((Pi.single j (1:ℝ) : Fin d → ℝ) k) ^ 2 from fun k => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, eval_sq i, eval_sq j]
  suffices h : ∑ k : Fin d, 2 * ((Pi.single i (1:ℝ) : Fin d → ℝ) k *
      (Pi.single j (1:ℝ) : Fin d → ℝ) k) = 0 by linarith
  simp_rw [show ∀ k : Fin d, 2 * ((Pi.single i (1:ℝ) : Fin d → ℝ) k *
    (Pi.single j (1:ℝ) : Fin d → ℝ) k) =
    (Pi.single i (1:ℝ) : Fin d → ℝ) k * (2 * (Pi.single j (1:ℝ) : Fin d → ℝ) k) from
    fun k => by ring]
  rw [sum_single_mul, Pi.single_apply, if_neg hij, mul_zero]

/-- Entries are bounded by `Λ` (from the two-sided quadratic bounds). -/
theorem EllipticCoeffs.abs_le (hlam : 0 ≤ lam) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |A.a i j x| ≤ Lam := by
  by_cases hij : i = j
  · subst hij
    have hup := A.upper x (Pi.single i 1)
    have hlo := A.lower x (Pi.single i 1)
    rw [eval_quad (A.a · · x) i, eval_sq i, mul_one] at hup hlo
    exact _root_.abs_le.mpr ⟨by linarith, hup⟩
  · -- Use ξ = e_i ± e_j (pointwise addition)
    set ei : Fin d → ℝ := Pi.single i 1
    set ej : Fin d → ℝ := Pi.single j 1
    -- Upper/lower for ξ = ei + ej and ξ = ei - ej
    have hp_up := A.upper x (fun k => ei k + ej k)
    have hp_lo := A.lower x (fun k => ei k + ej k)
    have hm_up := A.upper x (fun k => ei k - ej k)
    have hm_lo := A.lower x (fun k => ei k - ej k)
    rw [expand_plus (A.a · · x) i j, sq_plus i j hij] at hp_up hp_lo
    rw [expand_minus (A.a · · x) i j, sq_minus i j hij] at hm_up hm_lo
    rw [A.symm j i x] at hp_up hp_lo hm_up hm_lo
    -- hp_up: a_ii + 2*a_ij + a_jj ≤ 2Λ
    -- hm_up: a_ii - 2*a_ij + a_jj ≤ 2Λ
    -- hp_lo: 2λ ≤ a_ii + 2*a_ij + a_jj
    -- hm_lo: 2λ ≤ a_ii - 2*a_ij + a_jj
    exact _root_.abs_le.mpr ⟨by nlinarith, by nlinarith⟩



/-- Entry bound without `0 ≤ lam` assumption: `|a_{ij}(x)| ≤ |λ| + |Λ|`. -/
private lemma abs_le_gen (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |A.a i j x| ≤ |lam| + |Lam| := by
  by_cases hij : i = j
  · subst hij
    have hup := A.upper x (Pi.single i 1)
    have hlo := A.lower x (Pi.single i 1)
    rw [eval_quad (A.a · · x) i, eval_sq i, mul_one] at hup hlo
    exact _root_.abs_le.mpr ⟨by linarith [neg_abs_le lam, abs_nonneg Lam],
                              by linarith [le_abs_self Lam, abs_nonneg lam]⟩
  · set ei : Fin d → ℝ := Pi.single i 1
    set ej : Fin d → ℝ := Pi.single j 1
    have hp_up := A.upper x (fun k => ei k + ej k)
    have hm_up := A.upper x (fun k => ei k - ej k)
    rw [expand_plus (A.a · · x) i j, sq_plus i j hij] at hp_up
    rw [expand_minus (A.a · · x) i j, sq_minus i j hij] at hm_up
    rw [A.symm j i x] at hp_up hm_up
    have hii_lo := A.lower x (Pi.single i 1)
    have hjj_lo := A.lower x (Pi.single j 1)
    rw [eval_quad (A.a · · x) i, eval_sq i, mul_one] at hii_lo
    rw [eval_quad (A.a · · x) j, eval_sq j, mul_one] at hjj_lo
    exact _root_.abs_le.mpr ⟨by nlinarith [neg_abs_le lam, le_abs_self Lam],
                              by nlinarith [le_abs_self Lam, neg_abs_le lam]⟩

/-- **Pointwise Cauchy–Schwarz for the `A`-form**: `|Σ a_{ij} ξⱼ ηᵢ| ≤ Λ |ξ| |η|`. -/
theorem EllipticCoeffs.abs_bilin_le [NeZero d] (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d))
    (ξ η : Fin d → ℝ) :
    |∑ i, ∑ j, A.a i j x * ξ j * η i| ≤
      Lam * Real.sqrt (∑ i, ξ i ^ 2) * Real.sqrt (∑ i, η i ^ 2) := by
  set B := ∑ i, ∑ j, A.a i j x * ξ j * η i with hB_def
  set Qξ := ∑ i, ∑ j, A.a i j x * ξ i * ξ j with hQξ_def
  set Qη := ∑ i, ∑ j, A.a i j x * η i * η j with hQη_def
  set Sξ := ∑ i, ξ i ^ 2 with hSξ_def
  set Sη := ∑ i, η i ^ 2 with hSη_def
  have hQξ_lo := A.lower x ξ; have hQξ_up := A.upper x ξ
  have hQη_lo := A.lower x η; have hQη_up := A.upper x η
  have hSξ_nn : 0 ≤ Sξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSη_nn : 0 ≤ Sη := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQξ_nn : 0 ≤ Qξ := le_trans (by positivity) hQξ_lo
  have hQη_nn : 0 ≤ Qη := le_trans (by positivity) hQη_lo
  have hLam_nn : 0 ≤ Lam := by
    have h1 := A.upper x (Pi.single (0 : Fin d) 1)
    have h2 := A.lower x (Pi.single (0 : Fin d) 1)
    rw [eval_quad (A.a · · x) (0 : Fin d), eval_sq (0 : Fin d), mul_one] at h1 h2
    linarith
  -- Q(ξ + tη) = Qξ + 2tB + t²Qη
  have bilin_expand : ∀ t : ℝ, ∑ i, ∑ j, A.a i j x * (ξ i + t * η i) * (ξ j + t * η j) =
      Qξ + 2 * t * B + t ^ 2 * Qη := by
    intro t
    simp_rw [show ∀ i j, A.a i j x * (ξ i + t * η i) * (ξ j + t * η j) =
      A.a i j x * ξ i * ξ j + t * (A.a i j x * ξ i * η j) +
      t * (A.a i j x * ξ j * η i) + t ^ 2 * (A.a i j x * η i * η j) from fun i j => by ring,
      Finset.sum_add_distrib]
    have h_B1 : ∑ i, ∑ j, t * (A.a i j x * ξ j * η i) = t * B := by
      simp_rw [← Finset.mul_sum]; rfl
    have h_B2 : ∑ i, ∑ j, t * (A.a i j x * ξ i * η j) = t * B := by
      have : ∑ i, ∑ j, t * (A.a i j x * ξ i * η j) =
        t * ∑ i, ∑ j, A.a i j x * ξ i * η j := by simp_rw [← Finset.mul_sum]
      rw [this]; congr 1
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [A.symm i j]
      exact Finset.sum_comm
    have h_Qη : ∑ i, ∑ j, t ^ 2 * (A.a i j x * η i * η j) = t ^ 2 * Qη := by
      simp_rw [← Finset.mul_sum]; rfl
    rw [h_B2, h_B1, h_Qη]; ring
  -- ∀ t, 0 ≤ Qξ + 2tB + t²Qη
  have hquad : ∀ t : ℝ, 0 ≤ Qξ + 2 * t * B + t ^ 2 * Qη := by
    intro t
    have h1 := A.lower x (fun i => ξ i + t * η i)
    rw [bilin_expand] at h1
    have hS_nn : 0 ≤ ∑ i : Fin d, (ξ i + t * η i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [mul_nonneg hlam hS_nn]
  -- Discriminant: B² ≤ Qξ * Qη
  have discrim : B ^ 2 ≤ Qξ * Qη := by
    by_contra h; push Not at h
    by_cases hQη_pos : 0 < Qη
    · have ht := hquad (-B / Qη)
      have calc1 : Qξ + 2 * (-B / Qη) * B + (-B / Qη) ^ 2 * Qη = Qξ - B ^ 2 / Qη := by
        field_simp; ring
      rw [calc1] at ht
      have : B ^ 2 ≤ Qξ * Qη := by rwa [sub_nonneg, div_le_iff₀ hQη_pos] at ht
      linarith
    · have hQη0 : Qη = 0 := le_antisymm (not_lt.mp hQη_pos) hQη_nn
      have hB_ne : B ≠ 0 := by
        intro h0; rw [h0, sq, mul_zero, hQη0, mul_zero] at h; exact absurd le_rfl (not_le.mpr h)
      have key := hquad (-(Qξ + 1) / (2 * B))
      have : Qξ + 2 * (-(Qξ + 1) / (2 * B)) * B + (-(Qξ + 1) / (2 * B)) ^ 2 * Qη = -1 := by
        rw [hQη0]; field_simp; ring
      linarith
  -- B² ≤ (Lam √Sξ √Sη)²
  have bound : B ^ 2 ≤ (Lam * Real.sqrt Sξ * Real.sqrt Sη) ^ 2 := by
    have hmsξ := Real.mul_self_sqrt hSξ_nn
    have hmsη := Real.mul_self_sqrt hSη_nn
    calc B ^ 2 ≤ Qξ * Qη := discrim
      _ ≤ (Lam * Sξ) * (Lam * Sη) :=
        mul_le_mul hQξ_up hQη_up hQη_nn (le_trans hQξ_nn hQξ_up)
      _ = (Lam * Real.sqrt Sξ * Real.sqrt Sη) ^ 2 := by
        have : (Lam * Real.sqrt Sξ * Real.sqrt Sη) ^ 2 =
          Lam * Lam * (Real.sqrt Sξ * Real.sqrt Sξ) * (Real.sqrt Sη * Real.sqrt Sη) := by ring
        rw [this, hmsξ, hmsη]; ring
  have hC_nn : 0 ≤ Lam * Real.sqrt Sξ * Real.sqrt Sη :=
    mul_nonneg (mul_nonneg hLam_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt ((Lam * Real.sqrt Sξ * Real.sqrt Sη) ^ 2) := Real.sqrt_le_sqrt bound
    _ = Lam * Real.sqrt Sξ * Real.sqrt Sη := Real.sqrt_sq hC_nn

/-- The coefficient form `a(u,v) = ∫_Ω Σ a_{ij} ∂ⱼu ∂ᵢv`. -/
noncomputable def coeffForm (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  ∑ i, ∑ j, ∫ x in Ω, A.a i j x * u.partialDerivLp j le_rfl x *
    v.partialDerivLp i le_rfl x

/-- Each integrand `a_{ij} ∂ⱼu ∂ᵢv` is integrable (no `hlam` needed). -/
theorem coeffForm_integrable (u v : WkpSpace volume Ω 2 1 ℝ) (i j : Fin d) :
    Integrable (fun x => A.a i j x * u.partialDerivLp j le_rfl x *
      v.partialDerivLp i le_rfl x) (volume.restrict (Ω : Set _)) := by
  have hprod : Integrable (fun x => u.partialDerivLp j le_rfl x *
      v.partialDerivLp i le_rfl x) (volume.restrict (Ω : Set _)) :=
    MemLp.integrable_mul (Lp.memLp (u.partialDerivLp j le_rfl))
      (Lp.memLp (v.partialDerivLp i le_rfl))
  have hmeas : AEStronglyMeasurable (A.a i j) (volume.restrict (Ω : Set _)) :=
    (A.measurable i j).aestronglyMeasurable
  have hbnd : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), ‖A.a i j x‖ ≤ |lam| + |Lam| :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_gen A i j x
  exact (hprod.bdd_mul hmeas hbnd).congr (ae_of_all _ fun x => by ring)

/-- `coeffForm A` is symmetric in its last two arguments. -/
theorem coeffForm_comm (u v : WkpSpace volume Ω 2 1 ℝ) : coeffForm A u v = coeffForm A v u := by
  simp only [coeffForm]
  rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext j
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : A.a j i y = A.a i j y := A.symm j i y
  dsimp only; rw [h]; ring

/-- `coeffForm` preserves addition in the second argument. -/
theorem coeffForm_add_right (u v w : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u (v + w) = coeffForm A u v + coeffForm A u w := by
  unfold coeffForm
  simp only [WkpSpace.partialDerivLp_add]
  rw [← Finset.sum_add_distrib]
  congr 1; ext i; rw [← Finset.sum_add_distrib]; congr 1; ext j
  rw [← integral_add (coeffForm_integrable A u v i j) (coeffForm_integrable A u w i j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (v.partialDerivLp i le_rfl) (w.partialDerivLp i le_rfl)] with y hy
  rw [hy, Pi.add_apply]; ring

/-- `coeffForm A u (c • w)` equals `c * coeffForm A u w`. -/
theorem coeffForm_smul_right (u : WkpSpace volume Ω 2 1 ℝ) (c : ℝ) (w : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u (c • w) = c * coeffForm A u w := by
  unfold coeffForm
  simp only [WkpSpace.partialDerivLp_smul, Finset.mul_sum]
  congr 1; ext i; congr 1; ext j
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (w.partialDerivLp i le_rfl)] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]; ring

/-- `coeffForm` preserves subtraction in the second argument. -/
theorem coeffForm_sub_right (u v w : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u (v - w) = coeffForm A u v - coeffForm A u w := by
  have hsub : v - w = v + (-1 : ℝ) • w := by rw [neg_one_smul]; abel
  rw [hsub, coeffForm_add_right A u v ((-1 : ℝ) • w), coeffForm_smul_right A u (-1) w]; ring

/-- `@inner ℝ ℝ _ a a` equals `a ^ 2`. -/
private lemma inner_eq_sq (a : ℝ) : @inner ℝ ℝ _ a a = a ^ 2 := by
  rw [Real.inner_apply, sq]

/-- **Ellipticity integrated**: `λ ∫|Du|² ≤ a(u,u)`. -/
theorem le_coeffForm_self (hlam : 0 ≤ lam) (u : WkpSpace volume Ω 2 1 ℝ) :
    lam * dirichletEnergy u ≤ coeffForm A u u := by
  simp only [coeffForm, dirichletEnergy_eq_sum]
  -- Convert double-sum-of-integrals to integral-of-double-sum
  have hinner : ∀ i : Fin d, ∑ j, ∫ x in Ω, A.a i j x * u.partialDerivLp j le_rfl x *
      u.partialDerivLp i le_rfl x =
    ∫ x in Ω, ∑ j, A.a i j x * u.partialDerivLp j le_rfl x * u.partialDerivLp i le_rfl x :=
    fun i => (integral_finsetSum _ fun j _ => coeffForm_integrable A u u i j).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => coeffForm_integrable A u u i j]
  -- Convert ∑ ‖∂u‖² to ∫ ∑ (∂u)²
  have hnorm_eq : ∀ i : Fin d, ‖u.partialDerivLp i le_rfl‖ ^ 2 =
      ∫ x in Ω, (u.partialDerivLp i le_rfl x) ^ 2 := by
    intro i
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => inner_eq_sq _)
  simp_rw [hnorm_eq]
  have hsq_int : ∀ i : Fin d,
      Integrable (fun x => (u.partialDerivLp i le_rfl x) ^ 2) (volume.restrict (Ω : Set _)) := by
    intro i
    have heq : (fun x => (u.partialDerivLp i le_rfl x) ^ 2) =
        (fun x => u.partialDerivLp i le_rfl x *
          u.partialDerivLp i le_rfl x) := funext fun x => sq _
    rw [heq]
    exact MemLp.integrable_mul (Lp.memLp (u.partialDerivLp i le_rfl))
      (Lp.memLp (u.partialDerivLp i le_rfl))
  let sqTerm (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (u.partialDerivLp i le_rfl x) ^ 2
  have hsqi (i : Fin d) : Integrable (sqTerm i) (volume.restrict (Ω : Set _)) := hsq_int i
  have hsum : Integrable (fun x => ∑ i, sqTerm i x) (volume.restrict (Ω : Set _)) :=
    integrable_finsetSum Finset.univ (f := sqTerm) (fun i _ => hsqi i)
  rw [← integral_finsetSum _ fun i _ => hsq_int i, ← integral_const_mul]
  apply integral_mono_ae
  · exact hsum.const_mul _
  · exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => coeffForm_integrable A u u i j
  · exact ae_of_all _ fun x => by
      dsimp only
      have h := A.lower x (fun i => u.partialDerivLp i le_rfl x)
      refine le_trans h (le_of_eq ?_)
      congr 1; ext i; congr 1; ext j; ring

/-- **Upper bound**: `a(u,u) ≤ Λ E(u)`. -/
theorem coeffForm_self_le (hlam : 0 ≤ lam) (u : WkpSpace volume Ω 2 1 ℝ) :
    coeffForm A u u ≤ Lam * dirichletEnergy u := by
  simp only [coeffForm, dirichletEnergy_eq_sum]
  have hinner : ∀ i : Fin d, ∑ j, ∫ x in Ω, A.a i j x * u.partialDerivLp j le_rfl x *
      u.partialDerivLp i le_rfl x =
    ∫ x in Ω, ∑ j, A.a i j x * u.partialDerivLp j le_rfl x * u.partialDerivLp i le_rfl x :=
    fun i => (integral_finsetSum _ fun j _ => coeffForm_integrable A u u i j).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => coeffForm_integrable A u u i j]
  have hnorm_eq : ∀ i : Fin d, ‖u.partialDerivLp i le_rfl‖ ^ 2 =
      ∫ x in Ω, (u.partialDerivLp i le_rfl x) ^ 2 := by
    intro i
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => inner_eq_sq _)
  simp_rw [hnorm_eq]
  have hsq_int : ∀ i : Fin d,
      Integrable (fun x => (u.partialDerivLp i le_rfl x) ^ 2) (volume.restrict (Ω : Set _)) := by
    intro i
    have heq : (fun x => (u.partialDerivLp i le_rfl x) ^ 2) =
        (fun x => u.partialDerivLp i le_rfl x *
          u.partialDerivLp i le_rfl x) := funext fun x => sq _
    rw [heq]
    exact MemLp.integrable_mul (Lp.memLp (u.partialDerivLp i le_rfl))
      (Lp.memLp (u.partialDerivLp i le_rfl))
  let sqTerm (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (u.partialDerivLp i le_rfl x) ^ 2
  have hsqi (i : Fin d) : Integrable (sqTerm i) (volume.restrict (Ω : Set _)) := hsq_int i
  have hsum : Integrable (fun x => ∑ i, sqTerm i x) (volume.restrict (Ω : Set _)) :=
    integrable_finsetSum Finset.univ (f := sqTerm) (fun i _ => hsqi i)
  rw [← integral_finsetSum _ fun i _ => hsq_int i, ← integral_const_mul]
  apply integral_mono_ae
  · exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => coeffForm_integrable A u u i j
  · exact hsum.const_mul _
  · exact ae_of_all _ fun x => by
      dsimp only
      have h := A.upper x (fun i => u.partialDerivLp i le_rfl x)
      refine le_trans (le_of_eq ?_) h
      congr 1; ext i; congr 1; ext j; ring

/-- **Boundedness**: `|a(u,v)| ≤ Λ √E(u) √E(v)` via integral-level Cauchy–Schwarz. -/
theorem abs_coeffForm_le [NeZero d] (hlam : 0 ≤ lam) (u v : WkpSpace volume Ω 2 1 ℝ) :
    |coeffForm A u v| ≤ Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) := by
  set au := coeffForm A u u
  set av := coeffForm A v v
  set auv := coeffForm A u v
  have hau_nn : 0 ≤ au := le_trans (mul_nonneg hlam (dirichletEnergy_nonneg u))
    (le_coeffForm_self A hlam u)
  have hav_nn : 0 ≤ av := le_trans (mul_nonneg hlam (dirichletEnergy_nonneg v))
    (le_coeffForm_self A hlam v)
  -- ∀ t, 0 ≤ a(u+tv, u+tv) = au + 2t·auv + t²·av
  have hquad : ∀ t : ℝ, 0 ≤ au + 2 * t * auv + t ^ 2 * av := by
    intro t
    have hexpand : coeffForm A (u + t • v) (u + t • v) = au + 2 * t * auv + t ^ 2 * av := by
      rw [coeffForm_add_right A (u + t • v) u (t • v),
          coeffForm_comm A (u + t • v) u,
          coeffForm_add_right A u u (t • v),
          coeffForm_smul_right A u t v,
          coeffForm_comm A (u + t • v) (t • v),
          coeffForm_add_right A (t • v) u (t • v),
          coeffForm_smul_right A (t • v) t v,
          coeffForm_comm A (t • v) v,
          coeffForm_smul_right A v t v,
          coeffForm_comm A (t • v) u,
          coeffForm_smul_right A u t v]; ring
    linarith [le_coeffForm_self A hlam (u + t • v),
      mul_nonneg hlam (dirichletEnergy_nonneg (u + t • v))]
  -- Discriminant: auv² ≤ au · av
  have discrim : auv ^ 2 ≤ au * av := by
    by_contra h; push Not at h
    by_cases hav_pos : 0 < av
    · have ht := hquad (-auv / av)
      have : au + 2 * (-auv / av) * auv + (-auv / av) ^ 2 * av = au - auv ^ 2 / av := by
        field_simp; ring
      rw [this] at ht
      linarith [div_le_iff₀ hav_pos |>.mp (le_of_sub_nonneg ht)]
    · have hav0 : av = 0 := le_antisymm (not_lt.mp hav_pos) hav_nn
      have : ∀ t, 0 ≤ au + 2 * t * auv := by
        intro t; have := hquad t; rw [hav0] at this; linarith
      have hauv0 : auv = 0 := by
        by_contra hauv
        have key := this (-(au + 1) / (2 * auv))
        have hne : (2 : ℝ) * auv ≠ 0 := mul_ne_zero two_ne_zero hauv
        have : au + 2 * (-(au + 1) / (2 * auv)) * auv = -1 := by field_simp; ring
        linarith
      rw [hauv0, hav0, sq, mul_zero, mul_zero] at h; linarith
  -- au ≤ Lam · E(u) and av ≤ Lam · E(v)
  have hau_up := coeffForm_self_le A hlam u
  have hav_up := coeffForm_self_le A hlam v
  have hEu := dirichletEnergy_nonneg u
  have hEv := dirichletEnergy_nonneg v
  have hLam_nn : 0 ≤ Lam := by
    have hup := A.upper (0 : EuclideanSpace ℝ (Fin d)) (Pi.single (0 : Fin d) 1)
    have hlo := A.lower (0 : EuclideanSpace ℝ (Fin d)) (Pi.single (0 : Fin d) 1)
    rw [eval_quad (A.a · · (0 : EuclideanSpace ℝ (Fin d))) (0 : Fin d), eval_sq (0 : Fin d),
      mul_one] at hup hlo
    linarith
  -- auv² ≤ (Lam·√E(u)·√E(v))²
  have bound : auv ^ 2 ≤ (Lam * Real.sqrt (dirichletEnergy u) *
      Real.sqrt (dirichletEnergy v)) ^ 2 := by
    have hmsU := Real.mul_self_sqrt hEu
    have hmsV := Real.mul_self_sqrt hEv
    calc auv ^ 2 ≤ au * av := discrim
      _ ≤ (Lam * dirichletEnergy u) * (Lam * dirichletEnergy v) :=
        mul_le_mul hau_up hav_up hav_nn (le_trans hau_nn hau_up)
      _ = (Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v)) ^ 2 := by
        have : (Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v)) ^ 2 =
          Lam * Lam * (Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy u)) *
            (Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy v)) := by ring
        rw [this, hmsU, hmsV]; ring
  have hC_nn : 0 ≤ Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) :=
    mul_nonneg (mul_nonneg hLam_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  calc |auv| = Real.sqrt (auv ^ 2) := (Real.sqrt_sq_eq_abs auv).symm
    _ ≤ Real.sqrt ((Lam * Real.sqrt (dirichletEnergy u) *
        Real.sqrt (dirichletEnergy v)) ^ 2) := Real.sqrt_le_sqrt bound
    _ = Lam * Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) :=
      Real.sqrt_sq hC_nn

/-- **Weak solution of `−div(A Dv) = 0` with boundary value `g`**: `v − g ∈ H¹₀(Ω)` and
`a(v, φ) = 0` for all `φ ∈ H¹₀(Ω)`. -/
def IsCoeffWeakSolution (g v : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  v - g ∈ WkpZero volume Ω 2 1 ℝ ∧ ∀ φ ∈ WkpZero volume Ω 2 1 ℝ, coeffForm A v φ = 0

/-- **Energy estimate**: `∫|Dv|² ≤ (Λ/λ)² ∫|Dg|²`. -/
theorem IsCoeffWeakSolution.dirichletEnergy_le [NeZero d] (hlam : 0 < lam)
    {g v : WkpSpace volume Ω 2 1 ℝ}
    (hv : IsCoeffWeakSolution A g v) :
    dirichletEnergy v ≤ (Lam / lam) ^ 2 * dirichletEnergy g := by
  have hlam' : (0 : ℝ) ≤ lam := le_of_lt hlam
  have htest := hv.2 (v - g) hv.1
  rw [coeffForm_sub_right A] at htest
  have hcf_eq : coeffForm A v v = coeffForm A v g := by linarith
  have hle := le_coeffForm_self A hlam' v
  have habs := abs_coeffForm_le A hlam' v g
  have hEv := dirichletEnergy_nonneg v
  have hEg := dirichletEnergy_nonneg g
  rw [hcf_eq] at hle
  have hle' : lam * dirichletEnergy v ≤ |coeffForm A v g| := le_trans hle (le_abs_self _)
  have key : lam * dirichletEnergy v ≤
      Lam * Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy g) :=
    le_trans hle' habs
  by_cases hEv0 : dirichletEnergy v = 0
  · rw [hEv0]; positivity
  · have hEv_pos : 0 < dirichletEnergy v := lt_of_le_of_ne hEv (Ne.symm hEv0)
    have hsqrt_pos : 0 < Real.sqrt (dirichletEnergy v) := Real.sqrt_pos.mpr hEv_pos
    -- lam * E(v) = lam * √E(v) * √E(v)
    have hEv_eq : lam * dirichletEnergy v =
        lam * Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy v) := by
      rw [mul_assoc, ← sq, Real.sq_sqrt hEv]
    -- Rearrange: lam * √E(v) * √E(v) ≤ Lam * √E(g) * √E(v)
    have key' : lam * Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy v) ≤
        Lam * Real.sqrt (dirichletEnergy g) * Real.sqrt (dirichletEnergy v) := by
      calc lam * Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy v) =
            lam * dirichletEnergy v := hEv_eq.symm
        _ ≤ Lam * Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy g) := key
        _ = Lam * Real.sqrt (dirichletEnergy g) * Real.sqrt (dirichletEnergy v) := by ring
    -- Cancel √E(v) > 0
    have key2 : lam * Real.sqrt (dirichletEnergy v) ≤ Lam * Real.sqrt (dirichletEnergy g) := by
      by_contra h; push Not at h
      have : Lam * Real.sqrt (dirichletEnergy g) * Real.sqrt (dirichletEnergy v) <
          lam * Real.sqrt (dirichletEnergy v) * Real.sqrt (dirichletEnergy v) :=
        mul_lt_mul_of_pos_right h hsqrt_pos
      linarith
    -- Divide by lam > 0
    have key3 : Real.sqrt (dirichletEnergy v) ≤ (Lam / lam) * Real.sqrt (dirichletEnergy g) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith
    calc dirichletEnergy v = Real.sqrt (dirichletEnergy v) ^ 2 :=
          (Real.sq_sqrt hEv).symm
      _ ≤ ((Lam / lam) * Real.sqrt (dirichletEnergy g)) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (dirichletEnergy v)]) key3
      _ = (Lam / lam) ^ 2 * dirichletEnergy g := by rw [mul_pow, Real.sq_sqrt hEg]

/-- The energy functional `I(f) = a(f,f)`. -/
noncomputable def coeffEnergy (f : WkpSpace volume Ω 2 1 ℝ) : ℝ := coeffForm A f f

/-- **Minimiser of `I` over `{f : f − g ∈ H¹₀}`**. -/
def IsCoeffMinimizer (g v : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  v - g ∈ WkpZero volume Ω 2 1 ℝ ∧
    ∀ f : WkpSpace volume Ω 2 1 ℝ, f - g ∈ WkpZero volume Ω 2 1 ℝ →
      coeffEnergy A v ≤ coeffEnergy A f

/-- Helper: if `∀ t, 0 ≤ 2*t*K + t^2*M` then `K = 0`. -/
private lemma linear_coeff_eq_zero' {K M : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * K + t ^ 2 * M) :
    K = 0 := by
  by_contra hK
  have h1 := h 1; have hm1 := h (-1)
  have hM : 0 < M := by
    by_contra hM_le; push Not at hM_le; exact hK (by nlinarith)
  have h2 := h (-K / M)
  have hsimp : 2 * (-K / M) * K + (-K / M) ^ 2 * M = -(K ^ 2 / M) := by field_simp; ring
  have hpos : 0 < K ^ 2 / M := div_pos (by positivity) hM
  linarith

/-- **Dirichlet's principle**: a minimiser of `I` is a weak solution. -/
theorem IsCoeffMinimizer.isCoeffWeakSolution {g v : WkpSpace volume Ω 2 1 ℝ}
    (hv : IsCoeffMinimizer A g v) : IsCoeffWeakSolution A g v := by
  refine ⟨hv.1, fun φ hφ => ?_⟩
  have hmem : ∀ t : ℝ, (v + t • φ) - g ∈ WkpZero volume Ω 2 1 ℝ := by
    intro t
    have : (v + t • φ) - g = (v - g) + t • φ := by abel
    rw [this]; exact Submodule.add_mem _ hv.1 (Submodule.smul_mem _ t hφ)
  have hineq : ∀ t : ℝ, coeffEnergy A v ≤ coeffEnergy A (v + t • φ) :=
    fun t => hv.2 _ (hmem t)
  have hexp : ∀ t : ℝ, coeffEnergy A (v + t • φ) =
      coeffEnergy A v + 2 * t * coeffForm A v φ + t ^ 2 * coeffEnergy A φ := by
    intro t; simp only [coeffEnergy]
    rw [coeffForm_add_right A (v + t • φ) v (t • φ),
        coeffForm_comm A (v + t • φ) v,
        coeffForm_add_right A v v (t • φ),
        coeffForm_smul_right A v t φ,
        coeffForm_comm A (v + t • φ) (t • φ),
        coeffForm_add_right A (t • φ) v (t • φ),
        coeffForm_smul_right A (t • φ) t φ,
        coeffForm_comm A (t • φ) φ,
        coeffForm_smul_right A φ t φ,
        coeffForm_comm A (t • φ) v,
        coeffForm_smul_right A v t φ]; ring
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * coeffForm A v φ + t ^ 2 * coeffEnergy A φ := by
    intro t; have := hineq t; rw [hexp] at this; linarith
  exact linear_coeff_eq_zero' hquad

end Elliptic
