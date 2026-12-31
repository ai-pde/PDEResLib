import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Elliptic.DifferentialOperators
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Elliptic.Garding

/-!
# Strongly elliptic symbols

A symbol `a` of order `m` is strongly elliptic if `Re ⟪a(x, ξ) u, u⟫ ≥ c ⟨ξ⟩^m ‖u‖²` for `‖ξ‖ ≥ R`,
with constants `c > 0` and `R`. For these symbols Gårding's inequality controls the full norm of
`H^{m/2}`. The main examples are strongly elliptic systems of differential operators.

## Main definitions

* `IsStronglyElliptic m a`: strong ellipticity.

## Main results

* `IsStronglyElliptic.isElliptic`: strongly elliptic symbols are elliptic.
* `IsStronglyElliptic.of_sub`: strong ellipticity depends only on the principal part of the symbol.
* `IsStronglyElliptic.exists_garding`: **Gårding's inequality**
  `c ‖u‖²_{H^{m/2}} ≤ Re ⟨Op(a) u, u⟩ + C ‖u‖²_{H^s}` with `c > 0`.
* `isStronglyElliptic_diffOpSymbol`: strongly elliptic differential operators have strongly elliptic
  symbols.
* `exists_garding_diffOp`: **Gårding's inequality for differential operators**.

## References

* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap Real

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : ℝ} {a : E × E → F →L[ℂ] F}

/-- **Strong ellipticity**: `Re ⟪a(x, ξ) u, u⟫ ≥ c ⟨ξ⟩^m ‖u‖²` for `‖ξ‖ ≥ R`, with constants `c > 0`
and `R`. -/
def IsStronglyElliptic (m : ℝ) (a : E × E → F →L[ℂ] F) : Prop :=
  ∃ c > 0, ∃ R : ℝ, ∀ z : E × E, R ≤ ‖z.2‖ →
    ∀ u, c * bracket z.2 ^ m * ‖u‖ ^ 2 ≤ (inner ℂ (a z u) u).re

omit [InnerProductSpace ℝ E] in
/-- Strongly elliptic symbols are elliptic. -/
theorem IsStronglyElliptic.isElliptic (h : IsStronglyElliptic m a) : IsElliptic m a := by
  obtain ⟨c, hc, R, hR⟩ := h
  refine ⟨c, hc, R, fun z hz u ↦ ?_⟩
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu, mul_zero]
    exact norm_nonneg _
  · have h1 := (hR z hz u).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [sq, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hu

/-- Strong ellipticity depends only on the principal part: a symbol that differs from a strongly
elliptic symbol of order `m` by a symbol of order less than `m` is strongly elliptic. -/
theorem IsStronglyElliptic.of_sub {m' : ℝ} {p : E × E → F →L[ℂ] F} (hp : IsStronglyElliptic m p)
    (h : IsSymbol 1 0 m' fun z ↦ a z - p z) (hm : m' < m) : IsStronglyElliptic m a := by
  obtain ⟨c, hc, R, hR⟩ := hp
  obtain ⟨R', hR'⟩ := h.exists_norm_le_mul_bracket hm (half_pos hc)
  refine ⟨c / 2, half_pos hc, max R R', fun z hz u ↦ ?_⟩
  have h1 := hR z ((le_max_left _ _).trans hz) u
  have h2 : |(inner ℂ ((a z - p z) u) u).re| ≤ c / 2 * bracket z.2 ^ m * ‖u‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((a z - p z).le_of_opNorm_le (hR' z ((le_max_right _ _).trans hz)) u) (norm_nonneg u)
  have h3 : (inner ℂ (a z u) u).re = (inner ℂ (p z u) u).re + (inner ℂ ((a z - p z) u) u).re := by
    rw [← Complex.add_re, ← inner_add_left, sub_apply, add_sub_cancel]
  have h4 := neg_le_of_abs_le h2
  linarith

/-- **Strongly elliptic differential operators** with smooth coefficients whose derivatives are
bounded have strongly elliptic symbols. The hypothesis `hell` concerns only the terms of the order
`N`; the factor `iᴺ` comes from the Fourier transform. -/
theorem isStronglyElliptic_diffOpSymbol {κ : Type*} {s : Finset κ} {k : κ → ℕ}
    (v : ∀ j, Fin (k j) → E) {c : κ → E → F →L[ℂ] F} (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) {N : ℕ}
    (hN : ∀ j ∈ s, k j ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ (x ξ : E) (u : F), c₀ * ‖ξ‖ ^ N * ‖u‖ ^ 2 ≤ (inner ℂ
      (Complex.I ^ N • ∑ j ∈ s with k j = N, (∏ i, inner ℝ (v j i) ξ) • c j x u) u).re) :
    IsStronglyElliptic N (diffOpSymbol s v c) := by
  refine IsStronglyElliptic.of_sub ⟨c₀ * π ^ N, by positivity, 1, fun z hz u ↦ ?_⟩
    (isSymbol_diffOpSymbol_sub_principal v hc hb hN) (sub_one_lt _)
  have h2 : (2 * π * Complex.I : ℂ) ^ N = (((2 * π) ^ N : ℝ) : ℂ) * Complex.I ^ N := by
    rw [mul_pow]
    push_cast
    rfl
  have h3 : bracket z.2 ≤ 2 * ‖z.2‖ := by linarith [bracket_le_one_add z.2]
  rw [diffOpSymbol_principal_apply, h2, mul_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Real.rpow_natCast]
  calc c₀ * π ^ N * bracket z.2 ^ N * ‖u‖ ^ 2
      ≤ c₀ * π ^ N * (2 * ‖z.2‖) ^ N * ‖u‖ ^ 2 := by
        have := bracket_pos z.2
        gcongr
    _ = (2 * π) ^ N * (c₀ * ‖z.2‖ ^ N * ‖u‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hell z.1 z.2 u) (by positivity)

/-! ### Gårding's inequality -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  [FiniteDimensional ℂ F]

/-- **Gårding's inequality** for strongly elliptic operators: there is `c > 0`, and for every
`s ≤ m/2` a constant `C`, with `c ‖u‖²_{H^{m/2}} ≤ Re ⟨Op(a) u, u⟩ + C ‖u‖²_{H^s}` for
`u ∈ H^{m/2}`. -/
theorem IsStronglyElliptic.exists_garding (h : IsStronglyElliptic m a) (ha : IsSymbol 1 0 m a) :
    ∃ c > 0, ∀ {s : ℝ} (hs : s ≤ m / 2), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : BesselPotentialSpace E F (m / 2) 2,
        c * ‖u‖ ^ 2 ≤ (BesselPotentialSpace.dualPairing (ha.sobolevCLM (m / 2) u) u).re
          + C * ‖BesselPotentialSpace.inclusion F hs u‖ ^ 2 := by
  obtain ⟨c, hc, R, hR⟩ := h
  exact ⟨c / 2, half_pos hc, fun hs ↦ ha.exists_garding hR (half_lt_self hc) hs⟩

/-- **Gårding's inequality for differential operators** `P = ∑ⱼ cⱼ(x) ∂^{vⱼ}` of order `N` with a
strongly elliptic principal part: there is `c > 0`, and for every `s ≤ N/2` a constant `C`, with
`c ‖f‖²_{H^{N/2}} ≤ Re ∫ ⟪P f, f⟫ dx + C ‖f‖²_{H^s}` for Schwartz functions `f`. -/
theorem exists_garding_diffOp {κ : Type*} {J : Finset κ} {k : κ → ℕ}
    (v : ∀ j, Fin (k j) → E) {c : κ → E → F →L[ℂ] F} (hc : ∀ j ∈ J, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ J, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) {N : ℕ}
    (hN : ∀ j ∈ J, k j ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ (x ξ : E) (u : F), c₀ * ‖ξ‖ ^ N * ‖u‖ ^ 2 ≤ (inner ℂ
      (Complex.I ^ N • ∑ j ∈ J with k j = N, (∏ i, inner ℝ (v j i) ξ) • c j x u) u).re) :
    ∃ c' > 0, ∀ s : ℝ, s ≤ N / 2 → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, F),
      c' * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F (N / 2) 2)‖ ^ 2
        ≤ (∫ x, inner ℂ (∑ j ∈ J, c j x ((∂^{v j} f : 𝓢(E, F)) x)) (f x)).re
          + C * ‖(BesselPotentialSpace.ofSchwartz f : BesselPotentialSpace E F s 2)‖ ^ 2 := by
  have ha : IsSymbol 1 0 N (diffOpSymbol J v c) :=
    isSymbol_diffOpSymbol v hc hb fun j hj ↦ by exact_mod_cast hN j hj
  obtain ⟨c₁, hc₁, R, hR⟩ := isStronglyElliptic_diffOpSymbol v hc hb hN hc₀ hell
  refine ⟨c₁ / 2, half_pos hc₁, fun s hs ↦ ?_⟩
  simpa only [pseudodiffOp_diffOpSymbol v hc hb] using
    ha.exists_garding_schwartz hR (half_lt_self hc₁) hs

end PDEResLib
