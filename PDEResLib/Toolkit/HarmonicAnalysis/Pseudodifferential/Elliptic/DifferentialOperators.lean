import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Elliptic.Regularity

/-!
# Elliptic differential operators

Let `P = ∑ⱼ cⱼ(x) ∂^{vⱼ}` be a differential operator of order `N` whose coefficients are smooth with
bounded derivatives. If the principal part is uniformly elliptic,

`c ‖ξ‖^N ‖u‖ ≤ ‖∑_{kⱼ = N} ⟪v_{j,1}, ξ⟫ ⋯ ⟪v_{j,N}, ξ⟫ cⱼ(x) u‖`,

then the symbol of `P` is elliptic, and `u ∈ H^t`, `P u ∈ H^s` imply `u ∈ H^{s+N}`.

## Main results

* `isSymbol_diffOpSymbol_sub_principal`: the symbol differs from its principal part by a symbol of
  order `N − 1`.
* `isElliptic_diffOpSymbol`: **uniformly elliptic differential operators have elliptic symbols**.
* `memSobolev_of_diffOp`: elliptic regularity for differential operators with scalar coefficients.
* `memSobolev_add_two_of_laplacian_of_memSobolev`: `u ∈ H^t` and `Δ u ∈ H^s` imply `u ∈ H^{s+2}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open TemperedDistribution LineDeriv Laplacian
open scoped ContDiff SchwartzMap RealInnerProductSpace Real

noncomputable section

namespace PDEResLib

variable {κ E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The symbol of a differential operator of order `N` differs from its principal part by a symbol
of order `N − 1`. -/
theorem isSymbol_diffOpSymbol_sub_principal {s : Finset κ} {k : κ → ℕ} (v : ∀ j, Fin (k j) → E)
    {c : κ → E → F →L[ℂ] G} (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) {N : ℕ}
    (hN : ∀ j ∈ s, k j ≤ N) : IsSymbol 1 0 ((N : ℝ) - 1)
      fun z ↦ diffOpSymbol s v c z - diffOpSymbol {j ∈ s | k j = N} v c z := by
  have h1 : IsSymbol 1 0 ((N : ℝ) - 1) (diffOpSymbol {j ∈ s | ¬k j = N} v c) := by
    refine isSymbol_diffOpSymbol v (fun j hj ↦ hc j (Finset.mem_filter.1 hj).1)
      (fun j hj ↦ hb j (Finset.mem_filter.1 hj).1) fun j hj ↦ ?_
    obtain ⟨hj, hjN⟩ := Finset.mem_filter.1 hj
    have h2 : k j + 1 ≤ N := lt_of_le_of_ne (hN j hj) hjN
    rw [le_sub_iff_add_le]
    exact_mod_cast h2
  convert h1 using 2 with z
  exact sub_eq_iff_eq_add'.2 (Finset.sum_filter_add_sum_filter_not s (fun j ↦ k j = N) _).symm

/-- The principal part of the symbol of a differential operator is
`(2πi)^N ∑_{kⱼ = N} ⟪v_{j,1}, ξ⟫ ⋯ ⟪v_{j,N}, ξ⟫ cⱼ(x)`. -/
theorem diffOpSymbol_principal_apply {s : Finset κ} {k : κ → ℕ} (v : ∀ j, Fin (k j) → E)
    (c : κ → E → F →L[ℂ] G) (N : ℕ) (z : E × E) (u : F) :
    diffOpSymbol {j ∈ s | k j = N} v c z u
      = (2 * π * Complex.I) ^ N • ∑ j ∈ s with k j = N, (∏ i, ⟪v j i, z.2⟫) • c j z.1 u := by
  simp only [diffOpSymbol, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h2 : (2 * π * Complex.I : ℂ) ^ N = (2 * π * Complex.I) ^ k j := by
    rw [(Finset.mem_filter.1 hj).2]
  rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_prod, smul_apply, mul_smul, Complex.coe_smul]

/-- **Uniformly elliptic differential operators** with smooth coefficients whose derivatives are
bounded have elliptic symbols. The hypothesis `hell` concerns only the terms of the order `N`. -/
theorem isElliptic_diffOpSymbol {s : Finset κ} {k : κ → ℕ} (v : ∀ j, Fin (k j) → E)
    {c : κ → E → F →L[ℂ] G} (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) {N : ℕ}
    (hN : ∀ j ∈ s, k j ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ (x ξ : E) (u : F), c₀ * ‖ξ‖ ^ N * ‖u‖
      ≤ ‖∑ j ∈ s with k j = N, (∏ i, ⟪v j i, ξ⟫) • c j x u‖) :
    IsElliptic N (diffOpSymbol s v c) := by
  refine IsElliptic.of_sub ⟨c₀ * π ^ N, by positivity, 1, fun z hz u ↦ ?_⟩
    (isSymbol_diffOpSymbol_sub_principal v hc hb hN) (sub_one_lt _)
  have h2 : ‖(2 * π * Complex.I : ℂ) ^ N‖ = (2 * π) ^ N := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have h3 : bracket z.2 ≤ 2 * ‖z.2‖ := by linarith [bracket_le_one_add z.2]
  rw [diffOpSymbol_principal_apply, norm_smul, h2, Real.rpow_natCast]
  calc c₀ * π ^ N * bracket z.2 ^ N * ‖u‖ ≤ c₀ * π ^ N * (2 * ‖z.2‖) ^ N * ‖u‖ := by
        have := bracket_pos z.2
        gcongr
    _ = (2 * π) ^ N * (c₀ * ‖z.2‖ ^ N * ‖u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hell z.1 z.2 u) (by positivity)

/-! ### Elliptic regularity -/

section Regularity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Elliptic regularity for differential operators** with scalar coefficients: if `u ∈ H^t` and
`∑ⱼ cⱼ ∂^{vⱼ} u ∈ H^s` for a uniformly elliptic operator of order `N`, then `u ∈ H^{s+N}`. -/
theorem memSobolev_of_diffOp {s : Finset κ} {k : κ → ℕ} (v : ∀ j, Fin (k j) → E)
    {c : κ → E → ℂ} (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) {N : ℕ}
    (hN : ∀ j ∈ s, k j ≤ N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ x ξ : E, c₀ * ‖ξ‖ ^ N ≤ ‖∑ j ∈ s with k j = N, (∏ i, ⟪v j i, ξ⟫) • c j x‖)
    {r t : ℝ} {u : 𝓢'(E, F)} (hu : MemSobolev t 2 u)
    (hPu : MemSobolev r 2 (∑ j ∈ s, smulLeftCLM F (c j) (∂^{v j} u))) :
    MemSobolev (r + N) 2 u := by
  have hc' (j) (hj : j ∈ s) := contDiff_smul_id (F := F) (hc j hj)
  have hb' (j) (hj : j ∈ s) := exists_norm_iteratedFDeriv_smul_id_le (F := F) (hc j hj) (hb j hj)
  have ha : IsSymbol 1 0 N (diffOpSymbol s v fun j x ↦ c j x • ContinuousLinearMap.id ℂ F) :=
    isSymbol_diffOpSymbol v hc' hb' fun j hj ↦ by exact_mod_cast hN j hj
  refine (isElliptic_diffOpSymbol v hc' hb' hN hc₀ fun x ξ w ↦ ?_).memSobolev ha hu ?_
  · have h1 : ∑ j ∈ s with k j = N, (∏ i, ⟪v j i, ξ⟫) • (c j x • ContinuousLinearMap.id ℂ F) w
        = (∑ j ∈ s with k j = N, (∏ i, ⟪v j i, ξ⟫) • c j x) • w := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_assoc _ _ _).symm
    rw [h1, norm_smul]
    exact mul_le_mul_of_nonneg_right (hell x ξ) (norm_nonneg w)
  · rwa [pseudodiffOpDistrib_diffOpSymbol v hc hb]

/-- If `u ∈ H^t` for some `t` and `Δ u ∈ H^s`, then `u ∈ H^{s+2}`. -/
theorem memSobolev_add_two_of_laplacian_of_memSobolev {s t : ℝ} {u : 𝓢'(E, F)}
    (hu : MemSobolev t 2 u) (hΔ : MemSobolev s 2 (Δ u)) : MemSobolev (s + 2) 2 u := by
  let e := stdOrthonormalBasis ℝ E
  have h1 : Δ u = ∑ j ∈ Finset.univ, smulLeftCLM F (fun _ : E ↦ (1 : ℂ)) (∂^{![e j, e j]} u) := by
    rw [laplacian_eq_sum e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smulLeftCLM_const, one_smul]
    rfl
  rw [h1] at hΔ
  have h2 := memSobolev_of_diffOp (s := Finset.univ) (k := fun _ ↦ 2) (N := 2)
    (fun j ↦ ![e j, e j]) (c := fun _ _ ↦ 1) (fun _ _ ↦ contDiff_const) (fun _ _ n ↦ ?_)
    (fun _ _ ↦ le_rfl) one_pos (fun x ξ ↦ ?_) hu hΔ
  · exact_mod_cast h2
  · refine ⟨1, fun x ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [iteratedFDeriv_const_of_ne hn.ne']
  · have h3 : ∑ j, ⟪e j, ξ⟫ ^ 2 = ‖ξ‖ ^ 2 := e.sum_sq_inner_right ξ
    have h4 : ∑ j with (fun _ ↦ 2) j = 2, (∏ i, ⟪![e j, e j] i, ξ⟫) • (1 : ℂ)
        = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h3, Finset.filter_true_of_mem fun _ _ ↦ rfl, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.prod_univ_two, sq]
    rw [one_mul]
    refine le_of_eq (Eq.trans ?_ (congrArg norm h4).symm)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

end Regularity

end PDEResLib
