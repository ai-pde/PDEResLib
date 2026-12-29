import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Adjoint
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.AsymptoticSum
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Elliptic symbols

A symbol `a` of order `m` with values in the operators `F → G` is elliptic if
`c ⟨ξ⟩^m ‖u‖ ≤ ‖a(x, ξ) u‖` for `‖ξ‖ ≥ R`, with constants `c > 0` and `R`. In this case `a(x, ξ)` is
injective for large `ξ`. This file constructs a symbol `b` of order `−m` with `b a = 1` for large
`ξ`.

## Main definitions

* `IsElliptic m a`: ellipticity.

## Main results

* `IsSymbol.isSmoothingSymbol_of_eq_zero`: a symbol that vanishes for large `ξ` is smoothing.
* `IsElliptic.exists_leftInverse`: **the inverse of an elliptic symbol** for large `ξ`.
* `IsSymbol.exists_norm_le_mul_bracket`: a symbol of order less than `m` is small compared to
  `⟨ξ⟩^m` for large `ξ`.
* `IsElliptic.of_sub`: ellipticity depends only on the principal part of the symbol.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open scoped ContDiff

noncomputable section

namespace PDEResLib

section Vanishing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A symbol that vanishes for large `ξ` is smoothing. -/
theorem IsSymbol.isSmoothingSymbol_of_eq_zero {m R : ℝ} {a : E × E → F} (ha : IsSymbol 1 0 m a)
    (h : ∀ z : E × E, R ≤ ‖z.2‖ → a z = 0) : IsSmoothingSymbol a := by
  intro r
  let ε : ℝ := (max R 1)⁻¹
  have hR : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  convert ha.sub_highFreqCutoff le_rfl le_rfl (ε := ε) (inv_pos.2 hR) r using 2 with z
  rcases le_or_gt R ‖z.2‖ with hz | hz
  · rw [h z hz, smul_zero, sub_zero]
  · rw [highFreqCutoff_eq_zero, zero_smul, sub_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, inv_mul_le_iff₀ hR, mul_one]
    exact hz.le.trans (le_max_left _ _)

end Vanishing

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- **Ellipticity**: `c ⟨ξ⟩^m ‖u‖ ≤ ‖a(x, ξ) u‖` for `‖ξ‖ ≥ R`, with constants `c > 0` and `R`. -/
def IsElliptic [NormedSpace ℂ F] [NormedSpace ℂ G] (m : ℝ) (a : E × E → F →L[ℂ] G) : Prop :=
  ∃ c > 0, ∃ R : ℝ, ∀ z : E × E, R ≤ ‖z.2‖ → ∀ u, c * bracket z.2 ^ m * ‖u‖ ≤ ‖a z u‖

/-- A symbol of order `m' < m` is small compared to `⟨ξ⟩^m` for large `ξ`. -/
theorem IsSymbol.exists_norm_le_mul_bracket [NormedSpace ℝ F] {m m' : ℝ} {a : E × E → F}
    (ha : IsSymbol 1 0 m' a) (hm : m' < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : E × E, R ≤ ‖z.2‖ → ‖a z‖ ≤ ε * bracket z.2 ^ m := by
  obtain ⟨C, hC0, hC⟩ := ha.norm_le
  have h1 : Filter.Tendsto (fun t : ℝ ↦ C * t ^ (-(m - m'))) Filter.atTop (nhds (C * 0)) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hm)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  refine ⟨T, fun z hz ↦ (hC z).trans ?_⟩
  have h2 := hT (bracket z.2) (hz.trans (norm_le_bracket z.2))
  rw [neg_sub] at h2
  calc C * bracket z.2 ^ m' = C * bracket z.2 ^ (m' - m) * bracket z.2 ^ m := by
        rw [mul_assoc, ← Real.rpow_add (bracket_pos _), sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (bracket_rpow_nonneg _ _)

/-- Ellipticity depends only on the principal part: a symbol that differs from an elliptic symbol of
order `m` by a symbol of order less than `m` is elliptic. -/
theorem IsElliptic.of_sub [NormedSpace ℂ F] [NormedSpace ℂ G] {m m' : ℝ}
    {a p : E × E → F →L[ℂ] G} (hp : IsElliptic m p)
    (h : IsSymbol 1 0 m' fun z ↦ a z - p z) (hm : m' < m) : IsElliptic m a := by
  obtain ⟨c, hc, R, hR⟩ := hp
  obtain ⟨R', hR'⟩ := h.exists_norm_le_mul_bracket hm (half_pos hc)
  refine ⟨c / 2, half_pos hc, max R R', fun z hz u ↦ ?_⟩
  have h1 := hR z ((le_max_left _ _).trans hz) u
  have h3 := hR' z ((le_max_right _ _).trans hz)
  have h4 : ‖p z u‖ ≤ ‖a z u‖ + ‖(a z - p z) u‖ := by
    rw [sub_apply, norm_sub_rev]
    exact norm_le_norm_add_norm_sub' _ _
  have h5 := ((a z - p z).le_opNorm u).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg u))
  linarith

/-! ### The inverse for large frequencies -/

section Inverse

variable [InnerProductSpace ℂ F] [InnerProductSpace ℂ G] [FiniteDimensional ℂ F]
  [FiniteDimensional ℂ G] [CompleteSpace F] [CompleteSpace G]

/-- On a compact set of operators `T : F → G` that are bounded from below there is a smooth function
`Φ` with `Φ(T) T = 1`. -/
private theorem exists_contDiff_leftInverse {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ Φ : (F →L[ℂ] G) → G →L[ℂ] F, ContDiff ℝ ∞ Φ ∧ ∀ T : F →L[ℂ] G, ‖T‖ ≤ M →
      (∀ u, c * ‖u‖ ≤ ‖T u‖) → Φ T ∘L T = ContinuousLinearMap.id ℂ F := by
  have : ProperSpace (F →L[ℂ] G) := FiniteDimensional.proper ℂ _
  have : FiniteDimensional ℝ (F →L[ℂ] G) := FiniteDimensional.trans ℝ ℂ _
  let P : (F →L[ℂ] G) → F →L[ℂ] F := fun T ↦ ContinuousLinearMap.adjoint T ∘L T
  have hadj : ContDiff ℝ ∞ fun T : F →L[ℂ] G ↦ ContinuousLinearMap.adjoint T :=
    (adjointRCLM F G).contDiff
  have hP : ContDiff ℝ ∞ P := (compBilin F G F).isBoundedBilinearMap.contDiff.comp
    (hadj.prodMk contDiff_id)
  -- The inverse `(T* T)⁻¹ T*` is smooth on the open set `U`.
  let U : Set (F →L[ℂ] G) := {T | IsUnit (P T)}
  have hU : IsOpen U := Units.isOpen.preimage hP.continuous
  let Ψ : (F →L[ℂ] G) → G →L[ℂ] F := fun T ↦ Ring.inverse (P T) ∘L ContinuousLinearMap.adjoint T
  have hΨ (T) (hT : T ∈ U) : ContDiffAt ℝ ∞ Ψ T := by
    obtain ⟨x, hx⟩ := hT
    have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℂ] F) → F →L[ℂ] F) (P T) :=
      hx ▸ contDiffAt_ringInverse ℝ x
    exact (compBilin G F F).isBoundedBilinearMap.contDiff.contDiffAt.comp T
      ((h1.comp T hP.contDiffAt).prodMk hadj.contDiffAt)
  -- The compact set of the operators in the statement.
  let K : Set (F →L[ℂ] G) := Metric.closedBall 0 M ∩ {T | ∀ u, c * ‖u‖ ≤ ‖T u‖}
  have hK : IsCompact K := by
    refine (isCompact_closedBall 0 M).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_le continuous_const
      (ContinuousLinearMap.apply ℂ G u).continuous.norm
  have hKU : K ⊆ U := by
    rintro T ⟨-, hT⟩
    have hinj : Function.Injective (P T) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
      have h1 : ‖T u‖ ^ 2 = 0 := by
        have h2 := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T u
        rw [h2]
        change RCLike.re (inner ℂ (P T u) u) = 0
        rw [hu, inner_zero_left, map_zero]
      have h3 := hT u
      rw [pow_eq_zero_iff two_ne_zero |>.1 h1] at h3
      exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h3 hc) (norm_nonneg u))
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  -- A smooth function that is `1` on `K` and vanishes near the complement of `U`.
  obtain ⟨V, hV, hKV, hVU, -⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, -, hχV, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff hV hK.isClosed hKV
  refine ⟨fun T ↦ χ T • Ψ T, contDiff_iff_contDiffAt.2 fun T ↦ ?_, fun T hTM hT ↦ ?_⟩
  · by_cases hT : T ∈ U
    · exact hχ.contDiffAt.smul (hΨ T hT)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hT (hVU h)] with T' hT'
      have h1 : χ T' = 0 := by
        by_contra h
        exact hT' (subset_closure (hχV ▸ Function.mem_support.2 h))
      rw [h1, zero_smul]
  · have hTK : T ∈ K := ⟨mem_closedBall_zero_iff.2 hTM, hT⟩
    have h1 : χ T = 1 := (hχ1 T).1 hTK
    change (χ T • Ψ T) ∘L T = _
    rw [h1, one_smul]
    exact Ring.inverse_mul_cancel _ (hKU hTK)

/-- **The inverse of an elliptic symbol**: for an elliptic symbol `a` of order `m` there is a symbol
`b` of order `−m` with `b a = 1` for large `ξ`. -/
theorem IsElliptic.exists_leftInverse {m : ℝ} {a : E × E → F →L[ℂ] G} (ha : IsSymbol 1 0 m a)
    (h : IsElliptic m a) :
    ∃ b : E × E → G →L[ℂ] F, IsSymbol 1 0 (-m) b ∧
      ∃ R : ℝ, ∀ z : E × E, R ≤ ‖z.2‖ → b z ∘L a z = ContinuousLinearMap.id ℂ F := by
  obtain ⟨c, hc, R, hR⟩ := h
  -- The normalized symbol of order `0`.
  let a₀ : E × E → F →L[ℂ] G := fun z ↦ bracket z.2 ^ (-m) • a z
  have ha₀ : IsSymbol 1 0 0 a₀ := by
    simpa using (isSymbol_bracket_rpow (-m)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) ha
  obtain ⟨M, hM0, hM⟩ := ha₀.norm_le
  simp only [Real.rpow_zero, mul_one] at hM
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_contDiff_leftInverse (F := F) (G := G) hc M
  have : ProperSpace (F →L[ℂ] G) := FiniteDimensional.proper ℂ _
  have h1 : IsSymbol 1 0 0 fun z ↦ Φ (a₀ z) :=
    ha₀.comp_contDiffOn isOpen_univ (isCompact_closedBall 0 M) (Set.subset_univ _)
      hΦ.contDiffOn fun z ↦ mem_closedBall_zero_iff.2 (hM z)
  refine ⟨fun z ↦ bracket z.2 ^ (-m) • Φ (a₀ z), ?_, R, fun z hz ↦ ?_⟩
  · simpa using (isSymbol_bracket_rpow (-m)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h1
  · have h2 := hΦ' (a₀ z) (hM z) fun u ↦ ?_
    · rw [← h2]
      ext u
      simp only [a₀, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.map_smul_of_tower]
    · have h3 := hR z hz u
      have h4 := bracket_rpow_pos z.2 m
      simp only [a₀, smul_apply, norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      rw [Real.rpow_neg (bracket_pos _).le, ← div_eq_inv_mul, le_div_iff₀ h4]
      linarith

end Inverse

end PDEResLib
