import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Uniqueness
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Elliptic.Basic

/-!
# Parametrices of elliptic operators

An elliptic pseudodifferential operator `Op(a)` has an inverse up to smoothing operators. For an
elliptic symbol `a` of order `m` there is a symbol `b` of order `−m` with `b # a − 1` smoothing. If
the spaces of values have the same dimension, then also `a # b − 1` is smoothing.

## Main results

* `exists_inverse_one_sub`: for a symbol `r` of order `−1` the symbol `1 − r` has an inverse up to
  smoothing symbols, the asymptotic sum of the powers of `r`.
* `IsElliptic.exists_leftParametrix`: **the left parametrix**.
* `IsElliptic.exists_parametrix`: **the two-sided parametrix**.

## Implementation notes

The first approximation is the pointwise inverse `b₀` for large `ξ`. Then `b₀ # a = 1 − r` with a
symbol `r` of order `−1`, and `b = s # b₀` with the asymptotic sum `s ∼ ∑ₖ r # ⋯ # r`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 18.1.9 and Section 18.1.
-/

open Filter
open scoped ContDiff SchwartzMap

noncomputable section

namespace PDEResLib

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The Neumann series -/

section Neumann

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The powers `r # ⋯ # r` of a symbol. -/
private def symbolPow (r : E × E → F →L[ℂ] F) : ℕ → E × E → F →L[ℂ] F
  | 0 => fun _ ↦ ContinuousLinearMap.id ℂ F
  | n + 1 => symbolComp (symbolPow r n) r

variable [CompleteSpace F] {r : E × E → F →L[ℂ] F}

/-- The powers of a symbol of order `−1`. -/
private theorem IsSymbol.symbolPow (hr : IsSymbol 1 0 (-1) r) (n : ℕ) :
    IsSymbol 1 0 (-(n : ℝ)) (symbolPow r n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, neg_zero]
    exact isSymbol_const _
  | succ n ih =>
    have h := ih.symbolComp hr
    rwa [show -(n : ℝ) + -1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring] at h

/-- The operators of the powers. -/
private theorem pseudodiffOp_symbolPow (hr : IsSymbol 1 0 (-1) r) (n : ℕ) :
    pseudodiffOp (symbolPow r n) = pseudodiffOp r ^ n := by
  induction n with
  | zero => exact pseudodiffOp_id
  | succ n ih =>
    rw [pow_succ, ← ih]
    exact (pseudodiffOp_comp (hr.symbolPow n) hr).symm

/-- **The inverse of `1 − r`**: for a symbol `r` of order `−1` there is a symbol `s` of order `0`
such that `s # (1 − r) − 1` and `(1 − r) # s − 1` are smoothing. -/
theorem exists_inverse_one_sub (hr : IsSymbol 1 0 (-1) r) :
    ∃ s : E × E → F →L[ℂ] F, IsSymbol 1 0 0 s ∧
      IsSmoothingSymbol (fun z ↦ symbolComp s (fun z ↦ ContinuousLinearMap.id ℂ F - r z) z
        - ContinuousLinearMap.id ℂ F) ∧
      IsSmoothingSymbol (fun z ↦ symbolComp (fun z ↦ ContinuousLinearMap.id ℂ F - r z) s z
        - ContinuousLinearMap.id ℂ F) := by
  let I : E × E → F →L[ℂ] F := fun _ ↦ ContinuousLinearMap.id ℂ F
  have hI : IsSymbol 1 0 0 I := isSymbol_const _
  let q : E × E → F →L[ℂ] F := fun z ↦ I z - r z
  have hr0 : IsSymbol 1 0 0 r := hr.mono (by norm_num)
  have hq : IsSymbol 1 0 0 q := hI.sub hr0
  obtain ⟨s, hs⟩ := exists_isAsymptoticSum (ρ := 1) (δ := 0) (m := fun n : ℕ ↦ -(n : ℝ))
    (a := symbolPow r) le_rfl le_rfl (fun i j h ↦ neg_le_neg (by exact_mod_cast h))
    (tendsto_neg_atBot_iff.2 tendsto_natCast_atTop_atTop) hr.symbolPow
  have hs0 : IsSymbol 1 0 0 s := by simpa using hs.isSymbol
  let A := pseudodiffOp r
  have hOpq : pseudodiffOp q = 1 - A := by
    rw [pseudodiffOp_sub hI hr0, pseudodiffOp_id]
    rfl
  -- The remainder after `N` terms of the series.
  let e : ℕ → E × E → F →L[ℂ] F := fun N z ↦ s z - ∑ j ∈ Finset.range N, symbolPow r j z
  have he (N : ℕ) : IsSymbol 1 0 (-(N : ℝ)) (e N) := hs N
  have hpow0 (N : ℕ) : IsSymbol 1 0 0 (symbolPow r N) := (hr.symbolPow N).mono (by simp)
  have hOps (N : ℕ) : pseudodiffOp s = pseudodiffOp (e N) + ∑ j ∈ Finset.range N, A ^ j := by
    have h1 := pseudodiffOp_sub hs0 (IsSymbol.sum fun j (_ : j ∈ Finset.range N) ↦ hpow0 j)
    rw [pseudodiffOp_sum fun j _ ↦ hpow0 j,
      Finset.sum_congr rfl fun j _ ↦ pseudodiffOp_symbolPow hr j] at h1
    exact (sub_eq_iff_eq_add.1 h1.symm)
  -- A symbol of order `0` whose operator is given for every `N` by a symbol of order `−N`.
  have hsm {k : E × E → F →L[ℂ] F} (hk : IsSymbol 1 0 0 k)
      (h : ∀ N : ℕ, ∃ k', IsSymbol 1 0 (-(N : ℝ)) k' ∧ pseudodiffOp k = pseudodiffOp k') :
      IsSmoothingSymbol k := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    obtain ⟨k', hk', hkk'⟩ := h N
    rw [hk.eq_of_pseudodiffOp_eq hk' hkk']
    exact hk'.mono (by linarith)
  refine ⟨s, hs0, hsm ?_ fun N ↦ ⟨fun z ↦ symbolComp (e N) q z - symbolPow r N z, ?_, ?_⟩,
    hsm ?_ fun N ↦ ⟨fun z ↦ symbolComp q (e N) z - symbolPow r N z, ?_, ?_⟩⟩
  · simpa using (hs0.symbolComp hq).sub (by simpa using hI)
  · have h1 := (he N).symbolComp hq
    rw [add_zero] at h1
    exact h1.sub (hr.symbolPow N)
  · have h1 := (hs0.symbolComp hq)
    have h2 := (he N).symbolComp hq
    rw [add_zero] at h1 h2
    refine (pseudodiffOp_sub h1 hI).trans (Eq.trans ?_ (pseudodiffOp_sub h2 (hr.symbolPow N)).symm)
    rw [← pseudodiffOp_comp hs0 hq, ← pseudodiffOp_comp (he N) hq, hOpq, hOps N, pseudodiffOp_id,
      pseudodiffOp_symbolPow hr]
    change (pseudodiffOp (e N) + ∑ j ∈ Finset.range N, A ^ j) * (1 - A) - 1
      = pseudodiffOp (e N) * (1 - A) - A ^ N
    rw [add_mul, geom_sum_mul_neg]
    abel
  · simpa using (hq.symbolComp hs0).sub (by simpa using hI)
  · have h1 := hq.symbolComp (he N)
    rw [zero_add] at h1
    exact h1.sub (hr.symbolPow N)
  · have h1 := (hq.symbolComp hs0)
    have h2 := hq.symbolComp (he N)
    rw [zero_add] at h1 h2
    refine (pseudodiffOp_sub h1 hI).trans (Eq.trans ?_ (pseudodiffOp_sub h2 (hr.symbolPow N)).symm)
    rw [← pseudodiffOp_comp hq hs0, ← pseudodiffOp_comp hq (he N), hOpq, hOps N, pseudodiffOp_id,
      pseudodiffOp_symbolPow hr]
    change (1 - A) * (pseudodiffOp (e N) + ∑ j ∈ Finset.range N, A ^ j) - 1
      = (1 - A) * pseudodiffOp (e N) - A ^ N
    rw [mul_add, mul_neg_geom_sum]
    abel

end Neumann

/-! ### Parametrices -/

section Parametrix

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [CompleteSpace F] [CompleteSpace G] {m : ℝ} {a : E × E → F →L[ℂ] G}

omit [CompleteSpace G] in
/-- If `b a = 1` for large `ξ`, then `1 − b # a` has order `−1`. -/
private theorem isSymbol_id_sub_symbolComp {b : E × E → G →L[ℂ] F} (ha : IsSymbol 1 0 m a)
    (hb : IsSymbol 1 0 (-m) b) {R : ℝ}
    (h : ∀ z : E × E, R ≤ ‖z.2‖ → b z ∘L a z = ContinuousLinearMap.id ℂ F) :
    IsSymbol 1 0 (-1) fun z ↦ ContinuousLinearMap.id ℂ F - symbolComp b a z := by
  have h0 : -m + m = 0 := neg_add_cancel m
  have h1 : IsSymbol 1 0 0 fun z ↦ b z ∘L a z := h0 ▸ hb.bilinear (compBilin F G F) ha
  have h2 : IsSmoothingSymbol fun z ↦ ContinuousLinearMap.id ℂ F - b z ∘L a z :=
    ((isSymbol_const _).sub h1).isSmoothingSymbol_of_eq_zero fun z hz ↦ by rw [h z hz, sub_self]
  have h3 := hb.symbolComp_sub_mul ha
  rw [h0, zero_sub] at h3
  convert (h2 (-1)).sub h3 using 2 with z
  abel

/-- The operator with the symbol `b # a − 1`, if the orders of `a` and `b` have the sum `0`. -/
private theorem pseudodiffOp_symbolComp_sub_id {m₁ m₂ : ℝ} {b : E × E → G →L[ℂ] F}
    (hb : IsSymbol 1 0 m₁ b) (ha : IsSymbol 1 0 m₂ a) (hm : m₁ + m₂ = 0) :
    pseudodiffOp (fun z ↦ symbolComp b a z - ContinuousLinearMap.id ℂ F)
      = pseudodiffOp b ∘L pseudodiffOp a - ContinuousLinearMap.id ℂ 𝓢(E, F) := by
  have h : IsSymbol 1 0 0 (symbolComp b a) := hm ▸ hb.symbolComp ha
  exact (pseudodiffOp_sub h (isSymbol_const _)).trans
    (congrArg₂ (· - ·) (pseudodiffOp_comp hb ha).symm pseudodiffOp_id)

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

/-- **The left parametrix**: for an elliptic symbol `a` of order `m` there is a symbol `b` of order
`−m` such that `b # a − 1` is smoothing. -/
theorem IsElliptic.exists_leftParametrix (h : IsElliptic m a) (ha : IsSymbol 1 0 m a) :
    ∃ b : E × E → G →L[ℂ] F, IsSymbol 1 0 (-m) b ∧
      IsSmoothingSymbol fun z ↦ symbolComp b a z - ContinuousLinearMap.id ℂ F := by
  obtain ⟨b₀, hb₀, R, hR⟩ := h.exists_leftInverse ha
  obtain ⟨s, hs, hs1, -⟩ := exists_inverse_one_sub (isSymbol_id_sub_symbolComp ha hb₀ hR)
  simp only [sub_sub_cancel] at hs1
  refine ⟨symbolComp s b₀, by simpa using hs.symbolComp hb₀, ?_⟩
  rw [symbolComp_assoc hs hb₀ ha]
  exact hs1

/-- **The parametrix**: if the spaces of values have the same dimension, then for an elliptic symbol
`a` of order `m` there is a symbol `b` of order `−m` such that `b # a − 1` and `a # b − 1` are
smoothing. -/
theorem IsElliptic.exists_parametrix (h : IsElliptic m a) (ha : IsSymbol 1 0 m a)
    (hFG : Module.finrank ℂ F = Module.finrank ℂ G) :
    ∃ b : E × E → G →L[ℂ] F, IsSymbol 1 0 (-m) b ∧
      IsSmoothingSymbol (fun z ↦ symbolComp b a z - ContinuousLinearMap.id ℂ F) ∧
      IsSmoothingSymbol fun z ↦ symbolComp a b z - ContinuousLinearMap.id ℂ G := by
  obtain ⟨b₀, hb₀, R, hR⟩ := h.exists_leftInverse ha
  obtain ⟨b, hb, hba⟩ := h.exists_leftParametrix ha
  -- The right parametrix `b' = b₀ # s`.
  have hR' (z : E × E) (hz : R ≤ ‖z.2‖) : a z ∘L b₀ z = ContinuousLinearMap.id ℂ G := by
    have h1 (u : F) : b₀ z (a z u) = u := congrArg (fun T ↦ T u) (hR z hz)
    have hinj : Function.Injective (a z).toLinearMap := Function.LeftInverse.injective h1
    ext w
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFG).1 hinj w
    exact congrArg (a z) (h1 u)
  have hb₀' : IsSymbol 1 0 (- -m) a := by rwa [neg_neg]
  obtain ⟨s, hs, -, hs1⟩ := exists_inverse_one_sub (isSymbol_id_sub_symbolComp hb₀ hb₀' hR')
  simp only [sub_sub_cancel] at hs1
  let b' := symbolComp b₀ s
  have hb' : IsSymbol 1 0 (-m) b' := by simpa using hb₀.symbolComp hs
  have hab' : IsSmoothingSymbol fun z ↦ symbolComp a b' z - ContinuousLinearMap.id ℂ G := by
    rw [← symbolComp_assoc ha hb₀ hs]
    exact hs1
  -- The left and the right parametrix differ by a smoothing symbol.
  have hdiff : IsSmoothingSymbol fun z ↦ b z - b' z := by
    have h1 := (hba.symbolComp_right hb')
    have h2 := IsSmoothingSymbol.symbolComp_left hb hab'
    suffices h : (fun z ↦ b z - b' z) = fun z ↦
        symbolComp (fun z ↦ symbolComp b a z - ContinuousLinearMap.id ℂ F) b' z
          - symbolComp b (fun z ↦ symbolComp a b' z - ContinuousLinearMap.id ℂ G) z from
      h ▸ fun t ↦ (h1 t).sub (h2 t)
    refine (hb.sub hb').eq_of_pseudodiffOp_eq ((h1 0).sub (h2 0)) ?_
    rw [pseudodiffOp_sub hb hb', pseudodiffOp_sub (h1 0) (h2 0), ← pseudodiffOp_comp (hba 0) hb',
      ← pseudodiffOp_comp hb (hab' 0), pseudodiffOp_symbolComp_sub_id hb ha (neg_add_cancel m),
      pseudodiffOp_symbolComp_sub_id ha hb' (add_neg_cancel m), ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_assoc]
    abel
  refine ⟨b, hb, hba, ?_⟩
  have h1 := IsSmoothingSymbol.symbolComp_left ha hdiff
  suffices h : (fun z ↦ symbolComp a b z - ContinuousLinearMap.id ℂ G) = fun z ↦
      symbolComp a b' z - ContinuousLinearMap.id ℂ G + symbolComp a (fun z ↦ b z - b' z) z from
    h ▸ fun t ↦ (hab' t).add (h1 t)
  have h0 : IsSymbol 1 0 0 (symbolComp a b) := by simpa using ha.symbolComp hb
  refine (h0.sub (isSymbol_const _)).eq_of_pseudodiffOp_eq ((hab' 0).add (h1 0)) ?_
  rw [pseudodiffOp_add (hab' 0) (h1 0), ← pseudodiffOp_comp ha (hdiff 0), pseudodiffOp_sub hb hb',
    pseudodiffOp_symbolComp_sub_id ha hb (add_neg_cancel m),
    pseudodiffOp_symbolComp_sub_id ha hb' (add_neg_cancel m), ContinuousLinearMap.comp_sub]
  abel

end Parametrix

end PDEResLib
