import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.OscillatoryParameters

/-!
# Double symbols

A double symbol of order `m` is a function `A(x, ξ; y, η)` which behaves like a symbol of order `m`
in `(x, ξ)` and like an amplitude in `(y, η)`. The main theorem states that

`(x, ξ) ↦ ∬ e^{−2πi y·η} A(x, ξ; y, η) dy dη`

is then a symbol of order `m`. The functions `a(x, ξ + η) b(x + y, ξ)` and `a(x + y, ξ + η)`, which
define the symbols of products and adjoints, are double symbols.

## Main definitions

* `doubleSeminorm`: the seminorms `‖v_x‖ + ‖v_y‖ + min(1, ⟨q⟩/⟨ξ⟩) (‖v_ξ‖ + ‖v_η‖)`, where
  `q = (y, η)`.
* `IsDoubleSymbol m A`: families of double symbols of order `m`.

## Main results

* `IsDoubleSymbol.isSymbolFamily_oscIntegral`: the oscillatory integral is a symbol of order `m`.
* `isDoubleSymbol_comp`: the functions `a(x + αy, ξ + βη)` are double symbols.

## Implementation notes

The factor `min(1, ⟨q⟩/⟨ξ⟩)` records that a derivative in `ξ` or `η` gains the power `⟨ξ⟩⁻¹`, at the
price of one power of `⟨q⟩`, and that it is bounded in any case.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace PDEResLib

variable {ι κ E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {m : ℝ}

/-- The factor `min(1, ⟨q⟩/⟨ξ⟩)` at the point `(x, ξ; q)`. -/
def gainFactor (z : (E × E) × (E × E)) : ℝ :=
  min 1 (pairBracket z.2 / bracket z.1.2)

omit [InnerProductSpace ℝ E] in
/-- The factor is nonnegative. -/
theorem gainFactor_nonneg (z : (E × E) × (E × E)) : 0 ≤ gainFactor z :=
  le_min zero_le_one (div_pos (pairBracket_pos _) (bracket_pos _)).le

omit [InnerProductSpace ℝ E] in
/-- The factor is at most `1`. -/
theorem gainFactor_le_one (z : (E × E) × (E × E)) : gainFactor z ≤ 1 :=
  min_le_left _ _

omit [InnerProductSpace ℝ E] in
/-- The factor is at most `⟨q⟩ ⟨ξ⟩⁻¹`. -/
theorem gainFactor_le (z : (E × E) × (E × E)) :
    gainFactor z ≤ pairBracket z.2 * (bracket z.1.2)⁻¹ :=
  min_le_right _ _

omit [InnerProductSpace ℝ E] in
/-- The factor is at least `⟨ξ⟩⁻¹`. -/
theorem inv_bracket_le_gainFactor (z : (E × E) × (E × E)) :
    (bracket z.1.2)⁻¹ ≤ gainFactor z :=
  le_min (inv_le_one_of_one_le₀ (one_le_bracket _))
    (le_mul_of_one_le_left (inv_nonneg.2 (bracket_pos _).le) (one_le_pairBracket _))

/-- The seminorm `‖v_x‖ + ‖v_y‖ + min(1, ⟨q⟩/⟨ξ⟩) (‖v_ξ‖ + ‖v_η‖)` at the point `(x, ξ; q)`. -/
def doubleSeminorm (z : (E × E) × (E × E)) : Seminorm ℝ ((E × E) × (E × E)) :=
  (phaseSeminorm 1 (gainFactor z)).comp (LinearMap.fst ℝ (E × E) (E × E))
    + (phaseSeminorm 1 (gainFactor z)).comp (LinearMap.snd ℝ (E × E) (E × E))

/-- The value of `doubleSeminorm`. -/
theorem doubleSeminorm_apply (z v : (E × E) × (E × E)) :
    doubleSeminorm z v = ‖v.1.1‖ + gainFactor z * ‖v.1.2‖
      + (‖v.2.1‖ + gainFactor z * ‖v.2.2‖) := by
  change phaseSeminorm 1 (gainFactor z) v.1 + phaseSeminorm 1 (gainFactor z) v.2 = _
  rw [phaseSeminorm_apply zero_le_one (gainFactor_nonneg z),
    phaseSeminorm_apply zero_le_one (gainFactor_nonneg z), one_mul, one_mul]

/-- The seminorms are bounded by the norm. -/
theorem doubleSeminorm_le (z v : (E × E) × (E × E)) : doubleSeminorm z v ≤ 4 * ‖v‖ := by
  rw [doubleSeminorm_apply]
  have h0 (x : E) : gainFactor z * ‖x‖ ≤ ‖x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (gainFactor_le_one z)
  linarith [h0 v.1.2, h0 v.2.2, norm_fst_le v, norm_snd_le v, norm_fst_le v.1, norm_snd_le v.1,
    norm_fst_le v.2, norm_snd_le v.2]

/-- A family of double symbols of order `m`: with a common exponent `M`, the weight is
`⟨ξ⟩^m ⟨q⟩^M`. -/
def IsDoubleSymbol (m : ℝ) (A : ι → (E × E) × (E × E) → F) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ HasSymbolBounds (fun z ↦ bracket z.1.2 ^ m * pairBracket z.2 ^ M)
    doubleSeminorm A

omit [InnerProductSpace ℝ E] in
/-- The weights are nonnegative. -/
theorem doubleWeight_nonneg (m M : ℝ) (z : (E × E) × (E × E)) :
    0 ≤ bracket z.1.2 ^ m * pairBracket z.2 ^ M :=
  mul_nonneg (bracket_rpow_nonneg _ _) (pairBracket_rpow_nonneg _ _)

/-- Larger exponents `M` give larger weights. -/
private theorem HasSymbolBounds.mono_exponent {M M' : ℝ} {A : ι → (E × E) × (E × E) → F}
    (h : M ≤ M') (hA : HasSymbolBounds (fun z ↦ bracket z.1.2 ^ m * pairBracket z.2 ^ M)
      doubleSeminorm A) :
    HasSymbolBounds (fun z ↦ bracket z.1.2 ^ m * pairBracket z.2 ^ M') doubleSeminorm A :=
  hA.mono_weight (doubleWeight_nonneg m M) (A := 1) fun z ↦ by
    have := bracket_rpow_nonneg z.1.2 m
    rw [one_mul]
    gcongr
    exact one_le_pairBracket _

namespace IsDoubleSymbol

variable {A A' : ι → (E × E) × (E × E) → F}

/-- Double symbols are smooth. -/
theorem contDiff (hA : IsDoubleSymbol m A) (i : ι) : ContDiff ℝ ∞ (A i) :=
  hA.choose_spec.2.contDiff i

/-- Reindexing of families. -/
theorem reindex (hA : IsDoubleSymbol m A) (e : κ → ι) : IsDoubleSymbol m fun k ↦ A (e k) :=
  hA.imp fun _ h ↦ ⟨h.1, h.2.reindex e⟩

/-- The zero function is a double symbol. -/
protected theorem zero : IsDoubleSymbol m fun (_ : ι) (_ : (E × E) × (E × E)) ↦ (0 : F) :=
  ⟨0, le_rfl, HasSymbolBounds.zero⟩

/-- Sums of double symbols. -/
protected theorem add (hA : IsDoubleSymbol m A) (hA' : IsDoubleSymbol m A') :
    IsDoubleSymbol m fun i z ↦ A i z + A' i z := by
  obtain ⟨M, hM, h⟩ := hA
  obtain ⟨M', hM', h'⟩ := hA'
  exact ⟨max M M', hM.trans (le_max_left _ _),
    (h.mono_exponent (le_max_left _ _)).add (h'.mono_exponent (le_max_right _ _))⟩

/-- Finite sums of double symbols. -/
protected theorem sum {s : Finset κ} {A : κ → ι → (E × E) × (E × E) → F}
    (hA : ∀ k ∈ s, IsDoubleSymbol m (A k)) : IsDoubleSymbol m fun i z ↦ ∑ k ∈ s, A k i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDoubleSymbol.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hA k (by simp)).add (ih fun j hj ↦ hA j (by simp [hj]))

/-- Continuous linear maps of the values. -/
theorem clm_comp (L : F →L[ℝ] G) (hA : IsDoubleSymbol m A) :
    IsDoubleSymbol m fun i z ↦ L (A i z) :=
  hA.imp fun M h ↦ ⟨h.1, h.2.clm_comp L (doubleWeight_nonneg m M)⟩

/-- Bilinear expressions in double symbols; the orders add. -/
theorem bilinear {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {m' : ℝ}
    {A' : ι → (E × E) × (E × E) → F'} (B : F →L[ℝ] F' →L[ℝ] G) (hA : IsDoubleSymbol m A)
    (hA' : IsDoubleSymbol m' A') : IsDoubleSymbol (m + m') fun i z ↦ B (A i z) (A' i z) := by
  obtain ⟨M, hM, h⟩ := hA
  obtain ⟨M', hM', h'⟩ := hA'
  refine ⟨M + M', add_nonneg hM hM', ?_⟩
  have h1 := h.bilinear B h' (doubleWeight_nonneg m M) (doubleWeight_nonneg m' M')
  convert h1 using 2 with z
  rw [Real.rpow_add (bracket_pos _), Real.rpow_add (pairBracket_pos _)]
  ring

/-- A derivative in the variable `y` keeps the order. -/
theorem fderiv_fst (hA : IsDoubleSymbol m A) (u : E) :
    IsDoubleSymbol m fun i z ↦ fderiv ℝ (A i) z (0, (u, 0)) := by
  obtain ⟨M, hM, h⟩ := hA
  refine ⟨M, hM, (h.fderiv_apply (doubleWeight_nonneg m M) (fun _ ↦ (0, (u, 0)))
    (r := fun _ ↦ ‖u‖) fun _ z ↦ ?_).mono_weight
    (fun z ↦ mul_nonneg (doubleWeight_nonneg m M z) (norm_nonneg u)) (A := ‖u‖)
    fun z ↦ (mul_comm _ _).le⟩
  simp [doubleSeminorm_apply]

/-- A derivative in the variable `η` lowers the order by one. -/
theorem fderiv_snd (hA : IsDoubleSymbol m A) (u : E) :
    IsDoubleSymbol (m - 1) fun i z ↦ fderiv ℝ (A i) z (0, (0, u)) := by
  obtain ⟨M, hM, h⟩ := hA
  refine ⟨M + 1, by positivity, (h.fderiv_apply (doubleWeight_nonneg m M) (fun _ ↦ (0, (0, u)))
    (r := fun z ↦ gainFactor z * ‖u‖) fun _ z ↦ ?_).mono_weight
    (fun z ↦ mul_nonneg (doubleWeight_nonneg m M z)
      (mul_nonneg (gainFactor_nonneg z) (norm_nonneg u))) (A := ‖u‖) fun z ↦ ?_⟩
  · simp [doubleSeminorm_apply]
  · have h1 := gainFactor_le z
    have h2 := doubleWeight_nonneg m M z
    rw [Real.rpow_sub_one (bracket_pos _).ne', Real.rpow_add_one (pairBracket_pos _).ne']
    calc bracket z.1.2 ^ m * pairBracket z.2 ^ M * (gainFactor z * ‖u‖)
        ≤ bracket z.1.2 ^ m * pairBracket z.2 ^ M
          * (pairBracket z.2 * (bracket z.1.2)⁻¹ * ‖u‖) := by gcongr
      _ = _ := by ring

/-- The functions `A(x, ξ; y, tη)`, for `0 ≤ t ≤ 1`, are double symbols with uniform bounds. -/
theorem comp_smul_snd (hA : IsDoubleSymbol m A) : IsDoubleSymbol m
    fun (k : ι × Set.Icc (0 : ℝ) 1) z ↦ A k.1 (z.1, (z.2.1, (k.2 : ℝ) • z.2.2)) := by
  obtain ⟨M, hM, h⟩ := hA
  let L (t : ℝ) : (E × E) × (E × E) →L[ℝ] (E × E) × (E × E) :=
    (ContinuousLinearMap.id ℝ (E × E)).prodMap
      ((ContinuousLinearMap.id ℝ E).prodMap (t • ContinuousLinearMap.id ℝ E))
  have hL (t : ℝ) (z : (E × E) × (E × E)) : L t z = (z.1, (z.2.1, t • z.2.2)) := rfl
  have hq (t : Set.Icc (0 : ℝ) 1) (q : E × E) :
      pairBracket (q.1, (t : ℝ) • q.2) ≤ pairBracket q := by
    refine abs_le_of_sq_le_sq' ?_ (pairBracket_pos _).le |>.2
    rw [pairBracket_sq, pairBracket_sq, norm_smul, Real.norm_of_nonneg t.property.1, mul_pow]
    have h1 : (t : ℝ) ^ 2 ≤ 1 := pow_le_one₀ t.property.1 t.property.2
    nlinarith [sq_nonneg ‖q.2‖]
  refine ⟨M, hM, (h.reindex Prod.fst).comp_clm (doubleWeight_nonneg m M)
    (fun k : ι × Set.Icc (0 : ℝ) 1 ↦ L k.2) (A := 1) (fun k z ↦ ?_) zero_le_one fun k z v ↦ ?_⟩
  · have := bracket_rpow_nonneg z.1.2 m
    have := (pairBracket_pos (z.2.1, (k.2 : ℝ) • z.2.2)).le
    simp only [hL, one_mul]
    gcongr
    exact hq _ _
  · have h1 : gainFactor (L k.2 z) ≤ gainFactor z := by
      have := (bracket_pos z.1.2).le
      simp only [gainFactor, hL]
      gcongr
      exact hq _ _
    have h2 : ‖(k.2 : ℝ) • v.2.2‖ ≤ ‖v.2.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg k.2.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) k.2.property.2
    have h3 := gainFactor_nonneg z
    have h4 := gainFactor_nonneg (L k.2 z)
    rw [one_mul, doubleSeminorm_apply, doubleSeminorm_apply]
    simp only [hL] at h1 h4 ⊢
    gcongr

/-- A double symbol as amplitudes in `(y, η)` that depend on the parameter `(x, ξ)`. -/
theorem isParamAmplitude {A : (E × E) × (E × E) → H} (hA : IsDoubleSymbol m fun _ : Unit ↦ A) :
    ∃ M : ℝ, 0 ≤ M ∧ IsParamAmplitude (fun p : E × E ↦ bracket p.2 ^ m) M A :=
  hA.imp fun M h ↦ ⟨h.1, h.2.mono_seminorm (doubleWeight_nonneg m M) (B := 4) (by simp)
    doubleSeminorm_le⟩

/-- The derivatives of order `n` of a double symbol in the parameter `(x, ξ)` are amplitudes in
`(y, η)`, with the weights of a symbol of order `m`. -/
private theorem exists_norm_iteratedFDeriv_iteratedFDeriv_apply_le
    {A : ι → (E × E) × (E × E) → H} {M : ℝ}
    (h : HasSymbolBounds (fun z : (E × E) × (E × E) ↦ bracket z.1.2 ^ m * pairBracket z.2 ^ M)
      doubleSeminorm A) (n j : ℕ) :
    ∃ C : ℝ, ∀ (k : ι × (E × E) × (Fin n → E × E)) (q : E × E) (u : Fin j → E × E),
      ‖iteratedFDeriv ℝ j (fun q ↦ iteratedFDeriv ℝ n (A k.1) (k.2.1, q) fun l ↦ (k.2.2 l, 0)) q u‖
        ≤ C * ((bracket k.2.1.2 ^ m * ∏ l, symbolSeminorm 1 0 k.2.1 (k.2.2 l))
          * pairBracket q ^ (M + n)) * ∏ l, ‖u l‖ := by
  obtain ⟨C, hC1, hC⟩ := h.exists_bound (doubleWeight_nonneg m M) (j + n)
  refine ⟨C * 2 ^ j, fun k q u ↦ ?_⟩
  let V : Fin n → (E × E) × (E × E) := fun l ↦ (k.2.2 l, 0)
  have hs := contDiff_iteratedFDeriv_apply_const (h.contDiff k.1) V
  obtain ⟨W, hW1, hW2⟩ :=
    exists_iteratedFDeriv_iteratedFDeriv_apply_eq (h.contDiff k.1) V j (k.2.1, q)
    fun l ↦ (0, u l)
  have h1 : iteratedFDeriv ℝ j (fun q ↦ iteratedFDeriv ℝ n (A k.1) (k.2.1, q) V) q u
      = iteratedFDeriv ℝ (j + n) (A k.1) (k.2.1, q) W := by
    rw [← hW1]
    exact congrArg (fun T ↦ T u) (iteratedFDeriv_prodMk_right hs j k.2.1 q)
  have hu (l : Fin j) : doubleSeminorm (k.2.1, q) (0, u l) ≤ 2 * ‖u l‖ := by
    have h2 : gainFactor (k.2.1, q) * ‖(u l).2‖ ≤ ‖(u l).2‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (gainFactor_le_one _)
    rw [doubleSeminorm_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero, zero_add]
    linarith [norm_fst_le (u l), norm_snd_le (u l)]
  have hv (l : Fin n) : doubleSeminorm (k.2.1, q) (V l)
      ≤ pairBracket q * symbolSeminorm 1 0 k.2.1 (k.2.2 l) := by
    have h2 := gainFactor_le (k.2.1, q)
    rw [doubleSeminorm_apply, symbolSeminorm_one_zero, mul_add, ← mul_assoc]
    simp only [V, Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero, add_zero]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pairBracket q)
  have hw0 := doubleWeight_nonneg m M (k.2.1, q)
  rw [h1]
  refine (hC (j + n) le_rfl k.1 (k.2.1, q) W).trans ?_
  rw [hW2]
  calc C * (bracket k.2.1.2 ^ m * pairBracket q ^ M)
        * ((∏ l, doubleSeminorm (k.2.1, q) (0, u l)) * ∏ l, doubleSeminorm (k.2.1, q) (V l))
      ≤ C * (bracket k.2.1.2 ^ m * pairBracket q ^ M) * ((∏ l, 2 * ‖u l‖)
        * ∏ l, pairBracket q * symbolSeminorm 1 0 k.2.1 (k.2.2 l)) := by
        have h3 : 0 ≤ C * (bracket k.2.1.2 ^ m * pairBracket q ^ M) :=
          mul_nonneg (zero_le_one.trans hC1) hw0
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) h3
        · exact Finset.prod_le_prod₀ (fun l _ ↦ apply_nonneg _ _) fun l _ ↦ hu l
        · exact Finset.prod_le_prod₀ (fun l _ ↦ apply_nonneg _ _) fun l _ ↦ hv l
        · exact Finset.prod_nonneg fun l _ ↦ apply_nonneg _ _
        · exact Finset.prod_nonneg fun l _ ↦ by positivity
    _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [Real.rpow_add (pairBracket_pos q), Real.rpow_natCast]
        ring

/-- **Oscillatory integrals of double symbols are symbols** of the same order. -/
theorem isSymbolFamily_oscIntegral [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace H] {A : ι → (E × E) × (E × E) → H} (hA : IsDoubleSymbol m A) :
    IsSymbolFamily 1 0 m fun i p ↦ oscIntegral fun q ↦ A i (p, q) := by
  have hw (p : E × E) : 0 ≤ bracket p.2 ^ m := bracket_rpow_nonneg _ _
  have hwc : Continuous fun p : E × E ↦ bracket p.2 ^ m :=
    (contDiff_bracket_rpow m).continuous.comp continuous_snd
  have hP (i : ι) := (hA.reindex fun _ : Unit ↦ i).isParamAmplitude
  refine ⟨fun i ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨M, -, h⟩ := hP i
    exact h.contDiff_oscIntegral hw hwc
  obtain ⟨M, hM, h⟩ := hA
  -- The derivatives of order `n` in the parameter, with their weights.
  let B (k : ι × (E × E) × (Fin n → E × E)) (q : E × E) : H :=
    iteratedFDeriv ℝ n (A k.1) (k.2.1, q) fun j ↦ (k.2.2 j, 0)
  let c (k : ι × (E × E) × (Fin n → E × E)) : ℝ :=
    bracket k.2.1.2 ^ m * ∏ j, symbolSeminorm 1 0 k.2.1 (k.2.2 j)
  have hc (k) : 0 ≤ c k :=
    mul_nonneg (hw _) (Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _)
  have hBs (k) : ContDiff ℝ ∞ (B k) :=
    (contDiff_iteratedFDeriv_apply_const (h.contDiff k.1) _).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨C, hC0, hC⟩ := exists_norm_oscIntegral_le_mul hc hBs
    (exists_norm_iteratedFDeriv_iteratedFDeriv_apply_le h n)
  refine ⟨C, fun i p v ↦ ?_⟩
  obtain ⟨M', -, h'⟩ := hP i
  rw [h'.iteratedFDeriv_oscIntegral_apply hw hwc]
  exact (hC (i, p, v)).trans_eq (mul_assoc _ _ _).symm

end IsDoubleSymbol

/-- **Symbols give double symbols**: if `a` is a symbol of order `m`, then `a(x + αy, ξ + βη)` is a
double symbol of order `m`, for `|β| ≤ 1`. -/
theorem isDoubleSymbol_comp {a : ι → E × E → F} (ha : IsSymbolFamily 1 0 m a) (α : ℝ) {β : ℝ}
    (hβ : |β| ≤ 1) : IsDoubleSymbol m
      fun i (z : (E × E) × (E × E)) ↦ a i (z.1.1 + α • z.2.1, z.1.2 + β • z.2.2) := by
  let L : (E × E) × (E × E) →L[ℝ] E × E := ContinuousLinearMap.fst ℝ (E × E) (E × E)
    + ((α • ContinuousLinearMap.id ℝ E).prodMap (β • ContinuousLinearMap.id ℝ E)).comp
      (ContinuousLinearMap.snd ℝ (E × E) (E × E))
  have hL (z : (E × E) × (E × E)) : L z = (z.1.1 + α • z.2.1, z.1.2 + β • z.2.2) := rfl
  have hη (z : (E × E) × (E × E)) : bracket (β • z.2.2) ≤ pairBracket z.2 := by
    refine le_trans ?_ (bracket_snd_le_pairBracket z.2)
    refine abs_le_of_sq_le_sq' ?_ (bracket_pos _).le |>.2
    rw [bracket_sq, bracket_sq, norm_smul]
    have h1 : ‖β‖ * ‖z.2.2‖ ≤ ‖z.2.2‖ := mul_le_of_le_one_left (norm_nonneg _) hβ
    gcongr
  have hgain (z : (E × E) × (E × E)) : (bracket (L z).2)⁻¹ ≤ 2 * gainFactor z := by
    have h1 : (bracket (L z).2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_bracket _)
    have h2 := bracket_add_rpow_le z.1.2 (β • z.2.2) (-1)
    rw [abs_neg, abs_one, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_one] at h2
    have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    have h4 : 0 < (bracket z.1.2)⁻¹ := inv_pos.2 (bracket_pos _)
    rw [gainFactor, mul_min_of_nonneg _ _ zero_le_two]
    refine le_min (by linarith) ?_
    calc (bracket (L z).2)⁻¹ ≤ 2 ^ (1 / 2 : ℝ) * (bracket z.1.2)⁻¹ * bracket (β • z.2.2) := h2
      _ ≤ 2 * (bracket z.1.2)⁻¹ * pairBracket z.2 := by
          have := (bracket_pos (β • z.2.2)).le
          gcongr
          exact hη z
      _ = 2 * (pairBracket z.2 / bracket z.1.2) := by ring
  refine ⟨|m|, abs_nonneg m, ha.comp_clm (fun z ↦ bracket_rpow_nonneg _ _) (fun _ ↦ L)
    (A := 2 ^ (|m| / 2)) (B := 2 + |α|) (fun _ z ↦ ?_) (by positivity) fun _ z v ↦ ?_⟩
  · refine (bracket_add_rpow_le z.1.2 (β • z.2.2) m).trans ?_
    have h1 := bracket_rpow_nonneg z.1.2 m
    have h2 := (bracket_pos (β • z.2.2)).le
    rw [mul_assoc]
    gcongr
    exact hη z
  · rw [symbolSeminorm_one_zero, doubleSeminorm_apply]
    simp only [hL v]
    have h1 : ‖v.1.1 + α • v.2.1‖ ≤ ‖v.1.1‖ + |α| * ‖v.2.1‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    have h2 : ‖v.1.2 + β • v.2.2‖ ≤ ‖v.1.2‖ + ‖v.2.2‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hβ
    have h3 := gainFactor_nonneg z
    have h4 : (bracket (L z).2)⁻¹ * ‖v.1.2 + β • v.2.2‖
        ≤ 2 * gainFactor z * (‖v.1.2‖ + ‖v.2.2‖) := by
      gcongr
      exact hgain z
    have h5 : 0 ≤ gainFactor z * (‖v.1.2‖ + ‖v.2.2‖) := by positivity
    nlinarith [norm_nonneg v.1.1, norm_nonneg v.2.1, abs_nonneg α,
      mul_nonneg (abs_nonneg α) (norm_nonneg v.1.1), mul_nonneg (abs_nonneg α) h5]

end PDEResLib
