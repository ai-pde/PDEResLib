import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Norm

/-!
# Fractional Sobolev seminorms on `ℝⁿ` in coordinates

The fractional layer of the Sobolev core measures the top-order differential `D^k u` of
`u ∈ W^{s,p}(Ω)`, `s = k + σ`, as a single multilinear map, pointwise in the Frobenius norm
(`homogeneousWspENorm`) or in the operator norm (`MemWsp`). Papers on `ℝⁿ` write
`Σ_{|α| = k} [∂^α u]_{W^{σ,p}(Ω)}` instead. For `E = EuclideanSpace ℝ (Fin n)`, this file compares
the two, with the weak partial derivatives `weakPartialDeriv μ Ω α u`
(`Sobolev/Basic/Euclidean/PartialDeriv.lean`), and with the analogous sums over ordered tuples of
directions `s : Fin k → Fin n`. No second notion of fractional Sobolev space is introduced.

## Main results

* For any family `D : E → E [×k]→L[ℝ] F` and any set `Ω`:
  `fracDiffENorm_apply_single_le` (`[D(e_s)] ≤ [|D|_Frob]`, for every `D`),
  `sum_fracDiffENorm_apply_single_le` (`Σ_s [D(e_s)] ≤ nᵏ [|D|_Frob]`), and, for `1 ≤ p` and a.e.
  strongly measurable `D`, `fracDiffENorm_toFrobenius_le_sum` (`[|D|_Frob] ≤ √(nᵏ) Σ_s [D(e_s)]`).
* The homogeneous seminorm of noninteger order `s`, `k = ⌊s⌋₊`, `σ = Int.fract s`:
  `sum_fracDiffENorm_weakPartialDeriv_le` (`Σ_{|α| = k} [∂^α u]_σ ≤ nᵏ homogeneousWspENorm`, for
  every `u`), `homogeneousWspENorm_le_sum_fracDiffENorm_weakPartialDeriv`
  (`homogeneousWspENorm ≤ √(nᵏ) nᵏ Σ_{|α| = k} [∂^α u]_σ` for `u ∈ W^{k,p}`), and the same for
  ordered tuples (`sum_fracDiffENorm_weakIteratedFDeriv_apply_single_le`,
  `homogeneousWspENorm_le_sum_fracDiffENorm_apply_single`).
* **The textbook definition of `W^{s,p}` as a theorem** (`1 ≤ p`): `memWsp_iff_weakPartialDeriv`
  (`u ∈ W^{k,p}(Ω)` and `[∂^α u]_{W^{σ,p}(Ω)} < ∞` for `|α| = k`) and `memWsp_iff_apply_single`
  (ordered tuples).

## Implementation notes

* The constants are crude (not optimized); only their dependence on `n` and `k` matters.
* Multi-indices of order `k` are the elements of `Finset.piAntidiag Finset.univ k`, as in
  `Sobolev/Basic/Euclidean/Norm.lean`.
-/

open MeasureTheory TopologicalSpace Filter Finset
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Comparison for a family of multilinear maps -/

section Family

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
  {σ : ℝ}

open FrobeniusMultilinear

/-- `[x ↦ D x (e_{s 0}, …, e_{s (k-1)})]_{W^{σ,p}(Ω)} ≤ [|D|_Frob]_{W^{σ,p}(Ω)}`, for every `D`. -/
theorem fracDiffENorm_apply_single_le (D : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] F) (s : Fin k → Fin n) :
    fracDiffENorm μ Ω p σ (fun x => D x fun m => EuclideanSpace.single (s m) 1) ≤
      fracDiffENorm μ Ω p σ (fun x => toFrobenius (D x)) := by
  by_cases hD : AEStronglyMeasurable (fracDiffQuot p σ fun x => toFrobenius (D x))
      ((μ.restrict Ω).prod (μ.restrict Ω))
  swap
  · rw [fracDiffENorm_def (g := fun x => toFrobenius (D x)),
      eLpNorm_of_not_aestronglyMeasurable hD]
    exact le_top
  have hDs : AEStronglyMeasurable (fracDiffQuot p σ fun x => D x fun m =>
      EuclideanSpace.single (s m) 1) ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) F
      fun m => EuclideanSpace.single (s m) 1).continuous.comp
        FrobeniusMultilinear.continuous_ofFrobenius).comp_aestronglyMeasurable hD
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp [fracDiffQuot_apply]
  refine (fracDiffENorm_le_mul_of_norm_sub_le (C := 1) hDs fun x y => ?_).trans_eq (one_mul _)
  rw [NNReal.coe_one, one_mul, ← toFrobenius_sub, ← sub_apply]
  exact norm_apply_single_le_norm_toFrobenius _ s

/-- `Σ_s [D(e_s)]_{W^{σ,p}(Ω)} ≤ nᵏ [|D|_Frob]_{W^{σ,p}(Ω)}` over the tuples `s : Fin k → Fin n`,
for every `D`. -/
theorem sum_fracDiffENorm_apply_single_le (D : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] F) :
    ∑ s : Fin k → Fin n, fracDiffENorm μ Ω p σ (fun x => D x fun m =>
      EuclideanSpace.single (s m) 1) ≤
      (n : ℝ≥0∞) ^ k * fracDiffENorm μ Ω p σ (fun x => toFrobenius (D x)) := by
  refine (Finset.sum_le_sum fun s _ => fracDiffENorm_apply_single_le D s).trans_eq ?_
  simp

/-- `[|D|_Frob]_{W^{σ,p}(Ω)} ≤ √(nᵏ) Σ_s [D(e_s)]_{W^{σ,p}(Ω)}` over the tuples `s : Fin k → Fin n`,
for `1 ≤ p` and `D` a.e. strongly measurable on `Ω`. -/
theorem fracDiffENorm_toFrobenius_le_sum (hp : 1 ≤ p)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] F}
    (hD : AEStronglyMeasurable D (μ.restrict Ω)) :
    fracDiffENorm μ Ω p σ (fun x => toFrobenius (D x)) ≤ ENNReal.ofReal √((n : ℝ) ^ k) *
      ∑ s : Fin k → Fin n, fracDiffENorm μ Ω p σ (fun x => D x fun m =>
        EuclideanSpace.single (s m) 1) := by
  let C : ℝ≥0 := ⟨√((n : ℝ) ^ k), Real.sqrt_nonneg _⟩
  have hC : ENNReal.ofReal √((n : ℝ) ^ k) = C := ENNReal.ofReal_eq_coe_nnreal _
  rw [hC]
  refine fracDiffENorm_le_mul_sum_of_norm_sub_le _ hp
    ((continuous_toFrobenius.comp_aestronglyMeasurable hD).fracDiffQuot _ _)
    (fun s _ => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) F
      _).continuous.comp_aestronglyMeasurable hD) fun x y => ?_
  rw [← toFrobenius_sub]
  refine (norm_toFrobenius_le_sum_norm_apply_single _).trans_eq ?_
  simp only [sub_apply]
  rfl

end Family

/-! ### The homogeneous seminorm in coordinates -/

section Homogeneous

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
  {s : ℝ} {u : EuclideanSpace ℝ (Fin n) → F}

open FrobeniusMultilinear

/-- The number of multi-indices of order `k` is at most the number `nᵏ` of tuples. -/
private theorem card_piAntidiag_le (k : ℕ) :
    #(piAntidiag (univ : Finset (Fin n)) k) ≤ n ^ k := by
  have h : piAntidiag (univ : Finset (Fin n)) k ⊆
      (univ : Finset (Fin k → Fin n)).image multiIndexOf := by
    intro α hα
    have key : ∀ j (α : Fin n → ℕ), ∑ i, α i = j → ∃ t : Fin j → Fin n, multiIndexOf t = α := by
      rintro _ α rfl
      exact exists_multiIndexOf_eq α
    obtain ⟨t, ht⟩ := key k α (mem_piAntidiag.1 hα).1
    exact mem_image.2 ⟨t, mem_univ _, ht⟩
  refine (card_le_card h).trans (card_image_le.trans_eq ?_)
  simp

/-- `[∂^α u]_{W^{σ,p}(Ω)} ≤ [|D^j u|_Frob]_{W^{σ,p}(Ω)}` for `|α| = j`, for every `u`. -/
theorem fracDiffENorm_weakPartialDeriv_le {σ : ℝ} {j : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i = j) :
    fracDiffENorm μ Ω p σ (weakPartialDeriv μ Ω α u) ≤
      fracDiffENorm μ Ω p σ (fun x => toFrobenius (weakIteratedFDeriv μ Ω j u x)) := by
  subst hα
  exact fracDiffENorm_apply_single_le _ _

/-- For noninteger `s`, `[|D^k u|_Frob]_{W^{σ,p}(Ω)}` (`k = ⌊s⌋₊`, `σ = Int.fract s`, junk-free)
is at most the homogeneous seminorm, for every `u`. -/
theorem fracDiffENorm_toFrobenius_weakIteratedFDeriv_le (hs : Int.fract s ≠ 0) :
    fracDiffENorm μ Ω p (Int.fract s)
      (fun x => toFrobenius (weakIteratedFDeriv μ Ω ⌊s⌋₊ u x)) ≤ homogeneousWspENorm μ Ω p s u := by
  by_cases h : ∃ D, HasWeakFTaylorSeriesUpTo μ Ω ⌊s⌋₊ u D
  · exact (homogeneousWspENorm_of_fract_ne_zero hs h).ge
  · rw [homogeneousWspENorm_of_not h]
    exact le_top

/-- **Partial derivatives are bounded by the homogeneous seminorm**: for noninteger `s`,
`k = ⌊s⌋₊`, `σ = Int.fract s` and every `u`,
`Σ_{|α| = k} [∂^α u]_{W^{σ,p}(Ω)} ≤ nᵏ homogeneousWspENorm μ Ω p s u`. -/
theorem sum_fracDiffENorm_weakPartialDeriv_le (hs : Int.fract s ≠ 0) :
    ∑ α ∈ piAntidiag univ ⌊s⌋₊, fracDiffENorm μ Ω p (Int.fract s) (weakPartialDeriv μ Ω α u) ≤
      (n : ℝ≥0∞) ^ ⌊s⌋₊ * homogeneousWspENorm μ Ω p s u := by
  calc ∑ α ∈ piAntidiag univ ⌊s⌋₊, fracDiffENorm μ Ω p (Int.fract s) (weakPartialDeriv μ Ω α u)
      ≤ ∑ _α ∈ piAntidiag univ ⌊s⌋₊, homogeneousWspENorm μ Ω p s u :=
        sum_le_sum fun α hα => (fracDiffENorm_weakPartialDeriv_le (mem_piAntidiag.1 hα).1).trans
          (fracDiffENorm_toFrobenius_weakIteratedFDeriv_le hs)
    _ ≤ (n : ℝ≥0∞) ^ ⌊s⌋₊ * homogeneousWspENorm μ Ω p s u := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_piAntidiag_le _

/-- **Partial derivatives are bounded by the homogeneous seminorm** (ordered tuples): for
noninteger `s` and every `u`, `Σ_s [D^k u (e_s)]_{W^{σ,p}(Ω)} ≤ nᵏ homogeneousWspENorm μ Ω p s u`
over the tuples `s : Fin k → Fin n`, `k = ⌊s⌋₊`. -/
theorem sum_fracDiffENorm_weakIteratedFDeriv_apply_single_le (hs : Int.fract s ≠ 0) :
    ∑ t : Fin ⌊s⌋₊ → Fin n, fracDiffENorm μ Ω p (Int.fract s)
      (fun x => weakIteratedFDeriv μ Ω ⌊s⌋₊ u x fun m => EuclideanSpace.single (t m) 1) ≤
      (n : ℝ≥0∞) ^ ⌊s⌋₊ * homogeneousWspENorm μ Ω p s u :=
  (sum_fracDiffENorm_apply_single_le _).trans
    (by gcongr; exact fracDiffENorm_toFrobenius_weakIteratedFDeriv_le hs)

/-- **The homogeneous seminorm is bounded by the partial derivatives** (ordered tuples): for
`1 ≤ p`, noninteger `s` and `u ∈ W^{k,p}(Ω)`, `k = ⌊s⌋₊`,
`homogeneousWspENorm μ Ω p s u ≤ √(nᵏ) Σ_s [D^k u (e_s)]_{W^{σ,p}(Ω)}`. -/
theorem homogeneousWspENorm_le_sum_fracDiffENorm_apply_single (hp : 1 ≤ p)
    (hs : Int.fract s ≠ 0) (h : MemWkp μ Ω p ⌊s⌋₊ u) :
    homogeneousWspENorm μ Ω p s u ≤ ENNReal.ofReal √((n : ℝ) ^ ⌊s⌋₊) *
      ∑ t : Fin ⌊s⌋₊ → Fin n, fracDiffENorm μ Ω p (Int.fract s)
        (fun x => weakIteratedFDeriv μ Ω ⌊s⌋₊ u x fun m => EuclideanSpace.single (t m) 1) := by
  rw [homogeneousWspENorm_of_fract_ne_zero hs ⟨_, h.hasWeakFTaylorSeriesUpTo⟩]
  exact fracDiffENorm_toFrobenius_le_sum hp (h.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable

/-- **The homogeneous seminorm is bounded by the partial derivatives**: for `1 ≤ p`, noninteger
`s` and `u ∈ W^{k,p}(Ω)`, `k = ⌊s⌋₊`, `σ = Int.fract s`,
`homogeneousWspENorm μ Ω p s u ≤ √(nᵏ) nᵏ Σ_{|α| = k} [∂^α u]_{W^{σ,p}(Ω)}`. -/
theorem homogeneousWspENorm_le_sum_fracDiffENorm_weakPartialDeriv (hp : 1 ≤ p)
    (hs : Int.fract s ≠ 0) (h : MemWkp μ Ω p ⌊s⌋₊ u) :
    homogeneousWspENorm μ Ω p s u ≤ ENNReal.ofReal √((n : ℝ) ^ ⌊s⌋₊) * (n : ℝ≥0∞) ^ ⌊s⌋₊ *
      ∑ α ∈ piAntidiag univ ⌊s⌋₊, fracDiffENorm μ Ω p (Int.fract s) (weakPartialDeriv μ Ω α u) := by
  refine (homogeneousWspENorm_le_sum_fracDiffENorm_apply_single hp hs h).trans ?_
  rw [mul_assoc]
  gcongr
  calc ∑ t : Fin ⌊s⌋₊ → Fin n, fracDiffENorm μ Ω p (Int.fract s)
        (fun x => weakIteratedFDeriv μ Ω ⌊s⌋₊ u x fun m => EuclideanSpace.single (t m) 1)
      ≤ ∑ _t : Fin ⌊s⌋₊ → Fin n, ∑ α ∈ piAntidiag univ ⌊s⌋₊,
          fracDiffENorm μ Ω p (Int.fract s) (weakPartialDeriv μ Ω α u) := by
        refine sum_le_sum fun t _ => ?_
        rw [← fracDiffENorm_congr_ae (h.weakPartialDeriv_ae_eq t rfl le_rfl)]
        exact single_le_sum (f := fun α => fracDiffENorm μ Ω p (Int.fract s)
          (weakPartialDeriv μ Ω α u)) (fun _ _ => bot_le)
          (mem_piAntidiag.2 ⟨sum_multiIndexOf t, fun _ _ => mem_univ _⟩)
    _ = _ := by simp

/-! ### `W^{s,p}` in coordinates -/

/-- **The textbook definition of `W^{s,p}(Ω)` as a theorem**: for `1 ≤ p`, `s = k + σ`,
`u ∈ W^{s,p}(Ω)` iff `u ∈ W^{k,p}(Ω)` and, if `σ ≠ 0`, `[∂^α u]_{W^{σ,p}(Ω)} < ∞` for all
multi-indices `|α| = k`. -/
theorem memWsp_iff_weakPartialDeriv (hp : 1 ≤ p) :
    MemWsp μ Ω p s u ↔ MemWkp μ Ω p ⌊s⌋₊ u ∧ (Int.fract s ≠ 0 →
      ∀ α ∈ piAntidiag univ ⌊s⌋₊,
        fracDiffENorm μ Ω p (Int.fract s) (weakPartialDeriv μ Ω α u) < ⊤) := by
  rw [memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top]
  refine and_congr_right fun h => ⟨fun hH hs α hα => ?_, fun hα => ?_⟩
  · exact (single_le_sum (fun _ _ => bot_le) hα).trans_lt
      ((sum_fracDiffENorm_weakPartialDeriv_le hs).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top n)) hH))
  · by_cases hs : Int.fract s = 0
    · rw [homogeneousWspENorm_of_fract_eq_zero hs]
      exact h.homogeneousWkpENorm_lt_top le_rfl
    refine (homogeneousWspENorm_le_sum_fracDiffENorm_weakPartialDeriv hp hs h).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (ENNReal.natCast_lt_top n))) ?_)
    exact ENNReal.sum_lt_top.2 fun α hα' => hα hs α hα'

/-- **`W^{s,p}(Ω)` in coordinates** (ordered tuples): for `1 ≤ p`, `s = k + σ`,
`u ∈ W^{s,p}(Ω)` iff `u ∈ W^{k,p}(Ω)` and, if `σ ≠ 0`, `[D^k u (e_s)]_{W^{σ,p}(Ω)} < ∞` for all
tuples `s : Fin k → Fin n`. -/
theorem memWsp_iff_apply_single (hp : 1 ≤ p) :
    MemWsp μ Ω p s u ↔ MemWkp μ Ω p ⌊s⌋₊ u ∧ (Int.fract s ≠ 0 → ∀ t : Fin ⌊s⌋₊ → Fin n,
      fracDiffENorm μ Ω p (Int.fract s)
        (fun x => weakIteratedFDeriv μ Ω ⌊s⌋₊ u x fun m => EuclideanSpace.single (t m) 1) < ⊤) := by
  rw [memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top]
  refine and_congr_right fun h => ⟨fun hH hs t => ?_, fun ht => ?_⟩
  · exact (single_le_sum (f := fun t : Fin ⌊s⌋₊ → Fin n => fracDiffENorm μ Ω p (Int.fract s)
      (fun x => weakIteratedFDeriv μ Ω ⌊s⌋₊ u x fun m => EuclideanSpace.single (t m) 1))
      (fun _ _ => bot_le) (mem_univ t)).trans_lt
      ((sum_fracDiffENorm_weakIteratedFDeriv_apply_single_le hs).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top n)) hH))
  · by_cases hs : Int.fract s = 0
    · rw [homogeneousWspENorm_of_fract_eq_zero hs]
      exact h.homogeneousWkpENorm_lt_top le_rfl
    exact (homogeneousWspENorm_le_sum_fracDiffENorm_apply_single hp hs h).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun t _ => ht hs t))

end Homogeneous

end PDEResLib
