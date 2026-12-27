import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.Embedding
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# `W^{t,p}(Ω) ⊂ L^q(Ω)` for all real orders on bounded cone domains

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a Banach space and `Ω` a bounded open set with the cone condition. The first-order cone
embeddings (`HasConeCondition.exists_eLpNorm_le`, `Sobolev/Embeddings/Cone/AveragingLp.lean`)
and the fractional one (`HasConeCondition.exists_eLpNorm_le_fracDiffENorm`,
`Fractional/Cone/Embedding.lean`) are iterated over the weak differentials.

Exponents are compared through `q.toReal⁻¹` (`= 1/q`, with `1/∞ = 0`;
`ENNReal.le_iff_toReal_inv_le`, `Sobolev/Basic/Lp.lean`).

## Main results

* `HasConeCondition.memLp_of_memLp_weakFDeriv` (**mixed exponents**): `g ∈ W^{1,p}(Ω)` with
  `Dg ∈ Lᵃ(Ω)`, `p ≤ a`, lies in `Lᵇ(Ω)` for `1/b > 1/a - 1/n`.
* `MemWsp.memLp_weakIteratedFDeriv_of_hasConeCondition` (**`W^{t,p}(Ω) ⊂ W^{j,q}`-type bounds**):
  for `f ∈ W^{t,p}(Ω)`, real `t ≥ 0`, `1 ≤ p < ∞` and `j ≤ ⌊t⌋`, `D^j f ∈ L^q(Ω)` whenever
  `1 ≤ q ≤ ∞` and `q ≤ p` or `1/q > 1/p - (t - j)/n`;
  `MemWsp.memWkp_of_hasConeCondition`: `W^{t,p}(Ω) ⊂ W^{m,q}(Ω)` for `m ≤ t` and
  `1/q > 1/p - (t - m)/n` (or `q ≤ p`).
-/

open MeasureTheory Set Module TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞}

local notation "n" => (finrank ℝ E : ℝ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [CompleteSpace F] in
/-- Hölder on a set of finite measure, through reciprocals of exponents. -/
private theorem memLp_of_toReal_inv_le {G : Type*} [NormedAddCommGroup G] {g : E → G}
    {a b : ℝ≥0∞} (hg : MemLp g a (μ.restrict Ω)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hΩ : μ Ω ≠ ⊤)
    (hab : a.toReal⁻¹ ≤ b.toReal⁻¹) : MemLp g b (μ.restrict Ω) := by
  haveI : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  exact hg.mono_exponent ((ENNReal.le_iff_toReal_inv_le hb ha).2 hab)

/-- The first-order cone embedding as a membership statement: `g ∈ W^{1,c}(Ω)`, `1 ≤ c < ∞`,
lies in `Lᵇ(Ω)` for `1 ≤ b` with `1/b > 1/c - 1/n` (bounded `Ω` with the cone condition). -/
private theorem memLp_of_memWkp_one (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) {c b : ℝ≥0∞} (hc1 : 1 ≤ c) (hc : c ≠ ⊤) (hb1 : 1 ≤ b)
    {g : E → F} (hg : MemWkp μ Ω c 1 g) (hcb : c.toReal⁻¹ - n⁻¹ < b.toReal⁻¹) :
    MemLp g b (μ.restrict Ω) := by
  rcases le_total b c with hbc | hcb'
  · exact memLp_of_toReal_inv_le hg.memLp hc1 hb1 hb.measure_lt_top.ne
      ((ENNReal.le_iff_toReal_inv_le hb1 hc1).1 hbc)
  obtain ⟨C, hC, hle⟩ := hΩ.exists_eLpNorm_le μ F hc1 hc hcb' (by simpa only [one_div] using hcb)
  exact ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hb1).ne').2 ((hle g hg).trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2
    ⟨hg.memLp.2, (hg.memLp_weakFDeriv le_rfl).2⟩))))

/-- **Mixed-exponent cone embedding**: let `Ω` be bounded and open with the cone condition,
`n = dim E ≥ 1`, `1 ≤ p < ∞`, `g ∈ W^{1,p}(Ω; F)` with weak differential `Dg ∈ Lᵃ(Ω)`, `p ≤ a`.
Then `g ∈ Lᵇ(Ω)` for every `1 ≤ b ≤ ∞` with `1/b > 1/a - 1/n`. -/
theorem HasConeCondition.memLp_of_memLp_weakFDeriv (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hn : 0 < finrank ℝ E) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {g : E → F} (hg : MemWkp μ Ω p 1 g) {a : ℝ≥0∞} (hpa : p ≤ a)
    (hDg : MemLp (weakFDeriv μ Ω g) a (μ.restrict Ω)) {b : ℝ≥0∞} (hb1 : 1 ≤ b)
    (hab : a.toReal⁻¹ - n⁻¹ < b.toReal⁻¹) : MemLp g b (μ.restrict Ω) := by
  have hΩf : μ Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha1 : 1 ≤ a := hp1.trans hpa
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hPi : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)
  have hai : a.toReal⁻¹ ≤ p.toReal⁻¹ := (ENNReal.le_iff_toReal_inv_le hp1 ha1).1 hpa
  -- bootstrap: `N` applications of the first-order embedding
  have key : ∀ N : ℕ, 1 ≤ N → ∀ b : ℝ≥0∞, 1 ≤ b → a.toReal⁻¹ - n⁻¹ < b.toReal⁻¹ →
      p.toReal⁻¹ - N * n⁻¹ < b.toReal⁻¹ → MemLp g b (μ.restrict Ω) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro b hb1 _ hpb
      exact memLp_of_memWkp_one hΩ hb hp1 hp hb1 hg (by simpa using hpb)
    | succ N hN ih =>
      intro b hb1 hab hpb
      by_cases hN' : p.toReal⁻¹ - N * n⁻¹ < b.toReal⁻¹
      · exact ih b hb1 hab hN'
      rw [not_lt] at hN'
      have hb0 : 0 ≤ b.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
      push_cast at hpb
      set ε := (b.toReal⁻¹ - (p.toReal⁻¹ - (N + 1) * n⁻¹)) / 2
      have hε : 0 < ε := by simp only [ε]; linarith
      set x := max a.toReal⁻¹ (p.toReal⁻¹ - N * n⁻¹ + ε)
      have hx0 : 0 < x := lt_max_of_lt_right (by linarith)
      have hNn : (1 : ℝ) * n⁻¹ ≤ N * n⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (inv_nonneg.2 hnr.le)
      have hx1 : x ≤ 1 := max_le (hai.trans hPi) (by simp only [ε] at *; nlinarith)
      set c := (ENNReal.ofReal x)⁻¹
      have hcx : c.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0.le
      have hc1 : 1 ≤ c := ENNReal.one_le_inv_ofReal hx1
      have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne'
      have hgc : MemLp g c (μ.restrict Ω) := ih c hc1
        (by rw [hcx]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
        (by rw [hcx]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _))
      have hDgc : MemLp (weakFDeriv μ Ω g) c (μ.restrict Ω) :=
        memLp_of_toReal_inv_le hDg ha1 hc1 hΩf (by rw [hcx]; exact le_max_left _ _)
      have hgW : MemWkp μ Ω c 1 g :=
        memWkp_one_iff.2 ⟨hgc, _, hg.hasWeakFDeriv_weakFDeriv le_rfl, hDgc⟩
      refine memLp_of_memWkp_one hΩ hb hc1 hct hb1 hgW ?_
      rw [hcx]
      refine max_sub_sub_right a.toReal⁻¹ _ n⁻¹ ▸ max_lt hab ?_
      simp only [ε]
      linarith
  refine key (finrank ℝ E + 1) (by omega) b hb1 hab ?_
  have : (0 : ℝ) ≤ b.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  push_cast
  rw [add_mul, mul_inv_cancel₀ hnr.ne', one_mul]
  have : 0 < n⁻¹ := inv_pos.2 hnr
  linarith

/-- **`W^{t,p}(Ω) ⊂ L^q` for the weak differentials, all real orders**: let `Ω` be bounded and
open with the cone condition, `1 ≤ p < ∞`, `t ≥ 0`, `f ∈ W^{t,p}(Ω; F)` and `j ≤ ⌊t⌋₊`. Then
`D^j f ∈ L^q(Ω)` for every `1 ≤ q ≤ ∞` with `q ≤ p` or `1/q > 1/p - (t - j)/n`. -/
theorem MemWsp.memLp_weakIteratedFDeriv_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    {f : E → F} (h : MemWsp μ Ω p t f) {j : ℕ} (hj : j ≤ ⌊t⌋₊) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hpq : q ≤ p ∨ p.toReal⁻¹ - (t - j) / n < q.toReal⁻¹) :
    MemLp (weakIteratedFDeriv μ Ω j f) q (μ.restrict Ω) := by
  have hΩf : μ Ω ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨i, hi⟩ : ∃ i, j + i = ⌊t⌋₊ := ⟨⌊t⌋₊ - j, by omega⟩
  induction i generalizing j q with
  | zero =>
    rcases le_or_gt q p with hqp | hpq'
    · exact memLp_of_toReal_inv_le (h.1.memLp_weakIteratedFDeriv hj) hp1 hq1 hΩf
        ((ENNReal.le_iff_toReal_inv_le hq1 hp1).1 hqp)
    have hjk : j = ⌊t⌋₊ := by omega
    subst hjk
    have hfr : t - ⌊t⌋₊ = Int.fract t := by
      rw [← Int.self_sub_floor, natCast_floor_eq_intCast_floor ht]
    have hcond : p.toReal⁻¹ - Int.fract t / n < q.toReal⁻¹ := by
      rcases hpq with hqp | hpq
      · exact absurd hqp (not_le.2 hpq')
      · rwa [hfr] at hpq
    by_cases hτ : Int.fract t = 0
    · rw [hτ, zero_div, sub_zero] at hcond
      exact absurd ((ENNReal.le_iff_toReal_inv_le hp1 hq1).1 hpq'.le) (not_le.2 hcond)
    have hD := h.1.memLp_weakIteratedFDeriv (le_refl ⌊t⌋₊)
    obtain ⟨C, hC, hle⟩ := hΩ.exists_eLpNorm_le_fracDiffENorm μ (E [×⌊t⌋₊]→L[ℝ] F)
      Ω.isOpen.measurableSet hp1 hp hpq'.le (by simpa only [one_div] using hcond)
    exact ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq1).ne').2 ((hle _ hD).trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2
      ⟨hD.2, h.2 hτ⟩))))
  | succ i ih =>
    rcases le_or_gt q p with hqp | hpq'
    · exact memLp_of_toReal_inv_le (h.1.memLp_weakIteratedFDeriv hj) hp1 hq1 hΩf
        ((ENNReal.le_iff_toReal_inv_le hq1 hp1).1 hqp)
    have hcond : p.toReal⁻¹ - (t - j) / n < q.toReal⁻¹ := hpq.resolve_left (not_le.2 hpq')
    have hn : 0 < finrank ℝ E := by
      rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
      · rw [h0, Nat.cast_zero, div_zero, sub_zero] at hcond
        exact absurd ((ENNReal.le_iff_toReal_inv_le hq1 hp1).2 hcond.le) (not_le.2 hpq')
      · exact h0
    have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hPi : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)
    set δ := q.toReal⁻¹ - (p.toReal⁻¹ - (t - j) / n) with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    set y := max 0 (p.toReal⁻¹ - (t - j - 1) / n + δ / 2) with hydef
    set x := min p.toReal⁻¹ y with hxdef
    have hx0 : 0 ≤ x := le_min (inv_nonneg.2 ENNReal.toReal_nonneg) (le_max_left _ _)
    set a := (ENNReal.ofReal x)⁻¹
    have hax : a.toReal⁻¹ = x := ENNReal.toReal_inv_inv_ofReal hx0
    have ha1 : 1 ≤ a := ENNReal.one_le_inv_ofReal ((min_le_left _ _).trans hPi)
    have hpa : p ≤ a := (ENNReal.le_iff_toReal_inv_le hp1 ha1).2 (hax ▸ min_le_left _ _)
    have e1 : (t - j - 1) / n = (t - j) / n - n⁻¹ := by rw [sub_div, one_div]
    have e2 : (t - ((j + 1 : ℕ) : ℝ)) / n = (t - j - 1) / n := by push_cast; ring_nf
    have hDa : MemLp (weakIteratedFDeriv μ Ω (j + 1) f) a (μ.restrict Ω) := by
      refine ih (by omega) ha1 ?_ (by omega)
      by_cases hy : y ≤ p.toReal⁻¹
      · right
        rw [hax, hxdef, min_eq_right hy, e2]
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        linarith
      · left
        refine (ENNReal.le_iff_toReal_inv_le ha1 hp1).2 ?_
        rw [hax, hxdef, min_eq_left (le_of_not_ge hy)]
    have hg : MemWkp μ Ω p 1 (weakIteratedFDeriv μ Ω j f) :=
      h.1.weakIteratedFDeriv_memWkp (by omega)
    have hDg : MemLp (weakFDeriv μ Ω (weakIteratedFDeriv μ Ω j f)) a (μ.restrict Ω) :=
      (hDa.congr_norm ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
        F).continuous.comp_aestronglyMeasurable hDa.aestronglyMeasurable) (Filter.Eventually.of_forall fun x =>
        (LinearIsometryEquiv.norm_map _ _).symm)).ae_eq
        (h.1.hasWeakFDeriv_weakIteratedFDeriv (by omega)).weakFDeriv_ae_eq.symm
    refine hΩ.memLp_of_memLp_weakFDeriv hb hn hp1 hp hg hpa hDg hq1 ?_
    rw [hax]
    have hxy : x ≤ y := min_le_right _ _
    have hq0 : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    have hn0 : 0 < n⁻¹ := inv_pos.2 hnr
    have hy : y - n⁻¹ < q.toReal⁻¹ := by
      rcases max_cases 0 (p.toReal⁻¹ - (t - j - 1) / n + δ / 2) with ⟨hy, -⟩ | ⟨hy, -⟩
      · rw [hydef, hy]; linarith
      · rw [hydef, hy, e1, hδdef]; linarith
    linarith

/-- **`W^{t,p}(Ω) ⊂ W^{m,q}(Ω)` on bounded cone domains**, all real orders: for `f ∈ W^{t,p}(Ω)`,
`1 ≤ p < ∞`, `m ≤ t` and `1 ≤ q ≤ ∞` with `q ≤ p` or `1/q > 1/p - (t - m)/n`,
`f ∈ W^{m,q}(Ω)`. -/
theorem MemWsp.memWkp_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    {f : E → F} (h : MemWsp μ Ω p t f) {m : ℕ} (hm : (m : ℝ) ≤ t) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hpq : q ≤ p ∨ p.toReal⁻¹ - (t - m) / n < q.toReal⁻¹) : MemWkp μ Ω q m f := by
  have hmk : m ≤ ⌊t⌋₊ := Nat.le_floor hm
  refine memWkp_iff_weakIteratedFDeriv.2 ⟨(h.1.of_le hmk).hasWeakFTaylorSeriesUpTo,
    fun j hj => h.memLp_weakIteratedFDeriv_of_hasConeCondition hΩ hb hp1 hp ht (hj.trans hmk) hq1
      (hpq.imp id fun h' => lt_of_le_of_lt ?_ h')⟩
  have : (t - m) / n ≤ (t - j) / n := div_le_div_of_nonneg_right (by
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith) (Nat.cast_nonneg _)
  linarith

end Cone

end PDEResLib
