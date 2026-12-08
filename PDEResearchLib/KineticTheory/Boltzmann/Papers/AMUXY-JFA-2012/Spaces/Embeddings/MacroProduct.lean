import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Embeddings.MacroSobolev

/-!
# The macroscopic product estimate from AMUXY JFA (2012), Lemma 6.1

Lemma 6.1 (p. 991) on the smooth compactly supported core. The proof follows the paper: for `α = 0`,
`‖A²‖_{L²} ≤ ‖A‖_{L⁶} ‖A‖_{L³} ≲ ‖∇_x A‖_{L²} ‖A‖_{H¹}`; for `|α| ≥ 1`, expand `∂^α(A²)` by the
Leibniz rule and put the factor with fewer derivatives in `L^∞` by the Sobolev embedding, using
`N ≥ 3`. The estimates are stated with finite sums of partial-derivative norms, equivalent to the
`H^{N−1}` norms of `A` and `∇_x A`.

## Main results

* `exists_compact_macroProduct_zero_le`: the case `α = 0`.
* `exists_compact_macroProduct_le`: the bilinear estimate on the core.
* `exists_compact_macroProductTerm_le`: the estimate for each Leibniz term.
-/

open Filter MeasureTheory PDEResLib Set MultiIndex
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Three-coordinate derivative multi-indices. -/
local notation "A" => Fin 3 → ℕ

/-- Membership in the positive-order index set. -/
private theorem positiveOrder_iff {a : A} {N : ℕ} :
    a ∈ spatialPositiveOrders N ↔ a ≠ 0 ∧ order a ≤ N := by
  simp [spatialPositiveOrders, mem_ofOrderLE]

/-- The order of a sum of multi-indices is the sum of the orders. -/
private theorem order_add_indices (a b : A) : order (a + b) = order a + order b := by
  simp [order, Pi.add_apply, Finset.sum_add_distrib]

/-- `|α − β| + |β| = |α|` for `β ≤ α`. -/
private theorem order_sub_add {a b : A} (h : b ≤ a) :
    order (a - b) + order b = order a := by
  rw [← order_add_indices, show a - b + b = a from
    funext fun i => Nat.sub_add_cancel (h i)]

/-- An index of order `≤ N` belongs to the order-`N` index set. -/
private theorem idx_mem_spatialOrders {a : A} {N : ℕ} (h : order a ≤ N) :
    a ∈ spatialOrders N := mem_ofOrderLE.mpr h

/-- One derivative norm is bounded by the derivative sum over any family containing it. -/
private theorem multiDeriv_le_spatialDerivativeSum {S : Finset A} {g : V → ℝ} {a : A}
    (ha : a ∈ S) :
    eLpNorm (multiDeriv a g) 2 volume ≤ spatialDerivativeSum S (fun b => multiDeriv b g) :=
  Finset.single_le_sum (f := fun b => eLpNorm (multiDeriv b g) 2 volume) (fun _ _ => bot_le) ha

/-- One Leibniz term `∂^b u ∂^c v` with `|b| ≤ |c|` and `|c| > 0` is bounded by the energy sum of
`u` and the gradient sum of `v`, putting `∂^b u` in `L^∞` by the two-derivative embedding. -/
private theorem macroProduct_term_le {N : ℕ} (hN : 3 ≤ N) {C₂ : ℝ≥0∞}
    (hH : ∀ {g : V → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ (S : Finset A) (b : A), (∀ a, order a ≤ 2 → b + a ∈ S) →
        eLpNorm (multiDeriv b g) ⊤ volume ≤ C₂ * spatialDerivativeSum S (fun a => multiDeriv a g))
    {u v : V → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v)
    (b c : A) (hbc : order b + order c ≤ N) (hc : 0 < order c) (hb : order b ≤ order c) :
    let E (h : V → ℝ) := spatialDerivativeSum (spatialOrders (N - 1)) (fun a => multiDeriv a h)
    let G (h : V → ℝ) := spatialDerivativeSum (spatialPositiveOrders N) (fun a => multiDeriv a h)
    eLpNorm (multiDeriv b u * multiDeriv c v) 2 volume ≤
      C₂ * (E u * G v + G u * E v) := by
  intro E G
  have hv' : AEStronglyMeasurable (multiDeriv c v) (volume : Measure V) :=
    (contDiff_multiDeriv hv c).continuous.aestronglyMeasurable
  have hMul : eLpNorm (multiDeriv b u * multiDeriv c v) 2 volume ≤
      eLpNorm (multiDeriv b u) ⊤ volume * eLpNorm (multiDeriv c v) 2 volume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hv' (multiDeriv b u)
  have hnz : c ≠ 0 := by intro h; simp [h, order] at hc
  have hcG : c ∈ spatialPositiveOrders N := positiveOrder_iff.mpr ⟨hnz, by omega⟩
  by_cases hz : b = 0
  · subst b
    have hH' : eLpNorm u ⊤ volume ≤ C₂ * E u := by
      have hI (d : A) (hd : order d ≤ 2) : 0 + d ∈ spatialOrders (N - 1) := by
        rw [zero_add]
        exact idx_mem_spatialOrders (by omega)
      simpa only [multiDeriv_zero] using hH hu huc (spatialOrders (N - 1)) (0 : A) hI
    have hval : eLpNorm (multiDeriv c v) 2 volume ≤ G v :=
      multiDeriv_le_spatialDerivativeSum hcG
    rw [multiDeriv_zero] at hMul ⊢
    calc
      _ ≤ (C₂ * E u) * G v := hMul.trans (mul_le_mul' hH' hval)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (le_self_add (a := E u * G v) (b := G u * E v)) C₂
  · have hbpos : 0 < order b := Nat.pos_of_ne_zero fun h => hz (eq_zero_of_order_eq_zero h)
    have hb2 : order b + 2 ≤ N := by omega
    have hcE := idx_mem_spatialOrders (N := N - 1) (a := c) (by omega)
    have hHu : eLpNorm (multiDeriv b u) ⊤ volume ≤ C₂ * G u := by
      refine hH hu huc (spatialPositiveOrders N) b ?_
      intro d hd
      refine positiveOrder_iff.mpr ⟨?_, ?_⟩
      · intro h
        have hh : order (b + d) = 0 := h ▸ (show order (0 : A) = 0 by simp [order])
        rw [order_add_indices] at hh
        omega
      · rw [order_add_indices]
        omega
    have hv2 : eLpNorm (multiDeriv c v) 2 volume ≤ E v :=
      multiDeriv_le_spatialDerivativeSum hcE
    calc
      _ ≤ (C₂ * G u) * E v := hMul.trans (mul_le_mul' hHu hv2)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (le_add_self (a := G u * E v) (b := E u * G v)) C₂

/-- The zero spatial derivative uses the `L⁶ × L³ → L²` Hölder bound. -/
private theorem exists_compact_macroProduct_zero_le (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      let E (h : V → ℝ) := spatialDerivativeSum (spatialOrders (N - 1))
        (fun b => multiDeriv b h)
      let G (h : V → ℝ) := spatialDerivativeSum (spatialPositiveOrders N)
        (fun b => multiDeriv b h)
      eLpNorm (f * g) 2 volume ≤ C * (G f * E g) := by
  obtain ⟨C₁, hC₁, hG⟩ := exists_eLpNorm_six_le_firstSpatialDerivatives
  refine ⟨C₁ * C₁ ^ (1 / 2 : ℝ), ENNReal.mul_ne_top hC₁
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₁), ?_⟩
  intro f g hf hfc hg hgc E G
  have hEG {u : V → ℝ} : spatialDerivativeSum (spatialPositiveOrders 1)
      (fun b => multiDeriv b u) ≤ G u := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      rw [positiveOrder_iff] at hb ⊢
      exact ⟨hb.1, hb.2.trans (by omega)⟩
    · exact fun _ _ _ => bot_le
  have hEE {u : V → ℝ} : spatialDerivativeSum (spatialPositiveOrders 1)
      (fun b => multiDeriv b u) ≤ E u := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      exact idx_mem_spatialOrders ((positiveOrder_iff.mp hb).2.trans (by omega))
    · exact fun _ _ _ => bot_le
  have hf6 := (hG hf hfc).trans (mul_le_mul_right (hEG (u := f)) C₁)
  have hg6 := (hG hg hgc).trans (mul_le_mul_right (hEE (u := g)) C₁)
  have hg₂ : eLpNorm g 2 volume ≤ E g := by
    simpa only [multiDeriv_zero] using multiDeriv_le_spatialDerivativeSum (g := g)
      (idx_mem_spatialOrders (a := 0) (N := N - 1) (by simp [order]))
  have hInv (n : ℕ) (hn : 0 < n) : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  have h2 := hInv 2 (by decide)
  have h3 := hInv 3 (by decide)
  have h6 := hInv 6 (by decide)
  norm_cast at h2 h3 h6
  have hs : (3 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 / 2) * 2⁻¹ + ENNReal.ofReal (1 / 2) * 6⁻¹ := by
    rw [h3, h2, h6, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h₃ := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (μ := (volume : Measure V)) hg.continuous.aestronglyMeasurable
    (p := (2 : ℝ≥0∞)) (q := 6) (r := 3)
    (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [hs])
  have hg₃ : eLpNorm g 3 volume ≤ C₁ ^ (1 / 2 : ℝ) * E g := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h₃
    refine h₃.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hg₂ (by norm_num))
      (ENNReal.rpow_le_rpow hg6 (by norm_num))).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hfg : eLpNorm (f * g) 2 volume ≤ eLpNorm f 6 volume * eLpNorm g 3 volume := by
    haveI : ENNReal.HolderTriple 6 3 2 := ⟨by
      rw [h6, h3, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    exact eLpNorm_smul_le_mul_eLpNorm (φ := f) (f := g)
      hg.continuous.aestronglyMeasurable hf.continuous.aestronglyMeasurable
  calc
    _ ≤ (C₁ * G f) * (C₁ ^ (1 / 2 : ℝ) * E g) :=
      hfg.trans (mul_le_mul' hf6 hg₃)
    _ = (C₁ * C₁ ^ (1 / 2 : ℝ)) * (G f * E g) := by ac_rfl

/-- Bilinear version of the estimate for the macroscopic quadratic term on the
smooth compact core. Splitting the two factors by derivative order gives the
gradient norm on one factor and the order N−1 norm on the other. -/
theorem exists_compact_macroProduct_le (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ a : A, order a ≤ N →
        let E (h : V → ℝ) := spatialDerivativeSum (spatialOrders (N - 1))
          (fun b => multiDeriv b h)
        let G (h : V → ℝ) := spatialDerivativeSum (spatialPositiveOrders N)
          (fun b => multiDeriv b h)
        eLpNorm (multiDeriv a (f * g)) 2 volume ≤
          C * (E f * G g + G f * E g) := by
  classical
  obtain ⟨C₂, hC₂, hH⟩ := exists_eLpNorm_top_le_spatialDerivativeSum
  obtain ⟨C₀, hC₀, hZero⟩ := exists_compact_macroProduct_zero_le N hN
  let L : ℕ := ∑ a ∈ spatialOrders N, ∑ b ∈ Finset.Iic a, multiChoose a b
  let C := (L : ℝ≥0∞) * C₂ + C₀
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hC₂, hC₀⟩
  refine ⟨C, hC, ?_⟩
  intro f g hf hfc hg hgc a ha E G
  let K := E f * G g + G f * E g
  by_cases hzero : a = 0
  · subst a
    simp only [multiDeriv_zero]
    exact (hZero hf hfc hg hgc).trans
      (mul_le_mul' (le_add_self (a := C₀) (b := (L : ℝ≥0∞) * C₂))
        (le_add_self (a := G f * E g) (b := E f * G g)))
  · let term (b : A) := multiDeriv b f * multiDeriv (a - b) g
    have hterm (b : A) (hb : b ∈ Finset.Iic a) :
        eLpNorm (term b) 2 volume ≤ C₂ * K := by
      have hab := Finset.mem_Iic.mp hb
      have h := order_sub_add hab
      have hpos : 0 < order a := Nat.pos_of_ne_zero fun h => hzero (eq_zero_of_order_eq_zero h)
      by_cases hle : order b ≤ order (a - b)
      · exact macroProduct_term_le hN hH hf hfc hg b (a - b) (by omega) (by omega) hle
      · simp only [term]
        rw [mul_comm]
        simpa only [mul_comm, add_comm, K] using
          macroProduct_term_le hN hH hg hgc hf (a - b) b (by omega) (by omega) (by omega)
    have he : multiDeriv a (f * g) =
        ∑ b ∈ Finset.Iic a, (multiChoose a b : ℝ) • term b := by
      funext x
      change multiDeriv a (fun y => f y * g y) x = _
      rw [multiDeriv_mul hf hg]
      simp only [term, Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [he]
    have hm (b : A) : AEStronglyMeasurable ((multiChoose a b : ℝ) • term b)
        (volume : Measure V) :=
      ((contDiff_multiDeriv hf b).continuous.aestronglyMeasurable.mul
        (contDiff_multiDeriv hg _).continuous.aestronglyMeasurable).const_smul _
    refine (eLpNorm_sum_le (s := Finset.Iic a) (fun b _ => hm b) (by norm_num)).trans ?_
    have hS : ∑ b ∈ Finset.Iic a, (multiChoose a b : ℝ≥0∞) ≤ (L : ℝ≥0∞) := by
      exact_mod_cast (Finset.single_le_sum
        (f := fun a => ∑ b ∈ Finset.Iic a, multiChoose a b) (fun _ _ => Nat.zero_le _)
        (idx_mem_spatialOrders ha) : _)
    calc
      _ ≤ ∑ b ∈ Finset.Iic a, (multiChoose a b : ℝ≥0∞) * (C₂ * K) := by
        refine Finset.sum_le_sum fun b hb => ?_
        refine eLpNorm_const_smul_le.trans ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact mul_le_mul_right (hterm b hb) _
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← mul_assoc]
        have h' : (∑ b ∈ Finset.Iic a, (multiChoose a b : ℝ≥0∞)) * C₂ ≤ C :=
          (mul_le_mul_left hS C₂).trans le_self_add
        exact mul_le_mul_left h' K

/-- Each individual term in the spatial Leibniz product admits the
energy times gradient estimate of Lemma 6.1. -/
theorem exists_compact_macroProductTerm_le (N : ℕ) (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ a b : A, order a + order b ≤ N →
        let E (h : V → ℝ) := spatialDerivativeSum (spatialOrders (N - 1))
          (fun d => multiDeriv d h)
        let G (h : V → ℝ) := spatialDerivativeSum (spatialPositiveOrders N)
          (fun d => multiDeriv d h)
        eLpNorm (multiDeriv a f * multiDeriv b g) 2 volume ≤ C * (E f * G g + G f * E g) := by
  obtain ⟨C, hC, hprod⟩ := exists_compact_macroProduct_le N hN
  obtain ⟨D, hD, hEmb⟩ := exists_eLpNorm_top_le_spatialDerivativeSum
  refine ⟨C + D, ENNReal.add_ne_top.mpr ⟨hC, hD⟩, fun {f g} hf hfc hg hgc a b hab => ?_⟩
  intro E G
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hh := hprod hf hfc hg hgc 0 (by simp [order])
    simp only [multiDeriv_zero] at hh ⊢
    exact hh.trans (mul_le_mul' le_self_add le_rfl)
  · have hpos : 0 < order a ∨ 0 < order b := by
      by_contra! h'
      exact h ⟨eq_zero_of_order_eq_zero (Nat.eq_zero_of_le_zero h'.1),
        eq_zero_of_order_eq_zero (Nat.eq_zero_of_le_zero h'.2)⟩
    by_cases he : order a ≤ order b
    · have h := macroProduct_term_le hN hEmb hf hfc hg a b hab (by omega) he
      exact h.trans (mul_le_mul' le_add_self le_rfl)
    · have h := macroProduct_term_le hN hEmb hg hgc hf b a (by omega) (by omega) (by omega)
      rw [mul_comm (multiDeriv a f)]
      exact h.trans ((mul_le_mul' le_add_self le_rfl).trans_eq (by
        change (C + D) * (E g * G f + G g * E f) = _
        ac_rfl))

end KineticTheory.Boltzmann.AMUXY.JFA
