import PDEResLib.Toolkit.FunctionSpaces.Holder.SecondDifferences
import Mathlib.Tactic.FieldSimp

/-!
# Lipschitz bounds from Hölder bounds for increments

For equations which are invariant under translations, the increment `u (· + h) - u` of a solution
satisfies an equation of the same type, and an interior Hölder estimate holds for it. This bounds
the second differences of `u` by the product of a power of the second increment and the size of the
first increment. The iteration of this estimate shows that `u` is Lipschitz.

The argument is written for a set `X` of points on which the vectors of a normed space `G` act by a
map `S : X → G → X`. This includes increments in space, for elliptic and parabolic equations, and
increments in time towards the past.

## Main definitions

* `SecondDifferenceData`: the bound for the second differences by the first differences.

## Main results

* `exists_abs_sub_le_of_secondDifferenceData`: the Lipschitz bound.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Section 5.3.
-/

open PDEResLib Set

noncomputable section

namespace EllipticRegularity

variable {X G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A function `u` with `|u| ≤ M` on the largest of the sets `D r`, `3/4 ≤ r ≤ 1`, whose second
differences for the shifts `S` are bounded by a power of the second shift, times a bound `A` for the
first differences in a larger set. The number `N` stands for the data of the equation. -/
structure SecondDifferenceData (α κ C₁ : ℝ) (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X)
    (M N : ℝ) : Prop where
  /-- The number `N` is nonnegative. -/
  nonneg : 0 ≤ N
  /-- The sets increase. -/
  mono : ∀ r s, 3 / 4 ≤ r → r ≤ s → s ≤ 1 → D r ⊆ D s
  /-- Small shifts lead to larger sets. -/
  shift_mem : ∀ r s, 3 / 4 ≤ r → s ≤ 1 → ∀ x ∈ D r, ∀ h : G, ‖h‖ < s - r → S x h ∈ D s
  /-- The same shift twice. -/
  shift_shift : ∀ x h, S (S x h) h = S x ((2 : ℝ) • h)
  /-- The bound for the function. -/
  bound : ∀ x ∈ D 1, |u x| ≤ M
  /-- The bound for the second differences. -/
  second : ∀ r s, 3 / 4 ≤ r → r < s → s ≤ 7 / 8 → ∀ x ∈ D r, ∀ h k : G, ‖h‖ < (s - r) / 4 →
    ‖k‖ < (s - r) / 4 → ∀ A, 0 ≤ A → (∀ y ∈ D s, |u (S y h) - u y| ≤ A) →
    |u (S (S x h) k) - u (S x h) - u (S x k) + u x| ≤
      C₁ * (s - r) ^ (-κ) * ‖k‖ ^ α * (A + N * ‖h‖)

/-- The first differences are bounded by `2 M`, as long as the shifted point stays in `D 1`. -/
theorem SecondDifferenceData.abs_sub_le {α κ C₁ : ℝ} {u : X → ℝ} {S : X → G → X} {D : ℝ → Set X}
    {M N : ℝ} (hdata : SecondDifferenceData α κ C₁ u S D M N) {r : ℝ} (hr : 3 / 4 ≤ r) {x : X}
    (hx : x ∈ D r) {h : G} (hh : ‖h‖ < 1 - r) : |u (S x h) - u x| ≤ 2 * M := by
  have h1 := hdata.bound _ (hdata.shift_mem r 1 hr le_rfl x hx h hh)
  have h2 := hdata.bound x (hdata.mono r 1 hr (by linarith [norm_nonneg h]) le_rfl hx)
  linarith [abs_sub (u (S x h)) (u x)]

/-- **One step of the improvement of the exponent.** -/
theorem exists_forall_abs_sub_le_step {α α₀ κ C₁ C β r s g : ℝ} (hα : 0 < α) (hαα : α ≤ α₀)
    (hC₁ : 0 < C₁) (hC : 0 < C) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : β + α ≠ 1) (hr : 3 / 4 ≤ r)
    (hrs : r < s) (hs : s ≤ 7 / 8) (hg : 0 < g) (hgs : g ≤ (s - r) / 4) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X) (M N : ℝ),
      SecondDifferenceData α₀ κ C₁ u S D M N →
      (∀ x ∈ D s, ∀ h, h ≠ 0 → ‖h‖ < g → |u (S x h) - u x| ≤ C * (M + N) * ‖h‖ ^ β) →
      ∀ x ∈ D r, ∀ h, h ≠ 0 → ‖h‖ < g →
        |u (S x h) - u x| ≤ C' * (M + N) * ‖h‖ ^ min (β + α) 1 := by
  obtain ⟨C₂, hC₂, hzyg⟩ : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (D : G → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ h, ‖h‖ < g → |D h| ≤ A) →
      (∀ h, ‖h‖ < g / 2 → |D ((2 : ℝ) • h) - 2 * D h| ≤ B * ‖h‖ ^ (β + α)) →
      ∀ h, h ≠ 0 → ‖h‖ < g → |D h| ≤ C₂ * (A + B) * ‖h‖ ^ min (β + α) 1 := by
    rcases hγ.lt_or_gt with h1 | h1
    · rw [min_eq_left h1.le]
      exact abs_le_rpow_of_second_difference (by linarith) h1 hg
    · simpa only [min_eq_right h1.le, Real.rpow_one] using abs_le_mul_of_second_difference h1 hg
  have hsr : 0 < s - r := by linarith
  set C₃ := C₁ * (s - r) ^ (-κ) * (C + 1) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₂ * (2 + C₃), by positivity, fun u S D M N hdata hu x hx h h0 hh ↦ ?_⟩
  have hN := hdata.nonneg
  have hM : 0 ≤ M :=
    (abs_nonneg _).trans (hdata.bound x (hdata.mono r 1 hr (by linarith) le_rfl hx))
  refine (hzyg (fun h ↦ u (S x h) - u x) (2 * M) (C₃ * (M + N)) (by positivity) (by positivity)
    (fun h hh ↦ hdata.abs_sub_le hr hx (by linarith)) (fun h hh ↦ ?_) h h0 hh).trans
    (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC₂.le hN]) (by positivity))
  -- the second difference
  rw [← hdata.shift_shift, show u (S (S x h) h) - u x - 2 * (u (S x h) - u x) =
    u (S (S x h) h) - u (S x h) - u (S x h) + u x by ring]
  rcases eq_or_ne h 0 with rfl | h0
  · refine (hdata.second r s hr hrs hs x hx 0 0 (by simpa) (by simpa) (2 * M) (by positivity)
      fun y hy ↦ hdata.abs_sub_le (by linarith) hy (by simp; linarith)).trans ?_
    rw [norm_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul]
    positivity
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hn1 : ‖h‖ ≤ 1 := by linarith
  have h4 : ‖h‖ ≤ ‖h‖ ^ β := Real.self_le_rpow_of_le_one hn.le hn1 hβ1
  calc _ ≤ C₁ * (s - r) ^ (-κ) * ‖h‖ ^ α₀ * (C * (M + N) * ‖h‖ ^ β + N * ‖h‖) :=
        hdata.second r s hr hrs hs x hx h h (by linarith) (by linarith) _ (by positivity)
          fun y hy ↦ hu y hy h h0 (by linarith)
    _ ≤ C₁ * (s - r) ^ (-κ) * ‖h‖ ^ α * ((C + 1) * (M + N) * ‖h‖ ^ β) := by
        gcongr C₁ * (s - r) ^ (-κ) * ?_ * ?_
        · exact Real.rpow_le_rpow_of_exponent_ge hn hn1 hαα
        · linarith [mul_le_mul_of_nonneg_left h4 hN, mul_nonneg hM (h4.trans' hn.le)]
    _ = _ := by
        rw [Real.rpow_add hn, hC₃]
        ring

/-- **The Lipschitz bound.** A function whose second differences are bounded by a power of the
second shift, times the first differences in a larger set, is Lipschitz with respect to the shifts.
-/
theorem exists_abs_sub_le_of_secondDifferenceData (X G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℝ G] {α₀ : ℝ} (hα₀ : 0 < α₀) (κ : ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C g : ℝ, 0 < C ∧ 0 < g ∧ g ≤ 1 / 32 ∧
      ∀ (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X) (M N : ℝ),
      SecondDifferenceData α₀ κ C₁ u S D M N →
      ∀ x ∈ D (3 / 4), ∀ h, h ≠ 0 → ‖h‖ < g → |u (S x h) - u x| ≤ C * (M + N) * ‖h‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / α₀)
  set α : ℝ := 2 / (2 * m + 1) with hα
  have hα0 : 0 < α := by positivity
  have hαα : α ≤ α₀ := by
    rw [hα, div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hα₀).1 hm]
  have hkα (k : ℕ) (hk : k ≤ m) : (k : ℝ) * α < 1 := by
    have h1 : (k : ℝ) ≤ m := by exact_mod_cast hk
    rw [hα, mul_div_assoc', div_lt_one (by positivity)]
    linarith
  -- one step, from the exponent `β` in `D s` to the exponent `min (β + α) 1` in `D r`
  have step {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : β + α ≠ 1) {r s : ℝ} (hr : 3 / 4 ≤ r)
      (hrs : r < s) (hs : s ≤ 7 / 8) (H : ∃ C g : ℝ, 0 < C ∧ 0 < g ∧
        ∀ (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X) (M N : ℝ),
        SecondDifferenceData α₀ κ C₁ u S D M N → ∀ x ∈ D s, ∀ h, h ≠ 0 → ‖h‖ < g →
          |u (S x h) - u x| ≤ C * (M + N) * ‖h‖ ^ β) :
      ∃ C g : ℝ, 0 < C ∧ 0 < g ∧ g ≤ 1 / 32 ∧
        ∀ (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X) (M N : ℝ),
        SecondDifferenceData α₀ κ C₁ u S D M N → ∀ x ∈ D r, ∀ h, h ≠ 0 → ‖h‖ < g →
          |u (S x h) - u x| ≤ C * (M + N) * ‖h‖ ^ min (β + α) 1 := by
    obtain ⟨C, g, hC, hg, hu⟩ := H
    have hg' : 0 < min g ((s - r) / 4) := lt_min hg (by linarith)
    obtain ⟨C', hC', h⟩ := exists_forall_abs_sub_le_step (X := X) (G := G) (κ := κ) hα0 hαα hC₁
      hC hβ hβ1 hγ hr hrs hs hg' (min_le_right _ _)
    exact ⟨C', _, hC', hg', (min_le_right _ _).trans (by linarith), fun u S D M N hdata ↦
      h u S D M N hdata fun x hx h h0 hh ↦
        hu u S D M N hdata x hx h h0 (hh.trans_le (min_le_left _ _))⟩
  have key (k : ℕ) (hk : k ≤ m) : ∀ r : ℝ, 3 / 4 ≤ r → r < 7 / 8 → ∃ C g : ℝ, 0 < C ∧ 0 < g ∧
      ∀ (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X) (M N : ℝ),
      SecondDifferenceData α₀ κ C₁ u S D M N → ∀ x ∈ D r, ∀ h, h ≠ 0 → ‖h‖ < g →
        |u (S x h) - u x| ≤ C * (M + N) * ‖h‖ ^ (k * α) := by
    induction k with
    | zero =>
      refine fun r hr hr' ↦ ⟨2, 1 / 8, two_pos, by norm_num, fun u S D M N hdata x hx h _ hh ↦ ?_⟩
      rw [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
      linarith [hdata.abs_sub_le hr hx (h := h) (by linarith), hdata.nonneg]
    | succ k ih =>
      intro r hr hr'
      have h1 := hkα (k + 1) hk
      rw [Nat.cast_add_one, add_one_mul] at h1 ⊢
      obtain ⟨C, g, hC, hg, -, h⟩ := step (by positivity) (hkα k (by omega)).le h1.ne hr
        (left_lt_add_div_two.2 hr') (add_div_two_lt_right.2 hr').le
        (ih (by omega) _ (by linarith) (add_div_two_lt_right.2 hr'))
      rw [min_eq_left h1.le] at h
      exact ⟨C, g, hC, hg, h⟩
  have h1 : 1 < (m : ℝ) * α + α := by
    rw [hα, mul_div_assoc', ← add_div, one_lt_div (by positivity)]
    linarith
  simpa only [min_eq_right h1.le, Real.rpow_one] using step (by positivity) (hkα m le_rfl).le h1.ne'
    le_rfl (by norm_num : (3 / 4 : ℝ) < 13 / 16) (by norm_num)
    (key m le_rfl _ (by norm_num) (by norm_num))

end EllipticRegularity
