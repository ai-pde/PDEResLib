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
    · rw [min_eq_right h1.le]
      simp only [Real.rpow_one]
      exact abs_le_mul_of_second_difference h1 hg
  have hsr : 0 < s - r := by linarith
  set C₃ := C₁ * (s - r) ^ (-κ) * (C + 1) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₂ * (2 + C₃), by positivity, fun u S D M N hdata hu x hx h h0 hh ↦ ?_⟩
  have hN := hdata.nonneg
  have hx1 : x ∈ D 1 := hdata.mono r 1 hr (by linarith) le_rfl hx
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdata.bound x hx1)
  have h1 := hzyg (fun h ↦ u (S x h) - u x) (2 * M) (C₃ * (M + N)) (by positivity) (by positivity)
    (fun h hh ↦ by
      have e1 := abs_le.1 (hdata.bound _ (hdata.shift_mem r 1 hr le_rfl x hx h (by linarith)))
      have e2 := abs_le.1 (hdata.bound x hx1)
      exact abs_le.2 ⟨by linarith, by linarith⟩) (fun h hh ↦ ?_) h h0 hh
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ C₂ * N := by positivity
    linarith
  -- the second difference
  rcases eq_or_ne h 0 with rfl | h0
  · have e1 : u (S x 0) = u x := by
      have e3 := hdata.shift_shift x 0
      rw [smul_zero] at e3
      have e4 : ∀ y ∈ D s, |u (S y 0) - u y| ≤ 2 * M := fun y hy ↦ by
        have e5 := abs_le.1 (hdata.bound _ (hdata.shift_mem s 1 (by linarith) le_rfl y hy 0
          (by rw [norm_zero]; linarith)))
        have e6 := abs_le.1 (hdata.bound y (hdata.mono s 1 (by linarith) (by linarith) le_rfl hy))
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have e5 := hdata.second r s hr hrs hs x hx 0 0 (by rw [norm_zero]; linarith)
        (by rw [norm_zero]; linarith) (2 * M) (by positivity) e4
      rw [norm_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul, e3] at e5
      linarith [abs_nonpos_iff.1 e5]
    simp only [smul_zero, e1, sub_self, mul_zero, abs_zero]
    positivity
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hn1 : ‖h‖ ≤ 1 := by linarith
  have h2 := hdata.second r s hr hrs hs x hx h h (by linarith) (by linarith)
    (C * (M + N) * ‖h‖ ^ β) (by positivity) fun y hy ↦ hu y hy h h0 (by linarith)
  have h3 : u (S x ((2 : ℝ) • h)) - u x - 2 * (u (S x h) - u x) =
      u (S (S x h) h) - u (S x h) - u (S x h) + u x := by
    rw [hdata.shift_shift]
    ring
  rw [h3]
  refine h2.trans ?_
  have h4 : ‖h‖ ≤ ‖h‖ ^ β := by
    calc ‖h‖ = ‖h‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖h‖ ^ β := Real.rpow_le_rpow_of_exponent_ge hn hn1 hβ1
  have h5 : ‖h‖ ^ α₀ ≤ ‖h‖ ^ α := Real.rpow_le_rpow_of_exponent_ge hn hn1 hαα
  have h6 : C * (M + N) * ‖h‖ ^ β + N * ‖h‖ ≤ (C + 1) * (M + N) * ‖h‖ ^ β := by
    have e1 : N * ‖h‖ ≤ N * ‖h‖ ^ β := by gcongr
    have e2 : 0 ≤ M * ‖h‖ ^ β := by positivity
    linarith
  calc _ ≤ C₁ * (s - r) ^ (-κ) * ‖h‖ ^ α * ((C + 1) * (M + N) * ‖h‖ ^ β) := by gcongr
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
  have hm0 : (0 : ℝ) ≤ m := by positivity
  set α : ℝ := 2 / (2 * m + 1) with hα
  have hα0 : 0 < α := by positivity
  have hαα : α ≤ α₀ := by
    rw [hα, div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hα₀).1 hm
    linarith
  set δ : ℝ := 1 / (8 * (m + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδm : (m + 1) * δ = 1 / 8 := by
    rw [hδ]
    field_simp
  set r : ℕ → ℝ := fun k ↦ 7 / 8 - k * δ with hr
  have hrs : ∀ k, r (k + 1) = r k - δ := fun k ↦ by
    simp only [hr]
    push_cast
    ring
  have hr1 : ∀ k, r k ≤ 7 / 8 := fun k ↦ by
    have : (0 : ℝ) ≤ k * δ := by positivity
    simp only [hr]
    linarith
  have hrp : ∀ k ≤ m + 1, 3 / 4 ≤ r k := fun k hk ↦ by
    have h1 : (k : ℝ) ≤ m + 1 := by exact_mod_cast hk
    have : (k : ℝ) * δ ≤ (m + 1) * δ := by gcongr
    simp only [hr]
    linarith
  have hkα : ∀ k : ℕ, k ≤ m → (k : ℝ) * α < 1 := fun k hk ↦ by
    have h1 : (k : ℝ) ≤ m := by exact_mod_cast hk
    rw [hα, mul_div_assoc', div_lt_one (by positivity)]
    linarith
  have hg : 0 < δ / 4 := by positivity
  have key : ∀ k ≤ m, ∃ C : ℝ, 0 < C ∧ ∀ (u : X → ℝ) (S : X → G → X) (D : ℝ → Set X) (M N : ℝ),
      SecondDifferenceData α₀ κ C₁ u S D M N → ∀ x ∈ D (r k), ∀ h, h ≠ 0 → ‖h‖ < δ / 4 →
        |u (S x h) - u x| ≤ C * (M + N) * ‖h‖ ^ (k * α) := by
    intro k
    induction k with
    | zero =>
      refine fun _ ↦ ⟨2, two_pos, fun u S D M N hdata x hx h _ hh ↦ ?_⟩
      have h1 := abs_le.1 (hdata.bound _ (hdata.shift_mem (r 0) 1 (hrp 0 (by omega)) le_rfl x hx h
        (by linarith [hr1 0])))
      have h2 := abs_le.1 (hdata.bound x (hdata.mono (r 0) 1 (hrp 0 (by omega))
        (by linarith [hr1 0]) le_rfl hx))
      rw [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
      have := hdata.nonneg
      exact abs_le.2 ⟨by linarith, by linarith⟩
    | succ k ih =>
      intro hk
      have h1 := hkα (k + 1) hk
      have h2 : ((k + 1 : ℕ) : ℝ) * α = k * α + α := by push_cast; ring
      rw [h2] at h1 ⊢
      obtain ⟨C, hC, hu⟩ := ih (by omega)
      obtain ⟨C', hC', h3⟩ := exists_forall_abs_sub_le_step (X := X) (G := G) (κ := κ) hα0 hαα hC₁
        hC (by positivity) (hkα k (by omega)).le h1.ne (hrp (k + 1) (by omega))
        (by linarith [hrs k]) (hr1 k) hg (by linarith [hrs k])
      rw [min_eq_left h1.le] at h3
      exact ⟨C', hC', fun u S D M N hdata ↦ h3 u S D M N hdata (hu u S D M N hdata)⟩
  have h1 : 1 < (m : ℝ) * α + α := by
    rw [hα, mul_div_assoc', ← add_div, one_lt_div (by positivity)]
    linarith
  obtain ⟨C, hC, hu⟩ := key m le_rfl
  obtain ⟨C', hC', h3⟩ := exists_forall_abs_sub_le_step (X := X) (G := G) (κ := κ) hα0 hαα hC₁
    hC (by positivity) (hkα m le_rfl).le h1.ne' (hrp (m + 1) le_rfl)
    (by linarith [hrs m]) (hr1 m) hg (by linarith [hrs m])
  have h4 : r (m + 1) = 3 / 4 := by
    simp only [hr]
    push_cast
    linarith
  rw [min_eq_right h1.le, h4] at h3
  simp only [Real.rpow_one] at h3
  exact ⟨C', δ / 4, hC', hg, by linarith,
    fun u S D M N hdata ↦ h3 u S D M N hdata (hu u S D M N hdata)⟩

end EllipticRegularity
