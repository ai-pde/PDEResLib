import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Calculations.WeightSums
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.WindowSums

/-!
# Summation of the velocity weights in He, §2.3

The rates here are scalar estimates for the three regimes of (2.1).
-/

open Besov.Cutoff
open scoped ENNReal

namespace KineticTheory.Boltzmann.NonCutoff

/-- The two weighted Sobolev profiles absorb the kinetic weight at their
common velocity scale. A coefficient on the first input can be bounded
uniformly by its weighted \(L^1\) profile. -/
theorem tsum_velocity_weight_mul_sq_le
    (w₁ w₂ w : ℝ) (g h f c : ℕ → ℝ≥0∞) {C : ℝ≥0∞}
    (hc : ∀ j, c j ≤ C * weight (w₁ + w₂ + w) j) :
    (∑' j, c j * g j * h j * f j) ^ 2 ≤
      (C * ∑' j, weight w j * g j) ^ 2 *
        ((∑' j, (weight w₁ j * h j) ^ 2) * ∑' j, (weight w₂ j * f j) ^ 2) := by
  let G := ∑' j, weight w j * g j
  let H (j : ℕ) := weight w₁ j * h j
  let F (j : ℕ) := weight w₂ j * f j
  have hterm (j : ℕ) : c j * g j * h j * f j ≤ (C * G) * (H j * F j) := by
    have hg : weight w j * g j ≤ G := ENNReal.le_tsum (f := fun k => weight w k * g k) j
    calc
      _ ≤ (C * weight (w₁ + w₂ + w) j) * g j * h j * f j :=
        mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (hc j) _) _) _
      _ = (C * (weight w j * g j)) * (H j * F j) := by
        simp only [weight_add, H, F]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_right hg C) _
  calc
    _ ≤ (∑' j, (C * G) * (H j * F j)) ^ 2 :=
      ENNReal.pow_le_pow_left (ENNReal.tsum_le_tsum hterm)
    _ = (C * G) ^ 2 * (∑' j, H j * F j) ^ 2 := by rw [ENNReal.tsum_mul_left, mul_pow]
    _ ≤ _ := mul_le_mul_right (ENNReal.tsum_mul_sq_le H F) _

/-- The high-input part of (2.1) sums kinetic scales below the input scale.
This gives the first-input \(L^1\) weights in (1.24)–(1.26). -/
theorem exists_sum_range_kineticWeight_le (β δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∑ k ∈ Finset.range (j + 1), weight β k ≤
        C * weight (β + (if 0 < β then 0 else if β = 0 then δ else -β)) j := by
  obtain ⟨C, hC, hb⟩ := exists_sum_range_weight_le β δ hδ
  refine ⟨C, hC, fun j => (hb j).trans_eq ?_⟩
  by_cases hp : 0 < β
  · simp [hp]
  by_cases hz : β = 0
  · simp [hz]
  · simp [hp, hz]

/-- In the comparable velocity regime, the product of the two low-cutoff
costs is absorbed into the first-input moment from (2.16). -/
theorem weight_mul_lowCutoff_weights_le {β w₁ w₂ : ℝ} {r k j n : ℕ}
    (hk : k ∈ Finset.Icc (j - r) (j + r)) :
    weight β k * weight (max (-w₁) 0) (k + n) * weight (max (-w₂) 0) (k + n) ≤
      (weight (max (-w₁) 0 + max (-w₂) 0) n *
        ENNReal.ofReal ((2 : ℝ) ^ (|β + max (-w₁) 0 + max (-w₂) 0| * r))) *
          weight (β + max (-w₁) 0 + max (-w₂) 0) j := by
  let a := max (-w₁) 0
  let b := max (-w₂) 0
  change weight β k * weight a (k + n) * weight b (k + n) ≤
    (weight (a + b) n * ENNReal.ofReal ((2 : ℝ) ^ (|β + a + b| * r))) *
      weight (β + a + b) j
  have hshift (c : ℝ) : weight c (k + n) = weight c k * weight c n := by
    rw [weight, weight, weight, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [mul_add, Real.rpow_add two_pos]
  calc
    _ = weight (a + b) n * weight (β + a + b) k := by
      rw [hshift a, hshift b]
      simp only [weight_add]
      ac_rfl
    _ ≤ _ := by
      rw [mul_assoc]
      have hkj := Finset.mem_Icc.mp hk
      have hj : j ∈ Finset.Icc (k - r) (k + r) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact mul_le_mul_right (weight_le_of_mem_Icc hj) _

end KineticTheory.Boltzmann.NonCutoff

namespace KineticTheory.Boltzmann.NonCutoff

/-- The separated velocity contribution with the kinetic scale larger than
the first-input scale (the term (U_1) in §2.3). -/
theorem sum_velocity_kinetic_dominant_le_of_le (N : ℕ) {β w₁ w₂ : ℝ} (hw : β ≤ w₁ + w₂)
    (x H F : ℕ → ℝ≥0∞) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ (Finset.range (N + 1)).filter (· + 5 ≤ k),
      weight β k * x j * H k * F k) ≤
    (∑' j, x j) * (∑' k, (weight w₁ k * H k) * (weight w₂ k * F k)) := by
  rw [← ENNReal.tsum_mul_left]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum _)
  calc
    _ ≤ (∑ j ∈ (Finset.range (N + 1)).filter (· + 5 ≤ k), x j) *
        ((weight w₁ k * H k) * (weight w₂ k * F k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ weight (w₁ + w₂) k * x j * H k * F k := by
          gcongr
          exact weight_mono hw k
        _ = _ := by rw [weight_add]; ac_rfl
    _ ≤ _ := mul_le_mul_left (ENNReal.sum_le_tsum _) _

/-- The separated velocity contribution with the kinetic scale larger than
the first-input scale (the term (U_1) in §2.3). -/
theorem sum_velocity_kinetic_dominant_le (N : ℕ) {β w₁ w₂ : ℝ} (hw : w₁ + w₂ = β)
    (x H F : ℕ → ℝ≥0∞) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ (Finset.range (N + 1)).filter (· + 5 ≤ k),
      weight β k * x j * H k * F k) ≤
    (∑' j, x j) * (∑' k, (weight w₁ k * H k) * (weight w₂ k * F k)) := by
  exact sum_velocity_kinetic_dominant_le_of_le N hw.ge x H F

/-- The separated velocity contribution with the first-input scale larger
than the kinetic scale (the term (U_2) in §2.3). The (L^2) contribution
only occurs for the low kinetic block. -/
theorem exists_sum_velocity_input_dominant_le_of_weight (β w₁ w₂ δ : ℝ) (hδ : 0 < δ)
    {u : ℝ} (hu : β + (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u + (w₁ + w₂)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (N : ℕ) (x y H F : ℕ → ℝ≥0∞),
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ (Finset.range (N + 1)).filter (· + 5 ≤ j),
        (weight β k * x j + if k = 0 then y j else 0) * H j * F j) ≤
      (A * (∑' j, weight u j * x j) +
          (∑' j, (weight (max (-(w₁ + w₂)) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)) *
        (∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)) := by
  let v := if 0 < β then 0 else if β = 0 then δ else -β
  obtain ⟨A, hA, hsum⟩ := exists_sum_range_kineticWeight_le β δ hδ
  refine ⟨A, hA, fun N x y H F => ?_⟩
  let T := Finset.range (N + 1)
  let X := ∑' j, weight u j * x j
  let Y := (∑' j, (weight (max (-(w₁ + w₂)) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)
  have hrow (j : ℕ) : (∑ k ∈ T.filter (· + 5 ≤ j),
        (weight β k * x j + if k = 0 then y j else 0) * H j * F j) ≤
      (A * X + Y) * ((weight w₁ j * H j) * (weight w₂ j * F j)) := by
    have hs : T.filter (· + 5 ≤ j) ⊆ Finset.range (j + 1) := by
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    have hx : (∑ k ∈ T.filter (· + 5 ≤ j), weight β k) * x j ≤
        (A * X) * weight (w₁ + w₂) j := by
      refine (mul_le_mul_left ((Finset.sum_le_sum_of_subset hs).trans (hsum j)) _).trans ?_
      calc
        _ ≤ (A * weight (u + (w₁ + w₂)) j) * x j :=
          mul_le_mul_left (mul_le_mul_right (weight_mono hu j) _) _
        _ = (A * (weight u j * x j)) * weight (w₁ + w₂) j := by rw [weight_add]; ac_rfl
        _ ≤ _ := by
          have hxu : weight u j * x j ≤ X := ENNReal.le_tsum (f := fun k => weight u k * x k) j
          exact mul_le_mul_left (mul_le_mul_right hxu _) _
    have hy : y j ≤ Y * weight (w₁ + w₂) j := by
      have hroot : weight (max (-(w₁ + w₂)) 0) j * y j ≤ Y := by
        have hle : (weight (max (-(w₁ + w₂)) 0) j * y j) ^ 2 ≤
            (∑' k, (weight (max (-(w₁ + w₂)) 0) k * y k) ^ 2) * 1 ^ 2 := by
          rw [one_pow, mul_one]
          exact ENNReal.le_tsum (f := fun k => (weight (max (-(w₁ + w₂)) 0) k * y k) ^ 2) j
        simpa only [Y, mul_one] using ENNReal.le_rpow_half_mul_of_sq_le hle
      calc
        _ = weight (-(w₁ + w₂)) j * weight (w₁ + w₂) j * y j := by
          rw [← weight_add, neg_add_cancel, weight_zero, one_mul]
        _ = (weight (-(w₁ + w₂)) j * y j) * weight (w₁ + w₂) j := by ac_rfl
        _ ≤ _ := mul_le_mul_left
          ((mul_le_mul_left (weight_mono (le_max_left _ _) j) _).trans hroot) _
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have he : (∑ k ∈ T.filter (· + 5 ≤ j), if k = 0 then y j else 0) ≤ y j := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp
    refine (mul_le_mul_left (mul_le_mul_left (add_le_add hx (he.trans hy)) _) _).trans_eq ?_
    rw [← add_mul, weight_add]
    ac_rfl
  refine (Finset.sum_le_sum fun j _ => hrow j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

/-- The separated velocity contribution with the first-input scale larger
than the kinetic scale (the term (U_2) in §2.3). The (L^2) contribution
only occurs for the low kinetic block. -/
theorem exists_sum_velocity_input_dominant_le (β w₁ w₂ δ : ℝ) (hδ : 0 < δ)
    (hw : w₁ + w₂ = β) {u : ℝ} (hu : (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (N : ℕ) (x y H F : ℕ → ℝ≥0∞),
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ (Finset.range (N + 1)).filter (· + 5 ≤ j),
        (weight β k * x j + if k = 0 then y j else 0) * H j * F j) ≤
      (A * (∑' j, weight u j * x j) +
          (∑' j, (weight (max (-β) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)) *
        (∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)) := by
  simpa only [hw] using exists_sum_velocity_input_dominant_le_of_weight β w₁ w₂ δ hδ
    (u := u) (by rw [hw]; linarith)

/-- The comparable velocity contribution (U_3), after applying the two
low-cutoff Sobolev costs. -/
theorem exists_sum_velocity_comparable_le_of_nonneg (β w₁ w₂ u v : ℝ) (hv : 0 ≤ v)
    (hu : β + max (-w₁) 0 + max (-w₂) 0 ≤ u) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (N : ℕ) (x y : ℕ → ℝ≥0∞),
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ (Finset.range (N + 1)).filter
          (fun k => j < k + 5 ∧ k < j + 5),
        (weight β k * x j + if k = 0 then y j else 0) *
          weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6)) ≤
      A * ((∑' j, weight u j * x j) +
        (∑' j, (weight (v) j * y j) ^ 2) ^ (1 / 2 : ℝ)) := by
  let p := max (-w₁) 0
  let q := max (-w₂) 0
  let A := weight (p + q) 6 * ENNReal.ofReal ((2 : ℝ) ^ (|β + p + q| * 4))
  let B := weight p 6 * weight q 6
  have hweight (w : ℝ) (j : ℕ) : weight w j ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (hweight _ _) ENNReal.ofReal_ne_top
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (hweight _ _) (hweight _ _)
  refine ⟨9 * A + 5 * B, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) hA, ENNReal.mul_ne_top (by norm_num) hB⟩, ?_⟩
  intro N x y
  let T := Finset.range (N + 1)
  let S (j : ℕ) := T.filter (fun k => j < k + 5 ∧ k < j + 5)
  let X := ∑' j, weight u j * x j
  let Y := (∑' j, (weight (v) j * y j) ^ 2) ^ (1 / 2 : ℝ)
  have hn (j : ℕ) : (S j).card ≤ 9 := by
    refine (Finset.card_le_card (t := Finset.Icc (j - 4) (j + 4)) ?_).trans ?_
    · intro k hk
      have hm := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Nat.card_Icc]
      omega
  have hy (j : ℕ) : y j ≤ Y := by
    have hw : 1 ≤ weight (v) j := by
      rw [← weight_zero j]
      exact weight_mono hv j
    have hle : (weight (v) j * y j) ^ 2 ≤
        (∑' k, (weight (v) k * y k) ^ 2) * 1 ^ 2 := by
      rw [one_pow, mul_one]
      exact ENNReal.le_tsum (f := fun k => (weight v k * y k) ^ 2) j
    exact (le_mul_of_one_le_left zero_le hw).trans (by
      simpa only [Y, mul_one] using ENNReal.le_rpow_half_mul_of_sq_le hle)
  have hrow (j : ℕ) : (∑ k ∈ S j, (weight β k * x j + if k = 0 then y j else 0) *
        weight p (k + 6) * weight q (k + 6)) ≤
      (9 * A) * (weight u j * x j) + if j < 5 then B * Y else 0 := by
    simp only [add_mul, Finset.sum_add_distrib]
    apply add_le_add
    · calc
        _ ≤ ∑ k ∈ S j, A * (weight u j * x j) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hm := (Finset.mem_filter.mp hk).2
          have hi : k ∈ Finset.Icc (j - 4) (j + 4) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          calc
            _ = (weight β k * weight p (k + 6) * weight q (k + 6)) * x j := by ac_rfl
            _ ≤ (A * weight (β + p + q) j) * x j :=
              mul_le_mul_left (weight_mul_lowCutoff_weights_le (n := 6) hi) _
            _ ≤ _ := by
              rw [← mul_assoc]
              exact mul_le_mul_left (mul_le_mul_right (weight_mono hu j) _) _
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          have hcard : ((S j).card : ℝ≥0∞) ≤ 9 := by exact_mod_cast hn j
          calc
            _ ≤ 9 * (A * (weight u j * x j)) := by
              simpa only [A, mul_assoc] using mul_le_mul_left hcard (A * (weight u j * x j))
            _ = _ := by dsimp only [A]; ac_rfl
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq']
      split_ifs with hk hj hj
      · exact mul_le_mul_left (mul_le_mul_left (hy j) _) _ |>.trans_eq (by
          dsimp only [B]
          ac_rfl)
      · have hm := (Finset.mem_filter.mp hk).2
        omega
      · exact zero_le
      · exact le_rfl
  refine (Finset.sum_le_sum fun j _ => hrow j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hcard : (T.filter (· < 5)).card ≤ 5 := by
    simpa using Finset.card_le_card (t := Finset.range 5)
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
  calc
    _ ≤ (9 * A) * X + (5 * B) * Y := by
      refine add_le_add (mul_le_mul_right (ENNReal.sum_le_tsum _) _) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hcard' : ((T.filter (· < 5)).card : ℝ≥0∞) ≤ 5 := by exact_mod_cast hcard
      calc
        _ ≤ 5 * (B * Y) := by simpa only [B, mul_assoc] using mul_le_mul_left hcard' (B * Y)
        _ = _ := by dsimp only [B]; ac_rfl
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)

/-- The comparable velocity contribution (U_3), after applying the two
low-cutoff Sobolev costs. -/
theorem exists_sum_velocity_comparable_le (β w₁ w₂ u : ℝ)
    (hu : β + max (-w₁) 0 + max (-w₂) 0 ≤ u) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (N : ℕ) (x y : ℕ → ℝ≥0∞),
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ (Finset.range (N + 1)).filter
          (fun k => j < k + 5 ∧ k < j + 5),
        (weight β k * x j + if k = 0 then y j else 0) *
          weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6)) ≤
      A * ((∑' j, weight u j * x j) +
        (∑' j, (weight (max (-β) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)) := by
  exact exists_sum_velocity_comparable_le_of_nonneg β w₁ w₂ u _ (le_max_right _ _) hu

/-- The velocity sum, with annular profiles in the separated regimes
and low-cutoff bounds in the comparable regime. -/
theorem exists_sum_velocity_matrix_le_of_weights (β w₁ w₂ δ u : ℝ) (hδ : 0 < δ)
    (hw : β ≤ w₁ + w₂) (hu₀ : 0 ≤ u)
    (hu₁ : β + (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u + (w₁ + w₂))
    (hu₂ : β + max (-w₁) 0 + max (-w₂) 0 ≤ u) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (N : ℕ) (x y H F : ℕ → ℝ≥0∞) (L : ℝ≥0∞),
      (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (weight β k * x j + if k = 0 then y j else 0) *
          if j + 5 ≤ k then H k * F k else if k + 5 ≤ j then H j * F j
          else L * (weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6))) ≤
      A * ((∑' j, weight u j * x j) +
        (∑' j, (weight (max (-(w₁ + w₂)) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)) *
        ((∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)) + L) := by
  obtain ⟨A, hA, ha⟩ := exists_sum_velocity_input_dominant_le_of_weight β w₁ w₂ δ hδ hu₁
  obtain ⟨B, hB, hb⟩ := exists_sum_velocity_comparable_le_of_nonneg β w₁ w₂ u _
    (le_max_right _ _) hu₂
  refine ⟨1 + (A + 1) + B, ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.add_ne_top.mpr ⟨hA, by norm_num⟩⟩,
        hB⟩, ?_⟩
  intro N x y H F L
  let T := Finset.range (N + 1)
  let X := ∑' j, weight u j * x j
  let Y := (∑' j, (weight (max (-(w₁ + w₂)) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)
  let P := ∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)
  let D (k j : ℕ) := weight β k * x j + if k = 0 then y j else 0
  let E (k : ℕ) := weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6)
  have hX : (∑' j, x j) ≤ X := by
    refine ENNReal.tsum_le_tsum fun j => le_mul_of_one_le_left zero_le ?_
    rw [← weight_zero j]
    exact weight_mono hu₀ j
  have h₁ :
      (∑ k ∈ T, ∑ j ∈ T.filter (· + 5 ≤ k), D k j * (H k * F k)) ≤ (X + Y) * (P + L) := by
    have he (k : ℕ) (hk : k ∈ T) :
        (∑ j ∈ T.filter (· + 5 ≤ k), D k j * (H k * F k)) =
          ∑ j ∈ T.filter (· + 5 ≤ k), weight β k * x j * H k * F k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := (Finset.mem_filter.mp hj).2
      simp only [D, if_neg (by omega : k ≠ 0), add_zero, mul_assoc]
    refine (Finset.sum_congr rfl he).trans_le
      ((sum_velocity_kinetic_dominant_le_of_le N hw x H F).trans ?_)
    exact mul_le_mul' (hX.trans le_self_add) le_self_add
  have h₂ :
      (∑ j ∈ T, ∑ k ∈ T.filter (· + 5 ≤ j), D k j * (H j * F j)) ≤
        (A + 1) * (X + Y) * (P + L) := by
    refine (by simpa only [T, D, P, X, Y, mul_assoc] using ha N x y H F :
      (∑ j ∈ T, ∑ k ∈ T.filter (· + 5 ≤ j), D k j * (H j * F j)) ≤ (A * X + Y) * P).trans ?_
    refine mul_le_mul' ?_ le_self_add
    rw [add_mul, mul_add, one_mul]
    exact add_le_add le_self_add le_add_self
  have h₃ :
      (∑ j ∈ T, ∑ k ∈ T.filter (fun k => j < k + 5 ∧ k < j + 5), D k j * (L * E k)) ≤
        B * (X + Y) * (P + L) := by
    have hj (j : ℕ) : (∑ k ∈ T.filter (fun k => j < k + 5 ∧ k < j + 5), D k j * (L * E k)) =
        L * ∑ k ∈ T.filter (fun k => j < k + 5 ∧ k < j + 5), D k j * E k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ac_rfl
    simp_rw [hj, ← Finset.mul_sum]
    rw [mul_comm L]
    apply mul_le_mul' _ le_add_self
    simpa only [T, D, E, mul_assoc] using hb N x y
  have he (k j : ℕ) :
      D k j * (if j + 5 ≤ k then H k * F k else if k + 5 ≤ j then H j * F j else L * E k) =
        (if j + 5 ≤ k then D k j * (H k * F k) else 0) +
        (if k + 5 ≤ j then D k j * (H j * F j) else 0) +
        (if j < k + 5 ∧ k < j + 5 then D k j * (L * E k) else 0) := by
    split_ifs <;> first | omega | simp
  change (∑ k ∈ T, ∑ j ∈ T,
    D k j * (if j + 5 ≤ k then H k * F k else if k + 5 ≤ j then H j * F j else L * E k)) ≤ _
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k j => if k + 5 ≤ j then D k j * (H j * F j) else 0),
    Finset.sum_comm (f := fun k j => if j < k + 5 ∧ k < j + 5 then D k j * (L * E k) else 0)]
  simp_rw [← Finset.sum_filter]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  change _ = (1 + (A + 1) + B) * (X + Y) * (P + L)
  simp only [add_mul, one_mul]

/-- The velocity sum, with annular profiles in the separated regimes
and low-cutoff bounds in the comparable regime. -/
theorem exists_sum_velocity_matrix_le (β w₁ w₂ δ u : ℝ) (hδ : 0 < δ)
    (hw : w₁ + w₂ = β) (hu₀ : 0 ≤ u)
    (hu₁ : (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u)
    (hu₂ : β + max (-w₁) 0 + max (-w₂) 0 ≤ u) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (N : ℕ) (x y H F : ℕ → ℝ≥0∞) (L : ℝ≥0∞),
      (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (weight β k * x j + if k = 0 then y j else 0) *
          if j + 5 ≤ k then H k * F k else if k + 5 ≤ j then H j * F j
          else L * (weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6))) ≤
      A * ((∑' j, weight u j * x j) +
        (∑' j, (weight (max (-β) 0) j * y j) ^ 2) ^ (1 / 2 : ℝ)) *
        ((∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)) + L) := by
  simpa only [hw] using exists_sum_velocity_matrix_le_of_weights β w₁ w₂ δ u hδ hw.ge hu₀
    (by rw [hw]; linarith) hu₂

end KineticTheory.Boltzmann.NonCutoff
