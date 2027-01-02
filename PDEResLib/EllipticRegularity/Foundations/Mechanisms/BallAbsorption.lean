import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LpComparison

/-!
# Absorption for quantities on balls

Let `N(B)` be a quantity on balls, for example the `L^p` norm of a function on `B`, which is at most
the sum of its values on the balls of a covering. If `N(B_r) ≤ a + ε N(B_{4r})` for all balls inside
a given ball, with a small `ε`, then the last term can be left out on a smaller ball. The proof
covers `B_r` by smaller balls and looks at the supremum of `r^k N(B_r)`.

## Main results

* `IsDoublingWith.exists_finset_cover`: balls are covered by a bounded number of smaller balls.
* `exists_le_of_ball_absorption`: the absorption.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {D : ℝ≥0}

/-- A separated subset of a ball has a bounded number of elements. -/
theorem IsDoublingWith.card_le_of_separated (hD : IsDoublingWith μ D) {z : X} {r : ℝ} (hr : 0 < r)
    {t : Finset X} (ht : ∀ y ∈ t, y ∈ ball z r)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r / 16 ≤ dist x y) : t.card ≤ ⌈D ^ 8⌉₊ := by
  have hdisj : (t : Set X).PairwiseDisjoint fun y ↦ closedBall y (r / 40) := fun x hx y hy hxy ↦
    closedBall_disjoint_closedBall (by linarith [hsep x hx y hy hxy])
  have h1 : ∑ y ∈ t, μ (closedBall y (r / 40)) ≤ μ (closedBall z (2 * r)) := by
    rw [← measure_biUnion_finset hdisj fun y _ ↦ measurableSet_closedBall]
    refine measure_mono (iUnion₂_subset fun y hy ↦ closedBall_subset_closedBall' ?_)
    linarith [mem_ball.1 (ht y hy)]
  have h2 : ∀ y ∈ t, μ (closedBall z (2 * r)) ≤ D ^ 8 * μ (closedBall y (r / 40)) := fun y hy ↦
    (measure_mono (closedBall_subset_closedBall' (by
      have := mem_ball'.1 (ht y hy)
      linarith))).trans (hD.pow_mul_le y (by positivity : 0 < r / 40) 8)
  have h3 : (t.card : ℝ≥0∞) * μ (closedBall z (2 * r)) ≤ D ^ 8 * μ (closedBall z (2 * r)) := by
    calc (t.card : ℝ≥0∞) * μ (closedBall z (2 * r)) = ∑ _y ∈ t, μ (closedBall z (2 * r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ t, D ^ 8 * μ (closedBall y (r / 40)) := Finset.sum_le_sum h2
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have h4 := (ENNReal.mul_le_mul_iff_left (hD.pos z _ (by positivity)) (hD.ne_top z _)).1 h3
  have h5 : (t.card : ℝ≥0) ≤ D ^ 8 := by exact_mod_cast h4
  exact_mod_cast h5.trans (Nat.le_ceil _)

/-- **Coverings by smaller balls.** In a space with a doubling measure every ball of radius `r` is
covered by a bounded number of balls of radius `r/16` with centers in this ball. -/
theorem IsDoublingWith.exists_finset_cover (hD : IsDoublingWith μ D) (z : X) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset X, t.card ≤ ⌈D ^ 8⌉₊ ∧ (∀ y ∈ t, y ∈ ball z r) ∧
      ball z r ⊆ ⋃ y ∈ t, ball y (r / 16) := by
  classical
  set P : ℕ → Prop := fun m ↦ ∃ t : Finset X, t.card = m ∧ (∀ y ∈ t, y ∈ ball z r) ∧
    (t : Set X).Pairwise fun x y ↦ r / 16 ≤ dist x y
  have hbd : ∀ m, P m → m ≤ ⌈D ^ 8⌉₊ := by
    rintro _ ⟨t, rfl, ht, hsep⟩
    exact hD.card_le_of_separated hr ht hsep
  obtain ⟨t, hcard, ht, hsep⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le ⌈D ^ 8⌉₊)
    ⟨∅, rfl, by simp, by simp⟩
  refine ⟨t, hcard ▸ Nat.findGreatest_le _, ht, fun x hx ↦ ?_⟩
  by_contra hx'
  simp only [mem_iUnion, not_exists, mem_ball, not_lt] at hx'
  have hxt : x ∉ t := fun h ↦ by linarith [hx' x h, dist_self x]
  have h1 : P (t.card + 1) := by
    refine ⟨insert x t, Finset.card_insert_of_notMem hxt, by simpa using ⟨hx, ht⟩, ?_⟩
    have : Std.Symm fun x y : X ↦ r / 16 ≤ dist x y := ⟨fun x y h ↦ by rwa [dist_comm]⟩
    rw [Finset.coe_insert, pairwise_insert_of_symm]
    exact ⟨hsep, fun y hy _ ↦ hx' y hy⟩
  have h2 := Nat.le_findGreatest (hbd _ h1) h1
  omega

/-- **Absorption for quantities on balls.** Let `N(z, r) ≥ 0` be at most the sum of its values on
the balls of a finite covering of `B_r(z)`. If `N(z, r) ≤ (R/r)^k a + ε N(z, 4r)` whenever
`B_{4r}(z) ⊆ B_R(x₀)` and `r ≤ R`, then `N(x₀, R/4) ≤ C a`. The constants depend only on the
doubling constant and on `k`. -/
theorem exists_le_of_ball_absorption (D : ℝ≥0) (k : ℕ) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ ∀ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X}, IsDoublingWith μ D → ∀ (N : X → ℝ → ℝ≥0∞) (x₀ : X) (R : ℝ) (a Φ : ℝ≥0∞),
      0 < R → Φ ≠ ∞ →
      (∀ (z : X) (r ρ : ℝ) (t : Finset X), 0 < r → ball z r ⊆ ⋃ y ∈ t, ball y ρ →
        N z r ≤ ∑ y ∈ t, N y ρ) →
      (∀ z r, 0 < r → r ≤ R → ball z (4 * r) ⊆ ball x₀ R → N z r ≤ Φ) →
      (∀ z r, 0 < r → r ≤ R → ball z (4 * r) ⊆ ball x₀ R →
        N z r ≤ ENNReal.ofReal (R / r) ^ k * a + ε * N z (4 * r)) →
      N x₀ (R / 4) ≤ C * a := by
  set n : ℕ := ⌈D ^ 8⌉₊ + 1
  have hn0 : (0 : ℝ≥0) < n := by positivity
  obtain ⟨ε, hε, hεn⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ (n : ℝ≥0) * (ε * 4 ^ k) = 2⁻¹ :=
    ⟨(2 * (n : ℝ≥0) * 4 ^ k)⁻¹, by positivity, by field_simp⟩
  refine ⟨ε, 2 * n * 64 ^ k, hε, ?_⟩
  intro X _ _ _ μ hD N x₀ R a Φ hR hΦ hcov hbd h
  set S : Set (X × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ R ∧ ball q.1 (4 * q.2) ⊆ ball x₀ R}
  -- the supremum `Q` of `(r/R)ᵏ N(z, r)`
  set Q : ℝ≥0∞ := ⨆ q ∈ S, N q.1 q.2 / ENNReal.ofReal (R / q.2) ^ k
  have h0 {r : ℝ} (hr : 0 < r) : ENNReal.ofReal (R / r) ^ k ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQle (z r) (h1 : 0 < r) (h2 : r ≤ R) (h3 : ball z (4 * r) ⊆ ball x₀ R) :
      N z r ≤ ENNReal.ofReal (R / r) ^ k * Q := by
    rw [mul_comm, ← ENNReal.div_le_iff (h0 h1) (by finiteness)]
    exact le_iSup₂_of_le (f := fun (q : X × ℝ) (_ : q ∈ S) ↦
      N q.1 q.2 / ENNReal.ofReal (R / q.2) ^ k) (z, r) ⟨h1, h2, h3⟩ le_rfl
  have hQt : Q ≠ ∞ := ne_top_of_le_ne_top hΦ (iSup₂_le fun q hq ↦
    (ENNReal.div_le_of_le_mul (le_mul_of_le_of_one_le (hbd _ _ hq.1 hq.2.1 hq.2.2)
      (one_le_pow₀ (ENNReal.one_le_ofReal.2 ((one_le_div hq.1).2 hq.2.1))))))
  have hmul (c r : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal (R / (r / c)) ^ k =
      ENNReal.ofReal c ^ k * ENNReal.ofReal (R / r) ^ k := by
    rw [← mul_pow, ← ENNReal.ofReal_mul hc, div_div_eq_mul_div, mul_div_assoc', mul_comm R]
  have hstep : Q ≤ n * (16 ^ k * a) + 2⁻¹ * Q := by
    refine iSup₂_le fun ⟨z, r⟩ ⟨hr, hrR, hball⟩ ↦ ?_
    dsimp only at hr hrR hball ⊢
    rw [ENNReal.div_le_iff (h0 hr) (by finiteness)]
    obtain ⟨t, htc, htz, htcov⟩ := hD.exists_finset_cover z hr
    have hone (y) (hy : y ∈ t) : N y (r / 16) ≤
        ENNReal.ofReal (R / r) ^ k * (16 ^ k * a + ε * (4 ^ k * Q)) := by
      have hsub (s) (hs : s ≤ r) : ball y s ⊆ ball x₀ R :=
        (ball_subset_ball' (by linarith [mem_ball.1 (htz y hy)])).trans hball
      have h1 := h y (r / 16) (by positivity) (by linarith) (hsub _ (by linarith))
      have h2 := hQle y (r / 4) (by positivity) (by linarith) (hsub _ (by linarith))
      rw [hmul _ _ (by norm_num), ENNReal.ofReal_ofNat] at h1 h2
      rw [show 4 * (r / 16) = r / 4 by ring] at h1
      exact h1.trans ((add_le_add le_rfl (mul_le_mul_right h2 _)).trans_eq (by ring))
    calc N z r ≤ ∑ y ∈ t, N y (r / 16) := hcov z r _ t hr htcov
      _ ≤ n * (ENNReal.ofReal (R / r) ^ k * (16 ^ k * a + ε * (4 ^ k * Q))) := by
          refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
          rw [nsmul_eq_mul]
          gcongr
          exact htc.trans (Nat.le_succ _)
      _ = (n * (16 ^ k * a) + ((n * (ε * 4 ^ k) : ℝ≥0) : ℝ≥0∞) * Q) *
            ENNReal.ofReal (R / r) ^ k := by push_cast; ring
      _ = _ := by rw [hεn, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  have hQ2 : Q ≤ 2 * (n * (16 ^ k * a)) := by
    have h1 : 2⁻¹ * Q ≤ n * (16 ^ k * a) := by
      refine (ENNReal.add_le_add_iff_right (by finiteness : 2⁻¹ * Q ≠ ∞)).1 (le_trans ?_ hstep)
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    rwa [← ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top]
  refine (hQle x₀ (R / 4) (by positivity) (by linarith)
    (by rw [show 4 * (R / 4) = R by ring])).trans ?_
  rw [hmul _ _ (by norm_num), div_self hR.ne', ENNReal.ofReal_one, one_pow, mul_one,
    ENNReal.ofReal_ofNat]
  refine (mul_le_mul_right hQ2 _).trans_eq ?_
  push_cast
  rw [show (64 : ℝ≥0∞) = 4 * 16 by norm_num, mul_pow]
  ring

end EllipticRegularity
