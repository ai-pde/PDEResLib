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
    ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r / 16 ≤ dist x y with hP
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hbd : ∀ m, P m → m ≤ ⌈D ^ 8⌉₊ := by
    rintro _ ⟨t, rfl, ht, hsep⟩
    exact hD.card_le_of_separated hr ht hsep
  obtain ⟨t, hcard, ht, hsep⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le ⌈D ^ 8⌉₊) hP0
  refine ⟨t, hcard ▸ Nat.findGreatest_le _, ht, fun x hx ↦ ?_⟩
  by_contra hx'
  simp only [mem_iUnion, not_exists, mem_ball, not_lt] at hx'
  have hxt : x ∉ t := fun h ↦ by
    have := hx' x h
    rw [dist_self] at this
    linarith
  have h1 : P (t.card + 1) := by
    refine ⟨insert x t, Finset.card_insert_of_notMem hxt, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [hx, ht y hy]
    · intro y hy y' hy' hne
      rcases Finset.mem_insert.1 hy with h1 | h1 <;> rcases Finset.mem_insert.1 hy' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1]
        exact hx' y' h2
      · rw [h2, dist_comm]
        exact hx' y h1
      · exact hsep y h1 y' h2 hne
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
  set n : ℕ := ⌈D ^ 8⌉₊ + 1 with hn
  have hn0 : (0 : ℝ≥0) < n := by positivity
  obtain ⟨ε, hε, hεn⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ (n : ℝ≥0) * (ε * 4 ^ k) = 1 / 2 :=
    ⟨(2 * (n : ℝ≥0) * 4 ^ k)⁻¹, by positivity, by field_simp⟩
  refine ⟨ε, 2 * n * 64 ^ k, hε, ?_⟩
  intro X _ _ _ μ hD N x₀ R a Φ hR hΦ hcov hbd h
  set S : Set (X × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ R ∧ ball q.1 (4 * q.2) ⊆ ball x₀ R} with hS
  set Q : ℝ≥0∞ := ⨆ q ∈ S, ENNReal.ofReal q.2 ^ k * N q.1 q.2 with hQ
  have hQle : ∀ z r, 0 < r → r ≤ R → ball z (4 * r) ⊆ ball x₀ R →
      ENNReal.ofReal r ^ k * N z r ≤ Q := fun z r h1 h2 h3 ↦
    le_iSup₂_of_le (f := fun (q : X × ℝ) (_ : q ∈ S) ↦ ENNReal.ofReal q.2 ^ k * N q.1 q.2) (z, r)
      ⟨h1, h2, h3⟩ le_rfl
  have hQt : Q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := Φ) (a := ENNReal.ofReal R ^ k)
      (by finiteness) hΦ) (iSup₂_le fun q hq ↦ ?_)
    gcongr
    · exact hq.2.1
    · exact hbd _ _ hq.1 hq.2.1 hq.2.2
  have hstep : Q ≤ n * (16 ^ k * ENNReal.ofReal R ^ k * a) + 1 / 2 * Q := by
    refine iSup₂_le fun q hq ↦ ?_
    obtain ⟨z, r⟩ := q
    obtain ⟨hr, hrR, hball⟩ := hq
    dsimp only at hr hrR hball ⊢
    obtain ⟨t, htc, htz, htcov⟩ := hD.exists_finset_cover z hr
    have hone : ∀ y ∈ t, ENNReal.ofReal r ^ k * N y (r / 16) ≤
        16 ^ k * ENNReal.ofReal R ^ k * a + ε * (4 ^ k * Q) := by
      intro y hy
      have hy' := mem_ball.1 (htz y hy)
      have hsub : ∀ s, s ≤ r → ball y s ⊆ ball x₀ R := fun s hs ↦
        (ball_subset_ball' (by linarith)).trans hball
      have h1 := h y (r / 16) (by positivity) (by linarith) (hsub _ (by linarith))
      have h2 := hQle y (r / 4) (by positivity) (by linarith) (hsub _ (by linarith))
      have h3 : ENNReal.ofReal r ^ k * ENNReal.ofReal (R / (r / 16)) ^ k =
          16 ^ k * ENNReal.ofReal R ^ k := by
        rw [← mul_pow, ← mul_pow, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        field_simp
      have h4 : ENNReal.ofReal r ^ k = 4 ^ k * ENNReal.ofReal (r / 4) ^ k := by
        rw [← mul_pow, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
      rw [show 4 * (r / 16) = r / 4 by ring] at h1
      calc ENNReal.ofReal r ^ k * N y (r / 16)
          ≤ ENNReal.ofReal r ^ k * (ENNReal.ofReal (R / (r / 16)) ^ k * a +
              ε * N y (r / 4)) := by gcongr
        _ = ENNReal.ofReal r ^ k * ENNReal.ofReal (R / (r / 16)) ^ k * a +
              ε * (ENNReal.ofReal r ^ k * N y (r / 4)) := by ring
        _ ≤ _ := by
            rw [h3, h4, mul_assoc (4 ^ k)]
            gcongr
    have hcoef : (n : ℝ≥0∞) * (ε * (4 ^ k * Q)) = 1 / 2 * Q := by
      have h6 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
        rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat]
      rw [← h6, ← hεn]
      push_cast
      ring
    calc ENNReal.ofReal r ^ k * N z r ≤ ENNReal.ofReal r ^ k * ∑ y ∈ t, N y (r / 16) := by
          gcongr
          exact hcov z r _ t hr htcov
      _ ≤ ∑ _y ∈ t, (16 ^ k * ENNReal.ofReal R ^ k * a +
            ε * (4 ^ k * Q)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hone
      _ ≤ n * (16 ^ k * ENNReal.ofReal R ^ k * a + ε * (4 ^ k * Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact htc.trans (Nat.le_succ _)
      _ = _ := by rw [mul_add, hcoef]
  have hQ2 : Q ≤ 2 * (n * (16 ^ k * ENNReal.ofReal R ^ k * a)) := by
    have h1 : 1 / 2 * Q ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hQt
    have h2 : 1 / 2 * Q + 1 / 2 * Q = Q := by
      rw [← add_mul, ENNReal.add_halves, one_mul]
    have h3 : 1 / 2 * Q ≤ n * (16 ^ k * ENNReal.ofReal R ^ k * a) :=
      (ENNReal.add_le_add_iff_right h1).1 (h2.trans_le hstep)
    calc Q = 2 * (1 / 2 * Q) := by rw [two_mul, h2]
      _ ≤ _ := by gcongr
  have h1 := (hQle x₀ (R / 4) (by positivity) (by linarith)
    (by rw [show 4 * (R / 4) = R by ring])).trans hQ2
  have h2 : ENNReal.ofReal R ^ k = 4 ^ k * ENNReal.ofReal (R / 4) ^ k := by
    rw [← mul_pow, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  have h3 : ENNReal.ofReal (R / 4) ^ k ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (ENNReal.mul_le_mul_iff_right h3 (by finiteness)).1 (h1.trans (le_of_eq ?_))
  have h4 : (64 : ℝ≥0∞) ^ k = 16 ^ k * 4 ^ k := by
    rw [← mul_pow]
    norm_num
  rw [h2]
  push_cast
  rw [h4]
  ring

end EllipticRegularity
