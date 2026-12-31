import PDEResLib.EllipticRegularity.Foundations.Covering.ForwardCylinders
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power decay from spreading forward in time

Let `G t`, `t ≥ 1`, be a growing family of sets in space-time; for the Harnack inequality,
`G t = {u ≤ t}`. The family *spreads forward* if a cylinder in which `G (M t)` has small density is
followed by a much larger cylinder which does not meet `G t`. If this holds and `G 1` contains a
point at a later time, then the complement of `G t` in the unit cylinder has measure at most
`C t^{−ε}`.

## Main definitions

* `SpreadsForward W G μ₀ M T ρ R`.

## Main results

* `exists_volume_sdiff_le_rpow_of_spreadsForward`.

## Proof outline

* If the complement of `G (M t)` has density above `1 − μ₀` in a dyadic cylinder `Q`, then the
  forward cylinder of the parent of `Q` lies in the complement of `G t`, and the covering lemma with
  a time delay gives a factor less than one.
* The forward cylinders may leave the unit cylinder. Iterating the hypothesis over cylinders of
  doubled size until the size one shows that the side of `Q` is at most a negative power of `t`,
  so the part outside is small.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- **Spreading forward in time.** If `G (M t)` has density at most `μ₀` in the cylinder
`(t₀ − s², t₀] × B_{s/2}(x₀)`, then `G t` does not meet `{t'} × B̄_{ρs}(x₀)` for the times `t'` in
`[t₀, t₀ + T s²]`. This is required for `t ≥ 1` and `s ≤ 1`, if the cylinder
`[t₀ − s², t'] × B̄_{Rs}(x₀)` lies in the domain `W`. -/
def SpreadsForward (W : Set (ℝ × 𝔼 d)) (G : ℝ → Set (ℝ × 𝔼 d)) (μ₀ M T ρ R : ℝ) : Prop :=
  ∀ (t s t₀ : ℝ) (x₀ : 𝔼 d), 1 ≤ t → 0 < s → s ≤ 1 →
    volume (Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∩ G (M * t)) ≤
      ENNReal.ofReal (μ₀ * s ^ (d + 2)) →
    ∀ t' ∈ Icc t₀ (t₀ + T * s ^ 2), Icc (t₀ - s ^ 2) t' ×ˢ closedBall x₀ (R * s) ⊆ W →
      ∀ y ∈ closedBall x₀ (ρ * s), (t', y) ∉ G t

variable {W : Set (ℝ × 𝔼 d)} {G : ℝ → Set (ℝ × 𝔼 d)} {μ₀ M T ρ R : ℝ}

/-- **Iteration over doubled cylinders.** If the complement of `G t` contains a cylinder of size `s`
and `t ≥ Mⁱ`, then the complement of `G (t / Mⁱ)` contains a cylinder of size `2ⁱ s`. All cylinders
are cut off at the time `b`. -/
private theorem SpreadsForward.iterate (hG : SpreadsForward W G μ₀ M T ρ R)
    (hM : 1 < M) (hT : 4 ≤ T) (hρ : 1 ≤ ρ) (hR : 0 ≤ R) {t s t₀ b : ℝ} {x₀ : 𝔼 d} (hs : 0 < s)
    (hb : t₀ + 4 / 3 ≤ b) (hW : Icc t₀ b ×ˢ closedBall x₀ R ⊆ W)
    (h0 : ∀ t' ∈ Icc t₀ (t₀ + T * s ^ 2), t' ≤ b → ∀ y ∈ closedBall x₀ (ρ * s), (t', y) ∉ G t)
    (i : ℕ) : 2 ^ i * s ≤ 1 → M ^ i ≤ t →
      ∀ t' ∈ Icc (t₀ + 4 / 3 * (4 ^ i - 1) * s ^ 2)
        (t₀ + 4 / 3 * (4 ^ i - 1) * s ^ 2 + T * (2 ^ i * s) ^ 2), t' ≤ b →
          ∀ y ∈ closedBall x₀ (ρ * (2 ^ i * s)), (t', y) ∉ G (t / M ^ i) := by
  have hM0 : 0 < M := by linarith
  have hsq : ∀ i : ℕ, (2 ^ i * s) ^ 2 = 4 ^ i * s ^ 2 := fun i ↦ by
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  induction i with
  | zero =>
    intro _ _
    simpa using h0
  | succ i ih =>
    intro hsi hti t' ht' hb'
    have h2 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
    have h4 : (4 : ℝ) ^ (i + 1) = 4 * 4 ^ i := pow_succ' _ _
    have hM1 : M ^ (i + 1) = M * M ^ i := pow_succ' _ _
    have hMi : 0 < M ^ i := by positivity
    have hs0 : 0 < 2 ^ i * s := by positivity
    have h1 := ih (by rw [h2] at hsi; linarith) (by
      refine le_trans ?_ hti
      rw [hM1]
      exact le_mul_of_one_le_left hMi.le hM.le)
    set s' : ℝ := 2 ^ (i + 1) * s with hs'
    have hs'2 : s' ^ 2 = 4 * (4 ^ i * s ^ 2) := by rw [hs', hsq, h4]; ring
    have hs'1 : s' ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsi
    have hq : 0 < 4 ^ i * s ^ 2 := by positivity
    have h4i : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    have hs2 : 0 < s ^ 2 := by positivity
    have hlow : 0 ≤ 4 / 3 * ((4 : ℝ) ^ i - 1) * s ^ 2 := by
      have : (0 : ℝ) ≤ 4 ^ i - 1 := by linarith
      positivity
    have htime : t₀ + 4 / 3 * (4 ^ (i + 1) - 1) * s ^ 2 - s' ^ 2 =
        t₀ + 4 / 3 * (4 ^ i - 1) * s ^ 2 := by
      rw [hs'2, h4]
      ring
    refine hG (t / M ^ (i + 1)) s' (t₀ + 4 / 3 * (4 ^ (i + 1) - 1) * s ^ 2) x₀
      ((one_le_div (by positivity)).2 hti) (by positivity) hsi ?_ t' ht' (fun q hq' ↦ hW (by
        rw [htime] at hq'
        exact ⟨⟨by linarith [hq'.1.1], hq'.1.2.trans hb'⟩,
          closedBall_subset_closedBall (mul_le_of_le_one_right hR hsi) hq'.2⟩))
    refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) bot_le
    rintro q ⟨hq1, hq2⟩
    have h5 : M * (t / M ^ (i + 1)) = t / M ^ i := by
      rw [hM1]
      field_simp
    rw [h5] at hq2
    refine h1 q.1 ⟨?_, ?_⟩ ?_ q.2 ?_ hq2
    · rw [htime] at hq1
      exact hq1.1.1.le
    · refine hq1.1.2.trans ?_
      have h6 : t₀ + 4 / 3 * (4 ^ (i + 1) - 1) * s ^ 2 =
          t₀ + 4 / 3 * (4 ^ i - 1) * s ^ 2 + s' ^ 2 := by linarith
      rw [h6, hs'2, hsq]
      gcongr
    · refine hq1.1.2.trans (le_trans ?_ hb)
      rw [h4]
      linarith
    · refine ball_subset_closedBall (ball_subset_ball ?_ hq1.2)
      have h7 : s' / 2 = 2 ^ i * s := by rw [hs', h2]; ring
      rw [h7]
      exact le_mul_of_one_le_left hs0.le hρ

/-- A dyadic cylinder of the unit cylinder in which the complement of `G (M t)` has large density.
Its size is a negative power of `t`, and the forward cylinder of its parent does not meet `G t`. -/
private theorem SpreadsForward.dyadic (hG : SpreadsForward W G μ₀ M T ρ R) (hμ₀ : 0 < μ₀)
    (hμ₀' : μ₀ < 1) (hM : 1 < M) {m : ℝ} (hm : 0 < m) (hT : 4 * m + 4 ≤ T) (hρ : 2 * d + 1 ≤ ρ)
    (hR : 0 ≤ R)
    (hGm : ∀ t, 1 ≤ t → MeasurableSet ((parabolicUnitCube d).top ∩ G t)) (hGmono : Monotone G)
    {z : ℝ × 𝔼 d} (hz : z ∈ Icc 2 (T - 1) ×ˢ closedBall (unitCenter d) (ρ - d)) (hzG : z ∈ G 1)
    (hW : Icc (-1) z.1 ×ˢ closedBall (unitCenter d) (R + d) ⊆ W)
    {t : ℝ} (ht : 1 ≤ t) (k : ℕ) {j : ℤ} {n : Fin d → ℤ} (hj : 0 ≤ j ∧ j < 4 ^ k)
    (hn : ∀ i, 0 ≤ n i ∧ n i < 2 ^ k)
    (hdense : ENNReal.ofReal (1 - μ₀) * volume (parabolicDyadicCube k j n) <
      volume (((parabolicUnitCube d).top \ G (M * t)) ∩ parabolicDyadicCube k j n)) :
    (∀ t' ∈ Icc (-(j : ℝ) / 4 ^ k) (-(j : ℝ) / 4 ^ k + T / 4 ^ k), t' ≤ z.1 →
      ∀ y ∈ closedBall (dyadicCenter k n) (ρ * (2 ^ k)⁻¹), (t', y) ∉ G t) ∧ t < M ^ k := by
  set Q := parabolicDyadicCube k j n with hQ
  have hQtop : Q ⊆ (parabolicUnitCube d).top := parabolicDyadicCube_subset_top hj hn
  set s : ℝ := (2 ^ k)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hs2 : s ^ 2 = 1 / 4 ^ k := by
    rw [hs, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  set t₀ : ℝ := -(j : ℝ) / 4 ^ k with ht₀
  set x₀ : 𝔼 d := dyadicCenter k n with hx₀
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have hlow : t₀ - s ^ 2 = -((j : ℝ) + 1) / 4 ^ k := by rw [hs2, ht₀]; ring
  have ht₀1 : -1 ≤ t₀ - s ^ 2 := by
    rw [hlow, le_div_iff₀ h4k]
    have : ((j + 1 : ℤ) : ℝ) ≤ ((4 ^ k : ℤ) : ℝ) := Int.cast_le.2 (by omega)
    push_cast at this
    linarith
  have ht₀0 : t₀ ≤ 0 := by
    rw [ht₀, neg_div, neg_nonpos]
    exact div_nonneg (Int.cast_nonneg hj.1) h4k.le
  have hx₀c : dist x₀ (unitCenter d) ≤ d := by
    have h1 := (hQtop (⟨⟨by rw [← hlow]; linarith [pow_pos hs0 2], le_rfl⟩, dyadicCenter_mem k n⟩ :
      ((t₀, x₀) : ℝ × 𝔼 d) ∈ Q)).2
    have h2 := norm_sub_le_of_mem_dyadicCube h1 (dyadicCenter_mem 0 (0 : Fin d → ℤ))
    rw [dist_eq_norm]
    simpa using h2
  have hball : closedBall x₀ R ⊆ closedBall (unitCenter d) (R + d) :=
    closedBall_subset_closedBall' (by linarith)
  have hT0 : 0 ≤ T := by linarith
  have hsq1 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  -- the density of `G (M t)` in the central cylinder
  have h0 : ∀ t' ∈ Icc t₀ (t₀ + T * s ^ 2), t' ≤ z.1 → ∀ y ∈ closedBall x₀ (ρ * s),
      (t', y) ∉ G t := by
    refine fun t' ht' hb ↦ hG t s t₀ x₀ ht hs0 hs1 ?_ t' ht' fun q hq ↦ hW
      ⟨⟨by linarith [hq.1.1], hq.1.2.trans hb⟩,
        hball (closedBall_subset_closedBall (mul_le_of_le_one_right hR hs1) hq.2)⟩
    have hsub : Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∩ G (M * t) ⊆ Q ∩ G (M * t) := by
      rintro q ⟨hq1, hq2⟩
      refine ⟨⟨?_, ball_dyadicCenter_subset k n hq1.2⟩, hq2⟩
      have := hq1.1
      rwa [hlow] at this
    refine (measure_mono hsub).trans ?_
    have hv : volume Q = ENNReal.ofReal (s ^ (d + 2)) := by
      have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      rw [hQ, parabolicDyadicCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        volume_dyadicCube, ← ENNReal.ofReal_mul (by
          rw [← sub_div]
          exact div_nonneg (by linarith) (by positivity))]
      congr 1
      rw [h4, hs, pow_add]
      field_simp
      ring
    have hvt : volume Q ≠ ∞ := by rw [hv]; exact ENNReal.ofReal_ne_top
    have hQm : MeasurableSet (Q ∩ G (M * t)) := by
      have h1 : Q ∩ G (M * t) = Q ∩ ((parabolicUnitCube d).top ∩ G (M * t)) := by
        rw [← inter_assoc, inter_eq_left.2 hQtop]
      rw [h1]
      exact (measurableSet_parabolicDyadicCube k j n).inter
        (hGm _ (by nlinarith))
    have hcompl : ((parabolicUnitCube d).top \ G (M * t)) ∩ Q = Q \ (Q ∩ G (M * t)) := by
      ext q
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩
        exact ⟨h2, fun h ↦ h1 h.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hQtop h1, fun h ↦ h2 ⟨h1, h⟩⟩, h1⟩
    rw [hcompl] at hdense
    by_contra hcon
    push Not at hcon
    have h2 := ENNReal.add_lt_add hcon hdense
    have h3 := measure_inter_add_sdiff (μ := volume) Q hQm
    rw [inter_eq_right.2 (inter_subset_left : Q ∩ G (M * t) ⊆ Q)] at h3
    rw [h3, hv, ENNReal.ofReal_mul hμ₀.le, ← add_mul,
      ← ENNReal.ofReal_add hμ₀.le (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul] at h2
    exact lt_irrefl _ h2
  refine ⟨by rwa [hs2, mul_one_div] at h0, ?_⟩
  -- the size of the cylinder
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ k * s = 1 := mul_inv_cancel₀ (by positivity)
  have h2 := hG.iterate hM (by linarith)
    (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hR hs0
    (by linarith [hz.1.1]) (fun q hq ↦ hW ⟨⟨by linarith [hq.1.1, pow_pos hs0 2], hq.1.2⟩,
      hball hq.2⟩) h0 k h1.le hcon
  rw [h1, hs2, one_pow, mul_one, mul_one] at h2
  have h3 : 4 / 3 * ((4 : ℝ) ^ k - 1) * (1 / 4 ^ k) ≤ 4 / 3 := by
    rw [mul_one_div, div_le_iff₀ h4k]
    linarith
  have h3' : 0 ≤ 4 / 3 * ((4 : ℝ) ^ k - 1) * (1 / 4 ^ k) := by
    have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 4 ^ k - 1 := by linarith
    positivity
  have h5 : 0 ≤ s ^ 2 := sq_nonneg s
  refine h2 z.1 ⟨?_, ?_⟩ le_rfl z.2 ?_
    (hGmono ((one_le_div (by positivity)).2 hcon) hzG)
  · linarith [hz.1.1]
  · linarith [hz.1.2]
  · refine mem_closedBall.2 ((dist_triangle_right _ _ (unitCenter d)).trans ?_)
    linarith [mem_closedBall.1 hz.2]

/-- A sequence with `a_{k+1} ≤ η (a_k + D qᵏ)`, `η, q < 1`, decays geometrically. -/
theorem exists_le_mul_pow_of_le_mul_add {η D q : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) (hD : 0 ≤ D)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ C ∧ ∀ a : ℕ → ℝ≥0∞, a 0 ≤ 1 →
      (∀ k, a (k + 1) ≤ ENNReal.ofReal η * (a k + ENNReal.ofReal (D * q ^ k))) →
      ∀ k, a k ≤ ENNReal.ofReal (C * r ^ k) := by
  set r : ℝ := max q ((1 + η) / 2) with hr
  have hr0 : 0 < r := hq.trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt hq1 (by linarith)
  have hrη : 0 < r - η := by
    have : (1 + η) / 2 ≤ r := le_max_right _ _
    linarith
  set C : ℝ := max 1 (η * D / (r - η)) with hC
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCD : η * D ≤ C * (r - η) := (div_le_iff₀ hrη).1 (le_max_right _ _)
  refine ⟨r, C, hr0, hr1, le_max_left _ _, fun a h0 h k ↦ ?_⟩
  induction k with
  | zero =>
    refine h0.trans ?_
    rw [pow_zero, mul_one, ENNReal.one_le_ofReal]
    exact le_max_left _ _
  | succ k ih =>
    refine (h k).trans ?_
    calc ENNReal.ofReal η * (a k + ENNReal.ofReal (D * q ^ k))
        ≤ ENNReal.ofReal η * (ENNReal.ofReal (C * r ^ k) + ENNReal.ofReal (D * r ^ k)) := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal ((η * C + η * D) * r ^ k) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hη]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (C * r ^ (k + 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ', ← mul_assoc]
          gcongr
          linarith

/-- **Power decay from spreading forward in time.** Let the growing family `G` spread forward, and
let `G 1` contain a point `z` of `[2, T − 1] × B̄_{ρ−d}(c)`, `c` the centre of the unit cube. Then
the measure of the complement of `G t` in `(−1, 0] × [0, 1)ᵈ` is at most `C t^{−ε}`. The domain is
only required to contain a cylinder which ends at the time of `z`. -/
theorem exists_volume_sdiff_le_rpow_of_spreadsForward (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ M T ρ R : ℝ, 1 < M → T₀ ≤ T → 2 * d + 1 ≤ ρ → 0 ≤ R →
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (W : Set (ℝ × 𝔼 d)) (G : ℝ → Set (ℝ × 𝔼 d)),
        SpreadsForward W G μ₀ M T ρ R →
        (∀ t, 1 ≤ t → MeasurableSet ((parabolicUnitCube d).top ∩ G t)) → Monotone G →
        (∃ z ∈ Icc 2 (T - 1) ×ˢ closedBall (unitCenter d) (ρ - d), z ∈ G 1 ∧
          Icc (-1) z.1 ×ˢ closedBall (unitCenter d) (R + d) ⊆ W) →
        ∀ t : ℝ, 0 < t →
          volume ((parabolicUnitCube d).top \ G t) ≤ ENNReal.ofReal (C * t ^ (-ε)) := by
  set m : ℝ := 2 / μ₀ with hm
  have hm0 : 0 < m := by positivity
  set η : ℝ := (1 - μ₀) * ((m + 1) / m) with hη
  have hη0 : 0 ≤ η := mul_nonneg (by linarith) (by positivity)
  have hη1 : η < 1 := by
    have h1 : (m + 1) / m = 1 + μ₀ / 2 := by rw [hm]; field_simp
    rw [hη, h1]
    nlinarith
  refine ⟨4 * m + 4, by positivity, fun M T ρ R hM hT hρ hR ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  -- the exponent for the size of the cylinders: `(1/4)^k = (M^k)^{−p}`
  set p : ℝ := Real.log 4 / Real.log M with hp
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hp0 : 0 < p := div_pos (Real.log_pos (by norm_num)) hlogM
  have hMp : M ^ p = 4 := by
    rw [Real.rpow_def_of_pos hM0, hp, mul_div_cancel₀ _ hlogM.ne', Real.exp_log (by norm_num)]
  obtain ⟨r, C, hr0, hr1, hC, hdecay⟩ := exists_le_mul_pow_of_le_mul_add (D := 4 * m)
    (q := M ^ (-p)) hη0 hη1 (by positivity) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hM (by linarith))
  have hC0 : 0 < C := by linarith
  -- the exponent of the decay: `M^{−ε} = r`
  set ε : ℝ := -(Real.log r / Real.log M) with hε
  have hε0 : 0 < ε := neg_pos.2 (div_neg_of_neg_of_pos (Real.log_neg hr0 hr1) hlogM)
  have hMε : M ^ (-ε) = r := by
    rw [Real.rpow_def_of_pos hM0, hε, neg_neg, mul_div_cancel₀ _ hlogM.ne', Real.exp_log hr0]
  refine ⟨ε, C / r, hε0, by positivity, fun W G hG hGm hGmono ⟨z, hz, hzG, hW⟩ ↦ ?_⟩
  set Q₀ := (parabolicUnitCube d).top with hQ₀
  have hQ₀v : volume Q₀ = 1 := by
    change volume (parabolicDyadicCube 0 0 0) = 1
    rw [parabolicDyadicCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      volume_dyadicCube]
    simp
  have hQ₀m : MeasurableSet Q₀ := measurableSet_parabolicDyadicCube 0 0 0
  have hone : ∀ k : ℕ, 1 ≤ M ^ k := fun k ↦ one_le_pow₀ hM.le
  have key : ∀ k : ℕ, volume (Q₀ \ G (M ^ k)) ≤ ENNReal.ofReal (C * r ^ k) := by
    refine hdecay (fun k ↦ volume (Q₀ \ G (M ^ k)))
      ((measure_mono sdiff_subset).trans hQ₀v.le) fun k ↦ ?_
    set F : Set (ℝ × 𝔼 d) := (Q₀ \ G (M ^ k)) ∪
      Ioc 0 (4 * m * (M ^ (-p)) ^ k) ×ˢ dyadicCube 0 (0 : Fin d → ℤ) with hF
    have hE : MeasurableSet (Q₀ \ G (M ^ (k + 1))) := by
      rw [← sdiff_inter_self_eq_sdiff, inter_comm]
      exact MeasurableSet.diff hQ₀m (hGm _ (hone _))
    have h1 := measure_le_mul_of_forwardCube (F := F) hm0 hE sdiff_subset (δ := 1 - μ₀)
      (by linarith) (by
        by_contra hcon
        push Not at hcon
        rw [pow_succ'] at hcon
        have h2 := (hG.dyadic hμ₀ hμ₀' hM hm0 hT hρ hR hGm hGmono hz hzG hW (hone k) 0
          (j := 0) (n := 0) (by norm_num) (fun i ↦ by simp) (by
            have h3 : (Q₀ \ G (M * M ^ k)) ∩ parabolicDyadicCube 0 0 0 = Q₀ \ G (M * M ^ k) :=
              inter_eq_left.2 sdiff_subset
            rw [h3]
            exact hcon)).2
        rw [pow_zero] at h2
        exact absurd (hone k) (not_le.2 h2)) (fun l j n hj hn hbad ↦ by
        rw [pow_succ' M] at hbad
        obtain ⟨h2, h3⟩ := hG.dyadic hμ₀ hμ₀' hM hm0 hT hρ hR hGm hGmono hz hzG hW (hone k)
          (l + 1) hj hn hbad
        have h4l : (0 : ℝ) < 4 ^ l := by positivity
        have hdiv1 : ((j / 4 : ℤ) : ℝ) * 4 ≤ j := by exact_mod_cast Int.ediv_mul_le j (by norm_num)
        have hdiv2 : (j : ℝ) < ((j / 4 : ℤ) : ℝ) * 4 + 4 := by
          have := Int.lt_ediv_add_one_mul_self j (by norm_num : (0 : ℤ) < 4)
          have h5 : (j : ℝ) < ((j / 4 : ℤ) + 1) * 4 := by exact_mod_cast this
          linarith
        have hj4 : (0 : ℝ) ≤ ((j / 4 : ℤ) : ℝ) :=
          Int.cast_nonneg (Int.ediv_nonneg hj.1 (by norm_num))
        have hj4' : ((j / 4 : ℤ) : ℝ) + 1 ≤ 4 ^ l := by
          have h5 : j / 4 < 4 ^ l := by
            rw [Int.ediv_lt_iff_lt_mul (by norm_num), ← pow_succ]
            exact hj.2
          exact_mod_cast h5
        have hx₀ : dyadicCenter (l + 1) n ∈ dyadicCube l fun i ↦ n i / 2 := by
          have h6 : ((-(j : ℝ) / 4 ^ (l + 1), dyadicCenter (l + 1) n) : ℝ × 𝔼 d) ∈
              parabolicDyadicCube (l + 1) j n :=
            ⟨⟨div_lt_div_of_pos_right (by linarith) (by positivity), le_rfl⟩,
              dyadicCenter_mem _ _⟩
          have h7 := parabolicDyadicCube_subset l 1 j n h6
          simpa using h7.2
        rintro ⟨τ, y⟩ ⟨⟨hτ1, hτ2⟩, hy⟩
        have hτ1' : -((j / 4 : ℤ) : ℝ) / 4 ^ l < τ := hτ1
        have hτ2' : τ ≤ -((j / 4 : ℤ) : ℝ) / 4 ^ l + m / 4 ^ l := hτ2
        have hy' : y ∈ dyadicCube l fun i ↦ n i / 2 := hy
        have hyG : τ ≤ 0 → ((τ, y) : ℝ × 𝔼 d) ∉ G (M ^ k) := fun hτ ↦ by
          refine h2 τ ⟨?_, ?_⟩ (by linarith [hz.1.1]) y ?_
          · refine le_trans ?_ hτ1'.le
            rw [pow_succ, div_le_div_iff₀ (by positivity) h4l]
            nlinarith
          · refine hτ2'.trans ?_
            rw [← add_div, ← add_div, pow_succ, div_le_div_iff₀ h4l (by positivity)]
            nlinarith
          · rw [mem_closedBall, dist_eq_norm]
            refine (norm_sub_le_of_mem_dyadicCube hy' hx₀).trans ?_
            rw [pow_succ, mul_inv]
            have h5 : (0 : ℝ) < (2 ^ l)⁻¹ := by positivity
            nlinarith
        have hy0 : y ∈ dyadicCube 0 (0 : Fin d → ℤ) := by
          have h6 : ((-((j / 4 : ℤ) : ℝ) / 4 ^ l, y) : ℝ × 𝔼 d) ∈
              parabolicDyadicCube l (j / 4) fun i ↦ n i / 2 :=
            ⟨⟨div_lt_div_of_pos_right (by linarith) (by positivity), le_rfl⟩, hy'⟩
          refine (parabolicDyadicCube_subset_top ⟨Int.ediv_nonneg hj.1 (by norm_num), ?_⟩
            (fun i ↦ ⟨Int.ediv_nonneg (hn i).1 (by norm_num), ?_⟩) h6).2
          · rw [Int.ediv_lt_iff_lt_mul (by norm_num), ← pow_succ]
            exact hj.2
          · rw [Int.ediv_lt_iff_lt_mul (by norm_num), ← pow_succ]
            exact (hn i).2
        rcases le_or_gt τ 0 with hτ | hτ
        · refine Or.inl ⟨⟨⟨?_, ?_⟩, hy0⟩, hyG hτ⟩
          · refine lt_of_le_of_lt ?_ hτ1'
            simp only [Int.cast_zero, zero_add, pow_zero, div_one]
            rw [le_div_iff₀ h4l]
            linarith
          · simpa using hτ
        · refine Or.inr ⟨⟨hτ, hτ2'.trans ?_⟩, hy0⟩
          have h5 : -((j / 4 : ℤ) : ℝ) / 4 ^ l ≤ 0 := by
            rw [neg_div, neg_nonpos]
            positivity
          -- `(1/4)^{l+1} ≤ (M^k)^{−p}`
          have h6 : (M ^ k) ^ p ≤ 4 ^ (l + 1) := by
            calc (M ^ k) ^ p ≤ (M ^ (l + 1)) ^ p := by gcongr
              _ = 4 ^ (l + 1) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, mul_comm,
                    Real.rpow_mul hM0.le, hMp, Real.rpow_natCast]
          have h7 : (M ^ (-p)) ^ k = ((M ^ k) ^ p)⁻¹ := by
            rw [Real.rpow_neg hM0.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le,
              mul_comm, Real.rpow_mul hM0.le, Real.rpow_natCast]
          have h8 : (4 ^ (l + 1) : ℝ)⁻¹ ≤ (M ^ (-p)) ^ k := by
            rw [h7]
            gcongr
          have h9 : m / 4 ^ l = 4 * m * (4 ^ (l + 1) : ℝ)⁻¹ := by
            rw [pow_succ]
            field_simp
          have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * m)
          linarith)
    refine h1.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    gcongr
    refine (measure_union_le _ _).trans ?_
    gcongr
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, volume_dyadicCube]
    simp
  intro t ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine (measure_mono sdiff_subset).trans (hQ₀v.trans_le ?_)
    rw [ENNReal.one_le_ofReal]
    have h1 : 1 ≤ t ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by linarith)
    have h2 : 1 ≤ C / r := (one_le_div hr0).2 (hr1.le.trans hC)
    nlinarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht1 hM
  refine (measure_mono (sdiff_subset_sdiff_right (hGmono hk1))).trans ((key k).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : r ^ (k + 1) ≤ t ^ (-ε) := by
    calc r ^ (k + 1) = (M ^ (k + 1)) ^ (-ε) := by
          rw [← hMε, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le, mul_comm,
            Real.rpow_mul hM0.le, Real.rpow_natCast]
      _ ≤ t ^ (-ε) := Real.rpow_le_rpow_of_nonpos ht hk2.le (by linarith)
  calc C * r ^ k = C / r * r ^ (k + 1) := by rw [pow_succ]; field_simp
    _ ≤ _ := by gcongr

end EllipticRegularity
