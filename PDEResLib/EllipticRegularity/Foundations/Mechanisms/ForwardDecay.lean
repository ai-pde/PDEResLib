import PDEResLib.EllipticRegularity.Foundations.Covering.ForwardCylinders
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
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
      ∀ t' ∈ Icc (t₀ + 4 / 3 * ((2 ^ i * s) ^ 2 - s ^ 2))
        (t₀ + 4 / 3 * ((2 ^ i * s) ^ 2 - s ^ 2) + T * (2 ^ i * s) ^ 2), t' ≤ b →
          ∀ y ∈ closedBall x₀ (ρ * (2 ^ i * s)), (t', y) ∉ G (t / M ^ i) := by
  induction i with
  | zero => exact fun _ _ ↦ by simpa using h0
  | succ i ih =>
    intro hsi hti t' ht' hb'
    rw [show (2 : ℝ) ^ (i + 1) * s = 2 * (2 ^ i * s) by ring] at hsi ht' ⊢
    have h1 := ih (by linarith [(by positivity : 0 < 2 ^ i * s)])
      ((pow_le_pow_right₀ hM.le i.le_succ).trans hti)
    have hsσ : s ≤ 2 ^ i * s := le_mul_of_one_le_left hs.le (one_le_pow₀ one_le_two)
    set σ : ℝ := 2 ^ i * s
    have hσ : 0 < σ := by positivity
    have hsq : s ^ 2 ≤ σ ^ 2 := by gcongr
    have hσ1 : (2 * σ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsi
    refine hG (t / M ^ (i + 1)) (2 * σ) _ x₀ ((one_le_div (by positivity)).2 hti) (by positivity)
      hsi ?_ t' ht' fun q hq ↦ hW ⟨⟨by linarith [hq.1.1], hq.1.2.trans hb'⟩,
        closedBall_subset_closedBall (mul_le_of_le_one_right hR hsi) hq.2⟩
    refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans bot_le
    rintro q ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩
    rw [show M * (t / M ^ (i + 1)) = t / M ^ i by rw [pow_succ]; field_simp] at hq4
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hq3
    exact h1 q.1 ⟨by linarith, by nlinarith⟩ (by linarith [sq_nonneg s]) q.2
      (ball_subset_closedBall (ball_subset_ball (le_mul_of_one_le_left hσ.le hρ) hq3)) hq4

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
  have hQtop : parabolicDyadicCube k j n ⊆ (parabolicUnitCube d).top :=
    parabolicDyadicCube_subset_top hj hn
  have hmem := hQtop (mk_mem_parabolicDyadicCube j (dyadicCenter_mem k n))
  set s : ℝ := (2 ^ k)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsq1 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs2 : s ^ 2 = 1 / 4 ^ k := by
    rw [hs, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  set t₀ : ℝ := -(j : ℝ) / 4 ^ k with ht₀
  set x₀ : 𝔼 d := dyadicCenter k n
  have hlow : t₀ - s ^ 2 = -((j : ℝ) + 1) / 4 ^ k := by rw [hs2, ht₀]; ring
  have ht₀1 : -1 ≤ t₀ - s ^ 2 := by
    have : (j : ℝ) + 1 ≤ 4 ^ k := by exact_mod_cast Int.add_one_le_of_lt hj.2
    rw [hlow, le_div_iff₀ (by positivity)]
    linarith
  have ht₀0 : t₀ ≤ 0 := by simpa using hmem.1.2
  have hx₀c : dist x₀ (unitCenter d) ≤ d := by
    simpa [dist_eq_norm] using norm_sub_le_of_mem_dyadicCube hmem.2 (dyadicCenter_mem 0 0)
  have hball : closedBall x₀ R ⊆ closedBall (unitCenter d) (R + d) :=
    closedBall_subset_closedBall' (by linarith)
  have h0 : ∀ t' ∈ Icc t₀ (t₀ + T * s ^ 2), t' ≤ z.1 → ∀ y ∈ closedBall x₀ (ρ * s),
      (t', y) ∉ G t := by
    refine fun t' ht' hb ↦ hG t s t₀ x₀ ht hs0 hs1 ?_ t' ht' fun q hq ↦ hW
      ⟨⟨by linarith [hq.1.1], hq.1.2.trans hb⟩,
        hball (closedBall_subset_closedBall (mul_le_of_le_one_right hR hs1) hq.2)⟩
    -- the density of `G (M t)` in the central cylinder
    refine (measure_mono (t := parabolicDyadicCube k j n ∩ G (M * t)) ?_).trans
      (not_lt.1 fun hcon ↦ hdense.not_ge ((measure_mono ?_).trans
        (measure_sdiff_le_of_le_measure_inter (A := (parabolicUnitCube d).top ∩ G (M * t)) ?_
          (hGm _ (one_le_mul_of_one_le_of_one_le hM.le ht)) hμ₀.le ?_)))
    · rw [hlow]
      exact inter_subset_inter_left _ (prod_mono subset_rfl (ball_dyadicCenter_subset k n))
    · exact fun q hq ↦ ⟨hq.2, fun h ↦ hq.1.2 h.2⟩
    · rw [Parabolic.volume_parabolicDyadicCube]
      exact ENNReal.ofReal_ne_top
    · rw [← inter_assoc, inter_eq_left.2 hQtop, Parabolic.volume_parabolicDyadicCube,
        ← ENNReal.ofReal_mul hμ₀.le]
      exact hcon.le
  refine ⟨by rwa [hs2, mul_one_div] at h0, not_le.1 fun hcon ↦ ?_⟩
  -- the size of the cylinder
  have h1 : 2 ^ k * s = 1 := mul_inv_cancel₀ (by positivity)
  have h2 := hG.iterate hM (by linarith)
    (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hR hs0
    (by linarith [hz.1.1]) (fun q hq ↦ hW ⟨⟨by linarith [hq.1.1, pow_pos hs0 2], hq.1.2⟩,
      hball hq.2⟩) h0 k h1.le hcon
  rw [h1, one_pow, mul_one, mul_one] at h2
  refine h2 z.1 ⟨by linarith [hz.1.1, sq_nonneg s], by linarith [hz.1.2]⟩ le_rfl z.2
    (mem_closedBall.2 ((dist_triangle_right _ _ (unitCenter d)).trans ?_))
    (hGmono ((one_le_div (by positivity)).2 hcon) hzG)
  linarith [mem_closedBall.1 hz.2]

/-- The position of the forward cylinder of the parent of a dyadic cylinder `Q`, relative to the
final time and the centre of `Q` and to the unit cylinder. -/
private theorem mem_of_mem_forwardCube {m : ℝ} {l : ℕ} {j : ℤ} {n : Fin d → ℤ}
    (hj : 0 ≤ j ∧ j < 4 ^ (l + 1)) (hn : ∀ i, 0 ≤ n i ∧ n i < 2 ^ (l + 1)) {q : ℝ × 𝔼 d}
    (hq : q ∈ forwardCube m l (j / 4) fun i ↦ n i / 2) :
    q.1 ∈ Icc (-(j : ℝ) / 4 ^ (l + 1)) (-(j : ℝ) / 4 ^ (l + 1) + (4 * m + 4) / 4 ^ (l + 1)) ∧
      q.2 ∈ closedBall (dyadicCenter (l + 1) n) (2 * d * (2 ^ (l + 1))⁻¹) ∧
      q.1 ≤ m / 4 ^ l ∧ -1 < q.1 ∧ q.2 ∈ dyadicCube 0 (0 : Fin d → ℤ) := by
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  have h1 := parabolicDyadicCube_subset l 1 j n
    (mk_mem_parabolicDyadicCube j (dyadicCenter_mem (l + 1) n))
  simp only [pow_one] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  have h5 := parabolicDyadicCube_subset_top (parent_index_mem hj hn).1 (parent_index_mem hj hn).2
    (mk_mem_parabolicDyadicCube (j / 4) hq3)
  have h6 : -1 < -((j / 4 : ℤ) : ℝ) / 4 ^ l ∧ -((j / 4 : ℤ) : ℝ) / 4 ^ l ≤ 0 := by
    simpa using h5.1
  refine ⟨⟨h3.trans hq1.le, ?_⟩, ?_, by linarith, by linarith, h5.2⟩
  · have h7 : (4 * m + 4) / 4 ^ (l + 1) = m / 4 ^ l + 1 / 4 ^ l := by rw [pow_succ]; field_simp
    rw [neg_add, add_div] at h2
    dsimp only at h2
    linarith [neg_div ((4 : ℝ) ^ l) 1]
  · rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le_of_mem_dyadicCube hq3 h4).trans_eq ?_
    rw [pow_succ, mul_inv]
    ring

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
    rw [hη, show (m + 1) / m = 1 + μ₀ / 2 by rw [hm]; field_simp]
    nlinarith
  refine ⟨4 * m + 4, by positivity, fun M T ρ R hM hT hρ hR ↦ ?_⟩
  obtain ⟨r, C, hr0, hr1, hC, hdecay⟩ := exists_le_mul_pow_of_le_mul_add (D := 4 * m) (q := 1 / 4)
    hη0 hη1 (by positivity) (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hpow⟩ := exists_le_rpow_neg_of_pow_le hM hr0 hr1 hC
  refine ⟨ε, C / r, hε, by positivity, fun W G hG hGm hGmono ⟨z, hz, hzG, hW⟩ t ht ↦ ?_⟩
  set Q₀ := (parabolicUnitCube d).top
  have hQ₀v : volume Q₀ = 1 := (Parabolic.volume_parabolicDyadicCube 0 0 0).trans (by simp)
  have hone (k : ℕ) : 1 ≤ M ^ k := one_le_pow₀ hM.le
  have key (k : ℕ) : volume (Q₀ \ G (M ^ k)) ≤ ENNReal.ofReal (C * r ^ k) := by
    refine hdecay (fun k ↦ volume (Q₀ \ G (M ^ k)))
      ((measure_mono sdiff_subset).trans hQ₀v.le) (fun k ↦ ?_) k
    have hd (l : ℕ) {j : ℤ} {n : Fin d → ℤ} := hG.dyadic hμ₀ hμ₀' hM hm0 hT hρ hR hGm hGmono hz hzG
      hW (hone k) l (j := j) (n := n)
    rw [← pow_succ'] at hd
    have hE : MeasurableSet (Q₀ \ G (M ^ (k + 1))) := by
      rw [← sdiff_self_inter]
      exact (measurableSet_parabolicDyadicCube 0 0 0).diff (hGm _ (hone _))
    refine (measure_le_mul_of_forwardCube (F := (Q₀ \ G (M ^ k)) ∪
      Ioc 0 (4 * m * (1 / 4) ^ k) ×ˢ dyadicCube 0 (0 : Fin d → ℤ)) hm0 hE sdiff_subset
      (δ := 1 - μ₀) (by linarith) (not_lt.1 fun hcon ↦ ?_) fun l j n hj hn hbad q hq ↦ ?_).trans ?_
    · refine (hone k).not_gt (pow_zero M ▸ (hd 0 (j := 0) (n := 0) (by norm_num)
        (fun i ↦ by simp) ?_).2)
      exact hcon.trans_eq (congrArg volume
        (inter_eq_left.2 (sdiff_subset : Q₀ \ G (M ^ (k + 1)) ⊆ Q₀)).symm)
    · obtain ⟨h2, h3⟩ := hd (l + 1) hj hn hbad
      obtain ⟨h4, h5, h6, h7, h8⟩ := mem_of_mem_forwardCube hj hn hq
      rcases le_or_gt q.1 0 with hτ | hτ
      · exact .inl ⟨⟨by simpa using ⟨h7, hτ⟩, h8⟩, h2 q.1 ⟨h4.1, h4.2.trans (by gcongr)⟩
          (by linarith [hz.1.1]) q.2 (closedBall_subset_closedBall (by gcongr; linarith) h5)⟩
      · have hkl : k ≤ l := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hM).1 h3)
        refine .inr ⟨⟨hτ, h6.trans ?_⟩, h8⟩
        rw [one_div_pow, mul_one_div]
        gcongr
        · linarith
        · norm_num
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
      gcongr
      refine (measure_union_le _ _).trans ?_
      gcongr
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, volume_dyadicCube]
      simp
  simpa using hpow (fun t ↦ volume (Q₀ \ G t)) 1 (fun t ↦ (measure_mono sdiff_subset).trans hQ₀v.le)
    (fun k t hk ↦ by
      rw [mul_one]
      exact (measure_mono (sdiff_subset_sdiff_right (hGmono hk))).trans (key k)) t ht

end EllipticRegularity
