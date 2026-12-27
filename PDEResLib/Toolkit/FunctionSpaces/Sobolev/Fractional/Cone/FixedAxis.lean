import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.HolderTranslation

/-!
# Translation estimates under a fixed-axis cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `G` a Banach space, and `v ∈ E` a fixed vector with `‖v‖ ≤ Λ`. The **fixed-axis cone
condition** on `A ⊆ U` at scale `r₀` is

  `closedBall (x - ρ • v) ρ ⊆ U` for all `x ∈ A` and `0 < ρ < r₀`.

It is the shape of all cone conditions of the old Sobolev layer (see `Core/Domains/Cone.lean`):
`Sobolev.HasConeCondition U A w Λ r₀` gives it with `v = Λ • w`, `‖w‖ ≤ 1`, `0 ≤ Λ`
(`PDEResLib.closedBall_subset_of_forall_add_smul_mem`), and `A ⊆ U` when `0 < r₀` (take
`t = 0`). This file proves the two cone embeddings from the translation estimate with ball room
`HasBallTranslationEstimate μ U g p τ (Λ + 2) M` (`Core/Fractional/Defs.lean`), with the room
constant `Λ + 2` of the old layer, by averaging over the balls `ball (x - ρ • v) ρ` instead of
over cones. The general-cone versions (`Embedding.lean`, `HolderTranslation.lean`) need
the larger room constants `8 (‖c‖ + r)/r`, resp. `8 (3 + 2θ)/θ`.

* The ball `ball (x - (ρ/2) • v) (ρ/2)` has the ball room `closedBall (-(5ρ/4) • v) (5ρ/4)`
  inside `closedBall (x - (7ρ/4) • v) (7ρ/4) ⊆ U`, and it is within `(5 + Λ)ρ/2 ≤ (Λ + 2) 5ρ/4`
  of every ball `ball (y - ρ₂ • v) ρ₂`, `‖x - y‖ ≤ ρ`, `ρ/2 ≤ ρ₂ ≤ ρ`. The two-set average
  estimate `PDEResLib.enorm_setAverage_sub_setAverage_rpow_le_of_translation` compares the two
  averages; Lebesgue points and telescoping give the Hölder estimate, as in
  `HolderTranslation.lean`.
* For the `L^q` bound, a point `z` of the closed cone `{x} ∪ finiteCone x (-v) (2ρ) 1` is
  `x + y` with `‖y + t • v‖ ≤ t`, `0 ≤ t < 2ρ`; it has the ball room
  `closedBall (-(2ρ) • v) (2ρ)` inside `closedBall (x - (t + 2ρ) • v) (t + 2ρ) ⊆ U`, and two such
  points differ by at most `4ρ + 2ρ‖v‖ ≤ (Λ + 2) 2ρ`. This feeds the abstract dyadic estimate
  `PDEResLib.exists_eLpNorm_restrict_le_of_translation`.

## Main results

* `PDEResLib.subset_and_closedBall_subset_of_forall_add_smul_mem`: the old segment-form cone
  condition gives the hypotheses of this file.
* `PDEResLib.exists_enorm_setAverage_ball_sub_le_of_hasBallTranslationEstimate`: averages over
  comparable balls of the cone condition.
* `PDEResLib.exists_ae_edist_setAverage_ball_le_of_hasBallTranslationEstimate`:
  `‖g x - ⨍_{ball (x - ρ • v) ρ} g‖ ≤ C ρ^α M` for a.e. `x ∈ A` and every `0 < 2ρ < r₀`.
* `PDEResLib.exists_null_enorm_sub_le_of_hasBallTranslationEstimate_of_closedBall_subset`:
  **the sharp Hölder estimate**, `‖g x - g y‖ ≤ C ‖x - y‖^α M` for `x, y ∈ A` off a null set with
  `‖x - y‖ < r₀/2`, `α = τ - n/p > 0`.
* `PDEResLib.exists_eLpNorm_restrict_le_of_hasBallTranslationEstimate_of_closedBall_subset`:
  **the `L^q` bound** `‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + M)`, `p ≤ q ≤ ∞`, `1/p - s/n < 1/q`.

## Implementation notes

* No boundedness or measurability of `U` and no measurability of `g` beyond `g ∈ Lᵖ(U)` is
  needed; `A` is measurable only for the `L^q` bound. The constants of the Hölder estimate depend
  only on `μ, p, τ, Λ`; those of the `L^q` bound on `μ, v, r₀, p, q, s`.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

section ConeFixedAxis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {p : ℝ≥0∞} {τ : ℝ}

local notation "n" => (finrank ℝ E : ℝ)

/-! ### Geometry of the fixed-axis cone condition -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Under the fixed-axis cone condition (and `A ⊆ U`), `z ∈ U` as soon as
`‖z - (x - t • v)‖ ≤ t` for some `x ∈ A` and `0 ≤ t < r₀`. -/
private theorem mem_of_norm_sub_sub_smul_le {U A : Set E} {v : E} {r₀ : ℝ} (hAU : A ⊆ U)
    (hball : ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) {x z : E} (hx : x ∈ A)
    {t : ℝ} (ht : t ∈ Ico 0 r₀) (hz : ‖z - (x - t • v)‖ ≤ t) : z ∈ U := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [norm_le_zero_iff, zero_smul, sub_zero, sub_eq_zero] at hz
    exact hz ▸ hAU hx
  · exact hball t ⟨ht0, ht.2⟩ x hx (by rwa [mem_closedBall, dist_eq_norm])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A point of the closed cone `{x} ∪ finiteCone x (-v) h 1` is at distance `≤ t` from
`x - t • v` for some `0 ≤ t < h`. -/
private theorem exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone {x v z : E} {h : ℝ}
    (hh : 0 < h) (hz : z ∈ insert x (finiteCone x (-v) h 1)) :
    ∃ t ∈ Ico 0 h, ‖z - (x - t • v)‖ ≤ t := by
  rcases hz with rfl | ⟨t, ht, u, hu, rfl⟩
  · exact ⟨0, ⟨le_rfl, hh⟩, by simp⟩
  · refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_⟩
    rw [mem_ball, dist_eq_norm] at hu
    rw [show x + t • u - (x - t • v) = t • (u - -v) by rw [smul_sub, smul_neg]; abel,
      norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right ht.1.le hu.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The segment form of the old cone condition (`Sobolev.HasConeCondition U A w Λ r₀` unfolds to
the hypothesis, on `Fin d → ℝ` with the sup norm) gives, for `0 < r₀`, the hypotheses of this
file: `A ⊆ U` (at `t = 0`) and the fixed-axis cone condition with `v = Λ • w` (at `t = 1`). -/
theorem subset_and_closedBall_subset_of_forall_add_smul_mem {U A : Set E} {w : E} {Λ r₀ : ℝ}
    (hr₀ : 0 < r₀) (h : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ∀ x ∈ A, ∀ k : E, ‖k + (Λ * ρ) • w‖ ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, x + t • k ∈ U) :
    A ⊆ U ∧ ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • (Λ • w)) ρ ⊆ U := by
  refine ⟨fun x hx => ?_, closedBall_subset_of_forall_add_smul_mem h⟩
  have hρ : 0 < r₀ / 2 := half_pos hr₀
  simpa using h (r₀ / 2) hρ (by linarith) x hx (-((Λ * (r₀ / 2)) • w)) (by simp [hρ.le]) 0
    ⟨le_rfl, zero_le_one⟩

/-! ### The `L^q` bound -/

variable (μ G) in
/-- **The `L^q` bound under the fixed-axis cone condition**, from a translation estimate with
ball room of room constant `Λ + 2`. Let `‖v‖ ≤ Λ`, `r₀ > 0`, `1 ≤ p < ∞`, `p ≤ q ≤ ∞` and
`1/p - s/n < 1/q` (`n = dim E`). There is `C < ∞`, depending only on `μ, v, r₀, p, q, s`, such
that for all sets `A ⊆ U`, `A` measurable, with `closedBall (x - ρ • v) ρ ⊆ U` for `x ∈ A`,
`0 < ρ < r₀`, and every `g ∈ Lᵖ(U; G)` with `HasBallTranslationEstimate μ U g p s (Λ + 2) M`,
`‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + M)`. -/
theorem exists_eLpNorm_restrict_le_of_hasBallTranslationEstimate_of_closedBall_subset {v : E}
    {Λ r₀ : ℝ} (hv : ‖v‖ ≤ Λ) (hr₀ : 0 < r₀) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hpq : p ≤ q) {s : ℝ} (hpqs : 1 / p.toReal - s / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U A : Set E) (g : E → G) (M : ℝ≥0∞), MeasurableSet A → A ⊆ U →
      (∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) → MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p s (Λ + 2) M →
      eLpNorm g q (μ.restrict A) ≤ C * (eLpNorm g p (μ.restrict U) + M) := by
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_of_translation μ (F := G) (-v) one_pos
    (half_pos hr₀) hp1 hp hpq hpqs
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hΛ : 0 ≤ Λ := (norm_nonneg v).trans hv
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ s) with hK_def
  refine ⟨C * (1 + K), ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩), fun U A g M hA hAU hball hg hT => ?_⟩
  have hmem := fun {x z : E} (hx : x ∈ A) {t : ℝ} (ht : t ∈ Ico 0 r₀)
    (hz : ‖z - (x - t • v)‖ ≤ t) => mem_of_norm_sub_sub_smul_le hAU hball hx ht hz
  refine (hmain U A g (K * M) hA hAU (fun x hx z hz => ?_) hg ?_).trans ?_
  · obtain ⟨t, ht, hzt⟩ := exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone (half_pos hr₀)
      (mem_insert_of_mem _ hz)
    exact hmem hx ⟨ht.1, by linarith [ht.2]⟩ hzt
  · intro ρ hρ S k hS hSk
    have hρ0 : 0 < ρ := hρ.1
    have hρr : 4 * ρ < r₀ := by linarith [hρ.2]
    rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · simp
    -- the points of `S` and their translates lie in `U`, with ball room
    have hSU : S ⊆ U := fun z hz => by
      obtain ⟨x, hx, h₁, -⟩ := hSk z hz
      obtain ⟨t, ht, hzt⟩ := exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone (by positivity) h₁
      exact hmem hx ⟨ht.1, by linarith [ht.2]⟩ hzt
    have hSkU : ∀ z ∈ S, z + k ∈ U := fun z hz => by
      obtain ⟨x, hx, -, h₂⟩ := hSk z hz
      obtain ⟨t, ht, hzt⟩ := exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone (by positivity) h₂
      exact hmem hx ⟨ht.1, by linarith [ht.2]⟩ hzt
    have hroom : ∀ z ∈ S, ∀ b ∈ closedBall (-((2 * ρ) • v)) (2 * ρ), z + b ∈ U :=
      fun z hz b hb => by
        obtain ⟨x, hx, h₁, -⟩ := hSk z hz
        obtain ⟨t, ht, hzt⟩ :=
          exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone (by positivity) h₁
        rw [mem_closedBall, dist_eq_norm] at hb
        refine mem_of_norm_sub_sub_smul_le hAU hball hx (t := t + 2 * ρ)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
        calc ‖z + b - (x - (t + 2 * ρ) • v)‖ = ‖(z - (x - t • v)) + (b - -((2 * ρ) • v))‖ := by
              congr 1; rw [add_smul]; abel
          _ ≤ t + 2 * ρ := (norm_add_le _ _).trans (add_le_add hzt hb)
    have hc : ‖-((2 * ρ) • v)‖ ≤ (Λ + 2) * (2 * ρ) := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg v]
    have hk : ‖k‖ ≤ (Λ + 2) * (2 * ρ) := by
      obtain ⟨x, -, h₁, h₂⟩ := hSk z₀ hz₀
      obtain ⟨t₁, ht₁, e₁⟩ :=
        exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone (by positivity) h₁
      obtain ⟨t₂, ht₂, e₂⟩ :=
        exists_norm_sub_sub_smul_le_of_mem_insert_finiteCone (by positivity) h₂
      have e₃ : ‖(t₁ - t₂) • v‖ ≤ 2 * ρ * Λ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (abs_sub_le_iff.2 ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1,
          ht₂.2]⟩) hv (norm_nonneg v) (by positivity)
      calc ‖k‖ = ‖(z₀ + k - (x - t₂ • v)) - (z₀ - (x - t₁ • v)) + (t₁ - t₂) • v‖ := by
            congr 1; rw [sub_smul]; abel
        _ ≤ ‖z₀ + k - (x - t₂ • v)‖ + ‖z₀ - (x - t₁ • v)‖ + ‖(t₁ - t₂) • v‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (Λ + 2) * (2 * ρ) := by nlinarith [ht₁.2, ht₂.2]
    have hest := hT S k (-((2 * ρ) • v)) (2 * ρ) hS (by positivity) hSU hSkU hroom hc hk
    rw [eLpNorm_le_iff_lintegral_rpow_le ?_ hp0 hp]
    swap
    · have hgS : ∀ {T : Set E}, T ⊆ U → AEStronglyMeasurable g (μ.restrict T) := fun hTU =>
        hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hTU le_rfl)
      have hV : MeasurableSet ((· + (-k)) ⁻¹' S) := measurable_add_const _ hS
      exact (AEStronglyMeasurable.comp_add_right_restrict hV
        (hgS fun z hz => by simpa using hSkU _ hz) fun x hx => by simpa using hx).sub (hgS hSU)
    refine hest.trans_eq ?_
    rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hP.le, hK_def,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      hP.le, ← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_comm ρ 2]
  · calc C * (eLpNorm g p (μ.restrict U) + K * M)
        ≤ C * ((1 + K) * (eLpNorm g p (μ.restrict U) + M)) := by
          gcongr
          calc eLpNorm g p (μ.restrict U) + K * M
              ≤ (1 + K) * eLpNorm g p (μ.restrict U) + (1 + K) * M := by
                gcongr
                · exact le_mul_of_one_le_left (by positivity) le_self_add
                · exact le_add_self
            _ = _ := by ring
      _ = _ := by ring

/-! ### Averages over the balls of the cone condition -/

/-- **Averages over comparable balls of the fixed-axis cone condition, translation form**: for
`1 ≤ p < ∞` and `Λ` there is `C < ∞` such that for `‖v‖ ≤ Λ`, `closedBall (x - ρ • v) ρ ⊆ U`
for `x ∈ A`, `0 < ρ < r₀`, every `g ∈ Lᵖ(U)` with
`HasBallTranslationEstimate μ U g p τ (Λ + 2) M`, vertices `x, y ∈ A` with `‖x - y‖ ≤ ρ`,
`2ρ < r₀`, and `ρ/2 ≤ ρ₂ ≤ ρ`,
`‖⨍_{ball (x - (ρ/2) • v) (ρ/2)} g - ⨍_{ball (y - ρ₂ • v) ρ₂} g‖ₑ ≤ C ρ^{τ - n/p} M`. -/
theorem exists_enorm_setAverage_ball_sub_le_of_hasBallTranslationEstimate (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (Λ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U A : Set E) (g : E → G) (M : ℝ≥0∞) (v : E) (r₀ : ℝ), ‖v‖ ≤ Λ →
      (∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) → MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p τ (Λ + 2) M →
      ∀ (x y : E) (ρ ρ₂ : ℝ), x ∈ A → y ∈ A → 0 < ρ → ρ / 2 ≤ ρ₂ → ρ₂ ≤ ρ → ‖x - y‖ ≤ ρ →
        2 * ρ < r₀ →
        ‖⨍ z in ball (x - (ρ / 2) • v) (ρ / 2), g z ∂μ - ⨍ z in ball (y - ρ₂ • v) ρ₂, g z ∂μ‖ₑ ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * M := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set c : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ finrank ℝ E) * μ (ball (0 : E) 1)
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos μ _ one_pos).ne'
  set K : ℝ≥0∞ := c⁻¹ * c⁻¹ * (ENNReal.ofReal (((5 + Λ) / 2) ^ finrank ℝ E) *
    μ (ball (0 : E) 1)) * ENNReal.ofReal ((5 / 4) ^ (τ * p.toReal))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 hc) (ENNReal.inv_ne_top.2 hc))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top
  refine ⟨K ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK,
    fun U A g M v r₀ hv hball hg hT x y ρ ρ₂ hx hy hρ hρ₂ hρ₂' hxy hρr => ?_⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg v).trans hv
  have hvΛ : ∀ t : ℝ, 0 ≤ t → ‖t • v‖ ≤ t * Λ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hv ht
  -- a strongly measurable representative
  set g' := hg.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[μ.restrict U] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g' p (μ.restrict U) := hg.ae_eq hgg'
  have hT' := hT.congr_ae hgg'
  set A' := ball (x - (ρ / 2) • v) (ρ / 2)
  set B' := ball (y - ρ₂ • v) ρ₂
  have hAU : A' ⊆ U := ball_subset_closedBall.trans (hball _ ⟨by positivity, by linarith⟩ x hx)
  have hBU : B' ⊆ U := ball_subset_closedBall.trans (hball _ ⟨by linarith, by linarith⟩ y hy)
  have hAm : MeasurableSet A' := measurableSet_ball
  have hBm : MeasurableSet B' := measurableSet_ball
  have hvol : ∀ (z : E) (r : ℝ), ρ / 2 ≤ r →
      c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ μ (ball z r) := fun z r hr => by
    rw [Measure.addHaar_ball_of_pos μ z (by linarith), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    gcongr
    linarith
  have hρn : 0 < ρ ^ finrank ℝ E := by positivity
  have hc0 : c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≠ 0 :=
    mul_ne_zero hc (ENNReal.ofReal_pos.2 hρn).ne'
  have hA0 : μ A' ≠ 0 := ((pos_iff_ne_zero.2 hc0).trans_le (hvol _ _ le_rfl)).ne'
  have hB0 : μ B' ≠ 0 := ((pos_iff_ne_zero.2 hc0).trans_le (hvol _ _ hρ₂)).ne'
  have hAt : μ A' ≠ ∞ := measure_ball_lt_top.ne
  have hBt : μ B' ≠ ∞ := measure_ball_lt_top.ne
  -- the mutual distances and the ball room
  have hD : ∀ a ∈ A', ∀ b ∈ B', ‖b - a‖ ≤ (5 + Λ) / 2 * ρ := fun a ha b hb => by
    rw [mem_ball, dist_eq_norm] at ha hb
    have e₁ := hvΛ (ρ₂ - ρ / 2) (by linarith)
    have e₂ : (ρ₂ - ρ / 2) * Λ ≤ ρ / 2 * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
    calc ‖b - a‖ = ‖(b - (y - ρ₂ • v)) - (a - (x - (ρ / 2) • v)) + (y - x) -
          (ρ₂ - ρ / 2) • v‖ := by
          congr 1; rw [sub_smul]; abel
      _ ≤ ‖b - (y - ρ₂ • v)‖ + ‖a - (x - (ρ / 2) • v)‖ + ‖y - x‖ + ‖(ρ₂ - ρ / 2) • v‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ (5 + Λ) / 2 * ρ := by
          rw [norm_sub_rev] at hxy
          nlinarith
  set s := 5 / 4 * ρ with hs
  have hLr : (5 + Λ) / 2 * ρ ≤ (Λ + 2) * s := by rw [hs]; nlinarith
  have htr : ∀ k : E, ‖k‖ ≤ (5 + Λ) / 2 * ρ →
      ∫⁻ z in {z | z ∈ A' ∧ z + k ∈ B'}, ‖g' (z + k) - g' z‖ₑ ^ p.toReal ∂μ ≤
        ENNReal.ofReal (s ^ (τ * p.toReal)) * M ^ p.toReal := fun k hk => by
    refine hT' _ k (-(s • v)) s (hAm.inter (measurable_add_const k hBm)) (by positivity)
      (fun z hz => hAU hz.1) (fun z hz => hBU hz.2) (fun z hz b hb => ?_) ?_ (hk.trans hLr)
    · have hz' : ‖z - (x - (ρ / 2) • v)‖ < ρ / 2 := by
        have := hz.1
        rwa [mem_ball, dist_eq_norm] at this
      rw [mem_closedBall, dist_eq_norm] at hb
      refine hball (ρ / 2 + s) ⟨by positivity, by linarith⟩ x hx ?_
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z + b - (x - (ρ / 2 + s) • v)‖ = ‖(z - (x - (ρ / 2) • v)) + (b - -(s • v))‖ := by
            congr 1; rw [add_smul]; abel
        _ ≤ ρ / 2 + s := (norm_add_le _ _).trans (add_le_add hz'.le hb)
    · rw [norm_neg]
      exact (hvΛ s (by positivity)).trans (by nlinarith)
  have hmain := enorm_setAverage_sub_setAverage_rpow_le_of_translation
    hg.aestronglyMeasurable.stronglyMeasurable_mk hAm hBm hA0 hAt hB0 hBt
    (hg'.integrableOn_of_subset hp hAU hAt) (hg'.integrableOn_of_subset hp hBU hBt) hP hD htr
  -- back to `g`
  have hav : ∀ S ⊆ U, ⨍ z in S, g z ∂μ = ⨍ z in S, g' z ∂μ := fun S hS =>
    average_congr (ae_restrict_of_ae_restrict_of_subset hS hgg')
  rw [hav A' hAU, hav B' hBU]
  -- the constant
  have hinv : ∀ X : ℝ≥0∞, c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ X →
      X⁻¹ ≤ c⁻¹ * ENNReal.ofReal (ρ ^ (-n)) := fun X hX => by
    refine (ENNReal.inv_le_inv.2 hX).trans_eq ?_
    rw [ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.2 hρn).ne'),
      ← ENNReal.ofReal_inv_of_pos hρn, Real.rpow_neg hρ.le, Real.rpow_natCast]
  have hreal : ρ ^ (-n) * ρ ^ (-n) * ρ ^ finrank ℝ E * ρ ^ (τ * p.toReal) =
      ρ ^ (τ * p.toReal - n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have h5 : 0 ≤ ((5 + Λ) / 2) ^ finrank ℝ E := pow_nonneg (by linarith) _
  have hbound : ‖⨍ z in A', g' z ∂μ - ⨍ z in B', g' z ∂μ‖ₑ ^ p.toReal ≤
      K * ENNReal.ofReal (ρ ^ (τ * p.toReal - n)) * M ^ p.toReal := by
    refine hmain.trans ?_
    rw [Measure.addHaar_closedBall μ _ (by positivity), mul_pow, ← hreal]
    calc (μ A')⁻¹ * ((μ B')⁻¹ * (ENNReal.ofReal (((5 + Λ) / 2) ^ finrank ℝ E *
          ρ ^ finrank ℝ E) * μ (ball 0 1) *
          (ENNReal.ofReal (s ^ (τ * p.toReal)) * M ^ p.toReal)))
        ≤ (c⁻¹ * ENNReal.ofReal (ρ ^ (-n))) * ((c⁻¹ * ENNReal.ofReal (ρ ^ (-n))) *
          (ENNReal.ofReal (((5 + Λ) / 2) ^ finrank ℝ E * ρ ^ finrank ℝ E) * μ (ball 0 1) *
          (ENNReal.ofReal (s ^ (τ * p.toReal)) * M ^ p.toReal))) := by
          gcongr
          · exact hinv _ (hvol _ _ le_rfl)
          · exact hinv _ (hvol _ _ hρ₂)
      _ = _ := by
          rw [hs, Real.mul_rpow (by positivity) hρ.le, ENNReal.ofReal_mul h5,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  refine (le_rpow_one_div_mul_of_rpow_le hq hbound).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hρ.le]
  congr 3
  field_simp

/-- **Ball averages at almost every point, translation form**: for `1 ≤ p < ∞`, `τ p > n`,
`α = τ - n/p` and `Λ` there is `C < ∞` such that for `‖v‖ ≤ Λ`, `A ⊆ U` with
`closedBall (x - ρ • v) ρ ⊆ U` for `x ∈ A`, `0 < ρ < r₀`, and every `g ∈ Lᵖ(U)` with
`HasBallTranslationEstimate μ U g p τ (Λ + 2) M`, for a.e. `x ∈ A` and every `ρ > 0` with
`2ρ < r₀`, `‖g x - ⨍_{ball (x - ρ • v) ρ} g‖ₑ ≤ C ρ^α M`. -/
theorem exists_ae_edist_setAverage_ball_le_of_hasBallTranslationEstimate (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hτn : n < τ * p.toReal) (Λ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U A : Set E) (g : E → G) (M : ℝ≥0∞) (v : E) (r₀ : ℝ), ‖v‖ ≤ Λ →
      A ⊆ U → (∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) →
      MemLp g p (μ.restrict U) → HasBallTranslationEstimate μ U g p τ (Λ + 2) M →
      ∀ᵐ x ∂μ, x ∈ A → ∀ ρ : ℝ, 0 < ρ → 2 * ρ < r₀ →
        edist (g x) (⨍ z in ball (x - ρ • v) ρ, g z ∂μ) ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * M := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set α := τ - n / p.toReal with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_iff₀ hq]
    exact hτn
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_ball_sub_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' Λ
  set r : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ α)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  set C₂ := C₁ * (1 - r)⁻¹
  refine ⟨C₂, ENNReal.mul_ne_top hC₁ (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'),
    fun U A g M v r₀ hv hAU hball hg hT => ?_⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg v).trans hv
  set T := toMeasurable μ U
  have hT' : MeasurableSet T := measurableSet_toMeasurable μ U
  set f := T.indicator g with hf_def
  have hf : LocallyIntegrable f μ := by
    refine MemLp.locallyIntegrable ?_ hp
    rw [memLp_indicator_iff_restrict hT'.nullMeasurableSet, Measure.restrict_toMeasurable_of_sFinite]
    exact hg
  set R : ℝ≥0∞ := ENNReal.ofReal ((1 + Λ) ^ finrank ℝ E)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_lintegral_enorm_sub_div
    hf] with x hx hxA ρ hρ hρr
  have hxT : x ∈ T := subset_toMeasurable μ U (hAU hxA)
  set ρs : ℕ → ℝ := fun N => ρ * (1 / 2) ^ N with hρs_def
  have hρs : ∀ N, 0 < ρs N := fun N => by positivity
  have hρsle : ∀ N, ρs N ≤ ρ := fun N =>
    mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hρsucc : ∀ N, ρs (N + 1) = ρs N / 2 := fun N => by
    simp only [hρs_def, pow_succ]
    ring
  set a : ℕ → G := fun N => ⨍ z in ball (x - ρs N • v) (ρs N), g z ∂μ with ha
  have hKN : ∀ N, ball (x - ρs N • v) (ρs N) ⊆ U := fun N =>
    ball_subset_closedBall.trans (hball _ ⟨hρs N, by linarith [hρsle N, hρs N]⟩ x hxA)
  -- the ball averages converge to `g x`
  have hδ : Tendsto (fun N => 1 * (ρs N * (1 + Λ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => by
      simp only [mem_Ioi, one_mul]; exact mul_pos (hρs N) (by linarith)⟩
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ρ).mul_const (1 + Λ)
    simpa [hρs_def] using h0
  have hleb := hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 1)
    (fun _ => x) _ hδ (Eventually.of_forall fun N => mem_closedBall_self (by
      have := hρs N; nlinarith)))
  have hdom : ∀ N, edist (a N) (g x) ≤ R *
      ((∫⁻ y in closedBall x (1 * (ρs N * (1 + Λ))), ‖f y - f x‖ₑ ∂μ) /
        μ (closedBall x (1 * (ρs N * (1 + Λ))))) := fun N => by
    set K := ball (x - ρs N • v) (ρs N)
    set B := closedBall x (1 * (ρs N * (1 + Λ)))
    have hKm : MeasurableSet K := measurableSet_ball
    have hKt : μ K ≠ ∞ := measure_ball_lt_top.ne
    have hK0 : μ K ≠ 0 := (measure_ball_pos μ _ (hρs N)).ne'
    have hB0 : μ B ≠ 0 :=
      (measure_closedBall_pos μ _ (by have := hρs N; rw [one_mul]; positivity)).ne'
    have hBt : μ B ≠ ∞ := measure_closedBall_lt_top.ne
    have hgK := hg.integrableOn_of_subset hp (hKN N) hKt
    have h1 : ‖a N - g x‖ₑ ≤ (μ K)⁻¹ * ∫⁻ z in K, ‖g z - g x‖ₑ ∂μ := by
      simpa using enorm_setAverage_sub_rpow_le hK0 hKt hgK (g x) le_rfl
    have h2 : ∫⁻ z in K, ‖g z - g x‖ₑ ∂μ ≤ ∫⁻ y in B, ‖f y - f x‖ₑ ∂μ := by
      refine le_trans (le_of_eq (setLIntegral_congr_fun hKm fun z hz => ?_))
        (lintegral_mono_set fun z hz => ?_)
      · rw [hf_def, indicator_of_mem (subset_toMeasurable μ U (hKN N hz)),
          indicator_of_mem hxT]
      · rw [mem_closedBall, dist_eq_norm, one_mul]
        rw [mem_ball, dist_eq_norm] at hz
        have hv' : ‖ρs N • v‖ ≤ ρs N * Λ := by
          rw [norm_smul, Real.norm_of_nonneg (hρs N).le]
          exact mul_le_mul_of_nonneg_left hv (hρs N).le
        calc ‖z - x‖ = ‖(z - (x - ρs N • v)) - ρs N • v‖ := by congr 1; abel
          _ ≤ ‖z - (x - ρs N • v)‖ + ‖ρs N • v‖ := norm_sub_le _ _
          _ ≤ ρs N * (1 + Λ) := by linarith
    have hBK : μ B ≤ R * μ K := by
      rw [Measure.addHaar_closedBall μ _ (by have := hρs N; rw [one_mul]; positivity),
        Measure.addHaar_ball_of_pos μ _ (hρs N), one_mul, mul_pow,
        ENNReal.ofReal_mul (pow_nonneg (hρs N).le _)]
      exact le_of_eq (by ring)
    have h3 : (μ K)⁻¹ ≤ R * (μ B)⁻¹ := by
      rw [ENNReal.inv_le_iff_le_mul (fun _ => hK0) (fun h => absurd h hKt)]
      calc (1 : ℝ≥0∞) = μ B * (μ B)⁻¹ := (ENNReal.mul_inv_cancel hB0 hBt).symm
        _ ≤ R * μ K * (μ B)⁻¹ := by gcongr
        _ = μ K * (R * (μ B)⁻¹) := by ring
    rw [edist_eq_enorm_sub]
    calc ‖a N - g x‖ₑ ≤ (μ K)⁻¹ * ∫⁻ y in B, ‖f y - f x‖ₑ ∂μ := h1.trans (by gcongr)
      _ ≤ R * (μ B)⁻¹ * ∫⁻ y in B, ‖f y - f x‖ₑ ∂μ := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hlim : Tendsto a atTop (𝓝 (g x)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have h0 := ENNReal.Tendsto.const_mul hleb (Or.inr ENNReal.ofReal_ne_top : _ ∨ R ≠ ⊤)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      hdom
  -- telescoping
  have hstep : ∀ k : ℕ, edist (a (k + 1)) (a k) ≤ C₁ * ENNReal.ofReal (ρ ^ α) * M * r ^ k :=
    fun k => by
    rw [edist_eq_enorm_sub,
      show a (k + 1) = ⨍ z in ball (x - (ρs k / 2) • v) (ρs k / 2), g z ∂μ by rw [← hρsucc]]
    refine (hC₁b U A g M v r₀ hv hball hg hT x x (ρs k) (ρs k) hxA hxA (hρs k)
      (by linarith [hρs k]) le_rfl (by rw [sub_self, norm_zero]; exact (hρs k).le)
      (by linarith [hρsle k])).trans_eq ?_
    rw [hρs_def]
    dsimp only
    rw [Real.mul_rpow hρ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    ring
  have hsum : ∀ N : ℕ, edist (a N) (a 0) ≤
      C₁ * ENNReal.ofReal (ρ ^ α) * M * ∑ k ∈ Finset.range N, r ^ k := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      exact (edist_triangle _ (a N) _).trans (add_le_add (hstep N) ih |>.trans_eq
        (add_comm _ _))
  have hbound : ∀ N : ℕ, edist (a N) (a 0) ≤ C₂ * ENNReal.ofReal (ρ ^ α) * M := fun N =>
    (hsum N).trans (by
      rw [mul_right_comm C₁ (1 - r)⁻¹, mul_right_comm (C₁ * _) (1 - r)⁻¹,
        ← ENNReal.tsum_geometric]
      gcongr
      exact ENNReal.sum_le_tsum _)
  have ha0 : a 0 = ⨍ z in ball (x - ρ • v) ρ, g z ∂μ := by simp [ha, hρs_def]
  rw [← ha0]
  exact le_of_tendsto' (hlim.edist tendsto_const_nhds) hbound

/-! ### The Hölder estimate -/

/-- **The sharp fractional Hölder estimate under the fixed-axis cone condition, translation
form.** Let `1 ≤ p < ∞`, `τ p > n`, `α = τ - n/p` and `Λ ∈ ℝ`. There is `C < ∞`, depending only
on `μ, p, τ, Λ`, such that for all `‖v‖ ≤ Λ`, `r₀`, `A ⊆ U` with `closedBall (x - ρ • v) ρ ⊆ U`
for `x ∈ A`, `0 < ρ < r₀`, and every `g ∈ Lᵖ(U)` with the translation estimate with ball room
`HasBallTranslationEstimate μ U g p τ (Λ + 2) M`, there is a null set `N` with
`‖g x - g y‖ₑ ≤ C ‖x - y‖^α M` for all `x, y ∈ A \ N` with `‖x - y‖ < r₀/2`.
No boundedness or measurability of `U`, `A` is needed. -/
theorem exists_null_enorm_sub_le_of_hasBallTranslationEstimate_of_closedBall_subset
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτn : n < τ * p.toReal) (Λ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U A : Set E) (g : E → G) (M : ℝ≥0∞) (v : E) (r₀ : ℝ), ‖v‖ ≤ Λ →
      A ⊆ U → (∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) →
      MemLp g p (μ.restrict U) → HasBallTranslationEstimate μ U g p τ (Λ + 2) M →
      ∃ N : Set E, μ N = 0 ∧ ∀ x ∈ A \ N, ∀ y ∈ A \ N, ‖x - y‖ < r₀ / 2 →
        ‖g x - g y‖ₑ ≤ C * ‖x - y‖ₑ ^ (τ - n / p.toReal) * M := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set α := τ - n / p.toReal with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_iff₀ hq]
    exact hτn
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_ball_sub_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' Λ
  obtain ⟨C₂, hC₂, hC₂b⟩ :=
    exists_ae_edist_setAverage_ball_le_of_hasBallTranslationEstimate (μ := μ) (G := G)
      hp hp' hτn Λ
  refine ⟨2 * C₂ + C₁, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₂, hC₁⟩,
    fun U A g M v r₀ hv hAU hball hg hT => ?_⟩
  refine ⟨_, ae_iff.1 (hC₂b U A g M v r₀ hv hAU hball hg hT), fun x hx y hy hxy => ?_⟩
  have hPx := not_not.1 hx.2 hx.1
  have hPy := not_not.1 hy.2 hy.1
  rcases eq_or_ne x y with rfl | hne
  · simp
  set ρ := ‖x - y‖
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h₁ := hPx (ρ / 2) (half_pos hρ) (by linarith)
  have h₂ := hPy (ρ / 2) (half_pos hρ) (by linarith)
  have h₃ := hC₁b U A g M v r₀ hv hball hg hT x y ρ (ρ / 2) hx.1 hy.1 hρ le_rfl (by linarith)
    le_rfl (by linarith)
  have hhalf : ENNReal.ofReal ((ρ / 2) ^ α) ≤ ENNReal.ofReal (ρ ^ α) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hα.le)
  have hpow : ENNReal.ofReal (ρ ^ α) = ‖x - y‖ₑ ^ α := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hρ]
  rw [← edist_eq_enorm_sub, ← hpow]
  rw [← edist_eq_enorm_sub] at h₃
  calc edist (g x) (g y) ≤ edist (g x) (⨍ z in ball (x - (ρ / 2) • v) (ρ / 2), g z ∂μ) +
        edist (⨍ z in ball (x - (ρ / 2) • v) (ρ / 2), g z ∂μ)
          (⨍ z in ball (y - (ρ / 2) • v) (ρ / 2), g z ∂μ) +
        edist (⨍ z in ball (y - (ρ / 2) • v) (ρ / 2), g z ∂μ) (g y) := edist_triangle4 _ _ _ _
    _ ≤ C₂ * ENNReal.ofReal (ρ ^ α) * M + C₁ * ENNReal.ofReal (ρ ^ α) * M +
        C₂ * ENNReal.ofReal (ρ ^ α) * M := by
        gcongr
        · exact h₁.trans (by gcongr)
        · rw [edist_comm]
          exact h₂.trans (by gcongr)
    _ = _ := by ring

end ConeFixedAxis

end PDEResLib
