import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.TranslationEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp

/-!
# `W^{s,p}(Ω) ↪ L^q(Ω)` under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `F` a real Banach space, `1 ≤ p < ∞`, `p ≤ q ≤ ∞` and `s` an order with
`1/p - s/n < 1/q`. This file proves the fractional Sobolev embedding
`‖g‖_{L^q(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{s,p}(Ω)})` on measurable sets `Ω` with the cone condition,
by the dyadic cone-averaging estimate of `Sobolev/Embeddings/Cone/Averaging.lean` fed with the
translation estimate with ball room of the Gagliardo seminorm
(`PDEResLib.hasBallTranslationEstimate_fracDiffENorm`). The constant depends only on `μ`, the cone
constants and the exponents; `Ω` need not be bounded.

## Main results

* `PDEResLib.add_mem_finiteCone_of_mem_insert_finiteCone`: **ball room inside a cone**, every
  point of the closed cone `{x} ∪ finiteCone x c (2ρ) r` has the ball
  `closedBall (2ρ c) (ρ r / 2)` of translations inside `finiteCone x c (4ρ) r`.
* `PDEResLib.exists_eLpNorm_restrict_le_of_hasBallTranslationEstimate`: the cone-averaging
  embedding for a fixed axis under an abstract translation estimate with ball room
  (`PDEResLib.HasBallTranslationEstimate`).
* `PDEResLib.exists_eLpNorm_restrict_le_fracDiffENorm_of_coneConditionOn`:
  `‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + [g]_{W^{s,p}(U)})` under `ConeConditionOn U A h θ`.
* `PDEResLib.HasConeCondition.exists_eLpNorm_le_fracDiffENorm`: **`W^{s,p}(Ω) ↪ L^q(Ω)` on
  measurable sets with the cone condition**. The Lipschitz corollary is
  `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_fracDiffENorm`
  (`Sobolev/Fractional/Cone/LipschitzDomain.lean`).
* `PDEResLib.pos_of_one_div_sub_div_lt_one_div`: the exponent condition with `p ≤ q` forces
  `s > 0` and `n > 0`.

## Implementation notes

* Domain hypotheses follow `Sobolev/Design-Note/FRACTIONAL-DESIGN.md` §9 (decided 24 Nov 2026): the
  cone condition. The sharp hypothesis is measure density.
* The translations `k` used by the cone averages at scale `ρ` join two points of one closed cone
  `{x} ∪ finiteCone x c (2ρ) r`, so `‖k‖ ≤ 4ρ (‖c‖ + r)`; the room ball is
  `closedBall (2ρ c) (ρ r / 2)`, of radius comparable to `ρ`, which gives the factor `ρˢ`
  required by the abstract estimate. The cone height is halved so that the translated balls stay
  in the cones of `Ω`.
* The case `q = ∞` (`sp > n`) is included; it is an `L^∞` bound, not a Hölder estimate (which
  fails under the cone condition alone, e.g. across the slit of a slit disc).
* No hypothesis on `s` is needed beyond the exponent condition (which forces `s > 0`); for
  `s ≥ 1` the Gagliardo seminorm is finite only for functions that are locally constant on `Ω`,
  but the statement remains true.
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### The exponent condition -/

/-- The exponent condition `1/p - s/n < 1/q` with `1 ≤ p ≤ q`, `p < ∞`, `n ≥ 0`, forces `s > 0`
and `n > 0`. -/
theorem pos_of_one_div_sub_div_lt_one_div {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    {s n : ℝ} (hn : 0 ≤ n) (h : 1 / p.toReal - s / n < 1 / q.toReal) : 0 < s ∧ 0 < n := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have hqp : 1 / q.toReal ≤ 1 / p.toReal := by
    rcases eq_or_ne q ⊤ with rfl | hq
    · rw [ENNReal.toReal_top, div_zero]; positivity
    · exact one_div_le_one_div_of_le hP (ENNReal.toReal_mono hq hpq)
  have hsn : 0 < s / n := by linarith
  rcases div_pos_iff.1 hsn with h' | h'
  · exact h'
  · exact absurd h'.2 (not_lt.2 hn)

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Ball room inside a cone -/

/-- **Ball room inside a cone**: if `z` lies in the closed cone `{x} ∪ finiteCone x c (2ρ) r`
(`r, ρ > 0`) and `‖v - 2ρ c‖ ≤ ρ r / 2`, then `z + v ∈ finiteCone x c (4ρ) r`. -/
theorem add_mem_finiteCone_of_mem_insert_finiteCone {x c z v : E} {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (hz : z ∈ insert x (finiteCone x c (2 * ρ) r))
    (hv : v ∈ closedBall ((2 * ρ) • c) (ρ * r / 2)) : z + v ∈ finiteCone x c (4 * ρ) r := by
  -- write `z = x + t • w` with `0 ≤ t < 2ρ` and `t ‖w - c‖ ≤ t r`
  obtain ⟨t, ht0, ht, w, hw, rfl⟩ : ∃ t, 0 ≤ t ∧ t < 2 * ρ ∧ ∃ w : E,
      t * ‖w - c‖ ≤ t * r ∧ x + t • w = z := by
    rcases hz with rfl | ⟨t, ⟨ht0, ht⟩, w, hw, rfl⟩
    · exact ⟨0, le_rfl, by linarith, c, by simp, by simp⟩
    · exact ⟨t, ht0.le, ht, w, mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hw).le ht0.le, rfl⟩
  have hT : 0 < t + 2 * ρ := by linarith
  have hv' : ‖v - (2 * ρ) • c‖ ≤ ρ * r / 2 := by rwa [mem_closedBall, dist_eq_norm] at hv
  refine ⟨t + 2 * ρ, ⟨hT, by linarith⟩, (t + 2 * ρ)⁻¹ • (t • w + v), ?_, ?_⟩
  · have he : (t + 2 * ρ)⁻¹ • (t • w + v) - c =
        (t + 2 * ρ)⁻¹ • (t • (w - c) + (v - (2 * ρ) • c)) := by
      have : t • (w - c) + (v - (2 * ρ) • c) = (t • w + v) - (t + 2 * ρ) • c := by
        simp only [smul_sub, add_smul]; abel
      rw [this, smul_sub, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    rw [mem_ball_iff_norm, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le),
      inv_mul_lt_iff₀ hT]
    calc ‖t • (w - c) + (v - (2 * ρ) • c)‖ ≤ t * ‖w - c‖ + ρ * r / 2 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ hv')
          rw [norm_smul, Real.norm_of_nonneg ht0]
      _ < (t + 2 * ρ) * r := by nlinarith
  · rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, add_assoc]

/-! ### The cone-averaging embedding under a translation estimate with ball room -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The cone-averaging embedding under a translation estimate with ball room** (fixed axis).
Let `c ∈ E`, `r, h > 0`, `1 ≤ p < ∞`, `p ≤ q ≤ ∞` and `1/p - s/n < 1/q` (`n = dim E`). There are
`L` and `C < ∞`, depending only on `μ, c, r, h, p, q, s`, such that for all sets `A ⊆ U`, `A`
measurable, with `finiteCone x c h r ⊆ U` for every `x ∈ A`, and every `g ∈ Lᵖ(U; F)` with the
translation estimate `HasBallTranslationEstimate μ U g p s L M`,
`‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + M)`. -/
theorem exists_eLpNorm_restrict_le_of_hasBallTranslationEstimate (c : E) {r h s : ℝ}
    (hr : 0 < r) (hh : 0 < h) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqs : 1 / p.toReal - s / finrank ℝ E < 1 / q.toReal) :
    ∃ (L : ℝ) (C : ℝ≥0∞), C < ⊤ ∧ ∀ (U A : Set E) (g : E → F) (M : ℝ≥0∞), MeasurableSet A →
      A ⊆ U → (∀ x ∈ A, finiteCone x c h r ⊆ U) → MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p s L M →
      eLpNorm g q (μ.restrict A) ≤ C * (eLpNorm g p (μ.restrict U) + M) := by
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_of_translation μ (F := F) c hr
    (half_pos hh) hp1 hp hpq hpqs
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set K : ℝ≥0∞ := ENNReal.ofReal ((r / 2) ^ s) with hK_def
  refine ⟨8 * (‖c‖ + r) / r, C * (1 + K), ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩), fun U A g M hA hAU hcone hg hT => ?_⟩
  refine (hmain U A g (K * M) hA hAU
    (fun x hx => (finiteCone_mono (by linarith) le_rfl).trans (hcone x hx)) hg ?_).trans ?_
  · intro ρ hρ S k hS hSk
    have hρ0 : 0 < ρ := hρ.1
    have hρh : 4 * ρ ≤ h := by linarith [hρ.2]
    -- the closed cones of height `2ρ` lie in `U`
    have hmem : ∀ x ∈ A, insert x (finiteCone x c (2 * ρ) r) ⊆ U := fun x hx =>
      insert_subset (hAU hx) ((finiteCone_mono (by linarith) le_rfl).trans (hcone x hx))
    have hSU : S ⊆ U := fun z hz => by
      obtain ⟨x, hx, h₁, -⟩ := hSk z hz
      exact hmem x hx h₁
    have hSkU : ∀ z ∈ S, z + k ∈ U := fun z hz => by
      obtain ⟨x, hx, -, h₂⟩ := hSk z hz
      exact hmem x hx h₂
    have hball : ∀ z ∈ S, ∀ b ∈ closedBall ((2 * ρ) • c) (ρ * r / 2), z + b ∈ U :=
      fun z hz b hb => by
        obtain ⟨x, hx, h₁, -⟩ := hSk z hz
        exact hcone x hx (finiteCone_mono hρh le_rfl
          (add_mem_finiteCone_of_mem_insert_finiteCone hr hρ0 h₁ hb))
    have hLr : 8 * (‖c‖ + r) / r * (ρ * r / 2) = 4 * ρ * (‖c‖ + r) := by
      field_simp
      ring
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    have hk : ‖k‖ ≤ 8 * (‖c‖ + r) / r * (ρ * r / 2) := by
      obtain ⟨x, -, h₁, h₂⟩ := hSk z hz
      have e₁ := norm_sub_le_of_mem_insert_finiteCone (by linarith) hr.le h₁
      have e₂ := norm_sub_le_of_mem_insert_finiteCone (by linarith) hr.le h₂
      rw [hLr]
      calc ‖k‖ = ‖(z + k - x) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z + k - x‖ + ‖z - x‖ := norm_sub_le _ _
        _ ≤ 4 * ρ * (‖c‖ + r) := by linarith
    have hc : ‖(2 * ρ) • c‖ ≤ 8 * (‖c‖ + r) / r * (ρ * r / 2) := by
      rw [hLr, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg c]
    have hest := hT S k ((2 * ρ) • c) (ρ * r / 2) hS (by positivity) hSU hSkU hball hc hk
    have hmp := (measurePreserving_add_right μ k).restrict_preimage_emb
      (measurableEmbedding_addRight k) U
    have hpre : S ⊆ (fun z => z + k) ⁻¹' U := fun z hz => hSkU z hz
    have hgk : AEStronglyMeasurable (fun z => g (z + k)) (μ.restrict S) :=
      (hg.aestronglyMeasurable.comp_measurePreserving hmp).mono_measure
        (Measure.restrict_mono hpre le_rfl)
    have hm : AEStronglyMeasurable (fun z => g (z + k) - g z) (μ.restrict S) :=
      hgk.sub (hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hSU le_rfl))
    rw [← eLpNormWithoutMeasurability_eq hm, eLpNorm_le_iff_lintegral_rpow_le hp0 hp]
    refine hest.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.mul_rpow_of_nonneg _ _ hP.le, hK_def,
      ← mul_assoc, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.rpow_mul hρ0.le, ← Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), mul_div_assoc]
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

/-! ### Fractional Sobolev embeddings under the cone condition -/

/-- **`W^{s,p}(U) ↪ L^q(A)` under the cone condition.** Let `h, θ > 0`, `1 ≤ p < ∞`,
`p ≤ q ≤ ∞` and `1/p - s/n < 1/q` (`n = dim E`). There is `C < ∞`, depending only on
`μ, h, θ, p, q, s`, such that for all sets `A ⊆ U`, `A` measurable, with
`ConeConditionOn U A h θ`, and every `g ∈ Lᵖ(U; F)`,
`‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + [g]_{W^{s,p}(U)})`. -/
theorem exists_eLpNorm_restrict_le_fracDiffENorm_of_coneConditionOn {h θ : ℝ} (hh : 0 < h)
    (hθ : 0 < θ) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q) {s : ℝ}
    (hpqs : 1 / p.toReal - s / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U A : Set E) (g : E → F), MeasurableSet A → A ⊆ U →
      ConeConditionOn U A h θ → MemLp g p (μ.restrict U) →
      eLpNorm g q (μ.restrict A) ≤ C * (eLpNorm g p (μ.restrict U) + fracDiffENorm μ U p s g) := by
  have hs : 0 < s := (pos_of_one_div_sub_div_lt_one_div hp1 hp hpq (Nat.cast_nonneg _) hpqs).1
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  have he : 0 ≤ (finrank ℝ E : ℝ) + s * p.toReal := by positivity
  obtain ⟨D, -, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  have hfix := fun d : E => exists_eLpNorm_restrict_le_of_hasBallTranslationEstimate μ F d
    (half_pos hθ) hh hp1 hp hpq hpqs
  choose L Cd hCd hmain using hfix
  -- the constant of the translation estimate of the Gagliardo seminorm for the axis `d`
  set K : E → ℝ≥0∞ := fun d => (2 ^ p.toReal * ENNReal.ofReal (2 * L d + 1) ^
    ((finrank ℝ E : ℝ) + s * p.toReal) * (μ (ball 0 1))⁻¹) ^ p.toReal⁻¹ with hK_def
  have hK : ∀ d, K d < ⊤ := fun d => by
    have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP.le (by simp))
        (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)) (ENNReal.inv_ne_top.2 h0))
  refine ⟨∑ d ∈ D, Cd d * (1 + K d), ENNReal.sum_lt_top.2 fun d _ =>
    ENNReal.mul_lt_top (hCd d) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hK d⟩),
    fun U A g hA hAU hcone hg => ?_⟩
  set B : E → Set E := fun d => A ∩ {x | finiteCone x d h (θ / 2) ⊆ U}
  have hB : A ⊆ ⋃ d ∈ D, B d := fun x hx => by
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hD U A h hcone hx)
    exact mem_iUnion₂.2 ⟨d, hd, hx, hxd⟩
  set X := eLpNorm g p (μ.restrict U)
  set Y := fracDiffENorm μ U p s g
  have hm : AEStronglyMeasurable g (μ.restrict A) :=
    hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hAU le_rfl)
  rw [← eLpNormWithoutMeasurability_eq hm]
  refine (eLpNorm_restrict_le_sum D B hB g (hp1.trans hpq)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => eLpNormWithoutMeasurability_le.trans ?_
  have hT := hasBallTranslationEstimate_fracDiffENorm (μ := μ) (L := L d) hp1 hp he hg.aestronglyMeasurable
  refine (hmain d U (B d) g _
    (hA.inter (isClosed_setOf_finiteCone_subset U d h (θ / 2)).measurableSet)
    (inter_subset_left.trans hAU) (fun x hx => hx.2) hg hT).trans ?_
  show Cd d * (X + K d * Y) ≤ Cd d * (1 + K d) * (X + Y)
  rw [mul_assoc]
  gcongr
  calc X + K d * Y ≤ (1 + K d) * X + (1 + K d) * Y := by
        gcongr
        · exact le_mul_of_one_le_left (by positivity) le_self_add
        · exact le_add_self
    _ = (1 + K d) * (X + Y) := by ring

/-- **`W^{s,p}(Ω) ↪ L^q(Ω)` on measurable sets with the cone condition**, `1 ≤ p < ∞`,
`p ≤ q ≤ ∞`, `1/p - s/n < 1/q` (`n = dim E`): there is `C < ∞` with
`‖g‖_{L^q(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{s,p}(Ω)})` for every `g ∈ Lᵖ(Ω; F)`. `Ω` need not be
bounded. -/
theorem HasConeCondition.exists_eLpNorm_le_fracDiffENorm {Ω : Set E} (hΩ : HasConeCondition Ω)
    (hΩm : MeasurableSet Ω) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q) {s : ℝ}
    (hpqs : 1 / p.toReal - s / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ g : E → F, MemLp g p (μ.restrict Ω) →
      eLpNorm g q (μ.restrict Ω) ≤ C * (eLpNorm g p (μ.restrict Ω) + fracDiffENorm μ Ω p s g) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hΩ
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_fracDiffENorm_of_coneConditionOn μ F hh hθ
    hp1 hp hpq hpqs
  exact ⟨C, hC, fun g hg => hmain Ω Ω g hΩm subset_rfl hc hg⟩

end Cone

end PDEResLib
