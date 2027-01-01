import Mathlib.MeasureTheory.Covering.DensityTheorem
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.Embedding

/-!
# The fractional Morrey estimate under the cone condition: translation form

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `G` a Banach space, `1 ≤ p < ∞`, `τ p > n` and `α = τ - n/p`. This file proves the sharp
Hölder estimate `‖g x - g y‖ ≤ C ‖x - y‖^α M` on the vertex sets of the cone condition for
functions `g ∈ Lᵖ(U)` with the **translation estimate with ball room**
`HasBallTranslationEstimate μ U g p τ L M` (`Sobolev/Fractional/Defs.lean`): translations by
`k` change `g` by at most `r^τ M` in `Lᵖ` of every set with ball room of radius `r`,
`‖k‖ ≤ L r`. A Gagliardo bound gives the translation estimate
(`PDEResLib.hasBallTranslationEstimate_fracDiffENorm`), so the Gagliardo versions of
`Sobolev/Fractional/Cone/Holder.lean` are corollaries.

The proof is Campanato's argument with cones in place of balls, as in `Holder.lean`, with the
two-set average estimate taken from translations. For `x ∈ U` let
`K(x, ρ) = finiteCone x d ρ θ ⊆ U` (`‖d‖ = 1`).
* Two sets `A, B` at mutual distances `≤ D` have
  `‖⨍_A g - ⨍_B g‖ᵖ ≤ μ(A)⁻¹ μ(B)⁻¹ μ(closedBall 0 D) K` if every translation by `‖k‖ ≤ D`
  changes `g` by at most `K` in `Lᵖ` of `{z ∈ A | z + k ∈ B}` (Jensen, the substitution
  `b = a + k` and Tonelli).
* The cone `K(x, ρ/2)` has the ball room `closedBall ((ρ/2) d) (ρθ/8)` inside `K(x, ρ)`, so the
  translation estimate with `L = 8 (3 + 2θ)/θ` compares `⨍_{K(x, ρ/2)} g` with the average over
  any cone `K(y, ρ₂) ⊆ U`, `ρ/2 ≤ ρ₂ ≤ ρ`, `‖x - y‖ ≤ ρ`: the difference is `≲ ρ^α M`.
* The cone averages converge to `g x` at the Lebesgue points of the zero extension of `g`;
  telescoping over the heights `ρ 2^{-k}` gives `‖g x - ⨍_{K(x, ρ)} g‖ ≤ C ρ^α M`.

## Main results

* `PDEResLib.enorm_setAverage_sub_setAverage_rpow_le_of_translation`: the two-set average
  estimate from translations.
* `PDEResLib.exists_enorm_setAverage_sub_setAverage_le_of_hasBallTranslationEstimate`: averages
  over two sets of size comparable to `ρ` differ by at most `C ρ^α M`.
* `PDEResLib.ae_edist_setAverage_le_of_shrinking`: `g x` against the average over the first of a
  sequence of sets shrinking to `x`, for a.e. `x`.
* `PDEResLib.exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate`: averages
  over a cone and a comparable cone.
* `PDEResLib.exists_ae_edist_setAverage_finiteCone_le_of_hasBallTranslationEstimate`:
  `‖g x - ⨍_{K(x, ρ)} g‖ ≤ C ρ^α M` for a.e. `x` and every cone `K(x, ρ) ⊆ U`.
* `PDEResLib.exists_null_enorm_sub_le_of_hasBallTranslationEstimate`: **the sharp Hölder
  estimate per cone**, `‖g x - g y‖ ≤ C ‖x - y‖^α M` for `x, y ∈ A` off a null set with
  `‖x - y‖ ≤ h`, under `ConeConditionOn U A h θ`.

Auxiliary facts used here: `PDEResLib.measure_finiteCone_ne_top`
(`Sobolev/Domains/Cone/Basic.lean`), `MeasureTheory.MemLp.integrableOn_of_subset`
(`Sobolev/Basic/Lp.lean`), `PDEResLib.HasBallTranslationEstimate.congr_ae`
(`Sobolev/Fractional/Interpolation/TranslationEstimate.lean`).

## Implementation notes

* The room constant `L = 8 (3 + 2θ)/θ` and the constants `C` depend only on `θ` (and on `μ`, `p`,
  `τ` for `C`). No boundedness or measurability of `U`, `A` and no measurability of `g` beyond
  `g ∈ Lᵖ(U)` is needed: `g` is replaced by a strongly measurable representative for Tonelli, and
  Lebesgue points are taken for the extension by zero outside `toMeasurable μ U`.
* The translation estimate only sees pairs of points of `U` joined by a translation with room,
  so, like the Gagliardo seminorm, it sees across slits.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

section MorreyConeTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {p : ℝ≥0∞} {τ : ℝ}

local notation "n" => (finrank ℝ E : ℝ)

/-! ### Auxiliary facts -/

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- A cone fills a fixed fraction of the ball around its vertex:
`μ(closedBall x (ρ (1 + θ))) ≤ (2 (1 + θ) / θ)ⁿ μ(finiteCone x d ρ θ)`. -/
private theorem measure_closedBall_le_finiteCone (x d : E) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : 0 < θ) : μ (closedBall x (ρ * (1 + θ))) ≤
      ENNReal.ofReal ((2 * (1 + θ) / θ) ^ finrank ℝ E) * μ (finiteCone x d ρ θ) := by
  rw [Measure.addHaar_closedBall μ x (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (le_measure_finiteCone μ x d hρ hθ))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 3
  field_simp

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- A cone of height `r ≥ ρ/2` and aperture `θ` is at least as large as a ball of radius `θρ/4`. -/
theorem measure_ball_le_measure_finiteCone (z w : E) {ρ r θ : ℝ} (hρ : 0 < ρ) (hr : ρ / 2 ≤ r)
    (hθ : 0 < θ) :
    ENNReal.ofReal ((θ / 4 * ρ) ^ finrank ℝ E) * μ (ball 0 1) ≤ μ (finiteCone z w r θ) := by
  refine le_trans ?_ (le_measure_finiteCone μ z w (by linarith) hθ)
  have : θ / 4 * ρ ≤ r / 2 * θ := by nlinarith
  gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ G]
  [CompleteSpace G] in
/-- Points of two cones of heights `≤ ρ` around unit axes, with vertices at distance `≤ ρ`, are at
distance `≤ (3 + 2θ) ρ`. -/
theorem norm_sub_le_of_mem_finiteCone_of_mem_finiteCone {x y d d' a b : E} {ρ ρ₁ ρ₂ θ : ℝ}
    (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1) (hθ : 0 ≤ θ) (hρ₁ : ρ₁ ≤ ρ) (hρ₂ : ρ₂ ≤ ρ)
    (hxy : ‖x - y‖ ≤ ρ) (ha : a ∈ finiteCone x d ρ₁ θ) (hb : b ∈ finiteCone y d' ρ₂ θ) :
    ‖b - a‖ ≤ (3 + 2 * θ) * ρ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hxy
  have h₁ := norm_sub_le_of_mem_insert_finiteCone hρ hθ
    (mem_insert_of_mem _ (finiteCone_mono hρ₁ le_rfl ha))
  have h₂ := norm_sub_le_of_mem_insert_finiteCone hρ hθ
    (mem_insert_of_mem _ (finiteCone_mono hρ₂ le_rfl hb))
  rw [hd] at h₁
  rw [hd'] at h₂
  have h₃ := norm_sub_le_norm_sub_add_norm_sub b y a
  have h₄ := norm_sub_le_norm_sub_add_norm_sub y x a
  rw [norm_sub_rev y x, norm_sub_rev x a] at h₄
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] in
/-- Taking `q`-th roots: `aᵠ ≤ K ρ^{τq - m} Sᵠ` gives `a ≤ K^{1/q} ρ^{τ - m/q} S`. -/
theorem le_rpow_mul_ofReal_rpow_mul_of_rpow_le {a K S : ℝ≥0∞} {q ρ m : ℝ} (hq : 0 < q)
    (hρ : 0 < ρ) (h : a ^ q ≤ K * ENNReal.ofReal (ρ ^ (τ * q - m)) * S ^ q) :
    a ≤ K ^ (1 / q) * ENNReal.ofReal (ρ ^ (τ - m / q)) * S := by
  refine (le_rpow_one_div_mul_of_rpow_le hq h).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hρ.le]
  congr 3
  field_simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] in
/-- If `c ρᴺ ≤ X`, then `X⁻¹ ≤ c⁻¹ ρ^{-N}` (`ρ > 0`). -/
theorem inv_le_inv_mul_ofReal_rpow_neg {c X : ℝ≥0∞} {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ}
    (hX : c * ENNReal.ofReal (ρ ^ N) ≤ X) : X⁻¹ ≤ c⁻¹ * ENNReal.ofReal (ρ ^ (-(N : ℝ))) := by
  refine (ENNReal.inv_le_inv.2 hX).trans_eq ?_
  rw [ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top)
    (.inr (ENNReal.ofReal_pos.2 (by positivity)).ne'),
    ← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg hρ.le, Real.rpow_natCast]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [NormedSpace ℝ G] [CompleteSpace G] in
/-- **The Hölder bound from two averages**: if `g x`, `g y` are at distance `≤ C₂ r^α M` from `a`,
`b` for `r = ‖x - y‖/2`, and `‖a - b‖ ≤ C₁ ‖x - y‖^α M`, `α > 0`, then
`‖g x - g y‖ ≤ (2 C₂ + C₁) ‖x - y‖^α M`. -/
theorem enorm_sub_le_of_edist_le {g : E → G} {x y : E} {a b : G} {C₁ C₂ M : ℝ≥0∞} {α : ℝ}
    (hα : 0 < α) (ha : edist (g x) a ≤ C₂ * ENNReal.ofReal ((‖x - y‖ / 2) ^ α) * M)
    (hb : edist (g y) b ≤ C₂ * ENNReal.ofReal ((‖x - y‖ / 2) ^ α) * M)
    (hab : ‖a - b‖ₑ ≤ C₁ * ENNReal.ofReal (‖x - y‖ ^ α) * M) :
    ‖g x - g y‖ₑ ≤ (2 * C₂ + C₁) * ‖x - y‖ₑ ^ α * M := by
  have hhalf : ENNReal.ofReal ((‖x - y‖ / 2) ^ α) ≤ ENNReal.ofReal (‖x - y‖ ^ α) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      (half_le_self (norm_nonneg _)) hα.le)
  rw [← eDist_eq_eNorm_sub] at hab ⊢
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le]
  calc edist (g x) (g y) ≤ edist (g x) a + edist a b + edist b (g y) := edist_triangle4 _ _ _ _
    _ ≤ C₂ * ENNReal.ofReal (‖x - y‖ ^ α) * M + C₁ * ENNReal.ofReal (‖x - y‖ ^ α) * M +
        C₂ * ENNReal.ofReal (‖x - y‖ ^ α) * M := by
      rw [edist_comm b]
      gcongr
      exacts [ha.trans (by gcongr), hb.trans (by gcongr)]
    _ = _ := by ring

/-! ### Averages over two sets -/

/-- **Averages over two sets, translation form**: for `A, B` measurable with
`0 < μ(A), μ(B) < ∞`, `g` strongly measurable and integrable on `A` and `B`, `P ≥ 1`,
`‖b - a‖ ≤ D` for `a ∈ A`, `b ∈ B`, and the translation estimate
`∫_{z ∈ A, z + k ∈ B} ‖g (z + k) - g z‖ᴾ ≤ K` for `‖k‖ ≤ D`,
`‖⨍_A g - ⨍_B g‖ₑᴾ ≤ μ(A)⁻¹ μ(B)⁻¹ μ(closedBall 0 D) K`. -/
theorem enorm_setAverage_sub_setAverage_rpow_le_of_translation {g : E → G}
    (hg : StronglyMeasurable g) {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : μ A ≠ 0) (hAt : μ A ≠ ∞) (hB0 : μ B ≠ 0) (hBt : μ B ≠ ∞) (hgA : IntegrableOn g A μ)
    (hgB : IntegrableOn g B μ) {P : ℝ} (hP : 1 ≤ P) {D : ℝ}
    (hD : ∀ a ∈ A, ∀ b ∈ B, ‖b - a‖ ≤ D) {K : ℝ≥0∞}
    (htr : ∀ k : E, ‖k‖ ≤ D → ∫⁻ z in {z | z ∈ A ∧ z + k ∈ B}, ‖g (z + k) - g z‖ₑ ^ P ∂μ ≤ K) :
    ‖⨍ z in A, g z ∂μ - ⨍ z in B, g z ∂μ‖ₑ ^ P ≤
      (μ A)⁻¹ * ((μ B)⁻¹ * (μ (closedBall (0 : E) D) * K)) := by
  set Φ : E → E → ℝ≥0∞ := fun a b ↦ ‖g b - g a‖ₑ ^ P
  -- two applications of Jensen's inequality
  have hJ : ‖⨍ z in A, g z ∂μ - ⨍ z in B, g z ∂μ‖ₑ ^ P ≤
      (μ A)⁻¹ * ((μ B)⁻¹ * ∫⁻ a in A, ∫⁻ b in B, Φ a b ∂μ ∂μ) := by
    refine (enorm_setAverage_sub_rpow_le hA0 hAt hgA _ hP).trans ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)]
    gcongr with a
    rw [eNorm_sub_rev]
    exact enorm_setAverage_sub_rpow_le hB0 hBt hgB _ hP
  refine hJ.trans ?_
  gcongr
  -- the substitution `b = a + k` and Tonelli
  set Ψ : E → E → ℝ≥0∞ := fun a k ↦ B.indicator (Φ a) (a + k)
  have hΨ : Measurable (Function.uncurry Ψ) := by
    have h1 : MeasurableSet {q : E × E | q.1 + q.2 ∈ B} := measurable_add hB
    refine Measurable.ite h1 ?_ measurable_const
    fun_prop
  have hsub : ∀ a, ∫⁻ b in B, Φ a b ∂μ = ∫⁻ k, Ψ a k ∂μ := fun a ↦ by
    rw [← lintegral_indicator hB]
    exact (lintegral_add_left_eq_self (μ := μ) (B.indicator (Φ a)) a).symm
  simp_rw [hsub]
  rw [lintegral_lintegral_swap hΨ.aemeasurable, mul_comm, ← lintegral_indicator_const
    measurableSet_closedBall K]
  refine lintegral_mono fun k ↦ ?_
  set S : Set E := {z | z ∈ A ∧ z + k ∈ B}
  have hSm : MeasurableSet S := hA.inter (measurable_add_const k hB)
  have hS : ∫⁻ a in A, Ψ a k ∂μ ≤ ∫⁻ z in S, ‖g (z + k) - g z‖ₑ ^ P ∂μ := by
    rw [← lintegral_indicator hA, ← lintegral_indicator hSm]
    refine lintegral_mono fun a ↦ ?_
    by_cases h₁ : a ∈ A
    · by_cases h₂ : a + k ∈ B
      · rw [indicator_of_mem h₁, indicator_of_mem (show a ∈ S from ⟨h₁, h₂⟩)]
        simp only [Ψ, Φ, indicator_of_mem h₂, le_rfl]
      · rw [indicator_of_mem h₁]
        simp only [Ψ, indicator_of_notMem h₂, zero_le]
    · rw [indicator_of_notMem h₁]
      exact zero_le
  by_cases hk : k ∈ closedBall (0 : E) D
  · rw [indicator_of_mem hk]
    exact hS.trans (htr k (mem_closedBall_zero_iff.1 hk))
  · rw [indicator_of_notMem hk]
    have hSe : S = ∅ := eq_empty_of_forall_notMem fun z hz ↦
      hk (mem_closedBall_zero_iff.2 (by simpa using hD z hz.1 (z + k) hz.2))
    refine hS.trans ?_
    rw [hSe, Measure.restrict_empty, lintegral_zero_measure]

/-- **Averages over two comparable sets, translation form**: for `1 ≤ p < ∞`, `κ, D, s > 0` and
`D ≤ L s` there is `C < ∞` such that for `g ∈ Lᵖ(U)` with `HasBallTranslationEstimate μ U g p τ L M`
and measurable `A, B ⊆ U` of finite measure at least that of a ball of radius `κρ`, with
`‖b - a‖ ≤ D ρ` for `a ∈ A`, `b ∈ B`, and `z + closedBall w (s ρ) ⊆ U` for `z ∈ A`, where
`‖w‖ ≤ L s ρ`, one has `‖⨍_A g - ⨍_B g‖ₑ ≤ C ρ^{τ - n/p} M`. -/
theorem exists_enorm_setAverage_sub_setAverage_le_of_hasBallTranslationEstimate (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (L : ℝ) {κ D s : ℝ} (hκ : 0 < κ) (hD0 : 0 < D) (hs : 0 < s) (hDL : D ≤ L * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G) (M : ℝ≥0∞), MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p τ L M → ∀ (A B : Set E) (w : E) (ρ : ℝ), 0 < ρ →
        MeasurableSet A → MeasurableSet B → A ⊆ U → B ⊆ U → μ A ≠ ∞ → μ B ≠ ∞ →
        ENNReal.ofReal ((κ * ρ) ^ finrank ℝ E) * μ (ball 0 1) ≤ μ A →
        ENNReal.ofReal ((κ * ρ) ^ finrank ℝ E) * μ (ball 0 1) ≤ μ B →
        (∀ a ∈ A, ∀ b ∈ B, ‖b - a‖ ≤ D * ρ) →
        (∀ z ∈ A, ∀ b ∈ closedBall w (s * ρ), z + b ∈ U) → ‖w‖ ≤ L * (s * ρ) →
        ‖⨍ z in A, g z ∂μ - ⨍ z in B, g z ∂μ‖ₑ ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * M := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set β := μ (ball (0 : E) 1)
  have hβ : β ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hβt : β ≠ ⊤ := measure_ball_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal (κ ^ finrank ℝ E) * β
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hβ
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hβt
  refine ⟨(c⁻¹ * (c⁻¹ * (ENNReal.ofReal (D ^ finrank ℝ E) * β *
    ENNReal.ofReal (s ^ (τ * p.toReal))))) ^ (1 / p.toReal),
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness),
    fun U g M hg hT A B w ρ hρ hAm hBm hAU hBU hAt hBt hA hB hD hroom hw ↦ ?_⟩
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), mul_right_comm] at hA hB
  have hc0 : 0 < c * ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    ENNReal.mul_pos hc (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- a strongly measurable representative
  set g' := hg.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[μ.restrict U] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g' p (μ.restrict U) := hg.ae_eq hgg'
  have hav : ∀ S ⊆ U, ⨍ z in S, g z ∂μ = ⨍ z in S, g' z ∂μ := fun S hS ↦
    average_congr (ae_restrict_of_ae_restrict_of_subset hS hgg')
  rw [hav A hAU, hav B hBU]
  have hmain := enorm_setAverage_sub_setAverage_rpow_le_of_translation
    hg.aestronglyMeasurable.stronglyMeasurable_mk hAm hBm (hc0.trans_le hA).ne' hAt
    (hc0.trans_le hB).ne' hBt (hg'.integrableOn_of_subset hp hAU hAt)
    (hg'.integrableOn_of_subset hp hBU hBt) hP hD fun k hk ↦
      (hT.congr_ae hgg') _ k w (s * ρ) (hAm.inter (measurable_add_const k hBm)) (by positivity)
        (fun z hz ↦ hAU hz.1) (fun z hz ↦ hBU hz.2) (fun z hz ↦ hroom z hz.1) hw
        (hk.trans (by nlinarith))
  -- the constant
  have hreal : ρ ^ (τ * p.toReal - n) =
      ρ ^ (-n) * ρ ^ (-n) * ρ ^ finrank ℝ E * ρ ^ (τ * p.toReal) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    ring_nf
  refine le_rpow_mul_ofReal_rpow_mul_of_rpow_le hq hρ ((hmain.trans (mul_le_mul'
    (inv_le_inv_mul_ofReal_rpow_neg hρ hA) (mul_le_mul' (inv_le_inv_mul_ofReal_rpow_neg hρ hB)
      le_rfl))).trans_eq ?_)
  rw [Measure.addHaar_closedBall μ _ (by positivity), mul_pow, hreal, Real.mul_rpow hs.le hρ.le]
  have h1 : 0 ≤ ρ ^ (-n) := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1]
  ring

/-- **Averages over shrinking sets at almost every point**: for `g ∈ Lᵖ(U)`, `p ≥ 1`, almost every
`x ∈ U` has the following property. If `K N ⊆ U` are measurable, contained in
`closedBall x (2⁻ᴺ ρ Θ)` and fill a fixed fraction `R⁻¹` of it, and consecutive averages of `g`
satisfy `‖⨍_{K (N + 1)} g - ⨍_{K N} g‖ₑ ≤ C (2⁻ᴺ ρ)^α M`, then
`edist (g x) (⨍_{K 0} g) ≤ C (1 - 2^{-α})⁻¹ ρ^α M`. -/
theorem ae_edist_setAverage_le_of_shrinking (hp : 1 ≤ p) {U : Set E} {g : E → G}
    (hg : MemLp g p (μ.restrict U)) {α Θ : ℝ} (hΘ : 0 < Θ) {R : ℝ≥0∞} (hR : R ≠ ⊤) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ (ρ : ℝ) (K : ℕ → Set E) (C M : ℝ≥0∞), 0 < ρ →
      (∀ N, MeasurableSet (K N) ∧ K N ⊆ U ∧ K N ⊆ closedBall x (ρ * (1 / 2) ^ N * Θ) ∧
        μ (closedBall x (ρ * (1 / 2) ^ N * Θ)) ≤ R * μ (K N)) →
      (∀ N, ‖(⨍ z in K (N + 1), g z ∂μ) - ⨍ z in K N, g z ∂μ‖ₑ ≤
        C * ENNReal.ofReal ((ρ * (1 / 2) ^ N) ^ α) * M) →
      edist (g x) (⨍ z in K 0, g z ∂μ) ≤
        C * (1 - ENNReal.ofReal ((1 / 2) ^ α))⁻¹ * ENNReal.ofReal (ρ ^ α) * M := by
  set f := (toMeasurable μ U).indicator g with hf_def
  have hf : LocallyIntegrable f μ := by
    refine MemLp.locallyIntegrable ?_ hp
    rwa [memLp_indicator_iff_restrict (measurableSet_toMeasurable μ U).nullMeasurableSet,
      Measure.restrict_toMeasurable_of_sfinite]
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_lintegral_eNorm_sub_div
    hf] with x hx hxU ρ K C M hρ hK hstep
  have hfU {z : E} (hz : z ∈ U) : f z = g z := indicator_of_mem (subset_toMeasurable μ U hz) g
  set s : ℕ → ℝ := fun N ↦ ρ * (1 / 2) ^ N * Θ
  have hs (N : ℕ) : 0 < s N := by positivity
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hs⟩
    simpa [s] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ρ).mul_const Θ
  have hleb := hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 1)
    (fun _ ↦ x) _ hs0 (.of_forall fun N ↦ mem_closedBall_self (by simpa using (hs N).le)))
  have hlim : Tendsto (fun N ↦ ⨍ z in K N, g z ∂μ) atTop (𝓝 (g x)) := by
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using ENNReal.Tendsto.const_mul hleb (.inr hR))
      (fun _ ↦ zero_le) fun N ↦ ?_)
    obtain ⟨hKm, hKU, hKB, hBK⟩ := hK N
    have hB0 : μ (closedBall x (s N)) ≠ 0 := (measure_closedBall_pos μ _ (hs N)).ne'
    have hBt : μ (closedBall x (s N)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hKt : μ (K N) ≠ ⊤ := measure_ne_top_of_subset hKB hBt
    have hK0 : μ (K N) ≠ 0 := fun h ↦
      hB0 (nonpos_iff_eq_zero.1 (hBK.trans_eq (by rw [h, mul_zero])))
    have h1 : ‖(⨍ z in K N, g z ∂μ) - g x‖ₑ ≤ (μ (K N))⁻¹ * ∫⁻ z in K N, ‖g z - g x‖ₑ ∂μ := by
      simpa using enorm_setAverage_sub_rpow_le hK0 hKt (hg.integrableOn_of_subset hp hKU hKt)
        (g x) le_rfl
    have h2 : ∫⁻ z in K N, ‖g z - g x‖ₑ ∂μ ≤ ∫⁻ y in closedBall x (s N), ‖f y - f x‖ₑ ∂μ :=
      (setLIntegral_congr_fun hKm fun z hz ↦ by simp only [hfU (hKU hz), hfU hxU]).trans_le
        (lintegral_mono_set hKB)
    have h3 : (μ (K N))⁻¹ ≤ R * (μ (closedBall x (s N)))⁻¹ := by
      rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hK0) (fun h ↦ absurd h hKt), ← mul_assoc,
        ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hB0) (.inl hBt), one_mul, mul_comm]
      exact hBK
    rw [eDist_eq_eNorm_sub]
    refine (h1.trans (mul_le_mul' h3 h2)).trans_eq ?_
    simp only [div_eq_mul_inv]
    ring
  rw [edist_comm]
  refine (edist_le_of_edist_le_geometric_of_tendsto₀ (ENNReal.ofReal ((1 / 2) ^ α))
    (C * ENNReal.ofReal (ρ ^ α) * M) (fun N ↦ ?_) hlim).trans_eq ?_
  · rw [edist_comm, eDist_eq_eNorm_sub]
    refine (hstep N).trans_eq ?_
    rw [Real.mul_rpow hρ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num), mul_comm (N : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    ring
  · rw [div_eq_mul_inv]; ring

/-! ### Cones -/

/-- **Averages over comparable cones, translation form**: for `θ > 0` and `1 ≤ p < ∞` there is
`C < ∞` such that for `g ∈ Lᵖ(U)` with `HasBallTranslationEstimate μ U g p τ (8 (3 + 2θ)/θ) M`,
unit axes `d, d'`, vertices `‖x - y‖ ≤ ρ` and a height `ρ/2 ≤ ρ₂ ≤ ρ` with the cones
`finiteCone x d ρ θ`, `finiteCone y d' ρ₂ θ` inside `U`,
`‖⨍_{finiteCone x d (ρ/2) θ} g - ⨍_{finiteCone y d' ρ₂ θ} g‖ₑ ≤ C ρ^{τ - n/p} M`. -/
theorem exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G) (M : ℝ≥0∞), MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p τ (8 * (3 + 2 * θ) / θ) M →
      ∀ (x y d d' : E) (ρ ρ₂ : ℝ), ‖d‖ = 1 → ‖d'‖ = 1 → 0 < ρ → ρ / 2 ≤ ρ₂ → ρ₂ ≤ ρ →
        ‖x - y‖ ≤ ρ → finiteCone x d ρ θ ⊆ U → finiteCone y d' ρ₂ θ ⊆ U →
        ‖⨍ z in finiteCone x d (ρ / 2) θ, g z ∂μ - ⨍ z in finiteCone y d' ρ₂ θ, g z ∂μ‖ₑ ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * M := by
  obtain ⟨C, hC, h⟩ := exists_enorm_setAverage_sub_setAverage_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' (8 * (3 + 2 * θ) / θ)
    (κ := θ / 4) (D := 3 + 2 * θ) (s := θ / 8) (by positivity) (by positivity) (by positivity)
    (by field_simp; rfl)
  refine ⟨C, hC, fun U g M hg hT x y d d' ρ ρ₂ hd hd' hρ hρ₂ hρ₂' hxy hK₁ hK₂ ↦ ?_⟩
  set A := finiteCone x d (ρ / 2) θ
  set B := finiteCone y d' ρ₂ θ
  refine h U g M hg hT A B ((2 * (ρ / 4)) • d) ρ hρ (isOpen_finiteCone _ _ _ _).measurableSet
    (isOpen_finiteCone _ _ _ _).measurableSet ((finiteCone_mono (by linarith) le_rfl).trans hK₁)
    hK₂ (measure_finiteCone_ne_top _ _ _ _) (measure_finiteCone_ne_top _ _ _ _)
    (measure_ball_le_measure_finiteCone _ _ hρ le_rfl hθ)
    (measure_ball_le_measure_finiteCone _ _ hρ hρ₂ hθ)
    (fun a ha b hb ↦ norm_sub_le_of_mem_finiteCone_of_mem_finiteCone hd hd' hθ.le
      (by linarith) hρ₂' hxy ha hb) (fun z hz b hb ↦ hK₁ ?_) ?_
  · have := add_mem_finiteCone_of_mem_insert_finiteCone (x := x) (ρ := ρ / 4) hθ (by positivity)
      (mem_insert_of_mem _ (by rwa [show 2 * (ρ / 4) = ρ / 2 by ring]))
      (by rwa [show ρ / 4 * θ / 2 = θ / 8 * ρ by ring])
    rwa [show 4 * (ρ / 4) = ρ by ring] at this
  · rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity),
      show 8 * (3 + 2 * θ) / θ * (θ / 8 * ρ) = (3 + 2 * θ) * ρ by field_simp]
    nlinarith

/-- **Cone averages at almost every point, translation form**: for `1 ≤ p < ∞`, `τ p > n`,
`α = τ - n/p` and `θ > 0` there is `C < ∞` such that for every `g ∈ Lᵖ(U)` with
`HasBallTranslationEstimate μ U g p τ (8 (3 + 2θ)/θ) M`, for a.e. `x ∈ U`, every unit axis `d`
and every `ρ > 0` with `finiteCone x d ρ θ ⊆ U`,
`‖g x - ⨍_{finiteCone x d ρ θ} g‖ₑ ≤ C ρ^α M`. -/
theorem exists_ae_edist_setAverage_finiteCone_le_of_hasBallTranslationEstimate (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hτn : n < τ * p.toReal) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G) (M : ℝ≥0∞), MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p τ (8 * (3 + 2 * θ) / θ) M →
      ∀ᵐ x ∂μ, x ∈ U → ∀ (d : E) (ρ : ℝ), ‖d‖ = 1 → 0 < ρ → finiteCone x d ρ θ ⊆ U →
        edist (g x) (⨍ z in finiteCone x d ρ θ, g z ∂μ) ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * M := by
  have hα : 0 < τ - n / p.toReal := by
    rwa [sub_pos, div_lt_iff₀ (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp')]
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' hθ
  refine ⟨_, ENNReal.mul_ne_top hC₁ (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one (by norm_num) one_half_lt_one hα))).ne'), fun U g M hg hT ↦ ?_⟩
  filter_upwards [ae_edist_setAverage_le_of_shrinking hp hg (α := τ - n / p.toReal)
    (Θ := 1 + θ) (by positivity)
    (ENNReal.ofReal_ne_top (r := (2 * (1 + θ) / θ) ^ finrank ℝ E))] with x hx hxU d ρ hd hρ hK
  have hρs (N : ℕ) : 0 < ρ * (1 / 2) ^ N := by positivity
  have hKN (N : ℕ) : finiteCone x d (ρ * (1 / 2) ^ N) θ ⊆ U := (finiteCone_mono
    (mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))) le_rfl).trans hK
  simpa using hx hxU ρ (fun N ↦ finiteCone x d (ρ * (1 / 2) ^ N) θ) C₁ M hρ
    (fun N ↦ ⟨(isOpen_finiteCone _ _ _ _).measurableSet, hKN N, fun z hz ↦ by
      simpa [hd, dist_eq_norm] using
        norm_sub_le_of_mem_insert_finiteCone (hρs N).le hθ.le (mem_insert_of_mem _ hz),
      measure_closedBall_le_finiteCone x d (hρs N) hθ⟩) fun N ↦ by
    have h := hC₁b U g M hg hT x x d d _ _ hd hd (hρs N) (by linarith [hρs N]) le_rfl
      (by simpa using (hρs N).le) (hKN N) (hKN N)
    rwa [show ρ * (1 / 2) ^ N / 2 = ρ * (1 / 2) ^ (N + 1) by ring] at h

/-! ### The Hölder estimate -/

/-- **The sharp fractional Hölder estimate per cone, translation form.** Let `1 ≤ p < ∞`,
`τ p > n`, `α = τ - n/p` and `θ > 0`. There is `C < ∞`, depending only on `μ, θ, p, τ`, such
that for all `A ⊆ U` with `ConeConditionOn U A h θ` and every `g ∈ Lᵖ(U)` with the translation
estimate with ball room `HasBallTranslationEstimate μ U g p τ (8 (3 + 2θ)/θ) M` there is a null
set `N` with `‖g x - g y‖ₑ ≤ C ‖x - y‖^α M` for all `x, y ∈ A \ N` with `‖x - y‖ ≤ h`.
No boundedness or measurability of `U`, `A` is needed. -/
theorem exists_null_enorm_sub_le_of_hasBallTranslationEstimate (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) {h θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U A : Set E) (g : E → G) (M : ℝ≥0∞), A ⊆ U →
      ConeConditionOn U A h θ → MemLp g p (μ.restrict U) →
      HasBallTranslationEstimate μ U g p τ (8 * (3 + 2 * θ) / θ) M →
      ∃ N : Set E, μ N = 0 ∧ ∀ x ∈ A \ N, ∀ y ∈ A \ N, ‖x - y‖ ≤ h →
        ‖g x - g y‖ₑ ≤ C * ‖x - y‖ₑ ^ (τ - n / p.toReal) * M := by
  have hα : 0 < τ - n / p.toReal := by
    rwa [sub_pos, div_lt_iff₀ (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp')]
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' hθ
  obtain ⟨C₂, hC₂, hC₂b⟩ :=
    exists_ae_edist_setAverage_finiteCone_le_of_hasBallTranslationEstimate (μ := μ) (G := G)
      hp hp' hτn hθ
  refine ⟨2 * C₂ + C₁, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₂, hC₁⟩,
    fun U A g M hAU hc hg hT ↦ ?_⟩
  refine ⟨_, ae_iff.1 (hC₂b U g M hg hT), fun x hx y hy hxy ↦ ?_⟩
  have hPx := not_not.1 hx.2 (hAU hx.1)
  have hPy := not_not.1 hy.2 (hAU hy.1)
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨dx, hdx, hKx⟩ := hc x hx.1
  obtain ⟨dy, hdy, hKy⟩ := hc y hy.1
  have hKx' := (finiteCone_mono hxy le_rfl).trans hKx
  have hKy' := (finiteCone_mono (half_le_self hρ.le) le_rfl).trans
    ((finiteCone_mono hxy le_rfl).trans hKy)
  exact enorm_sub_le_of_edist_le hα (hPx dx _ hdx (half_pos hρ)
    ((finiteCone_mono (half_le_self hρ.le) le_rfl).trans hKx')) (hPy dy _ hdy (half_pos hρ) hKy')
    (hC₁b U g M hg hT x y dx dy _ _ hdx hdy hρ le_rfl (half_le_self hρ.le) le_rfl hKx' hKy')

end MorreyConeTranslation

end PDEResLib
