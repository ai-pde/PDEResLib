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
* `PDEResLib.exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate`: averages
  over a cone and a comparable cone.
* `PDEResLib.exists_ae_edist_setAverage_finiteCone_le_of_hasBallTranslationEstimate`:
  `‖g x - ⨍_{K(x, ρ)} g‖ ≤ C ρ^α M` for a.e. `x` and every cone `K(x, ρ) ⊆ U`.
* `PDEResLib.exists_null_enorm_sub_le_of_hasBallTranslationEstimate`: **the sharp Hölder
  estimate per cone**, `‖g x - g y‖ ≤ C ‖x - y‖^α M` for `x, y ∈ A` off a null set with
  `‖x - y‖ ≤ h`, under `ConeConditionOn U A h θ`.

Auxiliary facts used here: `PDEResLib.measure_finiteCone_ne_top` (`Sobolev/Domains/Cone.lean`),
`MeasureTheory.MemLp.integrableOn_of_subset` (`Sobolev/Basic/Lp.lean`),
`PDEResLib.HasBallTranslationEstimate.congr_ae`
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
  set Φ : E → E → ℝ≥0∞ := fun a b => ‖g b - g a‖ₑ ^ P
  -- two applications of Jensen's inequality
  have hJ : ‖⨍ z in A, g z ∂μ - ⨍ z in B, g z ∂μ‖ₑ ^ P ≤
      (μ A)⁻¹ * ((μ B)⁻¹ * ∫⁻ a in A, ∫⁻ b in B, Φ a b ∂μ ∂μ) := by
    refine (enorm_setAverage_sub_rpow_le hA0 hAt hgA _ hP).trans ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)]
    gcongr with a
    rw [enorm_sub_rev]
    exact enorm_setAverage_sub_rpow_le hB0 hBt hgB _ hP
  refine hJ.trans ?_
  gcongr
  -- the substitution `b = a + k` and Tonelli
  set Ψ : E → E → ℝ≥0∞ := fun a k => B.indicator (Φ a) (a + k)
  have hΨ : Measurable (Function.uncurry Ψ) := by
    have h1 : MeasurableSet {q : E × E | q.1 + q.2 ∈ B} := measurable_add hB
    refine Measurable.ite h1 ?_ measurable_const
    exact (((hg.comp_measurable measurable_add).sub
      (hg.comp_measurable measurable_fst)).enorm).pow_const P
  have hsub : ∀ a, ∫⁻ b in B, Φ a b ∂μ = ∫⁻ k, Ψ a k ∂μ := fun a => by
    rw [← lintegral_indicator hB]
    exact (lintegral_add_left_eq_self (μ := μ) (B.indicator (Φ a)) a).symm
  simp_rw [hsub]
  rw [lintegral_lintegral_swap hΨ.aemeasurable, mul_comm, ← lintegral_indicator_const
    measurableSet_closedBall K]
  refine lintegral_mono fun k => ?_
  set S : Set E := {z | z ∈ A ∧ z + k ∈ B}
  have hSm : MeasurableSet S := hA.inter (measurable_add_const k hB)
  have hS : ∫⁻ a in A, Ψ a k ∂μ ≤ ∫⁻ z in S, ‖g (z + k) - g z‖ₑ ^ P ∂μ := by
    rw [← lintegral_indicator hA, ← lintegral_indicator hSm]
    refine lintegral_mono fun a => ?_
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
    have hSe : S = ∅ := eq_empty_of_forall_notMem fun z hz =>
      hk (mem_closedBall_zero_iff.2 (by simpa using hD z hz.1 (z + k) hz.2))
    refine hS.trans ?_
    rw [hSe, Measure.restrict_empty, lintegral_zero_measure]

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
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set c : ℝ≥0∞ := ENNReal.ofReal ((θ / 4) ^ finrank ℝ E) * μ (ball (0 : E) 1)
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos μ _ one_pos).ne'
  set K : ℝ≥0∞ := c⁻¹ * c⁻¹ * (ENNReal.ofReal ((3 + 2 * θ) ^ finrank ℝ E) * μ (ball (0 : E) 1)) *
    ENNReal.ofReal ((θ / 8) ^ (τ * p.toReal))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 hc) (ENNReal.inv_ne_top.2 hc))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top
  refine ⟨K ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK,
    fun U g M hg hT x y d d' ρ ρ₂ hd hd' hρ hρ₂ hρ₂' hxy hK₁ hK₂ => ?_⟩
  -- a strongly measurable representative
  set g' := hg.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[μ.restrict U] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g' p (μ.restrict U) := hg.ae_eq hgg'
  have hT' := hT.congr_ae hgg'
  set A := finiteCone x d (ρ / 2) θ
  set B := finiteCone y d' ρ₂ θ
  have hAU : A ⊆ U := (finiteCone_mono (by linarith) le_rfl).trans hK₁
  have hAm : MeasurableSet A := (isOpen_finiteCone _ _ _ _).measurableSet
  have hBm : MeasurableSet B := (isOpen_finiteCone _ _ _ _).measurableSet
  have hvol : ∀ (z w : E) (r : ℝ), ρ / 2 ≤ r →
      c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ μ (finiteCone z w r θ) := fun z w r hr => by
    calc c * ENNReal.ofReal (ρ ^ finrank ℝ E)
        = ENNReal.ofReal ((ρ / 2 / 2 * θ) ^ finrank ℝ E) * μ (ball 0 1) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
            show ρ / 2 / 2 * θ = θ / 4 * ρ by ring]
      _ ≤ ENNReal.ofReal ((r / 2 * θ) ^ finrank ℝ E) * μ (ball 0 1) := by gcongr
      _ ≤ _ := le_measure_finiteCone μ z w (by linarith) hθ
  have hρn : 0 < ρ ^ finrank ℝ E := by positivity
  have hc0 : c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≠ 0 :=
    mul_ne_zero hc (ENNReal.ofReal_pos.2 hρn).ne'
  have hA0 : μ A ≠ 0 := (pos_iff_ne_zero.2 hc0).trans_le (hvol _ _ _ le_rfl) |>.ne'
  have hB0 : μ B ≠ 0 := (pos_iff_ne_zero.2 hc0).trans_le (hvol _ _ _ hρ₂) |>.ne'
  have hAt : μ A ≠ ∞ := measure_finiteCone_ne_top _ _ _ _
  have hBt : μ B ≠ ∞ := measure_finiteCone_ne_top _ _ _ _
  -- the mutual distances and the ball room
  have hD : ∀ a ∈ A, ∀ b ∈ B, ‖b - a‖ ≤ (3 + 2 * θ) * ρ := fun a ha b hb => by
    have h₁ := norm_sub_le_of_mem_insert_finiteCone (by linarith) hθ.le (mem_insert_of_mem _ ha)
    have h₂ := norm_sub_le_of_mem_insert_finiteCone (by linarith) hθ.le (mem_insert_of_mem _ hb)
    rw [hd] at h₁
    rw [hd'] at h₂
    have h₃ : ‖y - x‖ ≤ ρ := by rwa [norm_sub_rev]
    calc ‖b - a‖ ≤ ‖b - x‖ + ‖x - a‖ := norm_sub_le_norm_sub_add_norm_sub b x a
      _ ≤ ‖b - y‖ + ‖y - x‖ + ‖a - x‖ := by
          gcongr
          · exact norm_sub_le_norm_sub_add_norm_sub b y x
          · rw [norm_sub_rev]
      _ ≤ (3 + 2 * θ) * ρ := by nlinarith
  have hLr : 8 * (3 + 2 * θ) / θ * (ρ / 4 * θ / 2) = (3 + 2 * θ) * ρ := by
    field_simp
    ring
  have htr : ∀ k : E, ‖k‖ ≤ (3 + 2 * θ) * ρ →
      ∫⁻ z in {z | z ∈ A ∧ z + k ∈ B}, ‖g' (z + k) - g' z‖ₑ ^ p.toReal ∂μ ≤
        ENNReal.ofReal ((ρ / 4 * θ / 2) ^ (τ * p.toReal)) * M ^ p.toReal := fun k hk => by
    refine hT' _ k ((2 * (ρ / 4)) • d) (ρ / 4 * θ / 2) (hAm.inter (measurable_add_const k hBm))
      (by positivity) (fun z hz => hAU hz.1) (fun z hz => hK₂ hz.2) (fun z hz b hb => hK₁ ?_)
      ?_ (by rw [hLr]; exact hk)
    · have hz' : z ∈ insert x (finiteCone x d (2 * (ρ / 4)) θ) :=
        mem_insert_of_mem _ (by rw [show 2 * (ρ / 4) = ρ / 2 by ring]; exact hz.1)
      have := add_mem_finiteCone_of_mem_insert_finiteCone hθ (by positivity) hz' hb
      rwa [show 4 * (ρ / 4) = ρ by ring] at this
    · rw [hLr, norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity)]
      nlinarith
  have hmain := enorm_setAverage_sub_setAverage_rpow_le_of_translation
    hg.aestronglyMeasurable.stronglyMeasurable_mk hAm hBm hA0 hAt hB0 hBt
    (hg'.integrableOn_of_subset hp hAU hAt) (hg'.integrableOn_of_subset hp hK₂ hBt) hP hD htr
  -- back to `g`
  have hav : ∀ S ⊆ U, ⨍ z in S, g z ∂μ = ⨍ z in S, g' z ∂μ := fun S hS =>
    average_congr (ae_restrict_of_ae_restrict_of_subset hS hgg')
  rw [hav A hAU, hav B hK₂]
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
  have hbound : ‖⨍ z in A, g' z ∂μ - ⨍ z in B, g' z ∂μ‖ₑ ^ p.toReal ≤
      K * ENNReal.ofReal (ρ ^ (τ * p.toReal - n)) * M ^ p.toReal := by
    refine hmain.trans ?_
    rw [Measure.addHaar_closedBall μ _ (by positivity), mul_pow, ← hreal]
    calc (μ A)⁻¹ * ((μ B)⁻¹ * (ENNReal.ofReal ((3 + 2 * θ) ^ finrank ℝ E *
          ρ ^ finrank ℝ E) * μ (ball 0 1) *
          (ENNReal.ofReal ((ρ / 4 * θ / 2) ^ (τ * p.toReal)) * M ^ p.toReal)))
        ≤ (c⁻¹ * ENNReal.ofReal (ρ ^ (-n))) * ((c⁻¹ * ENNReal.ofReal (ρ ^ (-n))) *
          (ENNReal.ofReal ((3 + 2 * θ) ^ finrank ℝ E * ρ ^ finrank ℝ E) * μ (ball 0 1) *
          (ENNReal.ofReal ((ρ / 4 * θ / 2) ^ (τ * p.toReal)) * M ^ p.toReal))) := by
          gcongr
          · exact hinv _ (hvol _ _ _ le_rfl)
          · exact hinv _ (hvol _ _ _ hρ₂)
      _ = _ := by
          rw [show ρ / 4 * θ / 2 = θ / 8 * ρ by ring, Real.mul_rpow (by positivity) hρ.le,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          ring
  refine (le_rpow_one_div_mul_of_rpow_le hq (by rwa [mul_assoc] at hbound)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hρ.le]
  congr 3
  field_simp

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
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set α := τ - n / p.toReal with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_iff₀ hq]
    exact hτn
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' hθ
  set r : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ α)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  set C₂ := C₁ * (1 - r)⁻¹
  refine ⟨C₂, ENNReal.mul_ne_top hC₁ (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'),
    fun U g M hg hT => ?_⟩
  set T := toMeasurable μ U
  have hT' : MeasurableSet T := measurableSet_toMeasurable μ U
  set f := T.indicator g with hf_def
  have hf : LocallyIntegrable f μ := by
    refine MemLp.locallyIntegrable ?_ hp
    rw [memLp_indicator_iff_restrict hT', Measure.restrict_toMeasurable_of_sFinite]
    exact hg
  set Λ : ℝ≥0∞ := ENNReal.ofReal ((2 * (1 + θ) / θ) ^ finrank ℝ E)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_lintegral_enorm_sub_div
    hf] with x hx hxU d ρ hd hρ hK
  have hxT : x ∈ T := subset_toMeasurable μ U hxU
  set ρs : ℕ → ℝ := fun N => ρ * (1 / 2) ^ N with hρs_def
  have hρs : ∀ N, 0 < ρs N := fun N => by positivity
  have hρsle : ∀ N, ρs N ≤ ρ := fun N =>
    mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hρsucc : ∀ N, ρs (N + 1) = ρs N / 2 := fun N => by
    simp only [hρs_def, pow_succ]
    ring
  set a : ℕ → G := fun N => ⨍ z in finiteCone x d (ρs N) θ, g z ∂μ with ha
  have hKN : ∀ N, finiteCone x d (ρs N) θ ⊆ U := fun N =>
    (finiteCone_mono (hρsle N) le_rfl).trans hK
  -- the cone averages converge to `g x`
  have hδ : Tendsto (fun N => 1 * (ρs N * (1 + θ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => by
      simp only [mem_Ioi]; have := hρs N; positivity⟩
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ρ).mul_const (1 + θ)
    simpa [hρs_def] using h0
  have hleb := hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 1)
    (fun _ => x) _ hδ (Eventually.of_forall fun N => mem_closedBall_self (by
      have := hρs N; positivity)))
  have hdom : ∀ N, edist (a N) (g x) ≤ Λ *
      ((∫⁻ y in closedBall x (1 * (ρs N * (1 + θ))), ‖f y - f x‖ₑ ∂μ) /
        μ (closedBall x (1 * (ρs N * (1 + θ))))) := fun N => by
    set K := finiteCone x d (ρs N) θ
    set B := closedBall x (1 * (ρs N * (1 + θ)))
    have hKm : MeasurableSet K := (isOpen_finiteCone _ _ _ _).measurableSet
    have hKt : μ K ≠ ∞ := measure_finiteCone_ne_top _ _ _ _
    have hK0 : μ K ≠ 0 := (lt_of_lt_of_le (by
      have := hρs N
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (measure_ball_pos μ _ one_pos).ne')
      (le_measure_finiteCone μ x d (hρs N) hθ)).ne'
    have hB0 : μ B ≠ 0 := (measure_closedBall_pos μ _ (by have := hρs N; positivity)).ne'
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
        have := norm_sub_le_of_mem_insert_finiteCone (hρs N).le hθ.le (mem_insert_of_mem _ hz)
        rwa [hd] at this
    have h3 : (μ K)⁻¹ ≤ Λ * (μ B)⁻¹ := by
      rw [ENNReal.inv_le_iff_le_mul (fun _ => hK0) (fun h => absurd h hKt)]
      calc (1 : ℝ≥0∞) = μ B * (μ B)⁻¹ := (ENNReal.mul_inv_cancel hB0 hBt).symm
        _ ≤ Λ * μ K * (μ B)⁻¹ := by
            gcongr
            have := measure_closedBall_le_finiteCone (μ := μ) x d (hρs N) hθ
            rwa [← one_mul (ρs N * (1 + θ))] at this
        _ = μ K * (Λ * (μ B)⁻¹) := by ring
    rw [edist_eq_enorm_sub]
    calc ‖a N - g x‖ₑ ≤ (μ K)⁻¹ * ∫⁻ y in B, ‖f y - f x‖ₑ ∂μ := h1.trans (by gcongr)
      _ ≤ Λ * (μ B)⁻¹ * ∫⁻ y in B, ‖f y - f x‖ₑ ∂μ := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hlim : Tendsto a atTop (𝓝 (g x)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have h0 := ENNReal.Tendsto.const_mul hleb (Or.inr ENNReal.ofReal_ne_top : _ ∨ Λ ≠ ⊤)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      hdom
  -- telescoping
  have hstep : ∀ k : ℕ, edist (a (k + 1)) (a k) ≤ C₁ * ENNReal.ofReal (ρ ^ α) * M * r ^ k :=
    fun k => by
    rw [edist_eq_enorm_sub,
      show a (k + 1) = ⨍ z in finiteCone x d (ρs k / 2) θ, g z ∂μ by rw [← hρsucc]]
    refine (hC₁b U g M hg hT x x d d (ρs k) (ρs k) hd hd (hρs k) (by linarith [hρs k]) le_rfl
      (by rw [sub_self, norm_zero]; exact (hρs k).le) (hKN k) (hKN k)).trans_eq ?_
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
  have ha0 : a 0 = ⨍ z in finiteCone x d ρ θ, g z ∂μ := by simp [ha, hρs_def]
  rw [← ha0]
  exact le_of_tendsto' (hlim.edist tendsto_const_nhds) hbound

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
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set α := τ - n / p.toReal with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_iff₀ hq]
    exact hτn
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_enorm_setAverage_finiteCone_sub_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) (τ := τ) hp hp' hθ
  obtain ⟨C₂, hC₂, hC₂b⟩ :=
    exists_ae_edist_setAverage_finiteCone_le_of_hasBallTranslationEstimate (μ := μ) (G := G)
      hp hp' hτn hθ
  refine ⟨2 * C₂ + C₁, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₂, hC₁⟩,
    fun U A g M hAU hc hg hT => ?_⟩
  refine ⟨_, ae_iff.1 (hC₂b U g M hg hT), fun x hx y hy hxy => ?_⟩
  have hPx := not_not.1 hx.2 (hAU hx.1)
  have hPy := not_not.1 hy.2 (hAU hy.1)
  rcases eq_or_ne x y with rfl | hne
  · simp
  set ρ := ‖x - y‖
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨dx, hdx, hKx⟩ := hc x hx.1
  obtain ⟨dy, hdy, hKy⟩ := hc y hy.1
  have hKx' : finiteCone x dx ρ θ ⊆ U := (finiteCone_mono hxy le_rfl).trans hKx
  have hKx'' : finiteCone x dx (ρ / 2) θ ⊆ U :=
    (finiteCone_mono (by linarith) le_rfl).trans hKx'
  have hKy' : finiteCone y dy (ρ / 2) θ ⊆ U :=
    (finiteCone_mono (by linarith) le_rfl).trans hKy
  have h₁ := hPx dx (ρ / 2) hdx (half_pos hρ) hKx''
  have h₂ := hPy dy (ρ / 2) hdy (half_pos hρ) hKy'
  have h₃ := hC₁b U g M hg hT x y dx dy ρ (ρ / 2) hdx hdy hρ le_rfl (by linarith) le_rfl hKx' hKy'
  have hhalf : ENNReal.ofReal ((ρ / 2) ^ α) ≤ ENNReal.ofReal (ρ ^ α) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hα.le)
  have hpow : ENNReal.ofReal (ρ ^ α) = ‖x - y‖ₑ ^ α := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hρ]
  rw [← edist_eq_enorm_sub, ← hpow]
  rw [← edist_eq_enorm_sub] at h₃
  calc edist (g x) (g y) ≤ edist (g x) (⨍ z in finiteCone x dx (ρ / 2) θ, g z ∂μ) +
        edist (⨍ z in finiteCone x dx (ρ / 2) θ, g z ∂μ)
          (⨍ z in finiteCone y dy (ρ / 2) θ, g z ∂μ) +
        edist (⨍ z in finiteCone y dy (ρ / 2) θ, g z ∂μ) (g y) := edist_triangle4 _ _ _ _
    _ ≤ C₂ * ENNReal.ofReal (ρ ^ α) * M + C₁ * ENNReal.ofReal (ρ ^ α) * M +
        C₂ * ENNReal.ofReal (ρ ^ α) * M := by
        gcongr
        · exact h₁.trans (by gcongr)
        · rw [edist_comm]
          exact h₂.trans (by gcongr)
    _ = _ := by ring

end MorreyConeTranslation

end PDEResLib
