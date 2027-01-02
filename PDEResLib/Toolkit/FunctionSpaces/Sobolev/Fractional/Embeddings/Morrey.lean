import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.FixedAxis
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Indicator

/-!
# The fractional Morrey embedding `W^{τ,p} ⊂ C^{0,τ-n/p}`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `G` a Banach space, `1 ≤ p < ∞` and `τ p > n`. A function with finite Gagliardo seminorm
`[g]_{W^{τ,p}}` is a.e. Hölder continuous of order `α = τ - n/p`. This is the fixed-axis cone
estimate of `Sobolev/Fractional/Cone/FixedAxis.lean` with axis `0`, on the balls `B(0, 2(k + 1))`.

## Main results

* `PDEResLib.enorm_setAverage_sub_setAverage_rpow_le_fracDiffENorm`: averages over two sets
  `A, B ⊆ Ω` at mutual distances `≤ D` differ by
  `‖⨍_A g - ⨍_B g‖ᵖ ≤ μ(A)⁻¹ μ(B)⁻¹ D^{n+τp} [g]ᵖ_{W^{τ,p}(Ω)}`;
  `PDEResLib.enorm_setAverage_sub_setAverage_le_fracDiffENorm`: the scaled form for sets of
  measure `≳ ρⁿ` at mutual distances `≲ ρ`.
* `PDEResLib.exists_fracDiffENorm_top_le_univ`: on the whole space,
  `[g]_{W^{τ-n/p,∞}(E)} ≤ C [g]_{W^{τ,p}(E)}` for every locally integrable `g`.

The estimates on domains (sets with the cone condition, bounded Lipschitz domains) are in
`Sobolev/Fractional/Cone/Holder.lean`. Together with
`PDEResLib.exists_holderOnWith_closure_ae_eq` (`Fractional/Embeddings/Holder.lean`) they give Hölder
representatives up to the boundary.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

section Morrey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {p : ℝ≥0∞} {τ : ℝ} {g : E → G}

local notation "n" => (finrank ℝ E : ℝ)

/-! ### Averages over two sets -/

omit [μ.IsAddHaarMeasure] in
/-- **Averages over two sets**: for `A, B ⊆ Ω` measurable with `0 < μ(A), μ(B) < ∞`, `g`
integrable on `A` and `B`, `1 ≤ p < ∞`, `τ ≥ 0`, and `‖a - b‖ ≤ D` for `a ∈ A`, `b ∈ B`,
`‖⨍_A g - ⨍_B g‖ₑᵖ ≤ μ(A)⁻¹ μ(B)⁻¹ D^{n + τp} [g]ᵖ_{W^{τ,p}(Ω)}`. -/
theorem enorm_setAverage_sub_setAverage_rpow_le_fracDiffENorm [SigmaFinite μ] {Ω A B : Set E}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω) (hA0 : μ A ≠ 0) (hAt : μ A ≠ ∞) (hB0 : μ B ≠ 0)
    (hBt : μ B ≠ ∞) (hgA : IntegrableOn g A μ) (hgB : IntegrableOn g B μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hτ : 0 ≤ τ) {D : ℝ} (hD : ∀ a ∈ A, ∀ b ∈ B, ‖a - b‖ ≤ D) :
    ‖⨍ z in A, g z ∂μ - ⨍ z in B, g z ∂μ‖ₑ ^ p.toReal ≤
      (μ A)⁻¹ * (μ B)⁻¹ * ENNReal.ofReal D ^ (n + τ * p.toReal) *
        fracDiffENorm μ Ω p τ g ^ p.toReal := by
  have he : 0 ≤ n + τ * p.toReal := by positivity
  refine (enorm_const_sub_setAverage_rpow_le hB0 hBt hgB hp hp' _).trans ?_
  rw [mul_comm (μ A)⁻¹, mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [fracDiffENorm_rpow_eq_lintegral (zero_lt_one.trans_le hp).ne' hp' hg, ← mul_assoc,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine (setLIntegral_mono' hB fun w hw ↦ ?_).trans (lintegral_mono_set hBΩ)
  rw [eNorm_sub_rev]
  exact enorm_sub_setAverage_rpow_le_mul_lintegral hp hp' he hA hAΩ hA0 hAt hgA
    fun z hz ↦ by rw [norm_sub_rev]; exact hD z hz w hw

omit [μ.IsAddHaarMeasure] in
/-- **Averages over two sets of size `ρ`**: if moreover `c ρⁿ ≤ μ(A), μ(B)` (`c ≠ 0`) and
`‖a - b‖ ≤ M ρ` for `a ∈ A`, `b ∈ B`, then
`‖⨍_A g - ⨍_B g‖ₑ ≤ (c⁻² M^{n + τp})^{1/p} ρ^{τ - n/p} [g]_{W^{τ,p}(Ω)}`. -/
theorem enorm_setAverage_sub_setAverage_le_fracDiffENorm [SigmaFinite μ] {Ω A B : Set E}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω) (hAt : μ A ≠ ∞) (hBt : μ B ≠ ∞) (hgA : IntegrableOn g A μ)
    (hgB : IntegrableOn g B μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτ : 0 ≤ τ) {c : ℝ≥0∞} (hc : c ≠ 0)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hcA : c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ μ A)
    (hcB : c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ μ B)
    (hD : ∀ a ∈ A, ∀ b ∈ B, ‖a - b‖ ≤ M * ρ) :
    ‖⨍ z in A, g z ∂μ - ⨍ z in B, g z ∂μ‖ₑ ≤
      (c⁻¹ * c⁻¹ * ENNReal.ofReal M ^ (n + τ * p.toReal)) ^ p.toReal⁻¹ *
        ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * fracDiffENorm μ Ω p τ g := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set e := n + τ * p.toReal with he_def
  have he : 0 ≤ e := by positivity
  have hc0 : 0 < c * ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    ENNReal.mul_pos hc (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hreal : ρ ^ (-n) * ρ ^ (-n) * ρ ^ e = ρ ^ (τ * p.toReal - n) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, he_def]
    congr 1
    ring
  have hmain := enorm_setAverage_sub_setAverage_rpow_le_fracDiffENorm hg hA hB hAΩ hBΩ
    (hc0.trans_le hcA).ne' hAt (hc0.trans_le hcB).ne' hBt hgA hgB hp hp' hτ hD
  rw [← one_div p.toReal]
  refine le_rpow_mul_ofReal_rpow_mul_of_rpow_le hq hρ (hmain.trans ((mul_le_mul_left
    (mul_le_mul_left (mul_le_mul' (inv_le_inv_mul_ofReal_rpow_neg hρ hcA)
      (inv_le_inv_mul_ofReal_rpow_neg hρ hcB)) _) _).trans_eq ?_))
  rw [ENNReal.ofReal_mul hM, ENNReal.mul_rpow_of_nonneg _ _ he, ENNReal.ofReal_rpow_of_pos hρ,
    ← hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  ring

/-! ### Balls -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_sub_le_two_mul_of_subset_closedBall {A B : Set E} {y : E} {R : ℝ}
    (hA : A ⊆ closedBall y R) (hB : B ⊆ closedBall y R) :
    ∀ a ∈ A, ∀ b ∈ B, ‖a - b‖ ≤ 2 * R := fun a ha b hb ↦ by
  rw [← dist_eq_norm, two_mul]
  exact (dist_triangle_right a b y).trans (add_le_add (hA ha) (hB hb))

/-- **Averages over two balls in a common ball**: for `g` locally integrable, `1 ≤ p < ∞`,
`τ ≥ 0` and closed balls `B₁, B₂ ⊆ closedBall y R`,
`‖⨍_{B₁} g - ⨍_{B₂} g‖ₑᵖ ≤ μ(B₁)⁻¹ μ(B₂)⁻¹ (2R)^{n + τp} [g]ᵖ_{W^{τ,p}(E)}`. -/
theorem enorm_setAverage_sub_setAverage_rpow_le (hg : LocallyIntegrable g μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hτ : 0 ≤ τ) {x₁ x₂ y : E} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : closedBall x₁ r₁ ⊆ closedBall y R) (h₂ : closedBall x₂ r₂ ⊆ closedBall y R) :
    ‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ ^ p.toReal ≤
      (μ (closedBall x₁ r₁))⁻¹ * (μ (closedBall x₂ r₂))⁻¹ *
        ENNReal.ofReal ((2 * R) ^ (n + τ * p.toReal)) * fracDiffENorm μ univ p τ g ^ p.toReal := by
  have hR : 0 ≤ R := dist_nonneg.trans (h₁ (mem_closedBall_self hr₁.le))
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  exact enorm_setAverage_sub_setAverage_rpow_le_fracDiffENorm hg.aestronglyMeasurable.restrict
    measurableSet_closedBall measurableSet_closedBall (subset_univ _) (subset_univ _)
    (measure_closedBall_pos μ _ hr₁).ne' measure_closedBall_lt_top.ne
    (measure_closedBall_pos μ _ hr₂).ne' measure_closedBall_lt_top.ne
    (hg.integrableOn_isCompact (isCompact_closedBall _ _))
    (hg.integrableOn_isCompact (isCompact_closedBall _ _)) hp hp' hτ
    (norm_sub_le_two_mul_of_subset_closedBall h₁ h₂)

/-- **Averages over comparable balls**: for `τ p > n` (`α = τ - n/p > 0`) there is `C < ∞` such
that for `g` locally integrable and closed balls `closedBall xᵢ rᵢ ⊆ closedBall y R` with
`R / 4 ≤ rᵢ`, `‖⨍_{B₁} g - ⨍_{B₂} g‖ₑ ≤ C R^α [g]_{W^{τ,p}(E)}`. -/
theorem exists_enorm_setAverage_sub_setAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτ : 0 ≤ τ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, LocallyIntegrable g μ → ∀ (x₁ x₂ y : E) (r₁ r₂ R : ℝ),
      0 < R → R / 4 ≤ r₁ → R / 4 ≤ r₂ → closedBall x₁ r₁ ⊆ closedBall y R →
      closedBall x₂ r₂ ⊆ closedBall y R →
      ‖⨍ z in closedBall x₁ r₁, g z ∂μ - ⨍ z in closedBall x₂ r₂, g z ∂μ‖ₑ ≤
        C * ENNReal.ofReal (R ^ (τ - n / p.toReal)) * fracDiffENorm μ univ p τ g := by
  have hc : ENNReal.ofReal ((1 / 4) ^ finrank ℝ E) * μ (closedBall (0 : E) 1) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (measure_closedBall_pos μ _ one_pos).ne'
  refine ⟨((ENNReal.ofReal ((1 / 4) ^ finrank ℝ E) * μ (closedBall (0 : E) 1))⁻¹ *
    (ENNReal.ofReal ((1 / 4) ^ finrank ℝ E) * μ (closedBall (0 : E) 1))⁻¹ *
      ENNReal.ofReal 2 ^ (n + τ * p.toReal)) ^ p.toReal⁻¹,
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness),
    fun g hg x₁ x₂ y r₁ r₂ R hR hr₁ hr₂ h₁ h₂ ↦ ?_⟩
  have hvol (x : E) {r : ℝ} (hr : R / 4 ≤ r) : ENNReal.ofReal ((1 / 4) ^ finrank ℝ E) *
      μ (closedBall (0 : E) 1) * ENNReal.ofReal (R ^ finrank ℝ E) ≤ μ (closedBall x r) := by
    rw [Measure.addHaar_closedBall' μ x (by linarith), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    gcongr
    linarith
  exact enorm_setAverage_sub_setAverage_le_fracDiffENorm hg.aestronglyMeasurable.restrict
    measurableSet_closedBall measurableSet_closedBall (subset_univ _) (subset_univ _)
    measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    (hg.integrableOn_isCompact (isCompact_closedBall _ _))
    (hg.integrableOn_isCompact (isCompact_closedBall _ _)) hp hp' hτ hc hR zero_le_two
    (hvol x₁ hr₁) (hvol x₂ hr₂) (norm_sub_le_two_mul_of_subset_closedBall h₁ h₂)

/-- **Morrey's embedding for the Gagliardo seminorm on the whole space**: for `1 ≤ p < ∞` and
`τ p > n` there is `C < ∞` with `[g]_{W^{τ-n/p,∞}(E)} ≤ C [g]_{W^{τ,p}(E)}` for every locally
integrable `g : E → G`, i.e. `‖g x - g y‖ ≤ C [g]_{W^{τ,p}(E)} ‖x - y‖^{τ-n/p}` for a.e.
`(x, y)`. -/
theorem exists_fracDiffENorm_top_le_univ (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτn : n < τ * p.toReal) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, LocallyIntegrable g μ →
      fracDiffENorm μ univ ⊤ (τ - n / p.toReal) g ≤ C * fracDiffENorm μ univ p τ g := by
  have he : 0 ≤ n + τ * p.toReal := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ n)]
  have hτ : 0 ≤ τ + n * p⁻¹.toReal := by
    have hτ : 0 < τ := pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hτn) ENNReal.toReal_nonneg
    positivity
  obtain ⟨C, hC, h⟩ := exists_null_enorm_sub_le_of_hasBallTranslationEstimate_of_closedBall_subset
    (μ := μ) (G := G) hp hp' hτn 0
  obtain ⟨K, hK, hT⟩ := exists_hasBallTranslationEstimate_fracDiffENorm (μ := μ) (G := G)
    hp hp' he (0 + 2)
  refine ⟨C * K + 1, by finiteness, fun g hg ↦ ?_⟩
  rcases eq_or_ne (fracDiffENorm μ univ p τ g) ⊤ with htop | htop
  · simp [htop]
  -- on the ball of radius `2 (k + 1)`
  have hr (k : ℕ) : (0 : ℝ) < 2 * (k + 1) := by positivity
  have hg' (k : ℕ) : MemLp g p (μ.restrict (ball 0 (2 * (k + 1)))) :=
    memLp_of_integrableOn_of_fracDiffENorm_lt_top measurableSet_ball measure_ball_lt_top.ne hp hp'
      hτ (norm_sub_le_two_mul_of_subset_closedBall ball_subset_closedBall ball_subset_closedBall)
      ((hg.integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall)
      ((fracDiffENorm_mono_set (subset_univ _) g).trans_lt htop.lt_top)
  choose N hN hNb using fun k : ℕ ↦ h (ball 0 (2 * (k + 1))) (ball 0 (k + 1)) g _ 0 (k + 1)
    (by simp) (ball_subset_ball (by linarith [hr k])) (fun ρ hρ x hx z hz ↦ by
      rw [smul_zero, sub_zero, mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hx ⊢
      linarith [norm_sub_norm_le z x, hρ.2]) (hg' k) (hT _ g hg.aestronglyMeasurable.restrict)
  refine fracDiffENorm_top_le_of_forall_mem_diff hg.aestronglyMeasurable.restrict
    (measure_iUnion_null hN) fun x hx y hy ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (‖x‖ + ‖y‖))
  simp only [Set.mem_sdiff, mem_iUnion, not_exists] at hx hy
  refine (hNb k x ⟨?_, hx.2 k⟩ y ⟨?_, hy.2 k⟩ ?_).trans ?_
  · rw [mem_ball_zero_iff]; linarith [norm_nonneg x, norm_nonneg y]
  · rw [mem_ball_zero_iff]; linarith [norm_nonneg x, norm_nonneg y]
  · linarith [norm_sub_le x y]
  · calc _ ≤ C * ‖x - y‖ₑ ^ (τ - n / p.toReal) * (K * fracDiffENorm μ univ p τ g) := by
          gcongr; exact fracDiffENorm_mono_set (subset_univ _) g
      _ = C * K * fracDiffENorm μ univ p τ g * ‖x - y‖ₑ ^ (τ - n / p.toReal) := by ring
      _ ≤ _ := by gcongr; exact le_self_add

end Morrey

end PDEResLib
