import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Morrey
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.LipschitzCone
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Cone.HolderTranslation

/-!
# The fractional Morrey embedding under the cone condition

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `G` a Banach space, `1 ≤ p < ∞`, `τ p > n` and `α = τ - n/p`. This file proves the fractional
Morrey embedding `W^{τ,p}(Ω) ⊂ C^{0,α}(Ω)` on sets with the cone condition, for the bare Gagliardo
seminorm `[g]_{W^{τ,p}(Ω)}` (`fracDiffENorm μ Ω p τ g`) of every order `τ` (no restriction
`τ < 1`), with no boundedness or measurability of `Ω`.

The proof is Campanato's argument with cones in place of balls. For `x ∈ Ω` let
`K(x, ρ) = finiteCone x d ρ θ ⊆ Ω` (`‖d‖ = 1`, `ρ ≤ h`).
* Two sets `A, B ⊆ Ω` at mutual distances `≤ D` have
  `‖⨍_A g - ⨍_B g‖ᵖ ≤ μ(A)⁻¹ μ(B)⁻¹ D^{n+τp} [g]ᵖ_{W^{τ,p}(Ω)}` (Jensen); this only uses pairs of
  points of `Ω`, so it sees across slits.
* Cones of comparable heights `ρ/2 ≤ ρᵢ ≤ ρ` at vertices `‖x - y‖ ≤ ρ` have measure `≳ ρⁿ` and
  mutual distances `≲ ρ`, so their averages differ by `≲ ρ^α [g]`.
* A cone `K(x, ρ)` fills a fixed fraction of `closedBall x (ρ (1 + θ))`, so the cone averages
  converge to `g x` at the Lebesgue points of the zero extension of `g`; telescoping over the
  heights `ρ 2^{-k}` gives `‖g x - ⨍_{K(x, ρ)} g‖ ≤ C ρ^α [g]`.
* Near pairs (`‖x - y‖ ≤ h`) use the cones of height `‖x - y‖`; far pairs use the cones of height
  `h` and `‖⨍_{K(x,h)} g‖ ≤ μ(K(x,h))^{-1/p} ‖g‖_{Lᵖ(Ω)}`.

## Main results

* `PDEResLib.enorm_setAverage_sub_setAverage_rpow_le_fracDiffENorm`: the two-set average estimate;
  `PDEResLib.enorm_setAverage_sub_setAverage_le_fracDiffENorm`: its scaled form for sets of
  measure `≳ ρⁿ` at mutual distances `≲ ρ`.
* `PDEResLib.exists_enorm_setAverage_finiteCone_sub_le`: averages over comparable cones.
* `PDEResLib.exists_ae_edist_setAverage_finiteCone_le`: `‖g x - ⨍_{K(x, ρ)} g‖ ≤ C ρ^α [g]` for
  a.e. `x` and every cone `K(x, ρ) ⊆ U`.
* `PDEResLib.enorm_setAverage_le_eLpNorm`: `‖⨍_B g‖ ≤ μ(B)^{-1/p} ‖g‖_{Lᵖ(U)}` for `B ⊆ U`.
* `PDEResLib.exists_null_enorm_sub_le_of_coneConditionOn`: **the sharp Hölder estimate per cone**,
  `‖g x - g y‖ ≤ C ‖x - y‖^α [g]_{W^{τ,p}(U)}` for `x, y ∈ A` off a null set with `‖x - y‖ ≤ h`,
  under `ConeConditionOn U A h θ`.
* `PDEResLib.exists_fracDiffENorm_top_le_of_coneConditionOn`:
  `[g]_{W^{α,∞}(A)} ≤ C (‖g‖_{Lᵖ(U)} + [g]_{W^{τ,p}(U)})`.
* `PDEResLib.HasConeCondition.exists_fracDiffENorm_top_le`:
  `[g]_{W^{α,∞}(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{τ,p}(Ω)})` on sets with the cone condition.
* `PDEResLib.HasLipschitzBoundary.exists_fracDiffENorm_top_le_fracDiffENorm`: the same on bounded
  sets with Lipschitz boundary, every order `τ`; its special case `0 < τ < 1`, measurable `Ω`, is
  `PDEResLib.HasLipschitzBoundary.exists_fracDiffENorm_top_le`.

## Implementation notes

* The a.e. cone-average estimate and the Hölder estimate per cone are the corollaries, through
  `PDEResLib.hasBallTranslationEstimate_fracDiffENorm`, of their translation forms in
  `Sobolev/Fractional/Cone/HolderTranslation.lean`, which only assume the translation
  estimate with ball room `PDEResLib.HasBallTranslationEstimate`. The two-set estimate of this
  file does not need ball room.
* The constants depend only on `μ`, the cone constants `h, θ` and the exponents.
* For `τ ≥ 1` a finite Gagliardo seminorm forces `g` to be locally constant on open connected
  pieces of `Ω`; the statements remain true and are stated without restriction on `τ`.
* No measurability of `U`, `A`, `Ω` is assumed: Lebesgue points are taken for the extension by
  zero outside `toMeasurable μ U`, and the vertices are covered by the closed sets
  `{x | finiteCone x d h (θ/2) ⊆ U}` over finitely many axes `d`
  (`PDEResLib.exists_finset_forall_coneConditionOn`).
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

section MorreyCone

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
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  set e := n + τ * p.toReal
  have he : 0 ≤ e := by positivity
  have hstep : ∀ w ∈ B, ‖(⨍ z in A, g z ∂μ) - g w‖ₑ ^ p.toReal ≤
      (μ A)⁻¹ * ENNReal.ofReal D ^ e *
        ∫⁻ z in Ω, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ := fun w hw ↦ by
    rw [eNorm_sub_rev]
    refine (enorm_const_sub_setAverage_rpow_le hA0 hAt hgA hp hp' (g w)).trans ?_
    rw [mul_assoc]
    gcongr
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)]
    exact (setLIntegral_mono' hA fun z hz ↦
      enorm_sub_rpow_le_mul_div_of_norm_le g hq he
        (by rw [norm_sub_rev]; exact hD z hz w hw)).trans (lintegral_mono_set hAΩ)
  calc _ ≤ (μ B)⁻¹ * ∫⁻ w in B, ‖(⨍ z in A, g z ∂μ) - g w‖ₑ ^ p.toReal ∂μ :=
        enorm_const_sub_setAverage_rpow_le hB0 hBt hgB hp hp' _
    _ ≤ (μ B)⁻¹ * ∫⁻ w in B, (μ A)⁻¹ * ENNReal.ofReal D ^ e *
          ∫⁻ z in Ω, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ ∂μ :=
        mul_le_mul' le_rfl (setLIntegral_mono' hB hstep)
    _ ≤ (μ B)⁻¹ * ((μ A)⁻¹ * ENNReal.ofReal D ^ e *
          ∫⁻ w in Ω, ∫⁻ z in Ω, ‖g w - g z‖ₑ ^ p.toReal / ‖w - z‖ₑ ^ e ∂μ ∂μ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA0)
          (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top))]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set hBΩ))
    _ = _ := by rw [fracDiffENorm_rpow_eq_lintegral hp0 hp' hg]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [μ.IsAddHaarMeasure] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] in
/-- Taking `q`-th roots: `aᵠ ≤ K ρ^{τq - m} Sᵠ` gives `a ≤ K^{1/q} ρ^{τ - m/q} S`. -/
private theorem le_of_rpow_le_aux {a K S : ℝ≥0∞} {q ρ m : ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (h : a ^ q ≤ K * ENNReal.ofReal (ρ ^ (τ * q - m)) * S ^ q) :
    a ≤ K ^ q⁻¹ * ENNReal.ofReal (ρ ^ (τ - m / q)) * S := by
  calc a = (a ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq.ne' _).symm
    _ ≤ (K * ENNReal.ofReal (ρ ^ (τ * q - m)) * S ^ q) ^ q⁻¹ :=
        ENNReal.rpow_le_rpow h (inv_nonneg.2 hq.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le),
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hq.le),
          ← Real.rpow_mul hρ.le]
        congr 3
        field_simp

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
  have hρn : 0 < ρ ^ finrank ℝ E := by positivity
  have hc0 : c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≠ 0 :=
    mul_ne_zero hc (ENNReal.ofReal_pos.2 hρn).ne'
  have hinv : ∀ X : ℝ≥0∞, c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ X →
      X⁻¹ ≤ c⁻¹ * ENNReal.ofReal (ρ ^ (-n)) := fun X hX ↦ by
    refine (ENNReal.inv_le_inv.2 hX).trans_eq ?_
    rw [ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.2 hρn).ne'),
      ← ENNReal.ofReal_inv_of_pos hρn, Real.rpow_neg hρ.le, Real.rpow_natCast]
  have hreal : ρ ^ (-n) * ρ ^ (-n) * ρ ^ e = ρ ^ (τ * p.toReal - n) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, he_def]
    congr 1
    ring
  have hmain := enorm_setAverage_sub_setAverage_rpow_le_fracDiffENorm hg hA hB hAΩ hBΩ
    (pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 hc0).trans_le hcA)) hAt
    (pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 hc0).trans_le hcB)) hBt hgA hgB hp hp' hτ hD
  refine le_of_rpow_le_aux hq hρ (hmain.trans ?_)
  calc (μ A)⁻¹ * (μ B)⁻¹ * ENNReal.ofReal (M * ρ) ^ e * fracDiffENorm μ Ω p τ g ^ p.toReal
      ≤ (c⁻¹ * ENNReal.ofReal (ρ ^ (-n))) * (c⁻¹ * ENNReal.ofReal (ρ ^ (-n))) *
          ENNReal.ofReal (M * ρ) ^ e * fracDiffENorm μ Ω p τ g ^ p.toReal := by
        gcongr
        · exact hinv _ hcA
        · exact hinv _ hcB
    _ = _ := by
        rw [ENNReal.ofReal_mul hM, ENNReal.mul_rpow_of_nonneg _ _ he,
          ENNReal.ofReal_rpow_of_pos hρ, ← hreal, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        ring

/-! ### Cones -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ G]
  [CompleteSpace G] in
/-- A point of a cone of height `≤ ρ` around a unit axis lies within `ρ (1 + θ)` of the vertex. -/
private theorem norm_sub_le_of_mem_finiteCone {x d a : E} {ρ₁ ρ θ : ℝ} (hd : ‖d‖ = 1)
    (hθ : 0 < θ) (hρ : ρ₁ ≤ ρ) (ha : a ∈ finiteCone x d ρ₁ θ) : ‖a - x‖ ≤ ρ * (1 + θ) := by
  have := finiteCone_subset_ball x d ρ₁ θ ha
  rw [mem_ball, dist_eq_norm, hd] at this
  nlinarith

/-- **Averages over comparable cones**: for `θ > 0`, `1 ≤ p < ∞` and `τ ≥ 0` there is `C < ∞`
such that for `g ∈ Lᵖ(U)`, unit axes `d, d'`, vertices `‖x - y‖ ≤ ρ` and heights
`ρ/2 ≤ ρ₁, ρ₂ ≤ ρ` with the cones `finiteCone x d ρ₁ θ`, `finiteCone y d' ρ₂ θ` inside `U`,
`‖⨍_{K₁} g - ⨍_{K₂} g‖ₑ ≤ C ρ^{τ - n/p} [g]_{W^{τ,p}(U)}`. -/
theorem exists_enorm_setAverage_finiteCone_sub_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτ : 0 ≤ τ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G), MemLp g p (μ.restrict U) →
      ∀ (x y d d' : E) (ρ ρ₁ ρ₂ : ℝ), ‖d‖ = 1 → ‖d'‖ = 1 → 0 < ρ → ρ / 2 ≤ ρ₁ → ρ₁ ≤ ρ →
        ρ / 2 ≤ ρ₂ → ρ₂ ≤ ρ → ‖x - y‖ ≤ ρ → finiteCone x d ρ₁ θ ⊆ U →
        finiteCone y d' ρ₂ θ ⊆ U →
        ‖⨍ z in finiteCone x d ρ₁ θ, g z ∂μ - ⨍ z in finiteCone y d' ρ₂ θ, g z ∂μ‖ₑ ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * fracDiffENorm μ U p τ g := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set c : ℝ≥0∞ := ENNReal.ofReal ((θ / 4) ^ finrank ℝ E) * μ (ball (0 : E) 1)
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos μ _ one_pos).ne'
  have he : 0 ≤ n + τ * p.toReal := by positivity
  refine ⟨(c⁻¹ * c⁻¹ * ENNReal.ofReal (3 + 2 * θ) ^ (n + τ * p.toReal)) ^ p.toReal⁻¹,
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 hc) (ENNReal.inv_ne_top.2 hc))
        (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)),
    fun U g hg x y d d' ρ ρ₁ ρ₂ hd hd' hρ hρ₁ hρ₁' hρ₂ hρ₂' hxy hK₁ hK₂ ↦ ?_⟩
  have hvol : ∀ (z w : E) (r : ℝ), ρ / 2 ≤ r →
      c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ μ (finiteCone z w r θ) := fun z w r hr ↦ by
    calc c * ENNReal.ofReal (ρ ^ finrank ℝ E)
        = ENNReal.ofReal ((ρ / 2 / 2 * θ) ^ finrank ℝ E) * μ (ball 0 1) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
            show ρ / 2 / 2 * θ = θ / 4 * ρ by ring]
      _ ≤ ENNReal.ofReal ((r / 2 * θ) ^ finrank ℝ E) * μ (ball 0 1) := by gcongr
      _ ≤ _ := le_measure_finiteCone μ z w (by linarith) hθ
  refine enorm_setAverage_sub_setAverage_le_fracDiffENorm hg.aestronglyMeasurable
    (isOpen_finiteCone _ _ _ _).measurableSet (isOpen_finiteCone _ _ _ _).measurableSet hK₁ hK₂
    (measure_finiteCone_ne_top _ _ _ _) (measure_finiteCone_ne_top _ _ _ _)
    (hg.integrableOn_of_subset hp hK₁ (measure_finiteCone_ne_top _ _ _ _))
    (hg.integrableOn_of_subset hp hK₂ (measure_finiteCone_ne_top _ _ _ _)) hp hp' hτ hc hρ
    (by positivity) (hvol _ _ _ hρ₁) (hvol _ _ _ hρ₂) fun a ha b hb ↦ ?_
  have h₁ := norm_sub_le_of_mem_finiteCone hd hθ hρ₁' ha
  have h₂ := norm_sub_le_of_mem_finiteCone hd' hθ hρ₂' hb
  calc ‖a - b‖ ≤ ‖a - x‖ + ‖x - y‖ + ‖b - y‖ := by
        rw [← norm_neg (b - y)]
        refine (norm_sub_le_norm_sub_add_norm_sub a y b).trans ?_
        gcongr
        · exact norm_sub_le_norm_sub_add_norm_sub a x y
        · rw [neg_sub]
    _ ≤ (3 + 2 * θ) * ρ := by linarith

omit [CompleteSpace G] in
/-- The Gagliardo seminorm gives the translation estimate with ball room, with a factor
`K < ∞` independent of `U` and `g` (`hasBallTranslationEstimate_fracDiffENorm`). -/
private theorem exists_hasBallTranslationEstimate_fracDiffENorm (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) (L : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G), AEStronglyMeasurable g (μ.restrict U) →
      HasBallTranslationEstimate μ U g p τ L (K * fracDiffENorm μ U p τ g) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have he : 0 ≤ n + τ * p.toReal := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ n)]
  refine ⟨_, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le) (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top))
    (ENNReal.inv_ne_top.2 (measure_ball_pos μ _ one_pos).ne')),
    fun U g hg ↦ hasBallTranslationEstimate_fracDiffENorm hp hp' he hg⟩

/-- **Cone averages at almost every point**: for `1 ≤ p < ∞`, `τ p > n`, `α = τ - n/p` and
`θ > 0` there is `C < ∞` such that for every `g ∈ Lᵖ(U)`, for a.e. `x ∈ U`, every unit axis `d` and
every `ρ > 0` with `finiteCone x d ρ θ ⊆ U`,
`‖g x - ⨍_{finiteCone x d ρ θ} g‖ₑ ≤ C ρ^α [g]_{W^{τ,p}(U)}`. -/
theorem exists_ae_edist_setAverage_finiteCone_le (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Set E) (g : E → G), MemLp g p (μ.restrict U) →
      ∀ᵐ x ∂μ, x ∈ U → ∀ (d : E) (ρ : ℝ), ‖d‖ = 1 → 0 < ρ → finiteCone x d ρ θ ⊆ U →
        edist (g x) (⨍ z in finiteCone x d ρ θ, g z ∂μ) ≤
          C * ENNReal.ofReal (ρ ^ (τ - n / p.toReal)) * fracDiffENorm μ U p τ g := by
  obtain ⟨C, hC, hmain⟩ := exists_ae_edist_setAverage_finiteCone_le_of_hasBallTranslationEstimate
    (μ := μ) (G := G) hp hp' hτn hθ
  obtain ⟨K, hK, hT⟩ :=
    exists_hasBallTranslationEstimate_fracDiffENorm (μ := μ) (G := G) hp hp' hτn
      (8 * (3 + 2 * θ) / θ)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, fun U g hg ↦ ?_⟩
  filter_upwards [hmain U g _ hg (hT U g hg.aestronglyMeasurable)] with x hx hxU d ρ hd hρ hKU
  exact (hx hxU d ρ hd hρ hKU).trans_eq (by ring)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- **The average is controlled by the `Lᵖ` norm**: for `B ⊆ U` with `0 < μ(B) < ∞`, `g`
integrable on `B` and `1 ≤ p < ∞`, `‖⨍_B g‖ₑ ≤ μ(B)^{-1/p} ‖g‖_{Lᵖ(U)}`. -/
theorem enorm_setAverage_le_eLpNorm {U B : Set E} (hBU : B ⊆ U) (hB0 : μ B ≠ 0)
    (hBt : μ B ≠ ∞) (hgB : IntegrableOn g B μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ‖⨍ z in B, g z ∂μ‖ₑ ≤ (μ B)⁻¹ ^ p.toReal⁻¹ * eLpNorm g p (μ.restrict U) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have h := enorm_const_sub_setAverage_rpow_le hB0 hBt hgB hp hp' (0 : G)
  simp only [zero_sub, eNorm_neg] at h
  have h2 : ∫⁻ z in B, ‖g z‖ₑ ^ p.toReal ∂μ ≤ eLpNorm g p (μ.restrict U) ^ p.toReal := by
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow
      (eLpNorm_mono_measure g (Measure.restrict_mono hBU le_rfl)) hq.le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hgB.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  calc ‖⨍ z in B, g z ∂μ‖ₑ = (‖⨍ z in B, g z ∂μ‖ₑ ^ p.toReal) ^ p.toReal⁻¹ :=
        (ENNReal.rpow_rpow_inv hq.ne' _).symm
    _ ≤ ((μ B)⁻¹ * eLpNorm g p (μ.restrict U) ^ p.toReal) ^ p.toReal⁻¹ :=
        ENNReal.rpow_le_rpow (h.trans (mul_le_mul' le_rfl h2)) (inv_nonneg.2 hq.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne']

/-! ### The Hölder estimate -/

/-- **The sharp fractional Hölder estimate per cone.** Let `1 ≤ p < ∞`, `τ p > n`,
`α = τ - n/p` and `θ > 0`. There is `C < ∞`, depending only on `μ, θ, p, τ`, such that for all
`A ⊆ U` with `ConeConditionOn U A h θ` and every `g ∈ Lᵖ(U)` there is a null set `N` with
`‖g x - g y‖ₑ ≤ C ‖x - y‖^α [g]_{W^{τ,p}(U)}` for all `x, y ∈ A \ N` with `‖x - y‖ ≤ h`.
No boundedness or measurability of `U`, `A` is needed. -/
theorem exists_null_enorm_sub_le_of_coneConditionOn (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) {h θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U A : Set E) (g : E → G), A ⊆ U → ConeConditionOn U A h θ →
      MemLp g p (μ.restrict U) → ∃ N : Set E, μ N = 0 ∧ ∀ x ∈ A \ N, ∀ y ∈ A \ N,
        ‖x - y‖ ≤ h →
        ‖g x - g y‖ₑ ≤ C * ‖x - y‖ₑ ^ (τ - n / p.toReal) * fracDiffENorm μ U p τ g := by
  obtain ⟨C, hC, hmain⟩ := exists_null_enorm_sub_le_of_hasBallTranslationEstimate (μ := μ)
    (G := G) (h := h) hp hp' hτn hθ
  obtain ⟨K, hK, hT⟩ :=
    exists_hasBallTranslationEstimate_fracDiffENorm (μ := μ) (G := G) hp hp' hτn
      (8 * (3 + 2 * θ) / θ)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, fun U A g hAU hc hg ↦ ?_⟩
  obtain ⟨N, hN, hNb⟩ := hmain U A g _ hAU hc hg (hT U g hg.aestronglyMeasurable)
  exact ⟨N, hN, fun x hx y hy hxy ↦ (hNb x hx y hy hxy).trans_eq (by ring)⟩

/-- **The fractional Morrey embedding under the cone condition, relative form.** Let
`1 ≤ p < ∞`, `τ p > n`, `α = τ - n/p`, `h, θ > 0`. There is `C < ∞`, depending only on
`μ, h, θ, p, τ`, such that for all `A ⊆ U` with `ConeConditionOn U A h θ` and every `g` a.e.
strongly measurable on `U`,
`[g]_{W^{α,∞}(A)} ≤ C (‖g‖_{Lᵖ(U)} + [g]_{W^{τ,p}(U)})`. -/
theorem exists_fracDiffENorm_top_le_of_coneConditionOn (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U A : Set E) (g : E → G), A ⊆ U → ConeConditionOn U A h θ →
      AEStronglyMeasurable g (μ.restrict U) →
      fracDiffENorm μ A ⊤ (τ - n / p.toReal) g ≤
        C * (eLpNorm g p (μ.restrict U) + fracDiffENorm μ U p τ g) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set α := τ - n / p.toReal with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_iff₀ hq]
    exact hτn
  have hθ' : 0 < θ / 2 := half_pos hθ
  obtain ⟨D, hDu, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  obtain ⟨C₀, hC₀, hC₀b⟩ :=
    exists_null_enorm_sub_le_of_coneConditionOn (μ := μ) (G := G) (h := h) hp hp' hτn hθ'
  obtain ⟨C₂, hC₂, hC₂b⟩ :=
    exists_ae_edist_setAverage_finiteCone_le (μ := μ) (G := G) hp hp' hτn hθ'
  set V₀ : ℝ≥0∞ := ENNReal.ofReal ((h / 2 * (θ / 2)) ^ finrank ℝ E) * μ (ball (0 : E) 1)
  have hV₀ : V₀ ≠ 0 := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos μ _ one_pos).ne' |>.ne'
  set c : ℝ≥0∞ := V₀⁻¹ ^ p.toReal⁻¹
  have hc : c ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le) (ENNReal.inv_ne_top.2 hV₀)
  set L : ℝ≥0∞ := ENNReal.ofReal (h ^ (-α))
  set C' := 2 * C₂ + 2 * c * L
  refine ⟨C₀ + C' + 1, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hC₀,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₂,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hc) ENNReal.ofReal_ne_top⟩⟩,
    ENNReal.one_ne_top⟩, fun U A g hAU hc' hgm ↦ ?_⟩
  set X := eLpNorm g p (μ.restrict U)
  set S := fracDiffENorm μ U p τ g
  have hCpos : C₀ + C' + 1 ≠ 0 := (lt_of_lt_of_le one_pos le_add_self).ne'
  rcases eq_or_ne X ⊤ with hX | hX
  · rw [hX, top_add, ENNReal.mul_top hCpos]
    exact le_top
  have hg : MemLp g p (μ.restrict U) :=
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (lt_top_iff_ne_top.2 hX))
  -- pass to a measurable hull `T` of `U` and a measurable set `V ⊇ A` of vertices
  set T := toMeasurable μ U
  have hT : MeasurableSet T := measurableSet_toMeasurable μ U
  have hUT : U ⊆ T := subset_toMeasurable μ U
  have hres : μ.restrict T = μ.restrict U := Measure.restrict_toMeasurable_of_sfinite U
  have hgT : MemLp g p (μ.restrict T) := by rwa [hres]
  have hST : fracDiffENorm μ T p τ g = S := by
    simp only [S, fracDiffENorm, hres]
  set V := T ∩ ⋃ d ∈ D, {x | finiteCone x d h (θ / 2) ⊆ U}
  have hVm : MeasurableSet V := hT.inter (isClosed_biUnion_finset fun d _ ↦
    isClosed_setOf_finiteCone_subset U d h (θ / 2)).measurableSet
  have hAV : A ⊆ V := fun x hx ↦ ⟨hUT (hAU hx), hD U A h hc' hx⟩
  have hcV : ConeConditionOn T V h (θ / 2) := fun x hx ↦ by
    obtain ⟨d, hdD, hdx⟩ := mem_iUnion₂.1 hx.2
    exact ⟨d, hDu d hdD, (show finiteCone x d h (θ / 2) ⊆ U from hdx).trans hUT⟩
  obtain ⟨N, hN0, hNb⟩ := hC₀b T V g inter_subset_left hcV hgT
  have hL := hC₂b T g hgT
  have hgood : ∀ᵐ x ∂μ.restrict V, x ∈ V \ N ∧ ∀ (d : E) (ρ : ℝ), ‖d‖ = 1 → 0 < ρ →
      finiteCone x d ρ (θ / 2) ⊆ T → edist (g x) (⨍ z in finiteCone x d ρ (θ / 2), g z ∂μ) ≤
        C₂ * ENNReal.ofReal (ρ ^ α) * fracDiffENorm μ T p τ g := by
    have h1 : ∀ᵐ x ∂μ.restrict V, x ∈ V := ae_restrict_mem hVm
    have h2 : ∀ᵐ x ∂μ.restrict V, x ∉ N :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN0)
    have h3 := (ae_restrict_iff' hVm).2 (hL.mono fun x hx hxV ↦ hx hxV.1)
    filter_upwards [h1, h2, h3] with x h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
  rw [hST] at hgood hNb
  refine (fracDiffENorm_mono_set hAV g).trans ?_
  rw [fracDiffENorm_top_le_iff ((hgT.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl)).fracDiffQuot _ _)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
    Measure.quasiMeasurePreserving_snd.ae hgood] with z hx hy
  obtain ⟨x, y⟩ := z
  obtain ⟨hxN, hPx⟩ := hx
  obtain ⟨hyN, hPy⟩ := hy
  simp only at hxN hPx hyN hPy ⊢
  set R := ‖x - y‖ₑ ^ α with hRdef
  rcases le_or_gt ‖x - y‖ h with hxy | hxy
  · -- near pairs
    calc ‖g x - g y‖ₑ ≤ C₀ * R * S := hNb x hxN y hyN hxy
      _ = C₀ * S * R := by ring
      _ ≤ (C₀ + C' + 1) * (X + S) * R := by
          gcongr
          · exact le_self_add.trans le_self_add
          · exact le_add_self
  -- far pairs
  have hρ : 0 < ‖x - y‖ := hh.trans hxy
  have hR : R = ENNReal.ofReal (‖x - y‖ ^ α) := by
    rw [hRdef, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hρ]
  have hHR : ENNReal.ofReal (h ^ α) ≤ R := by
    rw [hR]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hh.le hxy.le hα.le)
  have hLR : 1 ≤ L * R := by
    rw [hR, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg hh.le, le_inv_mul_iff₀ (by positivity), mul_one]
    exact Real.rpow_le_rpow hh.le hxy.le hα.le
  -- the cone at a vertex of `V` and its average
  have hcone : ∀ w ∈ V \ N, (∀ (d : E) (ρ : ℝ), ‖d‖ = 1 → 0 < ρ →
      finiteCone w d ρ (θ / 2) ⊆ T → edist (g w) (⨍ z in finiteCone w d ρ (θ / 2), g z ∂μ) ≤
        C₂ * ENNReal.ofReal (ρ ^ α) * S) → ∃ a : G,
      edist (g w) a ≤ C₂ * ENNReal.ofReal (h ^ α) * S ∧ ‖a‖ₑ ≤ c * X := fun w hw hP ↦ by
    obtain ⟨d, hdD, hdw⟩ := mem_iUnion₂.1 hw.1.2
    have hKU : finiteCone w d h (θ / 2) ⊆ U := hdw
    have hKt := measure_finiteCone_ne_top (μ := μ) w d h (θ / 2)
    have hVK : V₀ ≤ μ (finiteCone w d h (θ / 2)) := le_measure_finiteCone μ w d hh hθ'
    have hK0 : μ (finiteCone w d h (θ / 2)) ≠ 0 :=
      (lt_of_lt_of_le (pos_iff_ne_zero.2 hV₀) hVK).ne'
    refine ⟨_, hP d h (hDu d hdD) hh (hKU.trans hUT), ?_⟩
    refine (enorm_setAverage_le_eLpNorm hKU hK0 hKt
      (hg.integrableOn_of_subset hp hKU hKt) hp hp').trans ?_
    gcongr
    exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 hVK) (inv_nonneg.2 hq.le)
  obtain ⟨ax, hax₁, hax₂⟩ := hcone x hxN hPx
  obtain ⟨ay, hay₁, hay₂⟩ := hcone y hyN hPy
  have hcX : c * X ≤ c * (L * R) * X := by
    calc c * X = c * 1 * X := by ring
      _ ≤ c * (L * R) * X := by gcongr
  rw [← eDist_eq_eNorm_sub]
  calc edist (g x) (g y) ≤ edist (g x) ax + edist ax ay + edist ay (g y) :=
        edist_triangle4 _ _ _ _
    _ ≤ C₂ * ENNReal.ofReal (h ^ α) * S + (c * X + c * X) +
        C₂ * ENNReal.ofReal (h ^ α) * S := by
        gcongr
        · rw [eDist_eq_eNorm_sub]
          exact (eNorm_sub_le).trans (add_le_add hax₂ hay₂)
        · rw [edist_comm]
          exact hay₁
    _ ≤ C₂ * R * S + (c * (L * R) * X + c * (L * R) * X) + C₂ * R * S := by
        gcongr
    _ = (2 * C₂ * S + 2 * c * L * X) * R := by ring
    _ ≤ (C₀ + C' + 1) * (X + S) * R := by
        gcongr
        calc 2 * C₂ * S + 2 * c * L * X ≤ 2 * C₂ * (X + S) + 2 * c * L * (X + S) := by
              gcongr
              · exact le_add_self
              · exact le_self_add
          _ = C' * (X + S) := by ring
          _ ≤ (C₀ + C' + 1) * (X + S) := by
              gcongr
              exact le_add_self.trans le_self_add

/-- **The fractional Morrey embedding on sets with the cone condition**: for `1 ≤ p < ∞` and
`τ p > n` there is `C < ∞` with
`[g]_{W^{τ-n/p,∞}(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{τ,p}(Ω)})` for every `g` a.e. strongly measurable
on `Ω`. Every order `τ` is allowed; `Ω` need not be bounded or measurable. -/
theorem HasConeCondition.exists_fracDiffENorm_top_le {Ω : Set E} (hΩ : HasConeCondition Ω)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hτn : n < τ * p.toReal) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict Ω) →
      fracDiffENorm μ Ω ⊤ (τ - n / p.toReal) g ≤
        C * (eLpNorm g p (μ.restrict Ω) + fracDiffENorm μ Ω p τ g) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hΩ
  obtain ⟨C, hC, hmain⟩ := exists_fracDiffENorm_top_le_of_coneConditionOn (μ := μ) (G := G)
    hp hp' hτn hh hθ
  exact ⟨C, hC, fun g hg ↦ hmain Ω Ω g subset_rfl hc hg⟩

/-- **The fractional Morrey embedding on bounded sets with Lipschitz boundary**, every order:
for `1 ≤ p < ∞` and `τ p > n` there is `C < ∞` with
`[g]_{W^{τ-n/p,∞}(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{τ,p}(Ω)})` for every `g` a.e. strongly measurable
on `Ω`. -/
theorem HasLipschitzBoundary.exists_fracDiffENorm_top_le_fracDiffENorm {Ω : Set E}
    (hL : HasLipschitzBoundary Ω) (hb : Bornology.IsBounded Ω) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict Ω) →
      fracDiffENorm μ Ω ⊤ (τ - n / p.toReal) g ≤
        C * (eLpNorm g p (μ.restrict Ω) + fracDiffENorm μ Ω p τ g) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, ENNReal.one_ne_top, fun g _ ↦ by rw [fracDiffENorm_of_subsingleton]; exact zero_le⟩
  · exact (hL.hasConeCondition hb).exists_fracDiffENorm_top_le hp hp' hτn

/-- **Fractional Morrey embedding on bounded Lipschitz domains**: for `Ω` bounded and measurable
with Lipschitz boundary, `1 ≤ p < ∞`, `0 < τ < 1` and `τ p > n`, there is `C < ∞` with
`[g]_{W^{τ-n/p,∞}(Ω)} ≤ C (‖g‖_{Lᵖ(Ω)} + [g]_{W^{τ,p}(Ω)})` for every a.e. strongly measurable
`g : E → G`. The special case `0 < τ < 1`, `Ω` measurable, of
`HasLipschitzBoundary.exists_fracDiffENorm_top_le_fracDiffENorm`. -/
theorem HasLipschitzBoundary.exists_fracDiffENorm_top_le {Ω : Set E} (hL : HasLipschitzBoundary Ω)
    (hb : Bornology.IsBounded Ω) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hτn : n < τ * p.toReal) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict Ω) →
      fracDiffENorm μ Ω ⊤ (τ - n / p.toReal) g ≤
        C * (eLpNorm g p (μ.restrict Ω) + fracDiffENorm μ Ω p τ g) :=
  hL.exists_fracDiffENorm_top_le_fracDiffENorm hb hp hp' hτn

end MorreyCone

end PDEResLib
