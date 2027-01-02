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
* Near pairs (`‖x - y‖ ≤ h`) use the cones of height `‖x - y‖`; far pairs use the bound
  `‖g x‖ ≤ C (‖g‖_{Lᵖ(Ω)} + [g])` at a.e. vertex `x`, from the cone of height `h` and
  `‖⨍_{K(x,h)} g‖ ≤ μ(K(x,h))^{-1/p} ‖g‖_{Lᵖ(Ω)}`.

## Main results

* `PDEResLib.exists_enorm_setAverage_finiteCone_sub_le`: averages over comparable cones.
* `PDEResLib.exists_ae_edist_setAverage_finiteCone_le`: `‖g x - ⨍_{K(x, ρ)} g‖ ≤ C ρ^α [g]` for
  a.e. `x` and every cone `K(x, ρ) ⊆ U`.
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
  estimate with ball room `PDEResLib.HasBallTranslationEstimate`. The two-set estimates
  (`Sobolev/Fractional/Embeddings/Morrey.lean`) do not need ball room.
* The constants depend only on `μ`, the cone constants `h, θ` and the exponents.
* For `τ ≥ 1` a finite Gagliardo seminorm forces `g` to be locally constant on open connected
  pieces of `Ω`; the statements remain true and are stated without restriction on `τ`.
* No measurability of `U`, `A`, `Ω` is assumed: the Hölder bounds hold at all points of `A` off a
  null set, see `PDEResLib.fracDiffENorm_top_le_of_forall_mem_diff`.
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

/-! ### Cones -/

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
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness),
    fun U g hg x y d d' ρ ρ₁ ρ₂ hd hd' hρ hρ₁ hρ₁' hρ₂ hρ₂' hxy hK₁ hK₂ ↦ ?_⟩
  have hvol (z w : E) {r : ℝ} (hr : ρ / 2 ≤ r) :
      c * ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ μ (finiteCone z w r θ) := by
    refine le_trans (le_of_eq ?_) (measure_ball_le_measure_finiteCone z w hρ hr hθ)
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine enorm_setAverage_sub_setAverage_le_fracDiffENorm hg.aestronglyMeasurable
    (isOpen_finiteCone _ _ _ _).measurableSet (isOpen_finiteCone _ _ _ _).measurableSet hK₁ hK₂
    (measure_finiteCone_ne_top _ _ _ _) (measure_finiteCone_ne_top _ _ _ _)
    (hg.integrableOn_of_subset hp hK₁ (measure_finiteCone_ne_top _ _ _ _))
    (hg.integrableOn_of_subset hp hK₂ (measure_finiteCone_ne_top _ _ _ _)) hp hp' hτ hc hρ
    (by positivity) (hvol _ _ hρ₁) (hvol _ _ hρ₂) fun a ha b hb ↦ ?_
  rw [norm_sub_rev]
  exact norm_sub_le_of_mem_finiteCone_of_mem_finiteCone hd hd' hθ.le hρ₁' hρ₂' hxy ha hb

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
    exists_hasBallTranslationEstimate_fracDiffENorm (μ := μ) (G := G) (θ := τ) hp hp'
      (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ n)]) (8 * (3 + 2 * θ) / θ)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, fun U g hg ↦ ?_⟩
  filter_upwards [hmain U g _ hg (hT U g hg.aestronglyMeasurable)] with x hx hxU d ρ hd hρ hKU
  exact (hx hxU d ρ hd hρ hKU).trans_eq (by ring)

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
    exists_hasBallTranslationEstimate_fracDiffENorm (μ := μ) (G := G) (θ := τ) hp hp'
      (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ n)]) (8 * (3 + 2 * θ) / θ)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, fun U A g hAU hc hg ↦ ?_⟩
  obtain ⟨N, hN, hNb⟩ := hmain U A g _ hAU hc hg (hT U g hg.aestronglyMeasurable)
  exact ⟨N, hN, fun x hx y hy hxy ↦ (hNb x hx y hy hxy).trans_eq (by ring)⟩

/-- If a finite cone with vertex `x`, height `h` and opening `θ` lies in `U` and the average of `g`
over it has distance at most `D` from `g x`, then
`|g(x)| ≤ D + ((h θ / 2) ^ n μ(B₁)) ^ (-1 / p) ‖g‖_{Lᵖ(U)}`. -/
private theorem enorm_le_of_edist_setAverage_finiteCone_le (hp : 1 ≤ p) (hp' : p ≠ ∞) {h θ : ℝ}
    (hh : 0 < h) (hθ : 0 < θ) {U : Set E} {x d : E} (hK : finiteCone x d h θ ⊆ U)
    (hg : MemLp g p (μ.restrict U)) {D : ℝ≥0∞}
    (hD : edist (g x) (⨍ z in finiteCone x d h θ, g z ∂μ) ≤ D) :
    ‖g x‖ₑ ≤ D + (ENNReal.ofReal ((h / 2 * θ) ^ finrank ℝ E) * μ (ball 0 1))⁻¹ ^ p.toReal⁻¹ *
      eLpNorm g p (μ.restrict U) := by
  have hV : 0 < ENNReal.ofReal ((h / 2 * θ) ^ finrank ℝ E) * μ (ball (0 : E) 1) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (measure_ball_pos μ _ one_pos).ne'
  have hKt := measure_finiteCone_ne_top (μ := μ) x d h θ
  have hVK := le_measure_finiteCone μ x d hh hθ
  have h₂ := enorm_setAverage_le_eLpNorm hK (hV.trans_le hVK).ne' hKt
    (hg.integrableOn_of_subset hp hK hKt) hp hp'
  rw [eDist_eq_eNorm_sub] at hD
  calc ‖g x‖ₑ = ‖(g x - ⨍ z in finiteCone x d h θ, g z ∂μ) + ⨍ z in finiteCone x d h θ, g z ∂μ‖ₑ :=
        by rw [sub_add_cancel]
    _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add hD (h₂.trans (by gcongr)))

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
  have hα : 0 < τ - n / p.toReal := by rwa [sub_pos, div_lt_iff₀ hq]
  set α := τ - n / p.toReal
  obtain ⟨C₀, hC₀, hC₀b⟩ :=
    exists_null_enorm_sub_le_of_coneConditionOn (μ := μ) (G := G) (h := h) hp hp' hτn hθ
  obtain ⟨C₂, hC₂, hC₂b⟩ :=
    exists_ae_edist_setAverage_finiteCone_le (μ := μ) (G := G) hp hp' hτn hθ
  set V : ℝ≥0∞ := ENNReal.ofReal ((h / 2 * θ) ^ finrank ℝ E) * μ (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (measure_ball_pos μ _ one_pos).ne'
  set H : ℝ≥0∞ := ENNReal.ofReal (h ^ α)
  have hH : H ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- the bound of `g` at almost every vertex
  set B : ℝ≥0∞ := C₂ * H + V⁻¹ ^ p.toReal⁻¹
  refine ⟨C₀ + 2 * B * H⁻¹ + 1, by finiteness, fun U A g hAU hc hgm ↦ ?_⟩
  set X := eLpNorm g p (μ.restrict U)
  set S := fracDiffENorm μ U p τ g
  rcases eq_or_ne X ⊤ with hX | hX
  · simp [hX]
  have hg : MemLp g p (μ.restrict U) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 hX.lt_top
  obtain ⟨N, hN, hNb⟩ := hC₀b U A g hAU hc hg
  have hsup {x : E} (hx : x ∈ A) (hP : x ∈ U → ∀ (d : E) (ρ : ℝ), ‖d‖ = 1 → 0 < ρ →
      finiteCone x d ρ θ ⊆ U → edist (g x) (⨍ z in finiteCone x d ρ θ, g z ∂μ) ≤
        C₂ * ENNReal.ofReal (ρ ^ α) * S) : ‖g x‖ₑ ≤ B * (X + S) := by
    obtain ⟨d, hd, hK⟩ := hc x hx
    refine (enorm_le_of_edist_setAverage_finiteCone_le hp hp' hh hθ hK hg
      (hP (hAU hx) d h hd hh hK)).trans (le_of_le_of_eq ?_ (add_mul _ _ _).symm)
    gcongr
    exacts [le_add_self, le_self_add]
  refine fracDiffENorm_top_le_of_forall_mem_diff (hgm.mono_set hAU)
    (measure_union_null hN (ae_iff.1 (hC₂b U g hg))) fun x hx y hy ↦ ?_
  simp only [Set.mem_sdiff, mem_union, not_or, mem_ofPred_eq, not_not] at hx hy
  rcases le_or_gt ‖x - y‖ h with hxy | hxy
  · calc ‖g x - g y‖ₑ ≤ C₀ * ‖x - y‖ₑ ^ α * S := hNb x ⟨hx.1, hx.2.1⟩ y ⟨hy.1, hy.2.1⟩ hxy
      _ = C₀ * S * ‖x - y‖ₑ ^ α := by ring
      _ ≤ _ := by
        gcongr
        exacts [le_self_add.trans le_self_add, le_add_self]
  · have hHR : H ≤ ‖x - y‖ₑ ^ α := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hh.trans hxy)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hh.le hxy.le hα.le)
    calc ‖g x - g y‖ₑ ≤ B * (X + S) + B * (X + S) :=
          eNorm_sub_le.trans (add_le_add (hsup hx.1 hx.2.2) (hsup hy.1 hy.2.2))
      _ = 2 * B * (H⁻¹ * H) * (X + S) := by
          rw [ENNReal.inv_mul_cancel hH ENNReal.ofReal_ne_top]; ring
      _ ≤ 2 * B * (H⁻¹ * ‖x - y‖ₑ ^ α) * (X + S) := by gcongr
      _ = 2 * B * H⁻¹ * (X + S) * ‖x - y‖ₑ ^ α := by ring
      _ ≤ _ := by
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
