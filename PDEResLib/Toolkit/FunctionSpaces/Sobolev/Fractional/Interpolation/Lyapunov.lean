import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.Holder

/-!
# Lyapunov-type interpolation of Gagliardo seminorms across exponents

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `G` a real normed space and `Ω ⊆ E`. This file raises the exponent of a Gagliardo seminorm
at the cost of order, using either integrability or Hölder continuity of the function itself
(Hölder's inequality on `Ω × Ω`, "Lyapunov's inequality" for the difference quotients).

## Main results

* `PDEResLib.exists_fracDiffENorm_le_mul_rpow_mul_eLpNorm_rpow`
  (**`W^{θ,p}(Ω) ∩ L^{q₂}(Ω) ⊂ W^{σ,q}(Ω)`**): for bounded `Ω`, `1/q = ϑ/p + (1 - ϑ)/q₂`
  (`0 < ϑ < 1`, `1 ≤ q₂ < ∞`) and `σ < ϑ θ`, there is `C < ∞` with
  `[g]_{W^{σ,q}(Ω)} ≤ C [g]_{W^{θ,p}(Ω)}^ϑ ‖g‖_{L^{q₂}(Ω)}^{1-ϑ}`. No geometry of `Ω` is used.
  `PDEResLib.fracDiffENorm_lt_top_of_fracDiffENorm_ne_top` is the qualitative form.
* `PDEResLib.fracDiffENorm_rpow_le_of_fracDiffENorm_top` (Hölder leg): for `p ≤ q < ∞`,
  `[g]_{W^{σ,q}(Ω)}^q ≤ [g]_{W^{α,∞}(Ω)}^{q-p} [g]_{W^{τ,p}(Ω)}^p`, `τ p = σ q - α (q - p)`,
  for every set `Ω` (the a.e. Hölder seminorm `[g]_{W^{α,∞}}` replaces the `L^∞` bound of
  `PDEResLib.fracDiffENorm_rpow_le_of_ae_enorm_le`).

Both are sharp in the Sobolev scale up to the endpoint: with `q₂ < p*_θ` (`θ p < n`) the first
reaches every `(σ, q)` with `σ - n/q < θ - n/p`; with `α < θ - n/p` (`θ p > n`) the second does.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Set E}

local notation "n" => (finrank ℝ E : ℝ)

/-- **A uniform bound for the singular weight on a bounded set**: for bounded `Ω` and `c < n`
there is `K < ∞` with `∫_Ω ‖x - y‖^{-c} dμ(y) ≤ K` for a.e. `x ∈ Ω`. -/
theorem exists_setLIntegral_enorm_sub_rpow_le (hΩ : Bornology.IsBounded Ω) {c : ℝ}
    (hc : c < n) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᵐ x ∂μ.restrict Ω, ∫⁻ y in Ω, ‖x - y‖ₑ ^ (-c) ∂μ ≤ K := by
  obtain ⟨R, -, hΩR⟩ := hΩ.subset_ball_lt 0 0
  refine ⟨∫⁻ h in ball (0 : E) (2 * R), ‖h‖ₑ ^ (-c) ∂μ,
    (lintegral_ball_norm_rpow_lt_top μ (by linarith)).ne, ?_⟩
  have h1 : ∀ᵐ x ∂μ.restrict Ω, x ∈ closure Ω :=
    ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem isClosed_closure.measurableSet)
  filter_upwards [h1] with x hx
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall
    (closure_mono hΩR hx))
  have hsub : Ω ⊆ ball x (2 * R) := fun y hy ↦ by
    have h2 := mem_ball_zero_iff.1 (hΩR hy)
    rw [mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ < 2 * R := by linarith
  calc ∫⁻ y in Ω, ‖x - y‖ₑ ^ (-c) ∂μ ≤ ∫⁻ y in ball x (2 * R), ‖y - x‖ₑ ^ (-c) ∂μ := by
        simp_rw [eNorm_sub_rev x]
        exact lintegral_mono_set hsub
    _ = _ := setLIntegral_ball_norm_sub μ (fun h ↦ ‖h‖ₑ ^ (-c)) x _

omit [NormedSpace ℝ G] [μ.IsAddHaarMeasure] in
/-- `∫∫_{Ω × Ω} ‖g x - g y‖^{q₂} ‖x - y‖^{-c} ≤ 2^{q₂} K ‖g‖_{L^{q₂}(Ω)}^{q₂}` under the uniform
bound `K` of the weight (strongly measurable `g`). -/
private theorem lintegral_enorm_sub_rpow_mul_le [SigmaFinite μ]
    {g : E → G} (hg : StronglyMeasurable g)
    {Q₂ c : ℝ} (hQ₂ : 1 ≤ Q₂) {K : ℝ≥0∞}
    (hK : ∀ᵐ x ∂μ.restrict Ω, ∫⁻ y in Ω, ‖x - y‖ₑ ^ (-c) ∂μ ≤ K) :
    ∫⁻ z, ‖g z.1 - g z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) ∂((μ.restrict Ω).prod (μ.restrict Ω)) ≤
      2 ^ Q₂ * K * ∫⁻ x in Ω, ‖g x‖ₑ ^ Q₂ ∂μ := by
  have hm : Measurable fun x ↦ ‖g x‖ₑ ^ Q₂ := hg.eNorm.pow_const _
  have hw : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-c) :=
    (measurable_fst.sub measurable_snd).eNorm.pow_const _
  have hF₁ : Measurable fun z : E × E ↦ ‖g z.1‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) :=
    (hm.comp measurable_fst).mul hw
  have h₁ : ∫⁻ z, ‖g z.1‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) ∂((μ.restrict Ω).prod (μ.restrict Ω)) ≤
      K * ∫⁻ x in Ω, ‖g x‖ₑ ^ Q₂ ∂μ := by
    rw [lintegral_prod _ hF₁.aemeasurable,
      ← lintegral_const_mul _ hm]
    refine lintegral_mono_ae (hK.mono fun x hx ↦ ?_)
    dsimp only
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top),
      mul_comm]
    gcongr
  have h₂ : ∫⁻ z, ‖g z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) ∂((μ.restrict Ω).prod (μ.restrict Ω)) ≤
      K * ∫⁻ x in Ω, ‖g x‖ₑ ^ Q₂ ∂μ := by
    have hF : Measurable fun z : E × E ↦ ‖g z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) :=
      (hm.comp measurable_snd).mul hw
    rw [lintegral_prod_symm _ hF.aemeasurable,
      ← lintegral_const_mul _ hm]
    refine lintegral_mono_ae (hK.mono fun y hy ↦ ?_)
    dsimp only
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top),
      mul_comm]
    gcongr
    refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) hy
    rw [eNorm_sub_rev]
  calc _ ≤ ∫⁻ z, 2 ^ (Q₂ - 1) * (‖g z.1‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) +
        ‖g z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c)) ∂((μ.restrict Ω).prod (μ.restrict Ω)) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← add_mul, ← mul_assoc]
        gcongr
        exact (ENNReal.rpow_le_rpow eNorm_sub_le (by linarith)).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hQ₂)
    _ = 2 ^ (Q₂ - 1) * (∫⁻ z, ‖g z.1‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c)
          ∂((μ.restrict Ω).prod (μ.restrict Ω)) + ∫⁻ z, ‖g z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c)
          ∂((μ.restrict Ω).prod (μ.restrict Ω))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_left hF₁]
    _ ≤ 2 ^ (Q₂ - 1) * (K * ∫⁻ x in Ω, ‖g x‖ₑ ^ Q₂ ∂μ + K * ∫⁻ x in Ω, ‖g x‖ₑ ^ Q₂ ∂μ) := by
        gcongr
    _ = 2 ^ Q₂ * K * ∫⁻ x in Ω, ‖g x‖ₑ ^ Q₂ ∂μ := by
        rw [← two_mul, ← mul_assoc, ← mul_assoc]
        congr 2
        conv_rhs => rw [show Q₂ = (Q₂ - 1) + 1 by ring,
          ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]

/-- The pointwise Lyapunov identity behind
`PDEResLib.exists_fracDiffENorm_le_mul_rpow_mul_eLpNorm_rpow`. -/
private theorem rpow_div_rpow_le_mul_rpow {D d : ℝ≥0∞} (hD : D ≠ ⊤) (hd0 : D ≠ 0 → d ≠ 0)
    (hd : d ≠ ⊤) {P Q Q₂ l a b c : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hQ : P * l + Q₂ * (1 - l) = Q) (habc : a * l + c * (1 - l) = b) (hQ0 : 0 < Q) :
    D ^ Q / d ^ b ≤ (D ^ P / d ^ a) ^ l * (D ^ Q₂ * d ^ (-c)) ^ (1 - l) := by
  rcases eq_or_ne D 0 with rfl | hD0
  · rw [ENNReal.zero_rpow_of_pos hQ0, ENNReal.zero_div]
    exact zero_le
  refine le_of_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
    ENNReal.mul_rpow_of_nonneg _ _ hl0, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hD0 hD, ← ENNReal.rpow_add _ _ (hd0 hD0) hd]
  congr 2
  · linarith
  · linarith

/-- **Lyapunov interpolation of Gagliardo seminorms, `W^{θ,p}(Ω) ∩ L^{q₂}(Ω) ⊂ W^{σ,q}(Ω)`**: let
`Ω` be bounded, `1 ≤ p < ∞`, `1 ≤ q₂ < ∞`, `0 < ϑ < 1` with `1/q = ϑ/p + (1 - ϑ)/q₂`, and
`σ < ϑ θ`. There is `C < ∞` with
`[g]_{W^{σ,q}(Ω)} ≤ C [g]_{W^{θ,p}(Ω)}^ϑ ‖g‖_{L^{q₂}(Ω)}^{1-ϑ}` for every a.e. strongly measurable
`g`. No geometry of `Ω` is used (Hölder's inequality on `Ω × Ω` with exponents `p/(ϑq)` and
`q₂/((1-ϑ)q)`). -/
theorem exists_fracDiffENorm_le_mul_rpow_mul_eLpNorm_rpow (hΩ : Bornology.IsBounded Ω)
    {p q q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (hq₂1 : 1 ≤ q₂) (hq₂ : q₂ ≠ ⊤) {ϑ θ σ : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hpq : q.toReal⁻¹ = ϑ * p.toReal⁻¹ + (1 - ϑ) * q₂.toReal⁻¹) (hσ : σ < ϑ * θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict Ω) →
      fracDiffENorm μ Ω q σ g ≤
        C * fracDiffENorm μ Ω p θ g ^ ϑ * eLpNorm g q₂ (μ.restrict Ω) ^ (1 - ϑ) := by
  set P := p.toReal
  set Q := q.toReal
  set Q₂ := q₂.toReal
  have hP : 0 < P := ENNReal.toReal_pos hp0 hp
  have hQ₂ : 1 ≤ Q₂ := by simpa using ENNReal.toReal_mono hq₂ hq₂1
  have hQi : 0 < Q⁻¹ := by
    rw [hpq]
    have : 0 ≤ (1 - ϑ) * Q₂⁻¹ := mul_nonneg (by linarith) (inv_nonneg.2 (by linarith))
    have : 0 < ϑ * P⁻¹ := mul_pos hϑ0 (inv_pos.2 hP)
    linarith
  have hQ : 0 < Q := inv_pos.1 hQi
  have hq0 : q ≠ 0 := fun h ↦ by simp [Q, h] at hQ
  have hqt : q ≠ ⊤ := fun h ↦ by simp [Q, h] at hQ
  have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le hq₂1).ne'
  set l := ϑ * Q / P with hl
  have hl0 : 0 < l := by positivity
  have h1l : 1 - l = (1 - ϑ) * Q / Q₂ := by
    have e := congrArg (· * Q) hpq
    simp only [inv_mul_cancel₀ hQ.ne', add_mul] at e
    rw [hl, mul_div_assoc, mul_div_assoc, div_eq_mul_inv Q P, div_eq_mul_inv Q Q₂]
    linarith [show ϑ * P⁻¹ * Q = ϑ * (Q * P⁻¹) by ring,
      show (1 - ϑ) * Q₂⁻¹ * Q = (1 - ϑ) * (Q * Q₂⁻¹) by ring]
  have hl1 : l < 1 := by
    have : 0 < (1 - ϑ) * Q / Q₂ := by have := hϑ1; positivity
    linarith
  have hPQ : P * l + Q₂ * (1 - l) = Q := by
    rw [h1l, hl]
    field_simp
    ring
  set c := (n + σ * Q - (n + θ * P) * l) / (1 - l) with hc_def
  have hcl : (n + θ * P) * l + c * (1 - l) = n + σ * Q := by
    rw [hc_def, div_mul_cancel₀ _ (by linarith)]
    ring
  have hc : c < n := by
    rw [hc_def, div_lt_iff₀ (by linarith)]
    have : σ * Q < θ * P * l := by
      rw [hl, show θ * P * (ϑ * Q / P) = ϑ * θ * Q by field_simp]
      exact mul_lt_mul_of_pos_right hσ hQ
    nlinarith
  obtain ⟨K, hK, hKb⟩ := exists_setLIntegral_enorm_sub_rpow_le (μ := μ) hΩ hc
  refine ⟨(2 ^ Q₂ * K) ^ ((1 - l) / Q), ENNReal.rpow_ne_top_of_nonneg
    (div_nonneg (by linarith) hQ.le) (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by linarith) ENNReal.ofNat_ne_top) hK), fun g hg ↦ ?_⟩
  -- reduce to a strongly measurable representative
  rw [fracDiffENorm_congr_ae hg.ae_eq_mk, fracDiffENorm_congr_ae hg.ae_eq_mk,
    eLpNorm_congr_ae hg.ae_eq_mk]
  set g' := hg.mk g
  have hg' : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hΔ : Measurable fun z : E × E ↦ ‖g' z.1 - g' z.2‖ₑ :=
    ((hg'.comp_measurable measurable_fst).sub (hg'.comp_measurable measurable_snd)).eNorm
  have hd : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ :=
    (measurable_fst.sub measurable_snd).eNorm
  set A := fracDiffENorm μ Ω p θ g'
  set B := eLpNorm g' q₂ (μ.restrict Ω) with hBdef
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq ((μ.restrict Ω).prod (μ.restrict Ω))
    (Real.HolderConjugate.inv_inv hl0 (by linarith : 0 < 1 - l) (by ring))
    (((hΔ.pow_const P).div (hd.pow_const (n + θ * P))).pow_const l).aemeasurable
    (((hΔ.pow_const Q₂).mul (hd.pow_const (-c))).pow_const (1 - l)).aemeasurable
  simp only [Pi.div_apply, Pi.mul_apply] at hHolder
  have hA : ∫⁻ z, ((‖g' z.1 - g' z.2‖ₑ ^ P / ‖z.1 - z.2‖ₑ ^ (n + θ * P)) ^ l) ^ l⁻¹
      ∂((μ.restrict Ω).prod (μ.restrict Ω)) = A ^ P := by
    rw [fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg'.aestronglyMeasurable.fracDiffQuot _ _)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hl0.ne', ENNReal.rpow_one]
  have hB : ∫⁻ z, ((‖g' z.1 - g' z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c)) ^ (1 - l)) ^ (1 - l)⁻¹
      ∂((μ.restrict Ω).prod (μ.restrict Ω)) ≤ 2 ^ Q₂ * K * B ^ Q₂ := by
    have e : ∀ z : E × E, ((‖g' z.1 - g' z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c)) ^ (1 - l)) ^
        (1 - l)⁻¹ = ‖g' z.1 - g' z.2‖ₑ ^ Q₂ * ‖z.1 - z.2‖ₑ ^ (-c) := fun z ↦ by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith), ENNReal.rpow_one]
    simp_rw [e]
    refine (lintegral_enorm_sub_rpow_mul_le hg' hQ₂ hKb).trans_eq ?_
    rw [hBdef, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₂0 hq₂ hg'.aestronglyMeasurable,
      ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith : Q₂ ≠ 0), ENNReal.rpow_one]
  have hmain : fracDiffENorm μ Ω q σ g' ^ Q ≤ (A ^ P) ^ l * (2 ^ Q₂ * K * B ^ Q₂) ^ (1 - l) := by
    rw [fracDiffENorm_rpow_eq_lintegral_prod hq0 hqt (hg'.aestronglyMeasurable.fracDiffQuot _ _)]
    refine (lintegral_mono fun z ↦ ?_).trans (hHolder.trans ?_)
    · refine rpow_div_rpow_le_mul_rpow eNorm_ne_top (fun hD ↦ ?_) eNorm_ne_top hl0.le hl1 hPQ hcl hQ
      refine eNorm_ne_zero.2 (sub_ne_zero.2 fun h ↦ hD ?_)
      rw [h, sub_self, eNorm_zero]
    · rw [hA, one_div, inv_inv, one_div, inv_inv]
      gcongr
  have e1 : P * (l * Q⁻¹) = ϑ := by rw [hl]; field_simp
  have e2 : Q₂ * ((1 - l) * Q⁻¹) = 1 - ϑ := by rw [h1l]; field_simp
  calc fracDiffENorm μ Ω q σ g' = (fracDiffENorm μ Ω q σ g' ^ Q) ^ Q⁻¹ :=
        (ENNReal.rpow_rpow_inv hQ.ne' _).symm
    _ ≤ ((A ^ P) ^ l * (2 ^ Q₂ * K * B ^ Q₂) ^ (1 - l)) ^ Q⁻¹ :=
        ENNReal.rpow_le_rpow hmain (inv_nonneg.2 hQ.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hQ.le),
          ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1 - l),
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hQ.le), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e1,
          e2, div_eq_mul_inv]
        ring

/-- Qualitative form of `PDEResLib.exists_fracDiffENorm_le_mul_rpow_mul_eLpNorm_rpow`: under its
hypotheses,
`[g]_{W^{θ,p}(Ω)} < ∞` and `g ∈ L^{q₂}(Ω)` give `[g]_{W^{σ,q}(Ω)} < ∞`. -/
theorem fracDiffENorm_lt_top_of_fracDiffENorm_ne_top (hΩ : Bornology.IsBounded Ω) {p q q₂ : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) (hq₂1 : 1 ≤ q₂) (hq₂ : q₂ ≠ ⊤) {ϑ θ σ : ℝ} (hϑ0 : 0 < ϑ)
    (hϑ1 : ϑ < 1) (hpq : q.toReal⁻¹ = ϑ * p.toReal⁻¹ + (1 - ϑ) * q₂.toReal⁻¹)
    (hσ : σ < ϑ * θ) {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω))
    (hθ : fracDiffENorm μ Ω p θ g ≠ ⊤) (hg₂ : eLpNorm g q₂ (μ.restrict Ω) ≠ ⊤) :
    fracDiffENorm μ Ω q σ g < ⊤ := by
  obtain ⟨C, hC, hle⟩ := exists_fracDiffENorm_le_mul_rpow_mul_eLpNorm_rpow (μ := μ) (G := G) hΩ hp0
      hp hq₂1 hq₂ hϑ0 hϑ1
    hpq hσ
  exact (hle g hg).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top
    (ENNReal.rpow_lt_top_of_nonneg hϑ0.le hθ)) (ENNReal.rpow_lt_top_of_nonneg (by linarith) hg₂))

end Lyapunov

section HolderLeg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure E} {Ω : Set E} {g : E → G}

local notation "n" => (finrank ℝ E : ℝ)

/-- **Lyapunov bound with a Hölder leg**: for `0 < p ≤ q < ∞`, every set `Ω`, every a.e. strongly
measurable `g` with finite a.e. Hölder seminorm `H = [g]_{W^{α,∞}(Ω)}` and every `σ`,
`[g]_{W^{σ,q}(Ω)}^q ≤ H^{q-p} [g]_{W^{τ,p}(Ω)}^p` with `τ p = σ q - α (q - p)`. -/
theorem fracDiffENorm_rpow_le_of_fracDiffENorm_top [OpensMeasurableSpace E]
    [SecondCountableTopology E] {p q : ℝ≥0∞} (hg : AEStronglyMeasurable g (μ.restrict Ω))
    (hp0 : p ≠ 0) (hpq : p ≤ q)
    (hq : q ≠ ⊤) {α : ℝ} (hH : fracDiffENorm μ Ω ⊤ α g ≠ ⊤) (σ : ℝ) :
    fracDiffENorm μ Ω q σ g ^ q.toReal ≤
      fracDiffENorm μ Ω ⊤ α g ^ (q.toReal - p.toReal) * fracDiffENorm μ Ω p
        ((σ * q.toReal - α * (q.toReal - p.toReal)) / p.toReal) g ^ p.toReal := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := ((pos_iff_ne_zero.2 hp0).trans_le hpq).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hPQ : 0 ≤ q.toReal - p.toReal := sub_nonneg.2 (ENNReal.toReal_mono hq hpq)
  set H := fracDiffENorm μ Ω ⊤ α g
  have hae := (fracDiffENorm_top_le_iff (μ := μ) (Ω := Ω) (s := α) (g := g) (C := H)
    (hg.fracDiffQuot _ _)).1 le_rfl
  rw [fracDiffENorm_rpow_eq_lintegral_prod hq0 hq (hg.fracDiffQuot _ _),
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot _ _),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hPQ hH)]
  refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
  set D := ‖g z.1 - g z.2‖ₑ
  set d := ‖z.1 - z.2‖ₑ
  rcases eq_or_ne D 0 with hD0 | hD0
  · rw [hD0, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq0 hq), ENNReal.zero_div]
    exact zero_le
  have hd0 : d ≠ 0 := by
    refine eNorm_ne_zero.2 (sub_ne_zero.2 fun h ↦ hD0 ?_)
    simp only [D, h, sub_self, eNorm_zero]
  have hdt : d ≠ ⊤ := eNorm_ne_top
  have hDt : D ≠ ⊤ := eNorm_ne_top
  have e₁ : D ^ q.toReal = D ^ p.toReal * D ^ (q.toReal - p.toReal) := by
    rw [← ENNReal.rpow_add _ _ hD0 hDt, add_sub_cancel]
  have e₂ : (d ^ (n + (σ * q.toReal - α * (q.toReal - p.toReal)) / p.toReal * p.toReal))⁻¹ =
      (d ^ (n + σ * q.toReal))⁻¹ * d ^ (α * (q.toReal - p.toReal)) := by
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hd0 hdt,
      div_mul_cancel₀ _ hP.ne']
    ring_nf
  calc D ^ q.toReal / d ^ (n + σ * q.toReal)
      = D ^ p.toReal * D ^ (q.toReal - p.toReal) * (d ^ (n + σ * q.toReal))⁻¹ := by
        rw [div_eq_mul_inv, e₁]
    _ ≤ D ^ p.toReal * (H * d ^ α) ^ (q.toReal - p.toReal) * (d ^ (n + σ * q.toReal))⁻¹ := by
        gcongr
    _ = H ^ (q.toReal - p.toReal) * (D ^ p.toReal * (d ^ (n + (σ * q.toReal -
          α * (q.toReal - p.toReal)) / p.toReal * p.toReal))⁻¹) := by
        rw [e₂, ENNReal.mul_rpow_of_nonneg _ _ hPQ, ← ENNReal.rpow_mul]
        ring
    _ = _ := by rw [ENNReal.div_eq_inv_mul, mul_comm (_⁻¹)]

end HolderLeg

end PDEResLib
