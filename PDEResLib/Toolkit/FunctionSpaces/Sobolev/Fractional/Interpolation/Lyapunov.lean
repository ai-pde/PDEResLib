import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Interpolation.Basic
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

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Log-convexity of Gagliardo seminorms**: on every set `Ω`, if `1/r = a/p + (1 - a)/q` and
`σ = a θ + (1 - a) τ` with `0 ≤ a ≤ 1` (exponents in `ℝ≥0∞`, orders in `ℝ`), then
`[g]_{W^{σ,r}(Ω)} ≤ [g]_{W^{θ,p}(Ω)}^a [g]_{W^{τ,q}(Ω)}^{1-a}`. -/
theorem fracDiffENorm_le_rpow_mul_rpow [OpensMeasurableSpace E] [SecondCountableTopology E]
    {g : E → G} (hg : AEStronglyMeasurable g (μ.restrict Ω)) {p q r : ℝ≥0∞} (hp : p ≠ 0)
    (hq : q ≠ 0) {a θ τ σ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹)
    (hσ : σ = a * θ + (1 - a) * τ) :
    fracDiffENorm μ Ω r σ g ≤ fracDiffENorm μ Ω p θ g ^ a * fracDiffENorm μ Ω q τ g ^ (1 - a) := by
  refine Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_norm_le (hg.fracDiffQuot _ _)
    (hg.fracDiffQuot _ _) (hg.fracDiffQuot _ _) ha0 ha1 (.of_forall fun z ↦ ?_) hr
  rcases eq_or_ne z.1 z.2 with h | h
  · rw [show fracDiffQuot r σ g z = 0 by simp [fracDiffQuot_apply, h], norm_zero]
    positivity
  have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hr' := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal (sub_nonneg.2 ha1)] at hr'
  simp only [norm_fracDiffQuot]
  rw [Real.div_rpow (norm_nonneg _) (by positivity), Real.div_rpow (norm_nonneg _) (by positivity),
    div_mul_div_comm, ← Real.rpow_add_of_nonneg (norm_nonneg _) ha0 (sub_nonneg.2 ha1),
    add_sub_cancel, Real.rpow_one, ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le,
    ← Real.rpow_add hd, hσ, hr']
  exact le_of_eq (by ring_nf)

/-- **Negative orders**: for bounded `Ω`, `1 ≤ p < ∞` and `τ < 0` there is `C < ∞` with
`[g]_{W^{τ,p}(Ω)} ≤ C ‖g‖_{Lᵖ(Ω)}` for every a.e. strongly measurable `g`. -/
theorem exists_fracDiffENorm_le_mul_eLpNorm_of_neg (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {τ : ℝ} (hτ : τ < 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → G, AEStronglyMeasurable g (μ.restrict Ω) →
      fracDiffENorm μ Ω p τ g ≤ C * eLpNorm g p (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨K, hK, hKb⟩ := exists_setLIntegral_enorm_sub_rpow_le (μ := μ) hΩ
    (c := n + τ * p.toReal) (by nlinarith)
  refine ⟨(2 ^ p.toReal * K) ^ p.toReal⁻¹, by finiteness, fun g hg ↦ ?_⟩
  rw [← ENNReal.rpow_le_rpow_iff hP, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
    ENNReal.rpow_inv_rpow hP.ne', eLpNorm_rpow_toReal_eq_lintegral hp0 hp hg,
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot _ _)]
  simp only [div_eq_mul_inv, ← ENNReal.rpow_neg]
  exact lintegral_enorm_sub_rpow_mul_le hg (by simpa using ENNReal.toReal_mono hp hp1)
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _) (fun z ↦ by simp [eNorm_sub_rev z.2])
    hKb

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
  have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le hq₂1).ne'
  have h1ϑ : 0 < 1 - ϑ := sub_pos.2 hϑ1
  have hq0 : q ≠ 0 := by
    have := ENNReal.toReal_pos hp0 hp
    rintro rfl
    rw [ENNReal.toReal_zero, inv_zero] at hpq
    exact (by positivity : 0 < ϑ * p.toReal⁻¹ + (1 - ϑ) * q₂.toReal⁻¹).ne hpq
  obtain ⟨C, hC, hCb⟩ := exists_fracDiffENorm_le_mul_eLpNorm_of_neg (μ := μ) (G := G) hΩ hq₂1 hq₂
    (div_neg_of_neg_of_pos (sub_neg.2 hσ) h1ϑ)
  refine ⟨C ^ (1 - ϑ), by finiteness, fun g hg ↦ (fracDiffENorm_le_rpow_mul_rpow (θ := θ) hg hp0
    hq₂0 hϑ0.le hϑ1.le ?_ (by rw [mul_div_cancel₀ _ h1ϑ.ne', add_sub_cancel])).trans
      ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hCb g hg) h1ϑ.le)).trans_eq ?_)⟩
  · have e {r : ℝ≥0∞} (hr : r ≠ 0) : r⁻¹ = ENNReal.ofReal r.toReal⁻¹ := by
      rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hr)]
    rw [e hq0, e hp0, e hq₂0, hpq, ← ENNReal.ofReal_mul hϑ0.le, ← ENNReal.ofReal_mul h1ϑ.le,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  · rw [ENNReal.mul_rpow_of_nonneg _ _ h1ϑ.le]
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
  have _ := hH -- finiteness of the Hölder seminorm is not needed
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hPQ : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hQ : 0 < q.toReal := hP.trans_le hPQ
  have h := ENNReal.rpow_le_rpow (fracDiffENorm_le_rpow_mul_rpow (r := q) (σ := σ) hg hp0
    ENNReal.top_ne_zero (a := p.toReal / q.toReal) (τ := α) (θ := (σ * q.toReal - α *
      (q.toReal - p.toReal)) / p.toReal) (by positivity) ((div_le_one hQ).2 hPQ) ?_
      (by field_simp; ring)) hQ.le
  · rwa [ENNReal.mul_rpow_of_nonneg _ _ hQ.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, sub_mul,
      div_mul_cancel₀ _ hQ.ne', one_mul, mul_comm] at h
  · rw [ENNReal.inv_top, mul_zero, add_zero, ENNReal.ofReal_div_of_pos hQ, ENNReal.ofReal_toReal hp,
      ENNReal.ofReal_toReal hq, ← ENNReal.mul_div_right_comm, ENNReal.mul_inv_cancel hp0 hp,
      one_div]

end HolderLeg

end PDEResLib
