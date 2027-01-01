import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# Interpolation of Gagliardo seminorms on sets

Comparison of the Gagliardo seminorms `[g]_{W^{s,p}(Ω)} = PDEResLib.fracDiffENorm μ Ω p s g` of
different orders `s` and exponents `p`, on an arbitrary set `Ω` of a real normed space `E`, for
values in any real normed space `G`. Here `n = dim E`.

## Main results

* **Near/far splitting** `PDEResLib.fracDiffENorm_rpow_le_near_far`: for `1 ≤ p < ∞`, `σ ≤ ε`
  and a radius `δ`, splitting the double integral at `‖x - y‖ = δ`,
  `[g]_{σ,p}ᵖ ≤ δ^{(ε-σ)p} [g]_{ε,p}ᵖ + 2ᵖ W ‖g‖_{Lᵖ(Ω)}ᵖ`, where `W` bounds the far weights
  `∫_{Ω ∩ {‖x - y‖ ≥ δ}} ‖x - y‖^{-(n+σp)} dμ(y)`. Two choices of `W`:
  * `PDEResLib.fracDiffENorm_rpow_le_interp`: `W = μ(Ω) δ^{-(n+σp)}` (`0 ≤ σ`), useful on sets of
    finite measure;
  * `PDEResLib.fracDiffENorm_rpow_le_interp_addHaar`: `W = n δ^{-σp} / (σp) · μ(B(0,1))` for an
    additive Haar measure (`0 < σ`), on any set.
* **Monotonicity in the order** `PDEResLib.fracDiffENorm_le_add_of_le`: for an additive Haar
  measure, `0 < σ ≤ ε` and any set `Ω`,
  `[g]_{σ,p} ≤ [g]_{ε,p} + 2 (n μ(B(0,1)) / (σp))^{1/p} ‖g‖_{Lᵖ(Ω)}`.
* On a set of finite measure: `PDEResLib.fracDiffENorm_lt_top_of_le` (`[g]_{ε,p} < ∞` and
  `g ∈ Lᵖ` give `[g]_{σ,p} < ∞`, `0 ≤ σ ≤ ε`) and
  `PDEResLib.tendsto_fracDiffENorm_of_tendsto_eLpNorm` (bounded in `W^{ε,p}`, null in `Lᵖ` ⇒
  null in `W^{σ,p}`, `σ < ε`), and its version along a filter with an eventual bound,
  `PDEResLib.tendsto_fracDiffENorm_of_tendsto_eLpNorm'`.
* **Diameter bound** `PDEResLib.fracDiffENorm_le_of_le_of_norm_sub_le`: on a set of diameter at
  most `R`, `[g]_{σ,p} ≤ R^{ε-σ} [g]_{ε,p}` for `σ ≤ ε` and every `p`, including the Hölder case
  `p = ∞`.
* **Lyapunov bound** `PDEResLib.fracDiffENorm_rpow_le_of_ae_enorm_le`: if `‖g‖ ≤ M` a.e. on `Ω`
  and `0 < p ≤ q < ∞`, then `[g]_{s,q}^q ≤ (2M)^{q-p} [g]_{sq/p,p}ᵖ` (for `p = 2`:
  `[g]_{s,q}^q ≤ (2M)^{q-2} [g]_{sq/2,2}²`); pointwise form
  `PDEResLib.enorm_fracDiffQuot_rpow_le_of_enorm_le`.
* **Lowering the exponent** `PDEResLib.fracDiffENorm_le_eLpNorm_mul` (Hölder's inequality, from
  the kernel identity `PDEResLib.fracDiffQuot_eq_smul`):
  `[g]_{σ,q} ≤ ‖ ‖x - y‖^{-γ} ‖_{Lʳ(Ω×Ω)} [g]_{ε,p}` for `q ≤ p`, `1/q = 1/p + 1/r`,
  `γ = n(1/q - 1/p) - (ε - σ)`; the weight is finite on bounded sets when `0 < q < p` and `σ < ε`
  (`PDEResLib.eLpNorm_norm_sub_rpow_lt_top`), whence `PDEResLib.exists_fracDiffENorm_le_mul`
  (e.g. `[g]_{σ,q} ≤ C [g]_{ε,2}` for `q < 2`).

## Implementation notes

All bounds are in `ℝ≥0∞`. The identity `fracDiffENorm_rpow_eq_lintegral_prod` (in
`Sobolev/Fractional/Seminorm.lean`) and the Lyapunov
and diameter bounds need no measurability (`eLpNorm` is a lower integral); the near/far
splitting needs `AEStronglyMeasurable g (μ.restrict Ω)`, since it uses the additivity of the
integral. Results on products of restricted measures assume `[SFinite μ]`.
-/

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Double integrals against a symmetric weight -/

/-- For a measurable symmetric weight `w ≥ 0` with `∫ w(x, y) dν(y) ≤ K` for a.e. `x`, `1 ≤ q` and
an a.e. strongly measurable `g`,
`∫∫ ‖g x - g y‖^q w(x, y) dν dν ≤ 2^q K ∫ ‖g‖^q dν`. -/
theorem lintegral_enorm_sub_rpow_mul_le {α G : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] [NormedAddCommGroup G] {g : α → G} (hg : AEStronglyMeasurable g ν) {q : ℝ}
    (hq : 1 ≤ q) {w : α × α → ℝ≥0∞} (hw : Measurable w) (hws : ∀ z, w z.swap = w z) {K : ℝ≥0∞}
    (hK : ∀ᵐ x ∂ν, ∫⁻ y, w (x, y) ∂ν ≤ K) :
    ∫⁻ z, ‖g z.1 - g z.2‖ₑ ^ q * w z ∂(ν.prod ν) ≤ 2 ^ q * K * ∫⁻ x, ‖g x‖ₑ ^ q ∂ν := by
  have hF : AEMeasurable (fun z : α × α ↦ ‖g z.1‖ₑ ^ q * w z) (ν.prod ν) :=
    (hg.comp_fst.eNorm.pow_const q).mul hw.aemeasurable
  have h₁ : ∫⁻ z, ‖g z.1‖ₑ ^ q * w z ∂(ν.prod ν) ≤ K * ∫⁻ x, ‖g x‖ₑ ^ q ∂ν := by
    rw [lintegral_prod _ hF, ← lintegral_const_mul'' _ (hg.eNorm.pow_const q)]
    refine lintegral_mono_ae (hK.mono fun x hx ↦ ?_)
    dsimp only
    rw [lintegral_const_mul' _ _ (by finiteness), mul_comm]
    gcongr
  have h₂ : ∫⁻ z, ‖g z.2‖ₑ ^ q * w z ∂(ν.prod ν) = ∫⁻ z, ‖g z.1‖ₑ ^ q * w z ∂(ν.prod ν) := by
    rw [← lintegral_prod_swap]
    simp only [Prod.snd_swap, hws]
  have h2 : (2 : ℝ≥0∞) ^ q = 2 ^ (q - 1) * 2 := by
    conv_lhs => rw [← sub_add_cancel q 1]
    rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
  calc _ ≤ ∫⁻ z, 2 ^ (q - 1) * (‖g z.1‖ₑ ^ q * w z + ‖g z.2‖ₑ ^ q * w z) ∂(ν.prod ν) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← add_mul, ← mul_assoc]
        gcongr
        exact (ENNReal.rpow_le_rpow eNorm_sub_le (by linarith)).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
    _ = 2 ^ q * ∫⁻ z, ‖g z.1‖ₑ ^ q * w z ∂(ν.prod ν) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left' hF, h₂, ← two_mul,
          ← mul_assoc, ← h2]
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-! ### Near/far splitting -/

section NearFar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [SFinite μ] {Ω : Set E} {p : ℝ≥0∞} {σ ε : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  [NormedSpace ℝ G] in
/-- The pointwise near/far bound: for `0 < q`, `σ ≤ ε` and `δ ∈ ℝ`,
`‖g x - g y‖^q / ‖x - y‖^{n+σq}` is at most `δ^{(ε-σ)q} ‖g x - g y‖^q / ‖x - y‖^{n+εq}` (used
when `‖x - y‖ < δ`) plus `‖g x - g y‖^q ‖x - y‖^{-(n+σq)}` restricted to `‖x - y‖ ≥ δ`. -/
private theorem near_far_pointwise {q : ℝ} (hq0 : 0 < q) (hσε : σ ≤ ε) (δ : ℝ) (x y : E) :
    ‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ (n + σ * q) ≤
      ENNReal.ofReal (δ ^ ((ε - σ) * q)) * (‖g x - g y‖ₑ ^ q / ‖x - y‖ₑ ^ (n + ε * q)) +
      ‖g x - g y‖ₑ ^ q * (if δ ≤ ‖x - y‖ then ‖x - y‖ₑ ^ (-(n + σ * q)) else 0) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.zero_rpow_of_pos hq0]
  have hr0 : ‖x - y‖ₑ ≠ 0 := by simpa [sub_eq_zero] using hxy
  simp only [div_eq_mul_inv, ← ENNReal.rpow_neg]
  split_ifs with hδ
  · exact le_add_self
  · refine le_add_right ?_
    have hεσ : 0 ≤ (ε - σ) * q := mul_nonneg (sub_nonneg.2 hσε) hq0.le
    rw [show -(n + σ * q) = (ε - σ) * q + -(n + ε * q) by ring,
      ENNReal.rpow_add _ _ hr0 eNorm_ne_top, mul_left_comm]
    gcongr
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hεσ]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (not_le.1 hδ).le hεσ)

/-- **Near/far splitting** of the Gagliardo seminorm: for `1 ≤ p < ∞`, `σ ≤ ε`, `δ ∈ ℝ` and an
a.e. strongly measurable `g`, if `W` bounds the far weights,
`∫_{y ∈ Ω, ‖x - y‖ ≥ δ} ‖x - y‖^{-(n+σp)} dμ(y) ≤ W` for every `x`, then
`[g]_{W^{σ,p}(Ω)}ᵖ ≤ δ^{(ε-σ)p} [g]_{W^{ε,p}(Ω)}ᵖ + 2ᵖ W ‖g‖_{Lᵖ(Ω)}ᵖ`. -/
theorem fracDiffENorm_rpow_le_near_far (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hσε : σ ≤ ε) {δ : ℝ}
    {W : ℝ≥0∞}
    (hW : ∀ x, ∫⁻ y in Ω, (if δ ≤ ‖x - y‖ then ‖x - y‖ₑ ^ (-(n + σ * p.toReal)) else 0) ∂μ ≤ W)
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p σ g ^ p.toReal ≤
      ENNReal.ofReal (δ ^ ((ε - σ) * p.toReal)) * fracDiffENorm μ Ω p ε g ^ p.toReal +
        2 ^ p.toReal * W * eLpNorm g p (μ.restrict Ω) ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  rw [eLpNorm_rpow_toReal_eq_lintegral hp0 hp hg,
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot _ _),
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot _ _)]
  refine le_trans (lintegral_mono fun z ↦ near_far_pointwise (g := g)
    (zero_lt_one.trans_le hq1) hσε δ z.1 z.2) ?_
  have hn : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ :=
    (continuous_fst.sub continuous_snd).norm.measurable
  have he : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ :=
    (continuous_fst.sub continuous_snd).eNorm.measurable
  have hA : AEMeasurable (fun z : E × E ↦ ‖g z.1 - g z.2‖ₑ ^ p.toReal /
      ‖z.1 - z.2‖ₑ ^ (n + ε * p.toReal)) ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    ((hg.comp_fst.sub hg.comp_snd).eNorm.pow_const _).div (he.pow_const _).aemeasurable
  rw [lintegral_add_left' (hA.const_mul _), lintegral_const_mul'' _ hA]
  have hfar := lintegral_enorm_sub_rpow_mul_le hg hq1
    (w := fun z ↦ if δ ≤ ‖z.1 - z.2‖ then ‖z.1 - z.2‖ₑ ^ (-(n + σ * p.toReal)) else 0)
    (Measurable.ite (measurableSet_le measurable_const hn) (he.pow_const _) measurable_const)
    (fun z ↦ by simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2, eNorm_sub_rev z.2])
    (ae_of_all _ hW)
  gcongr

/-- **Interpolation inequality** on a set `Ω` (of finite measure, or the bound is trivial): for
`1 ≤ p < ∞`, `0 ≤ σ ≤ ε`, `δ > 0` and an a.e. strongly measurable `g`,
`[g]_{W^{σ,p}(Ω)}ᵖ ≤ δ^{(ε-σ)p} [g]_{W^{ε,p}(Ω)}ᵖ + 2ᵖ μ(Ω) δ^{-(n+σp)} ‖g‖_{Lᵖ(Ω)}ᵖ`. No
geometry of `Ω` is involved. -/
theorem fracDiffENorm_rpow_le_interp (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hσ : 0 ≤ σ) (hσε : σ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p σ g ^ p.toReal ≤
      ENNReal.ofReal (δ ^ ((ε - σ) * p.toReal)) * fracDiffENorm μ Ω p ε g ^ p.toReal +
        2 ^ p.toReal * (μ Ω * ENNReal.ofReal (δ ^ (-(n + σ * p.toReal)))) *
          eLpNorm g p (μ.restrict Ω) ^ p.toReal := by
  refine fracDiffENorm_rpow_le_near_far hp1 hp hσε (fun x ↦ ?_) hg
  have ha : 0 ≤ n + σ * p.toReal := by positivity
  calc _ ≤ ∫⁻ _ in Ω, ENNReal.ofReal (δ ^ (-(n + σ * p.toReal))) ∂μ := lintegral_mono fun y ↦ by
        split_ifs with h
        · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hδ.trans_le h)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hδ h (neg_nonpos.2 ha))
        · exact zero_le
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- On a set of finite measure, `[g]_{W^{ε,p}(Ω)} < ∞` and `g ∈ Lᵖ(Ω)` give
`[g]_{W^{σ,p}(Ω)} < ∞` for `0 ≤ σ ≤ ε` (`1 ≤ p < ∞`). -/
theorem fracDiffENorm_lt_top_of_le (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hΩ : μ Ω ≠ ⊤) (hσ : 0 ≤ σ)
    (hσε : σ ≤ ε) (hg : AEStronglyMeasurable g (μ.restrict Ω))
    (hε : fracDiffENorm μ Ω p ε g ≠ ⊤) (hgp : eLpNorm g p (μ.restrict Ω) ≠ ⊤) :
    fracDiffENorm μ Ω p σ g < ⊤ := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  rw [← ENNReal.rpow_lt_top_iff_of_pos hq0]
  refine (fracDiffENorm_rpow_le_interp hp1 hp hσ hσε one_pos hg).trans_lt ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq0.le hε), ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofNat_ne_top)
    (ENNReal.mul_lt_top hΩ.lt_top ENNReal.ofReal_lt_top))
    (ENNReal.rpow_lt_top_of_nonneg hq0.le hgp)⟩

/-- **Interpolation of convergence along a filter** on a set of finite measure: if eventually
`[f i]_{W^{ε,p}(Ω)} ≤ S < ∞` and `‖f i‖_{Lᵖ(Ω)} → 0`, then `[f i]_{W^{σ,p}(Ω)} → 0` for
`0 ≤ σ < ε` (`1 ≤ p < ∞`). The filter version of `tendsto_fracDiffENorm_of_tendsto_eLpNorm`.
-/
theorem tendsto_fracDiffENorm_of_tendsto_eLpNorm' {ι : Type*} {l : Filter ι} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) (hΩ : μ Ω ≠ ⊤) (hσ : 0 ≤ σ) (hσε : σ < ε) {f : ι → E → G}
    (hf : ∀ i, AEStronglyMeasurable (f i) (μ.restrict Ω)) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hbd : ∀ᶠ i in l, fracDiffENorm μ Ω p ε (f i) ≤ S)
    (hL : Tendsto (fun i ↦ eLpNorm (f i) p (μ.restrict Ω)) l (𝓝 0)) :
    Tendsto (fun i ↦ fracDiffENorm μ Ω p σ (f i)) l (𝓝 0) := by
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine ENNReal.tendsto_zero_of_tendsto_rpow hq0 (ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_)
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have ha : 0 < (ε - σ) * q := mul_pos (sub_pos.2 hσε) hq0
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ ((ε - σ) * q)) * S ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (b := S ^ q) (ENNReal.tendsto_ofReal
      (Real.continuousAt_rpow_const 0 ((ε - σ) * q) (.inr ha.le)).tendsto) (.inr (by finiteness))
    rw [Real.zero_rpow ha.ne', ENNReal.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδpos⟩ := ((hlim.eventually (gt_mem_nhds hη2)).and self_mem_nhdsWithin).exists
  have hfar : Tendsto (fun i ↦ 2 ^ q * (μ Ω * ENNReal.ofReal (δ ^ (-(n + σ * q)))) *
      eLpNorm (f i) p (μ.restrict Ω) ^ q) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2 ^ q * (μ Ω * ENNReal.ofReal (δ ^ (-(n + σ * q)))))
      (((ENNReal.continuous_rpow_const (y := q)).tendsto 0).comp hL) (.inr (by finiteness))
    rwa [ENNReal.zero_rpow_of_pos hq0, mul_zero] at h
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hfar _ hη2, hbd] with i hi hbi
  exact (fracDiffENorm_rpow_le_interp hp1 hp hσ hσε.le hδpos (hf i)).trans ((add_le_add
    ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hbi hq0.le)).trans hδ.le) hi).trans_eq
      (ENNReal.add_halves η))

/-- **Interpolation of convergence** on a set of finite measure: if `[f j]_{W^{ε,p}(Ω)} ≤ S < ∞`
and `‖f j‖_{Lᵖ(Ω)} → 0`, then `[f j]_{W^{σ,p}(Ω)} → 0` for every `0 ≤ σ < ε` (`1 ≤ p < ∞`). -/
theorem tendsto_fracDiffENorm_of_tendsto_eLpNorm (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hΩ : μ Ω ≠ ⊤)
    (hσ : 0 ≤ σ) (hσε : σ < ε) {f : ℕ → E → G}
    (hf : ∀ j, AEStronglyMeasurable (f j) (μ.restrict Ω)) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hbd : ∀ j, fracDiffENorm μ Ω p ε (f j) ≤ S)
    (hL : Tendsto (fun j ↦ eLpNorm (f j) p (μ.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ fracDiffENorm μ Ω p σ (f j)) atTop (𝓝 0) :=
  tendsto_fracDiffENorm_of_tendsto_eLpNorm' hp1 hp hΩ hσ hσε hf hS (Eventually.of_forall hbd) hL

end NearFar

/-! ### Changing the order on bounded sets, the Lyapunov bound, lowering the exponent -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} {Ω : Set E} {p : ℝ≥0∞} {σ ε : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

omit [MeasurableSpace E] in
/-- The order-`(σ, q)` difference quotient is the order-`(ε, p)` one times the weight
`‖x - y‖^{-γ}`, `γ = n (1/q - 1/p) - (ε - σ)` (with `1/∞ = 0`), for all exponents. -/
theorem fracDiffQuot_eq_smul (q : ℝ≥0∞) (g : E → G) :
    fracDiffQuot q σ g = (fun z : E × E ↦
      ‖z.1 - z.2‖ ^ (-(n * (q⁻¹.toReal - p⁻¹.toReal) - (ε - σ)))) • fracDiffQuot p ε g := by
  funext z
  change _ = ‖z.1 - z.2‖ ^ (-(n * (q⁻¹.toReal - p⁻¹.toReal) - (ε - σ))) • fracDiffQuot p ε g z
  rw [fracDiffQuot_apply, fracDiffQuot_apply, smul_smul]
  rcases eq_or_ne z.1 z.2 with h | h
  · simp [h]
  congr 1
  rw [← Real.rpow_add (norm_pos_iff.2 (sub_ne_zero.2 h))]
  congr 1
  ring

/-- **Lowering the order on a set of diameter at most `R`**: if `‖x - y‖ ≤ R` for all
`x, y ∈ Ω`, then `[g]_{W^{σ,p}(Ω)} ≤ R^{ε-σ} [g]_{W^{ε,p}(Ω)}` for `σ ≤ ε`, every `g` and every
exponent `p`, including the a.e. Hölder seminorms (`p = ∞`). `Ω` need not be measurable. -/
theorem fracDiffENorm_le_of_le_of_norm_sub_le [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    (hσε : σ ≤ ε) {R : ℝ} (hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R) (g : E → G) :
    fracDiffENorm μ Ω p σ g ≤ ENNReal.ofReal (R ^ (ε - σ)) * fracDiffENorm μ Ω p ε g := by
  have h1 : ∀ᵐ x ∂μ.restrict Ω, x ∈ closure Ω :=
    ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem isClosed_closure.measurableSet)
  have hc : closure Ω ×ˢ closure Ω ⊆ {z : E × E | ‖z.1 - z.2‖ ≤ R} := by
    rw [← closure_prod_eq]
    exact closure_minimal (fun z hz ↦ hR _ hz.1 _ hz.2)
      (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const)
  have hae : ∀ᵐ z ∂(μ.restrict Ω).prod (μ.restrict Ω), ‖z.1 - z.2‖ ≤ R := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with z h₁ h₂
    exact hc ⟨h₁, h₂⟩
  have e : fracDiffQuot p σ g = (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (ε - σ)) • fracDiffQuot p ε g := by
    simpa using fracDiffQuot_eq_smul (p := p) (σ := σ) (ε := ε) p g
  -- if the quotient of order `ε` is not measurable, then `R > 0` and the right side is `∞`
  by_cases hgε : AEStronglyMeasurable (fracDiffQuot p ε g) ((μ.restrict Ω).prod (μ.restrict Ω))
  swap
  · have hR0 : 0 < R := by
      by_contra! hR0
      refine hgε (aestronglyMeasurable_zero.congr (hae.mono fun z hz ↦ ?_))
      have : z.1 = z.2 := sub_eq_zero.1 (norm_le_zero_iff.1 (hz.trans hR0))
      rw [show z = (z.1, z.1) from Prod.ext rfl this.symm, fracDiffQuot_diag]
      rfl
    rw [fracDiffENorm, fracDiffENorm, eLpNorm_of_not_aestronglyMeasurable hgε,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hR0 _)).ne']
    exact le_top
  rw [fracDiffENorm, e]
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (((continuous_fst.sub
    continuous_snd).norm.measurable.pow_const _).aestronglyMeasurable.smul hgε)
    (c := (R ^ (ε - σ)).toNNReal) (hae.mono fun z hz ↦ ?_) p).trans_eq
      (by rw [ENNReal.smul_def, smul_eq_mul]; rfl)
  rw [Pi.smul_apply', nnNorm_smul]
  gcongr
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (by positivity), Real.coe_toNNReal']
  exact (Real.rpow_le_rpow (norm_nonneg _) hz (sub_nonneg.2 hσε)).trans (le_max_left _ _)

omit [MeasurableSpace E] in
/-- **Pointwise Lyapunov bound**: if `‖g x‖, ‖g y‖ ≤ M` and `0 < p ≤ q < ∞`, the difference
quotients satisfy `‖Q_{s,q} g (x, y)‖^q ≤ (2M)^{q-p} ‖Q_{sq/p,p} g (x, y)‖ᵖ` (both have the
denominator `‖x - y‖^{n+sq}`). -/
theorem enorm_fracDiffQuot_rpow_le_of_enorm_le {q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q)
    (hq : q ≠ ⊤) {M : ℝ≥0∞} (s : ℝ) {z : E × E} (h₁ : ‖g z.1‖ₑ ≤ M) (h₂ : ‖g z.2‖ₑ ≤ M) :
    ‖fracDiffQuot q s g z‖ₑ ^ q.toReal ≤
      (2 * M) ^ (q.toReal - p.toReal) *
        ‖fracDiffQuot p (s * q.toReal / p.toReal) g z‖ₑ ^ p.toReal := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := ((pos_iff_ne_zero.2 hp0).trans_le hpq).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpq' : 0 ≤ q.toReal - p.toReal := sub_nonneg.2 (ENNReal.toReal_mono hq hpq)
  have hΔ : ‖g z.1 - g z.2‖ₑ ≤ 2 * M :=
    eNorm_sub_le.trans ((add_le_add h₁ h₂).trans_eq (two_mul M).symm)
  rw [enorm_fracDiffQuot_rpow hq0 hq, enorm_fracDiffQuot_rpow hp0 hp, div_mul_cancel₀ _ hpr.ne',
    ← mul_div_assoc, ← sub_add_cancel q.toReal p.toReal,
    ENNReal.rpow_add_of_nonneg _ _ hpq' hpr.le, sub_add_cancel]
  gcongr

/-- **Lyapunov bound** for bounded functions: if `‖g x‖ ≤ M < ∞` for a.e. `x ∈ Ω` and
`0 < p ≤ q < ∞`, then `[g]_{W^{s,q}(Ω)}^q ≤ (2M)^{q-p} [g]_{W^{sq/p,p}(Ω)}ᵖ`, for every `s`
and a.e. strongly measurable `g` (for `p = 2`: `[g]_{s,q}^q ≤ (2M)^{q-2} [g]_{sq/2,2}²`). -/
theorem fracDiffENorm_rpow_le_of_ae_enorm_le [OpensMeasurableSpace E]
    [SecondCountableTopology E] {q : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpq : p ≤ q) (hq : q ≠ ⊤) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hgM : ∀ᵐ x ∂μ.restrict Ω, ‖g x‖ₑ ≤ M)
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) (s : ℝ) :
    fracDiffENorm μ Ω q s g ^ q.toReal ≤
      (2 * M) ^ (q.toReal - p.toReal) *
        fracDiffENorm μ Ω p (s * q.toReal / p.toReal) g ^ p.toReal := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := ((pos_iff_ne_zero.2 hp0).trans_le hpq).ne'
  have hpq' : 0 ≤ q.toReal - p.toReal := sub_nonneg.2 (ENNReal.toReal_mono hq hpq)
  rw [fracDiffENorm_rpow_eq_lintegral_prod hq0 hq (hg.fracDiffQuot _ _),
    fracDiffENorm_rpow_eq_lintegral_prod hp0 hp (hg.fracDiffQuot _ _),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpq'
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM))]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgM,
    Measure.quasiMeasurePreserving_snd.ae hgM] with z h₁ h₂
  simpa only [enorm_fracDiffQuot_rpow hq0 hq, enorm_fracDiffQuot_rpow hp0 hp] using
    (enorm_fracDiffQuot_rpow_le_of_enorm_le hp0 hpq hq s h₁ h₂)

/-- **Lowering the exponent** (Hölder's inequality): for `q ≤ p` and an a.e. strongly measurable
`g`, `[g]_{W^{σ,q}(Ω)} ≤ ‖ ‖x - y‖^{-γ} ‖_{Lʳ(Ω × Ω)} [g]_{W^{ε,p}(Ω)}` with `1/q = 1/p + 1/r`
and `γ = n (1/q - 1/p) - (ε - σ)`. The weight is finite on bounded sets when `q < p` and `σ < ε`
(`PDEResLib.eLpNorm_norm_sub_rpow_lt_top`). -/
theorem fracDiffENorm_le_eLpNorm_mul [OpensMeasurableSpace E] [SecondCountableTopology E]
    {q : ℝ≥0∞} (hqp : q ≤ p) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω q σ g ≤
      eLpNorm (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-(n * (q⁻¹.toReal - p⁻¹.toReal) - (ε - σ))))
        (q⁻¹ - p⁻¹)⁻¹ ((μ.restrict Ω).prod (μ.restrict Ω)) * fracDiffENorm μ Ω p ε g := by
  have : ENNReal.HolderTriple (q⁻¹ - p⁻¹)⁻¹ p q :=
    ⟨by rw [inv_inv]; exact tsub_add_cancel_of_le (ENNReal.inv_le_inv.2 hqp)⟩
  rw [fracDiffENorm, fracDiffQuot_eq_smul (p := p) (ε := ε)]
  exact eLpNorm_smul_le_mul_eLpNorm
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).aestronglyMeasurable
    (hg.fracDiffQuot p ε)

end Comparison

/-! ### Additive Haar measures -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Set E} {p : ℝ≥0∞} {σ ε : ℝ} {g : E → G}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- **Interpolation inequality for an additive Haar measure**, on any set `Ω`: for `1 ≤ p < ∞`,
`0 < σ ≤ ε`, `δ > 0` and an a.e. strongly measurable `g`,
`[g]_{W^{σ,p}(Ω)}ᵖ ≤ δ^{(ε-σ)p} [g]_{W^{ε,p}(Ω)}ᵖ + 2ᵖ (n δ^{-σp} / (σp)) μ(B(0,1)) ‖g‖_{Lᵖ(Ω)}ᵖ`
(the far weight is integrated over `{‖h‖ ≥ δ}`). -/
theorem fracDiffENorm_rpow_le_interp_addHaar (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hσ : 0 < σ)
    (hσε : σ ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p σ g ^ p.toReal ≤
      ENNReal.ofReal (δ ^ ((ε - σ) * p.toReal)) * fracDiffENorm μ Ω p ε g ^ p.toReal +
        2 ^ p.toReal * (ENNReal.ofReal (n * δ ^ (-(σ * p.toReal)) / (σ * p.toReal)) *
          μ (ball 0 1)) * eLpNorm g p (μ.restrict Ω) ^ p.toReal := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [fracDiffENorm_of_subsingleton, ENNReal.zero_rpow_of_pos hq0]
    exact zero_le
  refine fracDiffENorm_rpow_le_near_far hp1 hp hσε (fun x ↦ ?_) hg
  set F : E → ℝ≥0∞ := fun h ↦ if δ ≤ ‖h‖ then ‖h‖ₑ ^ (-(n + σ * p.toReal)) else 0
  rw [← lintegral_compl_ball_norm_rpow_far μ hσ hq0 hδ]
  calc _ ≤ ∫⁻ y, F (y - x) ∂μ := (setLIntegral_le_lintegral _ _).trans_eq (by
          simp only [F, norm_sub_rev x, eNorm_sub_rev x])
    _ = ∫⁻ h, F h ∂μ := lintegral_sub_right_eq_self F x
    _ = _ := by
        rw [← lintegral_indicator measurableSet_ball.compl]
        congr 1
        ext h
        simp only [F, indicator, mem_compl_iff, mem_ball_zero_iff, not_lt]

/-- **Monotonicity in the order** for an additive Haar measure, on any set `Ω`: for `1 ≤ p < ∞`,
`0 < σ ≤ ε` and an a.e. strongly measurable `g`,
`[g]_{W^{σ,p}(Ω)} ≤ [g]_{W^{ε,p}(Ω)} + 2 (n μ(B(0,1)) / (σp))^{1/p} ‖g‖_{Lᵖ(Ω)}`. -/
theorem fracDiffENorm_le_add_of_le (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hσ : 0 < σ) (hσε : σ ≤ ε)
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    fracDiffENorm μ Ω p σ g ≤ fracDiffENorm μ Ω p ε g +
      2 * (ENNReal.ofReal (n / (σ * p.toReal)) * μ (ball 0 1)) ^ p.toReal⁻¹ *
        eLpNorm g p (μ.restrict Ω) := by
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq1
  have h := fracDiffENorm_rpow_le_interp_addHaar hp1 hp hσ hσε one_pos hg
  simp only [Real.one_rpow, mul_one, ENNReal.ofReal_one, one_mul] at h
  calc fracDiffENorm μ Ω p σ g = (fracDiffENorm μ Ω p σ g ^ p.toReal) ^ p.toReal⁻¹ :=
        (ENNReal.rpow_rpow_inv hq0.ne' _).symm
    _ ≤ _ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hq0.le)
    _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ (inv_nonneg.2 hq0.le) (inv_le_one_of_one_le₀ hq1)
    _ = _ := by
        rw [ENNReal.rpow_rpow_inv hq0.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le),
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le), ENNReal.rpow_rpow_inv hq0.ne',
          ENNReal.rpow_rpow_inv hq0.ne']

/-- The weight of `PDEResLib.fracDiffENorm_le_eLpNorm_mul` is finite on a bounded set `Ω` when
`0 < q < p` and `σ < ε`: `‖ ‖x - y‖^{-γ} ‖_{Lʳ(Ω × Ω)} < ∞`, `1/r = 1/q - 1/p`,
`γ = n (1/q - 1/p) - (ε - σ)` (indeed `γ r = n - (ε - σ) r < n`). -/
theorem eLpNorm_norm_sub_rpow_lt_top (hΩ : Bornology.IsBounded Ω) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hqp : q < p) (hσε : σ < ε) :
    eLpNorm (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-(n * (q⁻¹.toReal - p⁻¹.toReal) - (ε - σ))))
      (q⁻¹ - p⁻¹)⁻¹ ((μ.restrict Ω).prod (μ.restrict Ω)) < ⊤ := by
  have hqi : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hq0
  have hlt : p⁻¹ < q⁻¹ := ENNReal.inv_lt_inv.2 hqp
  have ht0 : q⁻¹ - p⁻¹ ≠ 0 := (tsub_pos_iff_lt.2 hlt).ne'
  have htt : q⁻¹ - p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hqi tsub_le_self
  set t := q⁻¹.toReal - p⁻¹.toReal
  have ht : (q⁻¹ - p⁻¹).toReal = t := ENNReal.toReal_sub_of_le hlt.le hqi
  have htpos : 0 < t := ht ▸ ENNReal.toReal_pos ht0 htt
  have hr0 : (q⁻¹ - p⁻¹)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 htt
  have hrt : (q⁻¹ - p⁻¹)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 ht0
  have hr : ((q⁻¹ - p⁻¹)⁻¹).toReal = t⁻¹ := by rw [ENNReal.toReal_inv, ht]
  have hm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (-(n * t - (ε - σ))))
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hm, hr]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have ha : (n * t - (ε - σ)) * t⁻¹ < n := by
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]
    have : 0 < (ε - σ) * t⁻¹ := mul_pos (sub_pos.2 hσε) (inv_pos.2 htpos)
    linarith
  refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_)
    (lintegral_prod_ofReal_norm_sub_rpow_lt_top μ hΩ hΩ ha)
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ← Real.rpow_mul (norm_nonneg _), neg_mul]

/-- **Lowering the exponent on bounded sets**: for a bounded set `Ω`, `0 < q < p` and `σ < ε`
there is `C < ∞` with `[f]_{W^{σ,q}(Ω)} ≤ C [f]_{W^{ε,p}(Ω)}` for every a.e. strongly measurable
`f` (for instance `W^{ε,2}(Ω) ↪ W^{σ,q}(Ω)`, `q < 2`). -/
theorem exists_fracDiffENorm_le_mul (hΩ : Bornology.IsBounded Ω) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hqp : q < p) (hσε : σ < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → G, AEStronglyMeasurable f (μ.restrict Ω) →
      fracDiffENorm μ Ω q σ f ≤ C * fracDiffENorm μ Ω p ε f :=
  ⟨_, (eLpNorm_norm_sub_rpow_lt_top hΩ hq0 hqp hσε).ne, fun _ hf ↦
    fracDiffENorm_le_eLpNorm_mul hqp.le hf⟩

end Haar

end PDEResLib
