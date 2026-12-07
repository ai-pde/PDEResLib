import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.PositiveNegativeParts

/-!
# The `Ḣ^s` energy `E_s(u) = ∫ |ξ|^{2s} |û|²`: tools for Theorem 4.1 of AMSY

Properties of `E_s` used to pass from the form estimates of Propositions 4.1–4.2 to the dissipative
estimate of Theorem 4.1 on the operator domain. All go through the Gagliardo identity
`[u]²_{W^{s,2}} = c_{3,s} E_s(u)` (the Toolkit's `fracDiffENorm_two_sq_eq`).

## Main results

* `fracDiffENorm_sq_eq_velocityFrequencyEnergy`: the Gagliardo identity for `E_s`.
* `velocityFrequencyEnergy_le_of_norm_sub_le`: `E_s(u) ≤ E_s(w)` if `|Δu| ≤ |Δw|` pointwise.
* `velocityFrequencyEnergy_eq_re_add_im`: `E_s(u) = E_s(Re u) + E_s(Im u)`.
* `velocityFrequencyEnergy_schwartz_lt_top`: `E_s` is finite on Schwartz functions.
* `exists_velocityFrequencyEnergy_mul_le`: a `1`-Lipschitz multiplier bounded by `1` costs
  `E_s(m F) ≤ 2 E_s(F) + K ‖F‖²` (the weight `⟨v⟩^{-γ/2}` in Theorem 4.1).
* `velocityFrequencyEnergy_le_of_tendsto`: lower semicontinuity of `E_s` under `L²` convergence.
-/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal FourierTransform Topology SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

variable {s : ℝ}

/-- **The Gagliardo identity** for `E_s`: `[u]²_{W^{s,2}} = c_{3,s} E_s(u)`. -/
theorem fracDiffENorm_sq_eq_velocityFrequencyEnergy {u : Vel 3 → ℂ} (hu : MemLp u 2 volume)
    (s : ℝ) :
    fracDiffENorm volume univ 2 s u ^ 2 = fracFourierConst 3 s *
      velocityFrequencyEnergy s ⇑(𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  rw [fracDiffENorm_two_sq_eq hu s, finrank_euclideanSpace_fin, homogeneousSobolevENorm_lp_sq]
  rfl

/-- `(a + b)² ≤ 2 (a² + b²)` in `ℝ≥0∞`. -/
private theorem add_sq_le_two_mul (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
  norm_num [ENNReal.rpow_two] at h
  exact h

/-- `fracFourierConst 3 s` is nonzero. -/
private theorem fracFourierConst_three_ne_zero' (s : ℝ) : fracFourierConst 3 s ≠ 0 :=
  (fracFourierConst_pos (by norm_num) s).ne'

/-- **Monotonicity**: if `|u(x) - u(y)| ≤ |w(x) - w(y)|` everywhere, then `E_s(u) ≤ E_s(w)`. -/
theorem velocityFrequencyEnergy_le_of_norm_sub_le (hs : s ∈ Ioo (0 : ℝ) 1) {u w : Vel 3 → ℂ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (h : ∀ x y, ‖u x - u y‖ ≤ ‖w x - w y‖) :
    velocityFrequencyEnergy s ⇑(𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
      velocityFrequencyEnergy s ⇑(𝓕 (hw.toLp w) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  have hle : fracDiffENorm volume univ 2 s u ≤ fracDiffENorm volume univ 2 s w := by
    unfold fracDiffENorm
    refine eLpNorm_mono fun z => ?_
    simp only [fracDiffQuot, norm_smul]
    exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)
  have h2 := pow_le_pow_left₀ bot_le hle 2
  rw [fracDiffENorm_sq_eq_velocityFrequencyEnergy hu,
    fracDiffENorm_sq_eq_velocityFrequencyEnergy hw] at h2
  exact (ENNReal.mul_le_mul_iff_right (fracFourierConst_three_ne_zero' s)
    (fracFourierConst_ne_top 3 hs.1 hs.2)).1 h2

/-- **Real and imaginary parts**: `E_s(u) = E_s(Re u) + E_s(Im u)`. -/
theorem velocityFrequencyEnergy_eq_re_add_im (hs : s ∈ Ioo (0 : ℝ) 1) {u : Vel 3 → ℂ}
    (hu : MemLp u 2 volume) (hre : MemLp (fun v => (u v).re) 2 volume)
    (him : MemLp (fun v => (u v).im) 2 volume) :
    velocityFrequencyEnergy s ⇑(𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure (Vel 3))) =
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hre) : Lp ℂ 2 (volume : Measure (Vel 3))) +
        velocityFrequencyEnergy s ⇑(𝓕 (realL2 him) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  have hc0 := fracFourierConst_three_ne_zero' s
  have hct := fracFourierConst_ne_top 3 hs.1 hs.2
  have hsum : fracDiffENorm volume univ 2 s u ^ 2 =
      fracDiffENorm volume univ 2 s (fun v => ((u v).re : ℂ)) ^ 2 +
        fracDiffENorm volume univ 2 s (fun v => ((u v).im : ℂ)) ^ 2 := by
    unfold fracDiffENorm
    rw [eLpNorm_two_sq, eLpNorm_two_sq, eLpNorm_two_sq]
    have hm : AEMeasurable (fun z : Vel 3 × Vel 3 =>
        ‖fracDiffQuot 2 s (fun v => ((u v).re : ℂ)) z‖ₑ ^ 2)
        (((volume : Measure (Vel 3)).restrict univ).prod (volume.restrict univ)) := by
      have hr : AEStronglyMeasurable (fun v => ((u v).re : ℂ))
          ((volume : Measure (Vel 3)).restrict univ) := by
        rw [Measure.restrict_univ]; exact (hre.ofReal (K := ℂ)).1
      exact (hr.fracDiffQuot 2 s).enorm.pow_const 2
    rw [← lintegral_add_left' hm]
    refine lintegral_congr fun z => ?_
    simp only [fracDiffQuot, enorm_smul, mul_pow]
    rw [← mul_add]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    ring
  have hre2 := fracDiffENorm_sq_eq_velocityFrequencyEnergy
    (u := fun v => ((u v).re : ℂ)) (hre.ofReal (K := ℂ)) s
  have him2 := fracDiffENorm_sq_eq_velocityFrequencyEnergy
    (u := fun v => ((u v).im : ℂ)) (him.ofReal (K := ℂ)) s
  rw [fracDiffENorm_sq_eq_velocityFrequencyEnergy hu, hre2, him2, ← mul_add] at hsum
  exact (ENNReal.mul_right_inj hc0 hct).1 hsum

/-- **Schwartz functions have finite energy.** -/
theorem velocityFrequencyEnergy_schwartz_lt_top (hs : 0 ≤ s) (ψ : 𝓢(Vel 3, ℂ)) :
    velocityFrequencyEnergy s
      ⇑(𝓕 (ψ.toLp 2) : Lp ℂ 2 (volume : Measure (Vel 3))) < ⊤ := by
  have h := homogeneousSobolevENorm_lp_sq s (ψ.toLp 2)
  rw [Lp.toTemperedDistribution_toLp_eq] at h
  change _ = velocityFrequencyEnergy s _ at h
  rw [← h]
  exact ENNReal.pow_lt_top (homogeneousSobolevENorm_schwartz_lt_top hs ψ)

/-- **A bounded Lipschitz multiplier** (Gagliardo form, Toolkit's
`fracDiffENorm_smul_le_of_lipschitzWith`): if `m` is `1`-Lipschitz with `|m| ≤ 1`, then
`E_s(m F) ≤ 2 E_s(F) + K ‖F‖²`. -/
theorem exists_velocityFrequencyEnergy_mul_le (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {m F : Vel 3 → ℝ}, LipschitzWith 1 m → (∀ v, |m v| ≤ 1) →
      ∀ (hF : MemLp F 2 volume) (hmF : MemLp (fun v => m v * F v) 2 volume),
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hmF) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
        2 * velocityFrequencyEnergy s ⇑(𝓕 (realL2 hF) : Lp ℂ 2 (volume : Measure (Vel 3))) +
          K * ∫⁻ v, ENNReal.ofReal (F v ^ 2) := by
  set c := fracFourierConst 3 s
  have hc0 : c ≠ 0 := fracFourierConst_three_ne_zero' s
  have hct : c ≠ ⊤ := fracFourierConst_ne_top 3 hs.1 hs.2
  set κ := eLpNorm (fracLipKernel (E := Vel 3) 2 s 1 1) 2 volume
  have hκ : κ ≠ ⊤ := (eLpNorm_fracLipKernel_lt_top volume two_ne_zero ENNReal.ofNat_ne_top hs.1
    hs.2 zero_le_one zero_le_one).ne
  set A := ENNReal.ofReal (2 ^ (1 - s)) * κ
  refine ⟨2 * A ^ 2 / c, by finiteness, fun {m F} hmL hm1 hF hmF => ?_⟩
  have hG : AEStronglyMeasurable (fun v => (F v : ℂ)) (volume.restrict univ) := by
    rw [Measure.restrict_univ]; exact (hF.ofReal (K := ℂ)).1
  have h := fracDiffENorm_smul_le_of_lipschitzWith (μ := volume) (𝕜 := ℝ) (L := 1) (M := 1)
    one_le_two ENNReal.ofNat_ne_top hs.1.le univ hmL (fun v => by simpa using hm1 v) hG
  have hsm : (fun v => m v • (F v : ℂ)) = fun v => ((m v * F v : ℝ) : ℂ) := by
    funext v; rw [Complex.real_smul, Complex.ofReal_mul]
  simp only [ENNReal.coe_one, NNReal.coe_one, one_mul, Real.one_rpow, mul_one] at h
  rw [hsm] at h
  have hL2 : eLpNorm (fun v => (F v : ℂ)) 2 (volume.restrict univ) ^ 2 =
      ∫⁻ v, ENNReal.ofReal (F v ^ 2) := by
    rw [Measure.restrict_univ, eLpNorm_two_sq]
    refine lintegral_congr fun v => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have h2 := pow_le_pow_left₀ bot_le h 2
  have h3 := h2.trans (add_sq_le_two_mul _ _)
  have e1 := fracDiffENorm_sq_eq_velocityFrequencyEnergy
    (u := fun v => ((m v * F v : ℝ) : ℂ)) (hmF.ofReal (K := ℂ)) s
  have e2 := fracDiffENorm_sq_eq_velocityFrequencyEnergy
    (u := fun v => ((F v : ℝ) : ℂ)) (hF.ofReal (K := ℂ)) s
  rw [e1, e2, mul_pow, hL2] at h3
  change c * velocityFrequencyEnergy s ⇑(𝓕 (realL2 hmF) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
    2 * (c * velocityFrequencyEnergy s
      ⇑(𝓕 (realL2 hF) : Lp ℂ 2 (volume : Measure (Vel 3))) +
        A ^ 2 * ∫⁻ v, ENNReal.ofReal (F v ^ 2)) at h3
  rw [← ENNReal.mul_le_mul_iff_right hc0 hct]
  refine h3.trans_eq ?_
  have hcc : c * (2 * A ^ 2 / c) = 2 * A ^ 2 := by
    rw [mul_comm]; exact ENNReal.div_mul_cancel hc0 hct
  rw [mul_add c, ← mul_assoc c (2 * A ^ 2 / c), hcc]
  ring

/-- **Lower semicontinuity of `E_s`**: if `uₙ → g` in `L²` and `E_s(uₙ) ≤ Bₙ → b`, then
`E_s(g) ≤ b` (Fatou along an a.e. convergent subsequence of the Fourier transforms). -/
theorem velocityFrequencyEnergy_le_of_tendsto (hs : 0 ≤ s)
    {u : ℕ → Lp ℂ 2 (volume : Measure (Vel 3))}
    {g : Lp ℂ 2 (volume : Measure (Vel 3))} (hu : Tendsto u atTop (𝓝 g)) {B : ℕ → ℝ≥0∞}
    {b : ℝ≥0∞} (hB : ∀ n, velocityFrequencyEnergy s ⇑(𝓕 (u n) : Lp ℂ 2 volume) ≤ B n)
    (hb : Tendsto B atTop (𝓝 b)) :
    velocityFrequencyEnergy s ⇑(𝓕 g : Lp ℂ 2 volume) ≤ b := by
  have hF : Tendsto (fun n => (𝓕 (u n) : Lp ℂ 2 (volume : Measure (Vel 3)))) atTop
      (𝓝 (𝓕 g)) := (ContinuousFourier.continuous_fourier.tendsto g).comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  set G : ℕ → Vel 3 → ℝ≥0∞ := fun k ξ =>
    ‖ξ‖ₑ ^ (2 * s) * ‖(𝓕 (u (ns k)) : Lp ℂ 2 (volume : Measure (Vel 3))) ξ‖ₑ ^ 2
  have hGm (k : ℕ) : AEMeasurable (G k) volume :=
    (measurable_enorm.pow_const _).aemeasurable.mul
      ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
  have hlim : ∀ᵐ ξ ∂(volume : Measure (Vel 3)), ‖ξ‖ₑ ^ (2 * s) *
      ‖(𝓕 g : Lp ℂ 2 (volume : Measure (Vel 3))) ξ‖ₑ ^ 2 = liminf (fun k => G k ξ) atTop := by
    filter_upwards [hae] with ξ hξ
    have ht : Tendsto (fun k => G k ξ) atTop (𝓝 (‖ξ‖ₑ ^ (2 * s) *
        ‖(𝓕 g : Lp ℂ 2 (volume : Measure (Vel 3))) ξ‖ₑ ^ 2)) := by
      refine ENNReal.Tendsto.const_mul ?_
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top))
      exact ENNReal.Tendsto.pow ((continuous_enorm.tendsto _).comp hξ)
    exact ht.liminf_eq.symm
  unfold velocityFrequencyEnergy
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' hGm).trans ?_
  have hBn : Tendsto (fun k => B (ns k)) atTop (𝓝 b) := hb.comp hns.tendsto_atTop
  rw [← hBn.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k => hB (ns k))

end KineticTheory.Boltzmann.AMSY
