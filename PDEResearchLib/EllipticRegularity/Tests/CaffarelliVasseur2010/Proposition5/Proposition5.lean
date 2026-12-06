import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Extension
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Prop5Drift
import Mathlib.MeasureTheory.Integral.Average

/-!
# Caffarelli–Vasseur, Proposition 5: the local energy inequality

If `θ` satisfies the localized truncated energy inequalities with drift `v` on `(a, b] × box 2`, and

  `‖v(t)‖_{BMO(B₂)} + |⨍_{B₂} v(t)| ≤ C₀` for `t ∈ (a, b]`    (cf. (8)),

then inequality (9) holds with a constant `Φ = Φ(N, C₀)`. Proof (§3): the drift term is bounded by
`ε ‖η (θ − k)₊‖²_{L^{2N/(N−1)}} + ε⁻¹ ‖v‖²_{L^{2N}(B₂)} ∫ |∇η|² (θ − k)₊²`; the first part is absorbed
via the trace inequality and the Sobolev embedding `Ḣ^{1/2} ⊂ L^{2N/(N−1)}`, the second via
John–Nirenberg (`v ∈ L^{2N}(B₂)` from BMO and the mean).

The paper's condition (8) uses the BMO norm on `ℝᴺ`; only the cube `B₂` enters the proof. The proof's
Sobolev step needs `N ≥ 2` (`Ḣ^{1/2}(ℝ)` does not embed in `L^∞`); the paper claims all `N`.

Helpers: `Prop5Trace` (trace + Sobolev for `C¹_c`), `Prop5Truncation` (the same for the truncations
`η(θ* − k)₊`, by regularization), `Prop5Drift` (John–Nirenberg, Hölder, Young at a fixed time). Here:
time-independent cutoffs kill the `∂ₜη` term, the fixed-time drift bound is integrated in time, and
the gradient term is absorbed (`Φ = 3 + C_T (K C₀)²`).
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal

open PDEResLib.Laplace (measurable_poissonExtension_uncurry poissonExtension upperHalfSpace)

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

variable (N) in
/-- **Proposition 5** (Caffarelli–Vasseur): the drift term is absorbed into (9). -/
theorem proposition5 (hN : 2 ≤ N) (C₀ : ℝ) :
    ∃ Φ : ℝ, 0 < Φ ∧ ∀ (θ : ℝ → E → ℝ) (v : ℝ → E → E) (a b : ℝ),
      Measurable (Function.uncurry θ) → Measurable (Function.uncurry v) → (∀ t, MemLp (θ t) 2) →
      (∀ t ∈ Set.Ioc a b, BMO.MemBMOOn (BMO.cube 0 2) (v t) ∧
        BMO.seminormOn (BMO.cube 0 2) (v t) + ‖⨍ x in BMO.cube 0 2, v t x‖ₑ ≤ ENNReal.ofReal C₀) →
      LocalEnergyDrift θ v a b 2 → LocalEnergy Φ θ a b 2 := by
  obtain ⟨CT, K, hCT, hK, hD⟩ := lintegral_drift_le hN
  set κ : ℝ≥0∞ := ENNReal.ofReal CT * (ENNReal.ofReal K * ENNReal.ofReal C₀) ^ 2
  have hκ : κ ≠ ⊤ := by finiteness
  refine ⟨3 + κ.toReal, by positivity, fun θ v a b hθm hvm hθ hbmo hdrift k η hη => ?_⟩
  have hη2 : ContDiff ℝ 2 (Function.uncurry fun (_ : ℝ) => η) := hη.1.comp contDiff_snd
  have hpt : Measurable fun x : E => pt x 0 := by unfold pt; fun_prop
  have hθt : ∀ t, Measurable (θ t) := fun t => hθm.comp (measurable_const.prodMk measurable_id)
  have hvt : ∀ t, Measurable (v t) := fun t => hvm.comp (measurable_const.prodMk measurable_id)
  -- the time integrands of the cutoff terms are measurable
  have hmb : Measurable fun t => ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 *
      max (θ t x - k) 0 ^ 2) :=
    Measurable.lintegral_prod_right' (f := fun q : ℝ × E =>
      ENNReal.ofReal (‖fderiv ℝ η (pt q.2 0)‖ ^ 2 * max (θ q.1 q.2 - k) 0 ^ 2))
      ((((measurable_fderiv ℝ η).comp (hpt.comp measurable_snd)).norm.pow_const 2).mul
        (((hθm.sub_const k).max measurable_const).pow_const 2)).ennreal_ofReal
  have hmc : Measurable fun t => ∫⁻ p in upperHalfSpace E,
      ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) k p) := by
    refine Measurable.lintegral_prod_right' (f := fun q : ℝ × WithLp 2 (E × ℝ) =>
      ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ q.1)) k q.2)) ?_
    unfold cutoffGradSq
    exact ((((measurable_fderiv ℝ η).comp measurable_snd).norm.pow_const 2).mul
      ((((measurable_poissonExtension_uncurry hθm).sub_const k).max measurable_const).pow_const
          2)).ennreal_ofReal
  filter_upwards [hdrift k (fun _ => η) hη2 (fun _ => hη), ae_restrict_mem measurableSet_Ioo]
    with t₁ h ht₁ t₂ h12 h2b
  obtain ⟨hgrad, hbot, hineq⟩ := h t₂ h12 h2b
  simp only [deriv_const', mul_zero, zero_mul, integral_zero, add_zero] at hineq
  set grad := ∫⁻ t in Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
    ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) k p)
  set cut := ∫⁻ t in Ioc t₁ t₂, ∫⁻ p in upperHalfSpace E,
    ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) k p)
  set bc := ∫⁻ t in Ioc t₁ t₂, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 *
    max (θ t x - k) 0 ^ 2)
  set B₁ := ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t₁ x - k) 0 ^ 2)
  set B₂ := ∫⁻ x, ENNReal.ofReal (η (pt x 0) ^ 2 * max (θ t₂ x - k) 0 ^ 2)
  set D := ∫ t in Ioc t₁ t₂, ∫ x, η (pt x 0) * fderiv ℝ η (pt x 0) (pt (v t x) 0) *
    max (θ t x - k) 0 ^ 2
  -- step (c): the drift term, integrated in time
  have hDle : 2 * ENNReal.ofReal D ≤ grad + cut + κ * bc := by
    calc 2 * ENNReal.ofReal D ≤ 2 * ∫⁻ t in Ioc t₁ t₂, ∫⁻ x,
          ‖η (pt x 0) * fderiv ℝ η (pt x 0) (pt (v t x) 0) * max (θ t x - k) 0 ^ 2‖ₑ := by
          gcongr
          calc ENNReal.ofReal D ≤ ‖D‖ₑ := by
                rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self D)
            _ ≤ _ := enorm_integral_le_lintegral_enorm _
            _ ≤ _ := lintegral_mono fun t => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t in Ioc t₁ t₂, 2 * ∫⁻ x,
          ‖η (pt x 0) * fderiv ℝ η (pt x 0) (pt (v t x) 0) * max (θ t x - k) 0 ^ 2‖ₑ :=
          (lintegral_const_mul' _ _ ENNReal.ofNat_ne_top).symm
      _ ≤ ∫⁻ t in Ioc t₁ t₂, ((∫⁻ p in upperHalfSpace E,
            ENNReal.ofReal (truncGradSq η (poissonExtension (θ t)) k p)) +
          (∫⁻ p in upperHalfSpace E, ENNReal.ofReal (cutoffGradSq η (poissonExtension (θ t)) k p)) +
          κ * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ η (pt x 0)‖ ^ 2 * max (θ t x - k) 0 ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          obtain ⟨hb1, hb2⟩ := hbmo t ⟨ht₁.1.trans ht.1, ht.2.trans h2b⟩
          exact hD (θ t) (v t) η k _ (hθt t) (hθ t) (hvt t) hη hb1 hb2
      _ = grad + cut + κ * bc := by
          rw [lintegral_add_right' _ (hmb.const_mul κ).aemeasurable,
            lintegral_add_right' _ hmc.aemeasurable, lintegral_const_mul κ hmb]
  -- step (c): absorb
  have hΦ : ENNReal.ofReal (3 + κ.toReal) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hfin : B₁ = ⊤ ∨ cut = ⊤ ∨ bc = ⊤
  · rcases hfin with h | h | h <;> simp [h, ENNReal.mul_top hΦ]
  push Not at hfin
  obtain ⟨hB₁, hcut, hbc⟩ := hfin
  have hR : grad + cut + κ * bc ≠ ⊤ := by finiteness
  have hD' := ENNReal.toReal_mono hR hDle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add hgrad.ne hcut, ENNReal.toReal_mul] at hD'
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add hgrad.ne hbot.ne,
    ENNReal.toReal_add hB₁ (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hbc hcut]
  norm_num at hD'
  have hκ0 : 0 ≤ κ.toReal := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ cut.toReal := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ bc.toReal := ENNReal.toReal_nonneg
  nlinarith [le_max_left D 0]

end CaffarelliVasseur2010
