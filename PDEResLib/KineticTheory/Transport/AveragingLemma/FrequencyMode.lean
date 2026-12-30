import PDEResLib.KineticTheory.Transport.AveragingLemma.FrequencyShift
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Segment

/-!
# Weak transport at a single spatial frequency

The difference-quotient estimate applies to a weak velocity-frequency
derivative. Combining it with the frequency shift gives the scale-dependent
bound underlying Bouchut's Proposition 1.1.
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal Topology

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- `|z|² ≤ 2 (|w|² + |w - z|²)` in extended norms. -/
theorem enorm_sq_le_two_mul_add (z w : ℂ) :
    ‖z‖ₑ ^ 2 ≤ 2 * (‖w‖ₑ ^ 2 + ‖w - z‖ₑ ^ 2) := by
  have h : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
    simpa [norm_sub_rev, sub_sub_cancel] using (norm_sub_le w (w - z))
  have hsq : ‖z‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 + ‖w - z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖w‖ - ‖w - z‖),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖w‖ + ‖w - z‖ + ‖z‖ by positivity)]
  simpa only [ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hsq

/-- The squared (L^2) norm at a spatial mode is bounded by the velocity moment
at scale `R` and the squared weak derivative along a shift of length at least `2R`. -/
theorem lintegral_enorm_sq_le_velocityFrequencyEnergy_add_deriv
    {F G : Vel d → ℂ} {k : Vel d} {R : ℝ≥0} {s t : ℝ}
    (hs : 0 ≤ s) (hR : R ≠ 0) (ha : 2 * R ≤ ‖t • k‖₊)
    (hF : Measurable F)
    (hFG : HasWeakLineDeriv volume ⊤ F k G) :
    ∫⁻ η, ‖F η‖ₑ ^ 2 ≤
      3 * ((R : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s F +
        2 * ‖t‖ₑ ^ 2 * ∫⁻ η, ‖G η‖ₑ ^ 2 := by
  let D : Vel d → ℂ := fun η ↦ F (η + t • k) - F η
  have hweak := hFG.smul_direction t
  have hdiff : eLpNorm D 2 volume ≤ eLpNorm (fun η ↦ t • G η) 2 volume := by
    change eLpNorm D 2 volume ≤ eLpNorm (t • G) 2 volume
    simpa only [D, Measure.restrict_univ, TopologicalSpace.Opens.coe_top] using
      hweak.eLpNorm_sub_comp_add_le (A := Set.univ)
      (fun _ _ _ _ ↦ by simp) (p := 2) (by norm_num)
  have hGm : AEStronglyMeasurable G volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hFG.2.1.aestronglyMeasurable
  have hGt : AEStronglyMeasurable (fun η ↦ t • G η) volume := hGm.const_smul t
  have hDm : AEStronglyMeasurable D volume :=
    ((hF.comp (measurable_add_const _)).sub hF).aestronglyMeasurable
  have hsquared : (∫⁻ η, ‖D η‖ₑ ^ 2) ≤ ‖t‖ₑ ^ 2 * ∫⁻ η, ‖G η‖ₑ ^ 2 := by
    rw [← eLpNorm_two_sq (g := D) (by fun_prop)]
    calc
      _ ≤ eLpNorm (fun η ↦ t • G η) 2 volume ^ 2 := by gcongr
      _ = _ := by
        rw [eLpNorm_two_sq (by fun_prop)]
        simp only [eNorm_smul, mul_pow]
        exact lintegral_const_mul' _ _ (by simp)
  have hshift :=
    lintegral_enorm_sq_le_velocityFrequencyEnergy_add_shiftError hs hR ha hF
      (((hF.comp (measurable_id.add_const (t • k))).sub hF).eNorm.pow_const 2)
      (Filter.Eventually.of_forall fun η ↦ enorm_sq_le_two_mul_add (F η) (F (η + t • k)))
  refine hshift.trans ?_
  rw [mul_assoc (2 : ℝ≥0∞)]
  gcongr
  exact hsquared

/-- Bouchut's scale-dependent estimate at a nonzero spatial frequency. -/
theorem spatialFrequencyEnergy_le_velocityFrequencyEnergy_add_source
    {F G : Vel d → ℂ} {k : Vel d} {s : ℝ} (hs : 0 ≤ s) (hk : k ≠ 0)
    (hF : Measurable F) (hFG : HasWeakLineDeriv volume ⊤ F k G)
    {b : ℝ≥0} (hb : b ≠ 0) :
    ‖k‖ₑ ^ (2 * (s / (1 + s))) * (∫⁻ η, ‖F η‖ₑ ^ 2) ≤
      3 * ((b : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s F +
        8 * (b : ℝ≥0∞) ^ 2 * ∫⁻ η, ‖G η‖ₑ ^ 2 := by
  let K := ‖k‖₊
  set R : ℝ≥0 := b * K ^ (1 / (1 + s)) with hRdef
  set t : ℝ≥0 := 2 * R / K with htdef
  have hK : K ≠ 0 := by simpa [K] using hk
  have hK₀ : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h1s : 0 < 1 + s := by positivity
  have hR : R ≠ 0 := mul_ne_zero hb (NNReal.rpow_pos (pos_iff_ne_zero.mpr hK)).ne'
  have ht : 2 * R ≤ ‖(t : ℝ) • k‖₊ := by
    rw [nnNorm_smul, show ‖(t : ℝ)‖₊ =
      t from NNReal.eq ((coe_nnNorm _).trans (abs_of_nonneg t.val_nonneg))]
    exact (div_mul_cancel₀ _ hK).symm.le
  set A : ℝ≥0∞ := (K : ℝ≥0∞) ^ (2 * (s / (1 + s))) with hAdef
  have hA₀ : A ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hK₀) hKtop).ne'
  have hAtop : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hKtop
  have hRpow : (R : ℝ≥0∞) ^ (2 * s) = (b : ℝ≥0∞) ^ (2 * s) * A := by
    rw [hRdef, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
    congr 2
    ring
  have htₑ : ‖(t : ℝ)‖ₑ = (2 : ℝ≥0∞) * R / K := by
    change (↑‖(t : ℝ)‖₊ : ℝ≥0∞) = _
    rw [show ‖(t : ℝ)‖₊ = t from NNReal.eq ((coe_nnNorm _).trans (abs_of_nonneg t.val_nonneg)),
      htdef,
      ENNReal.coe_div, ENNReal.coe_mul]
    all_goals first | exact hK | norm_num
  have hR_sq : A * (R : ℝ≥0∞) ^ 2 = (b : ℝ≥0∞) ^ 2 * (K : ℝ≥0∞) ^ 2 := by
    rw [hRdef, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity), mul_pow,
      mul_left_comm, ← ENNReal.rpow_natCast ((K : ℝ≥0∞) ^ (1 / (1 + s))) 2,
      ← ENNReal.rpow_mul, hAdef,
      ← ENNReal.rpow_add _ _ hK₀ hKtop, ← ENNReal.rpow_natCast (K : ℝ≥0∞) 2]
    congr 2
    push_cast
    field_simp
    ring
  have hA_R : A * (3 * ((R : ℝ≥0∞) ^ (2 * s))⁻¹) =
      3 * ((b : ℝ≥0∞) ^ (2 * s))⁻¹ := by
    rw [hRpow, ENNReal.mul_inv (Or.inr hAtop) (Or.inr hA₀), ← mul_assoc, mul_comm A 3, mul_assoc 3,
      mul_left_comm A, ENNReal.mul_inv_cancel hA₀ hAtop, mul_one]
  have hA_t : A * (2 * ‖(t : ℝ)‖ₑ ^ 2) = 8 * (b : ℝ≥0∞) ^ 2 := by
    rw [htₑ, div_eq_mul_inv, mul_pow, mul_pow]
    calc
      _ = (2 * (2 : ℝ≥0∞) ^ 2) * ((A * (R : ℝ≥0∞) ^ 2) * (K : ℝ≥0∞)⁻¹ ^ 2) := by ac_rfl
      _ = _ := by
        rw [hR_sq, ← ENNReal.inv_pow, mul_assoc ((b : ℝ≥0∞) ^ 2),
          ENNReal.mul_inv_cancel (pow_ne_zero _ hK₀) (ENNReal.pow_ne_top hKtop), mul_one]
        norm_num
  change A * _ ≤ _
  calc
    _ ≤ A * _ := mul_le_mul_of_nonneg_left
      (lintegral_enorm_sq_le_velocityFrequencyEnergy_add_deriv hs hR ht hF hFG) bot_le
    _ = _ := by rw [mul_add, ← mul_assoc, hA_R, ← mul_assoc, hA_t]

end KineticTheory.AveragingLemma
