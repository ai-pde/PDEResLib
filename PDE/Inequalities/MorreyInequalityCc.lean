import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import PDE.Inequalities.MorreyLocalEstimate

/-!
# Morrey's inequality for `C¹_c(ℝⁿ)`: the `L^∞` bound for `p > n`

For `p > n ≥ 1` there is a constant `C = C(n,p)` such that every `u ∈ C¹_c(ℝⁿ)` satisfies

`‖u‖_{L^∞} ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p})`  (`Morrey.exists_sup_bound`, pointwise in `x`).

**Proof.** Fix `x` and `B = B(x,1)`, `ω = |B|`. Then
`ω |u(x)| ≤ ∫_B |u(y) − u(x)| dy + ∫_B |u(y)| dy`. The local Morrey estimate
(`Morrey.integral_abs_sub_le_of_contDiff`) bounds the first integral by
`(1/n) ∫_B ‖Du(z)‖ ‖x − z‖^{1−n} dz ≤ (1/n) ‖Du‖_{L^p} ‖ |·|^{1−n} ‖_{L^{p'}(B(0,1))}`
(Hölder), where `|z|^{(1−n)p'}` is integrable on the unit ball exactly because `(n−1)p' < n ⟺ p > n`
(polar coordinates, `integrableOn_fun_norm_addHaar`). The second integral is
`≤ ω^{1/p'} ‖u‖_{L^p}` by Hölder.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped ENNReal

namespace Morrey

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The singular weight `|z|^{-a}` is integrable on the unit ball of `ℝⁿ` for `a < n`. -/
theorem integrableOn_norm_rpow_neg_ball (hn : 0 < n) {a : ℝ} (ha : a < n) :
    IntegrableOn (fun z : E => ‖z‖ ^ (-a)) (ball (0 : E) 1) := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y => y ^ (-a))]
  have hrank : Module.finrank ℝ E = n := by simp
  rw [hrank]
  have h1 : IntegrableOn (fun y : ℝ => y ^ (((n : ℝ) - 1) - a)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy.1, Nat.cast_sub hn, Nat.cast_one]
  ring_nf

/-- The unit ball has positive finite volume. -/
theorem volume_ball_pos_lt_top (hn : 0 < n) :
    0 < (volume (ball (0 : E) 1)).toReal := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne

/-- `p > n` makes `(n−1) p' < n` for the conjugate exponent `p' = p/(p−1)`. -/
theorem conj_bound (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ((n : ℝ) - 1) * p.conjExponent < n := by
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp1' : 0 < p - 1 := by linarith
  rw [Real.conjExponent, ← mul_div_assoc, div_lt_iff₀ hp1']
  nlinarith

/-- **Morrey's `L^∞` bound for `C¹_c` functions, pointwise form**: for `p > n ≥ 1` there is
`C = C(n,p)` with `|u(x)| ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p})` for all `u ∈ C¹_c(ℝⁿ)` and all `x`. -/
theorem exists_sup_bound (hn : 0 < n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → ∀ x : E,
      |u x| ≤ C * ((∫ y, |u y| ^ p) ^ (1 / p) + (∫ y, ‖fderiv ℝ u y‖ ^ p) ^ (1 / p)) := by
  haveI : Nontrivial E := by
    have : 0 < Module.finrank ℝ E := by simp [hn]
    exact Module.nontrivial_of_finrank_pos this
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := by linarith
  set q : ℝ := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  set a : ℝ := ((n : ℝ) - 1) * q with ha
  have ha_lt : a < n := conj_bound hn hp
  have ha0 : 0 ≤ a := mul_nonneg (by simp [Nat.one_le_cast.mpr hn]) hq0.le
  -- the weight constant
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal with hω
  have hω_pos : 0 < ω := volume_ball_pos_lt_top hn
  set K : ℝ := (∫ z in ball (0 : E) 1, ‖z‖ ^ (-a)) ^ (1 / q) with hK
  have hK_nonneg : 0 ≤ K := Real.rpow_nonneg (integral_nonneg fun z => by positivity) _
  set C : ℝ := ω⁻¹ * max ((1 / n) * K) (ω ^ (1 / q)) + 1 with hC
  have hC_pos : 0 < C := by
    have : 0 ≤ ω⁻¹ * max ((1 / n) * K) (ω ^ (1 / q)) :=
      mul_nonneg (inv_nonneg.mpr hω_pos.le) (le_max_of_le_right (Real.rpow_nonneg hω_pos.le _))
    linarith
  refine ⟨C, hC_pos, fun u hu huc x => ?_⟩
  set B : Set E := ball x 1 with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hvolB : (volume B).toReal = ω := by rw [hB, Measure.addHaar_ball_center]
  haveI : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- integrability facts
  have hu_cont : Continuous u := hu.continuous
  have hDu_cont : Continuous fun z => ‖fderiv ℝ u z‖ := (hu.continuous_fderiv one_ne_zero).norm
  have hDu_cs : HasCompactSupport fun z => ‖fderiv ℝ u z‖ := (huc.fderiv (𝕜 := ℝ)).norm
  have hu_Lp : MemLp u (ENNReal.ofReal p) volume := hu_cont.memLp_of_hasCompactSupport huc
  have hDu_Lp : MemLp (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume :=
    hDu_cont.memLp_of_hasCompactSupport hDu_cs
  have hu_p_int : Integrable (fun y => |u y| ^ p) volume := by
    have := hu_Lp.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using this
  have hDu_p_int : Integrable (fun y => ‖fderiv ℝ u y‖ ^ p) volume := by
    have := hDu_Lp.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le] using this
  -- the two `L^p` norms
  set Np : ℝ := (∫ y, |u y| ^ p) ^ (1 / p) with hNp
  set Dp : ℝ := (∫ y, ‖fderiv ℝ u y‖ ^ p) ^ (1 / p) with hDp
  have hNp_nonneg : 0 ≤ Np := Real.rpow_nonneg (integral_nonneg fun y => by positivity) _
  have hDp_nonneg : 0 ≤ Dp := Real.rpow_nonneg (integral_nonneg fun y => by positivity) _
  -- Step A: `ω |u x| ≤ ∫_B |u y - u x| + ∫_B |u y|`
  have hint_ball : ∀ g : E → ℝ, Continuous g → IntegrableOn g B := fun g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall
  have hA : ω * |u x| ≤ (∫ y in B, |u y - u x|) + ∫ y in B, |u y| := by
    have h1 : ω * |u x| = ∫ _y in B, |u x| := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvolB]
    rw [h1, ← MeasureTheory.integral_add]
    · refine setIntegral_mono_on ?_ ?_ hBm fun y _ => ?_
      · exact (integrableOn_const measure_ball_lt_top.ne)
      · exact (hint_ball _ (hu_cont.sub continuous_const).abs).add (hint_ball _ hu_cont.abs)
      · have := abs_sub_abs_le_abs_sub (u x) (u y)
        rw [abs_sub_comm (u y) (u x)]; linarith
    · exact hint_ball _ (hu_cont.sub continuous_const).abs
    · exact hint_ball _ hu_cont.abs
  -- Step B: Hölder for `∫_B |u|`
  have hB2 : ∫ y in B, |u y| ≤ ω ^ (1 / q) * Np := by
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) hpq
      (Eventually.of_forall fun y => abs_nonneg (u y)) (Eventually.of_forall fun _ => zero_le_one)
      (hu_Lp.norm.mono_measure Measure.restrict_le_self) (memLp_const (1 : ℝ))
    simp only [mul_one, Real.one_rpow] at hH
    have h1int : ∫ _y in B, (1 : ℝ) = ω := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hvolB]
    rw [h1int] at hH
    refine hH.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hω_pos.le _)
    refine Real.rpow_le_rpow (integral_nonneg fun y => by positivity) ?_ (by positivity)
    exact setIntegral_le_integral hu_p_int (Eventually.of_forall fun y => by positivity)
  -- Step C: local Morrey + Hölder for `∫_B |u y - u x|`
  have hB1 : ∫ y in B, |u y - u x| ≤ (1 / n) * K * Dp := by
    have hM := integral_abs_sub_le_of_contDiff hn hu x one_pos
    rw [one_pow, show ((1 : ℝ) / n) = (1 / n : ℝ) from rfl] at hM
    refine hM.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- rewrite the weight as an rpow
    have hweight : ∀ z : E, ‖fderiv ℝ u z‖ / ‖x - z‖ ^ (n - 1)
        = ‖fderiv ℝ u z‖ * ‖x - z‖ ^ (-((n : ℝ) - 1)) := by
      intro z
      rw [div_eq_mul_inv, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_neg (norm_nonneg _)]
    simp_rw [hweight]
    -- the weight is in `L^q(B)`
    have hw_meas : AEStronglyMeasurable (fun z : E => ‖x - z‖ ^ (-((n : ℝ) - 1))) (volume.restrict B) :=
      (Measurable.aestronglyMeasurable (by fun_prop))
    have hpre : (fun z : E => z - x) ⁻¹' ball (0 : E) 1 = B := by
      ext z; simp [hB, mem_ball, dist_eq_norm]
    have hmp : MeasurePreserving (fun z : E => z - x) volume volume :=
      measurePreserving_sub_right volume x
    have hemb : MeasurableEmbedding (fun z : E => z - x) :=
      (MeasurableEquiv.subRight x).measurableEmbedding
    have hw_int : IntegrableOn (fun z : E => ‖x - z‖ ^ (-a)) B := by
      have := (hmp.integrableOn_comp_preimage hemb (f := fun w : E => ‖w‖ ^ (-a))
        (s := ball (0 : E) 1)).mpr (integrableOn_norm_rpow_neg_ball hn ha_lt)
      rw [hpre] at this
      refine this.congr_fun (fun z _ => ?_) hBm
      simp only [Function.comp, norm_sub_rev]
    have hw_Lq : MemLp (fun z : E => ‖x - z‖ ^ (-((n : ℝ) - 1))) (ENNReal.ofReal q) (volume.restrict B) := by
      rw [← integrable_norm_rpow_iff hw_meas (by simpa using hq0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le]
      refine hw_int.congr_fun (fun z _ => ?_) hBm
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ha]
      ring_nf
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) hpq
      (Eventually.of_forall fun z => norm_nonneg (fderiv ℝ u z))
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (hDu_Lp.mono_measure Measure.restrict_le_self) hw_Lq
    refine hH.trans ?_
    -- identify the weight integral with `K`
    have hKeq : (∫ z in B, (‖x - z‖ ^ (-((n : ℝ) - 1))) ^ q) ^ (1 / q) = K := by
      rw [hK]
      congr 1
      have h1 : ∀ z : E, (‖x - z‖ ^ (-((n : ℝ) - 1))) ^ q = ‖z - x‖ ^ (-a) := by
        intro z
        rw [← Real.rpow_mul (norm_nonneg _), ha, norm_sub_rev]; ring_nf
      simp_rw [h1]
      have := hmp.setIntegral_preimage_emb hemb (fun w : E => ‖w‖ ^ (-a)) (ball (0 : E) 1)
      rw [hpre] at this
      exact this
    rw [hKeq, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK_nonneg
    refine Real.rpow_le_rpow (integral_nonneg fun z => by positivity) ?_ (by positivity)
    exact setIntegral_le_integral hDu_p_int (Eventually.of_forall fun z => by positivity)
  -- combine
  have hmax1 : (1 / n) * K ≤ max ((1 / n) * K) (ω ^ (1 / q)) := le_max_left _ _
  have hmax2 : ω ^ (1 / q) ≤ max ((1 / n) * K) (ω ^ (1 / q)) := le_max_right _ _
  have hM_nonneg : 0 ≤ max ((1 / n) * K) (ω ^ (1 / q)) := le_trans (by positivity) hmax1
  have key : ω * |u x| ≤ max ((1 / n) * K) (ω ^ (1 / q)) * (Np + Dp) := by
    calc ω * |u x| ≤ (∫ y in B, |u y - u x|) + ∫ y in B, |u y| := hA
      _ ≤ (1 / n) * K * Dp + ω ^ (1 / q) * Np := add_le_add hB1 hB2
      _ ≤ max ((1 / n) * K) (ω ^ (1 / q)) * Dp + max ((1 / n) * K) (ω ^ (1 / q)) * Np :=
          add_le_add (mul_le_mul_of_nonneg_right hmax1 hDp_nonneg)
            (mul_le_mul_of_nonneg_right hmax2 hNp_nonneg)
      _ = max ((1 / n) * K) (ω ^ (1 / q)) * (Np + Dp) := by ring
  have hfinal : |u x| ≤ ω⁻¹ * max ((1 / n) * K) (ω ^ (1 / q)) * (Np + Dp) := by
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hω_pos, mul_comm]
    exact key
  refine hfinal.trans ?_
  rw [hC]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith

end Morrey
