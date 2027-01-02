import PDEResLib.EllipticRegularity.Kinetic.Equation.Energy
import PDEResLib.EllipticRegularity.Kinetic.Equation.Truncation
import PDEResLib.EllipticRegularity.Kinetic.Equation.WeakSolutions

/-!
# The energy estimate for solutions of kinetic equations

The velocity gradient of a solution is bounded in the half ball by the norm of the solution and of
the source. The energy estimate for nonnegative subsolutions is applied to the truncations `(f +
X)₊` and `(−f + X)₊`, where `X` is the size of `f`.

## Main results

* `exists_eLpNorm_grad_le`: the bound of the gradient.
-/

open MeasureTheory Set Filter Topology Metric PDEResLib
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {U : Set (Phase d)} {lam Lam : ℝ}

/-- A weighted integral of `(f + X)₊²` in terms of the norm of `f` in `L²(K)`, for weights which are
supported in `K`. -/
private theorem integral_max_sq_mul_add_le {K : Set (Phase d)} (hK : IsCompact K)
    {f w e : Phase d → ℝ} {B M X : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (mf : MemLp f 2 (volume.restrict K))
    (hfX : eLpNorm f 2 (volume.restrict K) ≤ ENNReal.ofReal X) (hw0 : ∀ z, 0 ≤ w z)
    (hw : ∀ z ∈ K, w z ≤ B) (hw' : ∀ z ∉ K, w z = 0) (he0 : ∀ z, 0 ≤ e z) (he : ∀ z, e z ≤ 1)
    (he' : ∀ z ∉ K, e z = 0) :
    ∫ z, (max (f z - -X) 0 ^ 2 * w z + e z * M ^ 2) ≤
      (B * (2 + 2 * volume.real K) + volume.real K) * (X + M) ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2
    hK.measure_lt_top.ne
  have hfX2 : ∫ z in K, f z ^ 2 ≤ X ^ 2 := by
    have h2 := ENNReal.toReal_le_of_le_ofReal hX hfX
    rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq mf, Real.sqrt_le_left hX] at h2
    simpa using h2
  have i1 : Integrable (fun z ↦ 2 * B * f z ^ 2) (volume.restrict K) :=
    mf.integrable_sq.const_mul _
  have i2 : Integrable (fun _ ↦ 2 * B * X ^ 2 + M ^ 2) (volume.restrict K) := integrable_const _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun z hz ↦ by
    simp [hw' z hz, he' z hz]]
  refine (integral_mono_of_nonneg (.of_forall fun z ↦ add_nonneg
    (mul_nonneg (sq_nonneg _) (hw0 z)) (mul_nonneg (he0 z) (sq_nonneg M))) (i1.add i2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have k1 : max (f z - -X) 0 ^ 2 ≤ 2 * f z ^ 2 + 2 * X ^ 2 := by
      rcases max_cases (f z - -X) 0 with h | h <;> rw [h.1] <;> nlinarith [sq_nonneg (f z - X)]
    have k3 := mul_le_mul k1 (hw z hz) (hw0 z) (by positivity)
    have k4 := mul_le_mul_of_nonneg_right (he z) (sq_nonneg M)
    rw [Pi.add_apply]
    linarith
  · rw [integral_add' i1 i2, integral_const_mul, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul]
    have hv : 0 ≤ volume.real K := measureReal_nonneg
    have k5 := mul_le_mul_of_nonneg_left hfX2 hB
    have k6 : 0 ≤ (B * (2 + 2 * volume.real K) + volume.real K) * (2 * (X * M)) := by positivity
    have k7 : 0 ≤ B * (2 + 2 * volume.real K) * M ^ 2 := by positivity
    have k8 : 0 ≤ volume.real K * X ^ 2 := by positivity
    linarith

/-- The energy estimate for the truncation `(f + X)₊` of a subsolution. -/
private theorem exists_eLpNorm_indicator_grad_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (M X : ℝ),
      0 ≤ M → 0 ≤ X → IsEllipticSub (ball 0 1) lam Lam f H S (fun _ ↦ M) →
      eLpNorm f 2 (volume.restrict (closedBall 0 (3 / 4))) ≤ ENNReal.ofReal X →
      eLpNorm ({z | -X < f z}.indicator H) 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
        ENNReal.ofReal (C * (X + M)) := by
  obtain ⟨C, hC, hE⟩ := exists_energy_le (d := d) hlam Lam
  let η : ContDiffBump (0 : Phase d) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  set K := closedBall (0 : Phase d) (3 / 4) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hts : tsupport η = K := η.tsupport_eq
  have hη : IsTest (ball 0 1) η := ⟨η.contDiff, η.hasCompactSupport, hts.trans_subset hKU⟩
  have hw : Continuous fun z ↦ ‖vGrad η z‖ ^ 2 + |η z * transport η z| + η z ^ 2 := by
    have := hη.contDiff
    fun_prop
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hw.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by norm_num)))
  set v := volume.real K with hv
  set Q := C * (B * (2 + 2 * v) + v) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨√Q + 1, by positivity, fun f H S M X hM hX hf hfX ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2
    hKc.measure_lt_top.ne
  have mf := hf.sub.memLp K hKU hKc
  have mH := hf.sub.memLp_grad K hKU hKc
  have ht := hf.posPart_sub_const isOpen_ball hlam.le (-X)
  set H' := {z | -X < f z}.indicator H with hH'
  have mH' := ht.sub.memLp_grad K hKU hKc
  have ht' : IsEllipticSub (ball 0 1) lam Lam (fun z ↦ max (f z - -X) 0) H'
      ({z | -X < f z}.indicator S) fun _ ↦ M := by
    refine ⟨ht.sub.mono_source (fun L hL hLc ↦ ?_) (.of_forall fun z ↦ ?_), ht.flux⟩
    · have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.2
        hLc.measure_lt_top.ne
      exact (((ht.sub.memLp_grad L hL hLc).integrable one_le_two).norm.const_mul Lam).add
        (integrable_const M)
    · exact add_le_add le_rfl (indicator_le_self' (fun _ _ ↦ hM) z)
  have h1 := hE (ball 0 1) _ (fun _ ↦ M) η H' _ isOpen_ball ht'
    (.of_forall fun z ↦ le_max_right _ _) (fun _ ↦ hM) (fun L _ hLc ↦ by
      have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.2
        hLc.measure_lt_top.ne
      exact memLp_const M) hη
  have h0 {z : Phase d} (hz : z ∉ K) : η z = 0 := image_eq_zero_of_notMem_tsupport (hts ▸ hz)
  have h3 := integral_max_sq_mul_add_le (e := fun z ↦ η z ^ 2) hKc hX hM hB0 mf hfX
    (fun z ↦ by positivity) (fun z hz ↦ (le_abs_self _).trans (hB z hz))
    (fun z hz ↦ by simp [h0 hz, vGrad_of_notMem_tsupport (hts ▸ hz)]) (fun z ↦ sq_nonneg _)
    (fun z ↦ pow_le_one₀ η.nonneg η.le_one) fun z hz ↦ by simp [h0 hz]
  have hm : MemLp (fun z ↦ η z • H' z) 2 volume := memLp_smul_of_support_left hKc mH'
    hη.contDiff.continuous fun z hz ↦ h0 hz
  have h4 : eLpNorm H' 2 (volume.restrict (closedBall 0 (1 / 2))) ≤
      eLpNorm (fun z ↦ η z • H' z) 2 volume := by
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [show η z = 1 from η.one_of_mem_closedBall hz, one_smul]
  refine h4.trans ?_
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hm]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have h5 : ∫ z, ‖η z • H' z‖ ^ 2 ≤ Q * (X + M) ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact h1.trans ((mul_le_mul_of_nonneg_left h3 hC).trans_eq (by rw [hQ]; ring))
  have h6 : Q ≤ (√Q + 1) ^ 2 := by nlinarith [Real.sq_sqrt hQ0, Real.sqrt_nonneg Q]
  rw [mul_pow]
  exact h5.trans (by gcongr)

/-- **The energy estimate for solutions**: the velocity gradient in the half ball is bounded by the
norm of the solution and the source. -/
theorem exists_eLpNorm_grad_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (M X : ℝ),
      0 ≤ M → 0 < X → IsEllipticSub (ball 0 1) lam Lam f H S (fun _ ↦ M) →
      IsEllipticSub (ball 0 1) lam Lam (-f) (-H) (-S) (fun _ ↦ M) →
      eLpNorm f 2 (volume.restrict (closedBall 0 (3 / 4))) ≤ ENNReal.ofReal X →
      eLpNorm H 2 (volume.restrict (closedBall 0 (1 / 2))) ≤ ENNReal.ofReal (C * (X + M)) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_indicator_grad_le d hlam Lam
  refine ⟨2 * C, by positivity, fun f H S M X hM hX hf hf' hfX ↦ ?_⟩
  have h1 := h f H S M X hM hX.le hf hfX
  have h2 := h (-f) (-H) (-S) M X hM hX.le hf' (by rwa [eLpNorm_neg])
  have hKU : closedBall (0 : Phase d) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have m := hf.sub.memLp _ hKU (isCompact_closedBall _ _)
  have mH := hf.sub.memLp_grad _ hKU (isCompact_closedBall _ _)
  have e1 : AEStronglyMeasurable ({z | -X < f z}.indicator H)
      (volume.restrict (closedBall 0 (1 / 2))) := mH.aestronglyMeasurable.indicator₀
    (nullMeasurableSet_lt aemeasurable_const m.aemeasurable)
  have e2 : AEStronglyMeasurable ({z | -X < (-f) z}.indicator (-H))
      (volume.restrict (closedBall 0 (1 / 2))) := mH.aestronglyMeasurable.neg.indicator₀
    (nullMeasurableSet_lt aemeasurable_const m.aemeasurable.neg)
  refine (eLpNorm_mono_real (g := fun z ↦ ‖{z | -X < f z}.indicator H z‖ +
    ‖{z | -X < (-f) z}.indicator (-H) z‖) mH.aestronglyMeasurable fun z ↦ ?_).trans
      ((eLpNorm_add_le one_le_two).trans ?_)
  · rcases lt_or_ge (-X) (f z) with hz | hz
    · rw [indicator_of_mem (show z ∈ {z | -X < f z} from hz)]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [indicator_of_mem (show z ∈ {z | -X < (-f) z} by
        rw [mem_ofPred_eq, Pi.neg_apply]; linarith), Pi.neg_apply, norm_neg]
      exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [mul_assoc, two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add ((eLpNorm_norm _ e1).trans_le h1) ((eLpNorm_norm _ e2).trans_le h2)

end EllipticRegularity.Kinetic
