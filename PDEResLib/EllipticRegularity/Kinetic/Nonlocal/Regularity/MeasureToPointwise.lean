import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.Comparison
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.LocalBound
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.Tail
import PDEResLib.EllipticRegularity.Kinetic.Regularity.DelayedAverages
import PDEResLib.EllipticRegularity.Kinetic.Regularity.Gain

/-!
# From measure to a pointwise lower bound for supersolutions with jumps

The balance `∫ (m_ϱ - g)₊ = ∫ (g - m_ϱ)₊` between a function and its averages over trajectories
gives a small cylinder on which the supersolution is mostly large. There it is at least `1/2` by
local boundedness, and a barrier carries this bound to later times.

## Main results

* `exists_ae_le_of_half_measure_le`: the lower bound.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

/-- Two integrable functions with the same integral have positive parts of the differences with the
same integral. -/
private theorem lintegral_ofReal_sub_comm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (h : ∫ x, a x ∂μ = ∫ x, b x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (a x - b x) ∂μ = ∫⁻ x, ENNReal.ofReal (b x - a x) ∂μ := by
  have h0 : ∫ x, (a - b) x ∂μ = 0 := by rw [integral_sub' ha hb, h, sub_self]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (ha.sub hb), sub_eq_zero] at h0
  simpa only [Pi.sub_apply, neg_sub] using (ENNReal.toReal_eq_toReal_iff'
    (ha.sub hb).lintegral_lt_top.ne (ha.sub hb).neg.lintegral_lt_top.ne).1 h0

/-- **The balance of averages**: averaging preserves the integral, so the averages of `g ≥ 0` over a
set where `g = 0` are bounded by the excess of `g` over its averages. -/
private theorem setLIntegral_trajectoryAverage_le {g : Phase d → ℝ} (hg : Integrable g)
    (hg0 : ∀ z, 0 ≤ g z) {k S : Set (Phase d)} (hgk : ∀ z ∉ k, g z = 0) (hS : MeasurableSet S)
    (hgS : ∀ z ∈ S, g z = 0) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    ∫⁻ z in S, ENNReal.ofReal (trajectoryAverage s r g z) ≤
      eLpNorm (fun z ↦ max (g z - trajectoryAverage s r g z) 0) (ENNReal.ofReal p) volume *
        volume k ^ (1 - 1 / p) := by
  obtain ⟨hmi, hmg⟩ := integral_trajectoryAverage (s := s) hg r
  set f : Phase d → ℝ := fun z ↦ max (g z - trajectoryAverage s r g z) 0
  have hfm : AEStronglyMeasurable f volume := (hg.sub hmi).pos_part.aestronglyMeasurable
  have hf0 : support f ⊆ k := fun z hz ↦ by_contra fun h ↦ hz (max_eq_right (by
    rw [hgk z h]; linarith [trajectoryAverage_nonneg (s := s) hg0 r z]))
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.2 hp)
    (hfm.restrict (s := k))
  rw [eLpNorm_restrict_eq_of_support_subset hfm hf0, eLpNorm_restrict_eq_of_support_subset hfm hf0,
    Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith),
    div_one, eLpNorm_one_eq_lintegral_eNorm hfm] at h
  refine ((setLIntegral_congr_fun hS fun z hz ↦ ?_).trans_le
    (setLIntegral_le_lintegral S _)).trans ((lintegral_ofReal_sub_comm hmi hg hmg).trans_le
      ((lintegral_mono fun z ↦ ?_).trans h))
  · simp only [hgS z hz, sub_zero]
  · rw [Real.eNorm_of_nonneg (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- Truncations of bounded functions are integrable. -/
private theorem integrable_levelTruncation {U : Set (Phase d)} {ζ f : Phase d → ℝ} {κ : ℝ}
    (hζ : IsTest U ζ)
    (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) (hf : Measurable f) (hf1 : ∀ z, f z ≤ κ + 1) :
    Measurable (levelTruncation ζ f κ) ∧ Integrable (levelTruncation ζ f κ) := by
  have hm : Measurable (levelTruncation ζ f κ) := ((hf.sub (measurable_const.sub
    hζ.contDiff.continuous.measurable)).max measurable_const).indicator
      (isClosed_tsupport ζ).measurableSet
  refine ⟨hm, (Measure.integrableOn_of_bounded (M := 1) hζ.hasCompactSupport.measure_lt_top.ne
    hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)).integrable_of_forall_notMem_eq_zero
      fun z hz ↦ indicator_of_notMem hz _⟩
  have h := levelTruncation_mem hζ1 (hf1 z)
  exact (Real.norm_of_nonneg h.1).trans_le h.2

/-- If `χ` is a cutoff, the averages of `(χ - u)₊` at small scales have a small integral over the
set where `u ≥ 1`. -/
private theorem exists_setLIntegral_trajectoryAverage_le {s lam Lam : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam) {χ : Phase d → ℝ} {N ε : ℝ} (hN : 1 ≤ N)
    (hχ : IsTest (ball 0 N) χ) (hχ1 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hε : 0 < ε) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ϱ₀ ≤ 1 ∧ ∀ (R : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ)
      (u : Phase d → ℝ) (κ ϱ : ℝ) (S : Set (Phase d)), 5 * N < R → IsJumpKernel s lam Lam R K →
      κ ≤ 1 → IsJumpSub s K (ball 0 N) (-u) (fun _ ↦ κ) → (∀ z, 0 ≤ u z) → Measurable u →
      0 < ϱ → ϱ ≤ ϱ₀ → MeasurableSet S → (∀ z ∈ S, 1 ≤ u z) →
      ∫⁻ z in S, ENNReal.ofReal (trajectoryAverage s ϱ (levelTruncation χ (-u) (-1)) z) ≤
        ENNReal.ofReal ε := by
  obtain ⟨p, γ, B, hp, hγ, hB, hgain⟩ :=
    exists_eLpNorm_levelTruncation_sub_le hs hs1 hlam hLam (by linarith) le_rfl hχ hχ1
  set V := volume (tsupport χ)
  have hV : V ≠ ⊤ := hχ.hasCompactSupport.measure_lt_top.ne
  have hp1 : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith))
  have hW : V ^ (1 / 2 : ℝ) * V ^ (1 - 1 / p) ≠ ⊤ := by finiteness
  obtain ⟨ϱ₀, h0, h1, hϱ₀⟩ :=
    exists_rpow_mul_le hγ (B * (V ^ (1 / 2 : ℝ) * V ^ (1 - 1 / p)).toReal) hε
  refine ⟨ϱ₀, h0, h1, fun R K u κ ϱ S hR hK hκ hu hu0 hum hϱ hϱ₀' hS hSu ↦ ?_⟩
  have hu1 (z) : (-u) z ≤ -1 + 1 := by simpa using hu0 z
  refine (setLIntegral_trajectoryAverage_le (p := p) (integrable_levelTruncation hχ hχ1 hum.neg
    hu1).2 (fun z ↦ (levelTruncation_mem hχ1 (hu1 z)).1) (k := tsupport χ)
    (fun z hz ↦ indicator_of_notMem hz _) hS (fun z hz ↦ ?_) (by linarith) ϱ).trans ?_
  · refine (not_lt.1 fun h ↦ ?_).antisymm (levelTruncation_mem hχ1 (hu1 z)).1
    have h := (levelTruncation_pos_iff.1 h).2
    linarith [hSu z hz, (hχ1 z).2, Pi.neg_apply u z]
  calc _ ≤ ENNReal.ofReal (B * ϱ₀ ^ γ) * V ^ (1 / 2 : ℝ) * V ^ (1 - 1 / p) := by
        gcongr
        refine (hgain R (-1) ϱ K _ _ hK hR hu (ae_of_all _ hu1) (ae_of_all _ fun _ ↦ hκ) hϱ
          (by linarith)).trans ?_
        gcongr
        exact measure_mono fun z hz ↦ (levelTruncation_pos_iff.1 hz).1
    _ ≤ ENNReal.ofReal ε := by
        rw [mul_assoc, ← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The averages of a measurable function are measurable in the point and the scale. -/
private theorem measurable_trajectoryAverage {g : Phase d → ℝ} (hg : Measurable g) :
    Measurable fun q : ℝ × Phase d ↦ trajectoryAverage s q.1 g q.2 := by
  have h := measurable_trajectory (d := d) (s := s)
  have hw := (contDiff_trajectoryWeight (d := d)).continuous.measurable
  exact (StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × Phase d) × _ ↦
    trajectoryWeight d q.2 * g (kmul q.1.2 (trajectory s q.1.1 q.2))) ((hw.comp measurable_snd).mul
      (hg.comp (measurable_fst.snd.kmul (h.comp (measurable_fst.fst.prodMk
        measurable_snd))))).stronglyMeasurable).measurable

/-- Some point of a set has averages over the scales at most the mean over the set. -/
private theorem exists_mem_lintegral_trajectoryAverage_le {g : Phase d → ℝ} (hg : Measurable g)
    {S : Set (Phase d)} (hS0 : volume S ≠ 0) (hSt : volume S ≠ ⊤) {ϱ : ℝ} {b : ℝ≥0∞}
    (h : ∀ r ∈ Ioc ϱ (2 * ϱ), ∫⁻ z in S, ENNReal.ofReal (trajectoryAverage s r g z) ≤
      volume S * b) :
    ∃ z ∈ S, ∫⁻ r in Ioc ϱ (2 * ϱ), ENNReal.ofReal (trajectoryAverage s r g z) ≤
      ENNReal.ofReal ϱ * b := by
  have hm : Measurable (uncurry fun (z : Phase d) (r : ℝ) ↦
      ENNReal.ofReal (trajectoryAverage s r g z)) :=
    ((measurable_trajectoryAverage (s := s) hg).comp measurable_swap).ennreal_ofReal
  obtain ⟨z, hz, h1⟩ := exists_le_setLAverage hS0 hSt
    (hm.lintegral_prod_right (ν := volume.restrict (Ioc ϱ (2 * ϱ)))).aemeasurable
  refine ⟨z, hz, h1.trans ?_⟩
  rw [setLAverage_eq, lintegral_lintegral_swap hm.aemeasurable]
  refine ENNReal.div_le_of_le_mul' ((setLIntegral_mono' measurableSet_Ioc h).trans_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioc, show 2 * ϱ - ϱ = ϱ by ring, mul_assoc, mul_comm b]

/-- Short times before the points of `pastCylinder d`. -/
private theorem kmul_neg_mem {z : Phase d} (hz : z ∈ pastCylinder d) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 3) : (kmul z (-τ, 0, 0)).1 < -4 ∧ ‖kmul z (-τ, 0, 0)‖ ≤ 12 := by
  obtain ⟨ht, hx, hv⟩ := hz
  rw [mem_ball_zero_iff] at hx hv
  have h : ‖-τ • z.2.2‖ ≤ 3 * 1 := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hτ.1]
    gcongr
    exact hτ.2
  simp only [norm_phase_le_iff, kmul, add_zero, abs_le]
  exact ⟨by linarith [ht.2, hτ.1], ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩,
    (norm_add_le _ _).trans (by linarith), by linarith⟩

/-- Dilations around points of norm at most `12`. -/
private theorem mapsTo_scaleMap (hs : 0 < s) {z : Phase d} (hz : ‖z‖ ≤ 12) {r ρ : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hρ : 0 ≤ ρ) : MapsTo (scaleMap s z r) (ball 0 ρ) (ball 0 (12 + 13 * ρ)) := by
  refine (mapsTo_scaleMap_ball hs hr hr1 hz ρ).mono_right (ball_subset_ball' ?_)
  rw [dist_zero_right, mul_assoc]
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ (1 + 12) * ρ)
    (Real.rpow_le_one hr.le hr1 (by positivity : 0 ≤ min 1 (2 * s)))]

/-- The averages of a bounded nonnegative function as lower integrals. -/
private theorem lintegral_trajectoryWeight_mul {g : Phase d → ℝ} (hg : Measurable g)
    (hg1 : ∀ z, g z ∈ Icc (0 : ℝ) 1) (z : Phase d) (r : ℝ) :
    ∫⁻ m, ENNReal.ofReal (trajectoryWeight d m) * ENNReal.ofReal (g (kmul z (trajectory s r m))) =
      ENNReal.ofReal (trajectoryAverage s r g z) := by
  rw [trajectoryAverage, ofReal_integral_eq_lintegral_ofReal]
  · exact lintegral_congr fun m ↦ (ENNReal.ofReal_mul (trajectoryWeight_nonneg m)).symm
  · refine integrable_trajectoryWeight.mul_bdd (c := 1)
      (hg.comp ((measurePreserving_kmul_left z).measurable.comp
        (contDiff_trajectory r).continuous.measurable)).aestronglyMeasurable (.of_forall fun m ↦ ?_)
    exact (Real.norm_of_nonneg (hg1 _).1).trans_le (hg1 _).2
  · exact ae_of_all _ fun m ↦ mul_nonneg (trajectoryWeight_nonneg m) (hg1 _).1

/-- The time delay at scales at most `1` is at most `3`. -/
private theorem rpow_mem_Icc (hs : 0 < s) (hs1 : s < 1) {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    (3 / 2 * ϱ) ^ (2 * s) ∈ Icc (0 : ℝ) 3 := by
  refine ⟨by positivity, ?_⟩
  calc (3 / 2 * ϱ) ^ (2 * s) ≤ (3 / 2) ^ (2 * s) := by gcongr; linarith
    _ ≤ (3 / 2) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 3 := by norm_num

/-- Averages over cylinders of radius two are bounded by averages over the curves. -/
private theorem exists_lintegral_scaleMap_ball_two_le (d : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ (ϱ : ℝ) (h : Phase d → ℝ≥0∞), 0 < ϱ → ϱ ≤ 1 →
      Measurable h →
      ∫⁻ y in ball 0 2, h (scaleMap s (-(3 / 2 * ϱ) ^ (2 * s), 0, 0) (c * ϱ) y) ≤
        ENNReal.ofReal (C / ϱ) * ∫⁻ r in Ioc ϱ (2 * ϱ), ∫⁻ m,
          ENNReal.ofReal (trajectoryWeight d m) * h (trajectory s r m) := by
  obtain ⟨c, C, hc, hc1, hC, hcyl⟩ := exists_lintegral_scaleMap_le d hs hs1
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_rpow_mul_le (by positivity : 0 < min 1 (2 * s)) 2 one_pos
  have hT : MapsTo (scaleMap s (0 : Phase d) ρ) (ball 0 2) (ball 0 1) :=
    (mapsTo_scaleMap_ball hs hρ hρ1 norm_zero.le 2).mono_right (ball_subset_ball (by simpa))
  set D := ρ ^ (-(2 * s + 2 * d * (1 + s)))
  refine ⟨c * ρ, D * C, by positivity, (mul_le_of_le_one_left hρ.le hc1).trans hρ1, by positivity,
    fun ϱ h hϱ hϱ1 hh ↦ ?_⟩
  have hS (z : Phase d) (r : ℝ) := (contDiff_scaleMap (s := s) z r).continuous.measurable
  set F := fun y ↦ h (scaleMap s (-(3 / 2 * ϱ) ^ (2 * s), 0, 0) (c * ϱ) y)
  have hF : Measurable F := hh.comp (hS _ _)
  calc _ = ∫⁻ y in ball 0 2, F (scaleMap s 0 ρ y) := by
        simp only [F, scaleMap_scaleMap_zero _ (by positivity : 0 ≤ c * ϱ) hρ.le, mul_right_comm]
    _ ≤ ENNReal.ofReal D * ∫⁻ y in ball 0 1, F y := by
        refine (lintegral_mono_set hT.subset_preimage).trans_eq ?_
        rw [← setLIntegral_map measurableSet_ball hF (hS _ _),
          map_scaleMap_volume 0 hρ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := by
        rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), mul_assoc]
        gcongr
        exact hcyl ϱ h hϱ hϱ1 hh

/-- **From averages over curves to a cylinder**: if the averages of `g` have small integrals over a
subset of `pastCylinder d`, then `g` has a small integral over some cylinder before this set. -/
private theorem exists_lintegral_scaleMap_le_of_trajectoryAverage (d : ℕ) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (g : Phase d → ℝ) (S : Set (Phase d)) (ϱ : ℝ) (b : ℝ≥0∞), Measurable g →
      (∀ z, g z ∈ Icc (0 : ℝ) 1) → S ⊆ pastCylinder d → volume S ≠ 0 → 0 < ϱ → ϱ ≤ 1 →
      (∀ r ∈ Ioc ϱ (2 * ϱ), ∫⁻ z in S, ENNReal.ofReal (trajectoryAverage s r g z) ≤
        volume S * b) → ∃ z : Phase d, z.1 < -4 ∧ ‖z‖ ≤ 12 ∧
          ∫⁻ y in ball 0 2, ENNReal.ofReal (g (scaleMap s z (c * ϱ) y)) ≤ ENNReal.ofReal C * b := by
  obtain ⟨c, C, hc, hc1, hC, hcyl⟩ := exists_lintegral_scaleMap_ball_two_le d hs hs1
  refine ⟨c, C, hc, hc1, hC, fun g S ϱ b hg hg1 hS hS0 hϱ hϱ1 h ↦ ?_⟩
  obtain ⟨z, hzS, h1⟩ := exists_mem_lintegral_trajectoryAverage_le hg hS0
    ((measure_mono hS).trans_lt (volume_pastCylinder_pos_lt_top d).2).ne h
  obtain ⟨hz, hz12⟩ := kmul_neg_mem (hS hzS) (rpow_mem_Icc hs hs1 hϱ hϱ1)
  refine ⟨_, hz, hz12, ?_⟩
  have h2 := hcyl ϱ (fun y ↦ ENNReal.ofReal (g (kmul z y))) hϱ hϱ1
    (hg.comp (by fun_prop)).ennreal_ofReal
  simp only [lintegral_trajectoryWeight_mul hg hg1 z, scaleMap, ← kmul_assoc] at h2
  refine h2.trans ((mul_le_mul_right h1 _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hϱ.ne']

/-- **A cylinder on which the supersolution is mostly large.** -/
private theorem exists_lintegral_le (d : ℕ) {s lam Lam ε : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (u : Phase d → ℝ) (κ : ℝ),
      IsJumpKernel s lam Lam 201 K → κ ≤ 1 → IsJumpSub s K (ball 0 40) (-u) (fun _ ↦ κ) →
      (∀ z, 0 ≤ u z) → Measurable u →
      ENNReal.ofReal (1 / 2) * volume (pastCylinder d) ≤ volume {z ∈ pastCylinder d | 1 ≤ u z} →
      ∃ z : Phase d, z.1 < -4 ∧ ‖z‖ ≤ 12 ∧
        ∫⁻ y in ball 0 2, ENNReal.ofReal (1 - u (scaleMap s z r y)) ≤ ENNReal.ofReal ε := by
  obtain ⟨L, χ, -, hL, -, hχ, hχ1, hχL⟩ := exists_isTest_eq_one
    (isCompact_closedBall (0 : Phase d) 38) isOpen_ball
      (closedBall_subset_ball (by norm_num : (38 : ℝ) < 40))
  obtain ⟨c, C, hc, hc1, hC, hcyl⟩ := exists_lintegral_scaleMap_le_of_trajectoryAverage d hs hs1
  obtain ⟨hV0, hVt⟩ := volume_pastCylinder_pos_lt_top d
  set V := ENNReal.ofReal (1 / 2) * volume (pastCylinder d)
  have hVt' : V ≠ ⊤ := by finiteness
  have hV : 0 < V.toReal := ENNReal.toReal_pos (by positivity) hVt'
  obtain ⟨ϱ₀, h0, h1, hbal⟩ := exists_setLIntegral_trajectoryAverage_le hs hs1 hlam hLam
    (by norm_num) hχ hχ1 (by positivity : 0 < V.toReal * (ε / C))
  obtain ⟨ϱ, hϱ, hϱ₀⟩ : ∃ ϱ, 0 < ϱ ∧ 2 * ϱ = ϱ₀ := ⟨ϱ₀ / 2, by positivity, by ring⟩
  have hr : 0 < c * ϱ := by positivity
  have hr1 : c * ϱ ≤ 1 := (mul_le_of_le_one_left hϱ.le hc1).trans (by linarith)
  refine ⟨c * ϱ, hr, hr1, fun K u κ hK hκ hu hu0 hum hm ↦ ?_⟩
  set g := levelTruncation χ (-u) (-1)
  have hu1 (z) : (-u) z ≤ -1 + 1 := by simpa using hu0 z
  have hgm : Measurable g := (integrable_levelTruncation hχ hχ1 hum.neg hu1).1
  obtain ⟨z, hz, hz12, hzε⟩ := hcyl g {z ∈ pastCylinder d | 1 ≤ u z} ϱ (ENNReal.ofReal (ε / C)) hgm
    (fun z ↦ levelTruncation_mem hχ1 (hu1 z)) (sep_subset _ _)
    ((ENNReal.toReal_pos_iff.1 hV).1.trans_le hm).ne' hϱ (by linarith) fun r hr ↦
      (hbal 201 K u κ r _ (by norm_num) hK hκ hu hu0 hum (hϱ.trans hr.1) (hr.2.trans_eq hϱ₀)
        ((measurableSet_Ioo.prod (measurableSet_ball.prod measurableSet_ball)).inter
          (measurableSet_le measurable_const hum)) fun z hz ↦ hz.2).trans (by
            rw [ENNReal.ofReal_mul hV.le, ENNReal.ofReal_toReal hVt']
            gcongr)
  refine ⟨z, hz, hz12, le_trans (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_)
    (hzε.trans_eq (by rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']))⟩
  have h := hχL _ (interior_subset (hL (closedBall_subset_closedBall (by norm_num)
    (ball_subset_closedBall (mapsTo_scaleMap hs hz12 hr hr1 zero_le_two hy)))))
  simp [g, levelTruncation, subset_tsupport χ (mem_support.2 (h.trans_ne one_ne_zero)), h,
    neg_add_eq_sub]

/-- **Dilations of supersolutions** around points of norm at most `12`. -/
private theorem IsJumpSub.neg_comp_scaleMap {lam Lam R R' κ r : ℝ} {u : Phase d → ℝ}
    {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) (hu : IsJumpSub s K (ball 0 R) (-u) fun _ ↦ κ) {z : Phase d}
    (hz : ‖z‖ ≤ 12) (hr : 0 < r) (hr1 : r ≤ 1) (hR' : 0 ≤ R') (hR : 12 + 13 * R' ≤ R) :
    IsJumpKernel s lam Lam R' (scaledKernel s z r K) ∧ IsJumpSub s (scaledKernel s z r K)
      (ball 0 R') (-(u ∘ scaleMap s z r)) fun _ ↦ r ^ (2 * s) * κ :=
  ⟨hK.scaledKernel hs hs1 hLam hr hr1 (by
    linarith [(norm_phase_le_iff.1 hz).2.2, mul_le_of_le_one_left hR' hr1]),
    hu.comp_scaleMap hs hs1 hLam hK isOpen_ball (ball_subset_velocityBall le_rfl) hr hr1
      ((mapsTo_scaleMap hs hz hr hr1 hR').mono_right (ball_subset_ball hR))⟩

/-- **A cylinder of fixed size on which the supersolution is at least `1/2`.** -/
private theorem exists_ae_half_le (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ 1 ∧ 10 ≤ R ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (u : Phase d → ℝ) (κ : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ κ → κ ≤ 1 → IsJumpSub s K (ball 0 R) (-u) (fun _ ↦ κ) →
      (∀ z, 0 ≤ u z) → Measurable u →
      ENNReal.ofReal (1 / 2) * volume (pastCylinder d) ≤ volume {z ∈ pastCylinder d | 1 ≤ u z} →
      ∃ z : Phase d, z.1 < -4 ∧ ‖z‖ ≤ 12 ∧
        ∀ᵐ y ∂volume.restrict (ball 0 1), 1 / 2 ≤ u (scaleMap s z r y) := by
  obtain ⟨R₁, ε, hR₁, hε, h2⟩ := exists_ae_le_half d hs hs1 hlam hLam
  obtain ⟨r, hr, hr1, h1⟩ := exists_lintegral_le d hs hs1 hlam hLam (pow_pos hε 2)
  refine ⟨r, 201 + 13 * R₁, hr, hr1, by linarith, fun K u κ hK hκ hκ1 hu hu0 hum hm ↦ ?_⟩
  obtain ⟨z, hz, hz12, hzε⟩ := h1 K u κ (hK.mono (by linarith)) hκ1
    (hu.mono (ball_subset_ball (by linarith))) hu0 hum hm
  refine ⟨z, hz, hz12, ?_⟩
  obtain ⟨hK', hu'⟩ := hu.neg_comp_scaleMap hs hs1 hLam hK hz12 hr hr1 (by linarith : 0 ≤ R₁)
    (by linarith)
  have hsub := (hu'.sub_const hs hs1 hLam hK' isOpen_ball (ball_subset_velocityBall le_rfl)
    (-1)).mono (ball_subset_ball hR₁)
  have hum' : Measurable (u ∘ scaleMap s z r) :=
    hum.comp (contDiff_scaleMap z r).continuous.measurable
  refine (h2 _ _ _ hK' hsub (ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun _ ↦ (mul_le_of_le_one_left hκ
    (Real.rpow_le_one hr.le hr1 (by positivity))).trans hκ1) ?_).mono fun y hy ↦ ?_
  · simpa using hu0 _
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (le_trans ?_ (hzε.trans_eq
      (ENNReal.ofReal_pow hε.le 2)))
    rw [PDEResLib.eLpNorm_two_sq ((hum'.neg.sub measurable_const).max
      measurable_const).aestronglyMeasurable]
    refine lintegral_mono fun y ↦ ?_
    simp only [Pi.sub_apply, Pi.neg_apply, comp_apply, sub_neg_eq_add, neg_add_eq_sub,
      Real.eNorm_of_nonneg (le_max_right _ _), ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
    exact pow_le_of_le_one bot_le (ENNReal.ofReal_le_one.2 (sub_le_self _ (hu0 _))) two_ne_zero
  · simp only [Pi.sub_apply, Pi.neg_apply, comp_apply] at hy
    linarith

/-- A nonnegative supersolution has a measurable nonnegative representative. -/
private theorem exists_measurable_ae_eq {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (Phase d)} {u h : Phase d → ℝ} (hu : IsJumpSub s K U (-u) h) (hu0 : ∀ᵐ z, 0 ≤ u z) :
    ∃ u' : Phase d → ℝ, Measurable u' ∧ (∀ z, 0 ≤ u' z) ∧ u =ᵐ[volume] u' ∧
      IsJumpSub s K U (-u') h := by
  have hm : AEStronglyMeasurable u volume := by simpa using hu.energy.aestronglyMeasurable.neg
  have h : u =ᵐ[volume] fun z ↦ max (hm.mk u z) 0 := by
    filter_upwards [hm.ae_eq_mk, hu0] with z hz h0
    rw [← hz, max_eq_left h0]
  exact ⟨_, hm.stronglyMeasurable_mk.measurable.max measurable_const, fun z ↦ le_max_right _ _, h,
    hu.congr_ae h.neg .rfl⟩

/-- Seen from a point before the time `-4`, the ball `B_{1/2}` lies in the future. -/
private theorem exists_preimage_scaleMap_subset (d : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hr1 : r ≤ 1) : ∃ T : ℝ, 1 ≤ T ∧ ∀ z : Phase d, z.1 < -4 → ‖z‖ ≤ 12 →
      scaleMap s z r ⁻¹' ball 0 (1 / 2) ⊆ Ioo 1 T ×ˢ ball 0 T := by
  refine ⟨13 * 13 / r ^ (1 + 2 * s), (one_le_div (by positivity)).2
    ((Real.rpow_le_one hr.le hr1 (by positivity)).trans (by norm_num)), fun z hz hz12 y hy ↦ ?_⟩
  have hB : ball 0 (1 / 2) ⊆
      ball z (r ^ (1 + 2 * s) * (13 * 13 / r ^ (1 + 2 * s) / (1 + 12))) := by
    refine ball_subset_ball' ?_
    rw [dist_zero_left]
    field_simp
    linarith
  have h1 := mem_ball_zero_iff.1 (preimage_scaleMap_ball_subset hs hr hr1 hz12 _ (hB hy))
  have h2 : |z.1 + r ^ (2 * s) * y.1| < 1 / 2 :=
    (norm_fst_le (scaleMap s z r y)).trans_lt (mem_ball_zero_iff.1 hy)
  have h3 : 0 < r ^ (2 * s) := by positivity
  have h4 : 1 < y.1 := not_le.1 fun h ↦ by
    linarith [(abs_lt.1 h2).1, mul_le_of_le_one_right h3.le h,
      Real.rpow_le_one hr.le hr1 (by positivity : 0 ≤ 2 * s)]
  exact ⟨⟨h4, (le_abs_self _).trans_lt ((norm_fst_le y).trans_lt h1)⟩,
    mem_ball_zero_iff.2 ((norm_snd_le y).trans_lt h1)⟩

/-- **From measure to a pointwise bound**: a nonnegative supersolution that is at least `1` on half
of `pastCylinder d` is bounded below on `B_{1/2}`. -/
theorem exists_ae_le_of_half_measure_le (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    ∃ R θ A : ℝ, 10 ≤ R ∧ 0 < θ ∧ θ < 1 ∧ 0 < A ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (u : Phase d → ℝ) (κ : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ κ → κ ≤ 1 → IsJumpSub s K (ball 0 R) (-u) (fun _ ↦ κ) →
      (∀ᵐ z, 0 ≤ u z) →
      ENNReal.ofReal (1 / 2) * volume (pastCylinder d) ≤
        volume {z ∈ pastCylinder d | 1 ≤ u z} →
      ∀ᵐ z ∂volume.restrict (ball 0 (1 / 2)), θ - A * κ ≤ u z := by
  obtain ⟨r, R₁, hr, hr1, hR₁, h1⟩ := exists_ae_half_le d hs hs1 hlam hLam
  obtain ⟨T, hT, hV⟩ := exists_preimage_scaleMap_subset d hs hr hr1
  obtain ⟨R₂, θ, A, hR₂, hθ, hA, h2⟩ :=
    exists_ae_le_of_half_le (R₀ := T) d hs hs1 hlam hLam one_pos hT
  refine ⟨R₁ + 12 + 13 * R₂, min θ (1 / 2), A, by linarith, by positivity,
    (min_le_right _ _).trans_lt (by norm_num), hA, fun K u κ hK hκ hκ1 hu hu0 hm ↦ ?_⟩
  obtain ⟨u', hu'm, hu'0, hu', hsub⟩ := exists_measurable_ae_eq hu hu0
  obtain ⟨z, hz, hz12, hzu⟩ := h1 K u' κ (hK.mono (by linarith)) hκ hκ1
    (hsub.mono (ball_subset_ball (by linarith))) hu'0 hu'm (hm.trans_eq (measure_congr
      (hu'.mono fun z hz ↦ by change _ ∧ _ ↔ _ ∧ _; rw [hz])))
  obtain ⟨hK', hsub'⟩ := hsub.neg_comp_scaleMap hs hs1 hLam hK hz12 hr hr1 hR₂.le (by linarith)
  have h3 := h2 _ (u' ∘ scaleMap s z r) _ hK' (by positivity) hsub' (ae_of_all _ fun y ↦ hu'0 _) hzu
  filter_upwards [ae_restrict_of_comp_scaleMap (P := fun y ↦ _ ≤ u' y) hr (hV z hz hz12) h3,
    ae_restrict_of_ae hu'] with y h h'
  rw [h']
  linarith [min_le_left θ (1 / 2), mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hκ
    (Real.rpow_le_one hr.le hr1 (by positivity : 0 ≤ 2 * s))) hA.le]

end EllipticRegularity.Kinetic.Nonlocal
