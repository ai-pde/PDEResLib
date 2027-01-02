import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Truncation
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.TrajectoryPairing
import PDEResLib.Toolkit.MeasureTheory.Lp.LpDualityRepresentation

/-!
# Gain of integrability for subsolutions with jumps

The subsolution inequality is tested with one smooth function `Ψ = ζ ∗ k`, where `k` is the density
of the points of the trajectories at all scales up to `ϱ`. By Young's inequality on the Galilean
group the energy norm of `Ψ` is bounded by a norm `‖ζ‖_{Lᵃ}` with `a < 2`. So only the boundedness
of the jump form on `L²_{t,x} Hˢ_v` is used. By duality the excess of `g` over its averages is in
`Lᵖ` with `p > 2`.

## Main results

* `exists_eLpNorm_sub_trajectoryAverage_le`: the gain of integrability.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {g F : Phase d → ℝ}

/-- **The excess tested with a smooth function**: the differential inequality for the dual and the
boundedness of the form. -/
theorem IsJumpSub.integral_mul_sub_trajectoryAverage_le (hs : 0 < s) (hs1 : s < 1)
    (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K)
    (hg : IsJumpSub s K (velocityBall d R) g F) (hgE : IsEnergyTest s (velocityBall d R) g)
    (hF : MemLp F 2 volume) {b ϱ : ℝ} (hϱ : b + 4 * ϱ ≤ R) {p q B : ℝ≥0∞} [p.HolderConjugate q]
    (hB : ∀ G : Phase d → ℝ, ContDiff ℝ ∞ G → eLpNorm (trajectoryError s ϱ G) p volume ≤
      B * eLpNorm (velocityQuotient s G) 2 volume) {ζ : Phase d → ℝ}
    (hζ : IsTest (velocityBall d b) ζ) (hζ0 : ∀ z, 0 ≤ ζ z)
    (hΨB : velocityNorm s (trajectoryDual s ϱ ζ) ≤ B * eLpNorm ζ q volume) :
    ENNReal.ofReal (∫ z, ζ z * (g z - trajectoryAverage s ϱ g z)) ≤
      B * ((1 + ENNReal.ofReal Lam) * (velocityNorm s g + eLpNorm F 2 volume)) *
        eLpNorm ζ q volume := by
  have hΨ := hζ.trajectoryDual hs hϱ
  have hΨE := hΨ.isEnergyTest hs hs1
  obtain ⟨M, hM⟩ := hg.energy.exists_bound
  have h1 := enorm_integral_mul_sub_add_le (q := q) hs ϱ hB hζ hgE
  have h2 := hg.le _ hΨ (trajectoryDual_nonneg hs hζ0)
  have h3 := neg_le_of_abs_le (hK.abs_jumpForm_le hs hs1 hLam hgE hM hΨE)
  have h4 := (le_abs_self _).trans (L2Convergence.abs_integral_mul_le hF
    (memLp_of_velocityNorm_ne_top hΨE.velocityNorm_ne_top))
  have f1 := hgE.velocityNorm_ne_top
  have f2 := hΨE.velocityNorm_ne_top
  have f3 := hF.eLpNorm_ne_top
  have f4 := (memLp_of_velocityNorm_ne_top f2).eLpNorm_ne_top
  set I := ∫ z, ζ z * (g z - trajectoryAverage s ϱ g z)
  set J := ∫ z, g z * transport (trajectoryDual s ϱ ζ) z
  refine (ENNReal.ofReal_le_of_le_toReal (b := ‖I + J‖ₑ + eLpNorm F 2 volume *
    eLpNorm (trajectoryDual s ϱ ζ) 2 volume + ENNReal.ofReal Lam * (velocityNorm s g *
      velocityNorm s (trajectoryDual s ϱ ζ))) ?_).trans ?_
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hLam, toReal_eNorm, Real.norm_eq_abs]
    linarith [le_abs_self (I + J)]
  · grw [h1, show eLpNorm (trajectoryDual s ϱ ζ) 2 volume ≤ _ from le_self_add.trans hΨB, hΨB]
    calc _ = B * (velocityNorm s g + eLpNorm F 2 volume + ENNReal.ofReal Lam * velocityNorm s g) *
          eLpNorm ζ q volume := by ring
      _ ≤ _ := by rw [add_mul, one_mul]; gcongr; exact le_self_add

/-- Bounds of the pairings of `w` with nonnegative test functions extend to the pairings of the
positive part of `w` with bounded functions. -/
private theorem ofReal_integral_mul_le {V k : Set (Phase d)} (hV : IsOpen V) (hk : IsCompact k)
    (hkV : k ⊆ V) {q B : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) (hB : B ≠ ⊤) {w f : Phase d → ℝ}
    (hw : MemLp w 2 volume) (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (h : ∀ ζ, IsTest V ζ → (∀ z, 0 ≤ ζ z) →
      ENNReal.ofReal (∫ z, ζ z * w z) ≤ B * eLpNorm ζ q volume) :
    ENNReal.ofReal (∫ z in k, |f z| * max (w z) 0) ≤ B * eLpNorm f q (volume.restrict k) := by
  let A := k ∩ {z | 0 < w z}
  let φ := A.indicator fun z ↦ ‖f z‖
  have hA : NullMeasurableSet A volume := hk.measurableSet.nullMeasurableSet.inter
    (nullMeasurableSet_lt aemeasurable_const hw.aestronglyMeasurable.aemeasurable)
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 (measure_inter_lt_top_of_left_ne_top hk.measure_lt_top.ne).ne
  have hφ (r) : MemLp φ r volume := (memLp_indicator_iff_restrict hA).2
    (MemLp.of_bound hf.aestronglyMeasurable M (.of_forall hM)).norm
  obtain ⟨G, hG, hl, -, hG0⟩ := exists_seq_isTest_tendsto hV hk hkV
    (memLp_one_iff_integrable.1 (hφ 1)) fun z hz ↦
      indicator_of_notMem (fun h : z ∈ A ↦ hz h.1) _
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (L2Convergence.tendsto_integral_mul
    (fun n ↦ (hG n).memLp 2) (fun _ ↦ hw) (hφ 2) hw (hl 2 one_le_two ENNReal.ofNat_ne_top (hφ 2))
      (by simp))
  have h2 := ENNReal.Tendsto.const_mul (a := B) ((hl q hq hq' (hφ q)).add_const
    (eLpNorm φ q volume)) (.inr hB)
  have h3 : ∫ z, φ z * w z = ∫ z in k, |f z| * max (w z) 0 := by
    rw [← integral_indicator hk.measurableSet]
    congr with z
    by_cases hz : z ∈ k <;> by_cases hw : 0 < w z <;>
      simp [φ, A, hz, hw, le_of_lt, le_of_not_gt]
  have h4 : eLpNorm φ q volume ≤ eLpNorm f q (volume.restrict k) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, eLpNorm_norm _ hf.aestronglyMeasurable]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)
  rw [zero_add] at h2
  rw [← h3]
  refine (le_of_tendsto_of_tendsto' h1 h2 fun n ↦ (h _ (hG n) (hG0 (fun z ↦ indicator_nonneg
    (fun _ _ ↦ norm_nonneg _) z) n)).trans (mul_le_mul_right ?_ B)).trans (mul_le_mul_right h4 B)
  simpa using eLpNorm_add_le (f := G n - φ) (g := φ) (μ := volume) hq

/-- **Duality**: the positive part of a function, with compact support in `V`, is bounded in `Lᵖ`
if the pairings of the function with nonnegative test functions are. -/
theorem eLpNorm_le_of_forall_integral_mul_le {V k : Set (Phase d)} (hV : IsOpen V)
    (hk : IsCompact k) (hkV : k ⊆ V) {p : ℝ} (hp : 1 < p) {q B : ℝ≥0∞}
    [hq : (ENNReal.ofReal p).HolderConjugate q] (hB : B ≠ ⊤) {w : Phase d → ℝ}
    (hw : MemLp w 2 volume) (h0 : ∀ z ∉ k, w z ≤ 0)
    (h : ∀ ζ, IsTest V ζ → (∀ z, 0 ≤ ζ z) →
      ENNReal.ofReal (∫ z, ζ z * w z) ≤ B * eLpNorm ζ q volume) :
    eLpNorm (fun z ↦ max (w z) 0) (ENNReal.ofReal p) volume ≤ B := by
  have hpq := ENNReal.HolderConjugate.toReal (p := ENNReal.ofReal p) (q := q)
    (by rwa [ENNReal.toReal_ofReal (by linarith)])
  have : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk.measure_lt_top⟩
  have hE : AEStronglyMeasurable (fun z ↦ max (w z) 0) volume :=
    hw.aestronglyMeasurable.sup aestronglyMeasurable_const
  have hE' := ae_restrict_of_ae (s := k) hE.ae_eq_mk
  rw [← eLpNorm_restrict_eq_of_support_subset hE fun z hz ↦
    by_contra fun h ↦ hz (max_eq_right (h0 z h)), eLpNorm_congr_ae hE']
  refine (LpDuality.eLpNorm_le_of_forall_integral_mul_le (p := q) hpq.symm.lt
    hE.stronglyMeasurable_mk.measurable
      (((hw.restrict k).integrable one_le_two).pos_part.congr hE') ENNReal.toReal_nonneg
        fun f hf ⟨M, hM⟩ ↦ ?_).trans ENNReal.ofReal_toReal_le
  have hfq : MemLp f q (volume.restrict k) := .of_bound hf.aestronglyMeasurable M (.of_forall hM)
  rw [← ENNReal.toReal_mul, ← ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top hB hfq.eLpNorm_ne_top)]
  refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (hE'.mono fun z hz ↦ ?_)))).trans (ofReal_integral_mul_le hV hk hkV
      (ENNReal.HolderConjugate.one_le q (ENNReal.ofReal p)) (by rintro rfl; simpa using
        hpq.symm.pos) hB hw hf hM h)
  simp only [← hz, abs_mul, abs_of_nonneg (le_max_right (w z) 0)]

/-- **Gain of integrability**: for a nonnegative subsolution `g` with compact support, the excess
over the averages at scale `ϱ` is bounded in `Lᵖ`, `p > 2`, by a power of `ϱ` times the energy. -/
theorem exists_eLpNorm_sub_trajectoryAverage_le (d : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ p γ : ℝ, 2 < p ∧ 0 < γ ∧ ∀ N Lam : ℝ, 0 < N → 0 ≤ Lam → ∃ C : ℝ, 0 < C ∧
      ∀ (lam R ϱ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (g F : Phase d → ℝ),
      IsJumpKernel s lam Lam R K → IsJumpSub s K (velocityBall d R) g F → (∀ z, 0 ≤ g z) →
      (∀ z ∉ closedBall 0 N, g z = 0) → (∀ z ∉ closedBall 0 N, F z = 0) → 0 < ϱ → ϱ ≤ N →
      N + 4 * ϱ < R →
      eLpNorm (fun z ↦ max (g z - trajectoryAverage s ϱ g z) 0) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * ϱ ^ γ) * (velocityNorm s g + eLpNorm F 2 volume) := by
  obtain ⟨p, γ, hp, hγ, h⟩ := exists_trajectoryDual_bounds d hs hs1
  refine ⟨p, γ, hp, hγ, fun N Lam hN hLam ↦ ?_⟩
  obtain ⟨C, hC, hC'⟩ := h N hN
  refine ⟨C * (1 + Lam), by positivity, fun lam R ϱ K g F hK hg hg0 hgN hFN hϱ hϱN hR ↦ ?_⟩
  obtain ⟨hΨ, hG⟩ := hC' ϱ hϱ hϱN
  have hsub {b : ℝ} (hb : N < b) : closedBall (0 : Phase d) N ⊆ velocityBall d b :=
    (closedBall_subset_ball hb).trans (ball_subset_velocityBall le_rfl)
  have hk := isCompact_closedBall (0 : Phase d) N
  have hgE := hg.energy.isEnergyTest isOpen_velocityBall hk (hsub (by linarith)) hgN
  have hF := PDEResLib.memLp_of_forall_notMem_eq_zero measurableSet_closedBall
    (hg.memLp_source _ (hsub (by linarith)) hk) hFN
  have := ENNReal.HolderConjugate.conjExponent (ENNReal.one_le_ofReal.2 (by linarith : 1 ≤ p))
  have hg2 := memLp_of_velocityNorm_ne_top hgE.velocityNorm_ne_top
  have havg := trajectoryAverage_nonneg (s := s) hg0 ϱ
  rw [show C * (1 + Lam) * ϱ ^ γ = C * ϱ ^ γ * (1 + Lam) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hLam,
    ENNReal.ofReal_one, mul_assoc]
  refine eLpNorm_le_of_forall_integral_mul_le (q := (ENNReal.ofReal p).conjExponent)
    (isOpen_velocityBall (R := R - 4 * ϱ)) hk (hsub (by linarith)) (by linarith) ?_
    (hg2.sub (memLp_trajectoryAverage hg2 ϱ)) (fun z hz ↦ ?_) fun ζ hζ hζ0 ↦ ?_
  · have h1 := hgE.velocityNorm_ne_top
    have h2 := hF.eLpNorm_ne_top
    finiteness
  · simpa [hgN z hz] using havg z
  · exact hg.integral_mul_sub_trajectoryAverage_le hs hs1 hLam hK hgE hF (by linarith) hG hζ hζ0
      (hΨ _ _ ζ inferInstance hζ)

end EllipticRegularity.Kinetic.Nonlocal
