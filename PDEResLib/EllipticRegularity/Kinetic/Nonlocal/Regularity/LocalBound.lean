import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Truncation
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.Gain

/-!
# Local boundedness of subsolutions with jumps

## Main results

* `exists_ae_le_half`: the De Giorgi iteration. A subsolution that is at most `1` for all velocities
  and has a small integral is at most `1/2` in a smaller ball.
* `exists_eLpNorm_levelTruncation_sub_le`: the gain of integrability for truncations.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R κ : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {ζ f h g : Phase d → ℝ} {N : ℝ}

/-- The second differences of a test function in the velocity variable. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.exists_abs_velocitySecondDiff_le
    {U : Set (Phase d)} (hζ : IsTest U ζ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z w, |velocitySecondDiff ζ z w| ≤ N * min 1 (‖w‖ ^ 2) := by
  obtain ⟨M, hM⟩ := hζ.contDiff.continuous.bounded_above_of_compact_support hζ.hasCompactSupport
  obtain ⟨N, hN, h⟩ := exists_abs_velocitySecondDiff_le_min (hζ.contDiff.of_le (by simp)) hM
    (hζ.hasCompactSupport.isCompact.cthickening (r := 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨N + 2 * M, by positivity, fun z w ↦ ?_⟩
  by_cases hz : z ∈ cthickening 1 (tsupport ζ)
  · exact (h z hz w).trans (by gcongr; linarith)
  have h0 (y : Phase d) (hy : dist z y ≤ 1) : ζ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (mem_cthickening_of_dist_le z y 1 _ h hy)
  rw [velocitySecondDiff, h0 z (by simp), mul_zero, sub_zero]
  rcases le_total 1 ‖w‖ with hw | hw
  · rw [min_eq_left (one_le_pow₀ hw), mul_one]
    exact (abs_add_le _ _).trans ((add_le_add (hM _) (hM _)).trans (by linarith))
  · rw [h0 _ (by simpa [norm_jump] using hw), h0 _ (by simpa [norm_jump] using hw), add_zero,
      abs_zero]
    positivity

/-- The excess over the averages is the function itself, if the curves leave the support. -/
private theorem max_sub_trajectoryAverage_eq {ϱ : ℝ} (hϱ : 4 ≤ ϱ ^ (2 * s)) (h0 : ∀ z, 0 ≤ g z)
    (hg : ∀ z ∉ ball 0 2, g z = 0) (z : Phase d) :
    max (g z - trajectoryAverage s ϱ g z) 0 = g z := by
  by_cases hz : z ∈ ball 0 2
  · have h1 : trajectoryAverage s ϱ g z = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun m ↦ ?_)
      refine mul_eq_zero_of_right _ (hg _ fun h ↦ ?_)
      have h2 := (norm_fst_le _).trans_lt (mem_ball_zero_iff.1 h)
      have h3 := (norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hz)
      simp only [kmul, trajectory, Real.norm_eq_abs, abs_lt] at h2 h3
      linarith
    rw [h1, sub_zero, max_eq_left (h0 z)]
  · rw [hg z hz, zero_sub, max_eq_right (neg_nonpos.2 (trajectoryAverage_nonneg h0 ϱ z))]

/-- The truncation `(f - κ - 1 + ζ)₊` with a cutoff `ζ`. It vanishes outside the support of `ζ` if
`f ≤ κ + 1`, and is equal to `(f - κ)₊` where `ζ = 1`. -/
def levelTruncation (ζ f : Phase d → ℝ) (κ : ℝ) : Phase d → ℝ :=
  (tsupport ζ).indicator fun z ↦ max (f z - (κ + 1 - ζ z)) 0

/-- The superlevel sets of the truncations. -/
theorem levelTruncation_pos_iff {z : Phase d} :
    0 < levelTruncation ζ f κ z ↔ z ∈ tsupport ζ ∧ κ + 1 - ζ z < f z := by
  by_cases hz : z ∈ tsupport ζ <;> simp [levelTruncation, hz]

/-- The barriers `κ + 1 - ζ` are regular, with bounds that do not depend on the level. -/
private theorem exists_jumpOperator_sub_transport_le (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hζ : IsTest (ball 0 N) ζ) : ∃ A M : ℝ, 0 ≤ A ∧
      (∀ κ z w, |velocitySecondDiff (fun z ↦ κ + 1 - ζ z) z w| ≤ M * min 1 (‖w‖ ^ 2)) ∧
      ∀ (lam R κ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ), IsJumpKernel s lam Lam R K →
      ∀ z ∈ velocityBall d R, jumpOperator K (fun z ↦ κ + 1 - ζ z) z -
        transport (fun z ↦ κ + 1 - ζ z) z ≤ A := by
  obtain ⟨M, hN0, hN⟩ := hζ.exists_abs_velocitySecondDiff_le
  obtain ⟨C, hC0, hC⟩ := IsJumpKernel.exists_abs_jumpOperator_le hs hs1 hLam
  obtain ⟨T, hT⟩ := hζ.transport.contDiff.continuous.bounded_above_of_compact_support
    hζ.transport.hasCompactSupport
  have hN' (κ z w) : |velocitySecondDiff (fun z ↦ κ + 1 - ζ z) z w| ≤ M * min 1 (‖w‖ ^ 2) := by
    convert hN z w using 1
    rw [← abs_neg, velocitySecondDiff, velocitySecondDiff]
    ring_nf
  refine ⟨C * M + T, M, add_nonneg (by positivity) ((norm_nonneg _).trans (hT 0)), hN',
    fun lam R κ K hK z hz ↦ ?_⟩
  have h1 := abs_le.1 (hC hK _ z M hz hN0 (.of_forall (hN' κ z)))
  have h2 := abs_le.1 (hT z)
  have h3 : transport (fun z ↦ κ + 1 - ζ z) z = -transport ζ z := by
    simp [transport, fderiv_const_sub]
  linarith

/-- The truncations are subsolutions with a source that does not depend on the level. -/
private theorem exists_isJumpSub_levelTruncation (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hζ : IsTest (ball 0 N) ζ) (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) : ∃ A : ℝ, 1 ≤ A ∧
      ∀ (lam R κ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f h : Phase d → ℝ),
      IsJumpKernel s lam Lam R K → N ≤ R → IsJumpSub s K (ball 0 N) f h → (∀ᵐ z, f z ≤ κ + 1) →
      (∀ᵐ z ∂volume.restrict (ball 0 N), h z ≤ 1) →
      IsJumpSub s K (velocityBall d R) (levelTruncation ζ f κ)
        ({z | 0 < levelTruncation ζ f κ z}.indicator fun _ ↦ A) := by
  obtain ⟨A, M, hA, hN, hAz⟩ := exists_jumpOperator_sub_transport_le hs hs1 hLam hζ
  refine ⟨1 + A, by linarith, fun lam R κ K f h hK hR hf hf1 hh ↦ ?_⟩
  have hBR := ball_subset_velocityBall (d := d) hR
  have h1 := hf.truncation hs hs1 hLam hK isOpen_ball hBR
    (contDiff_const.sub (hζ.contDiff.of_le (by simp))) (φ := fun z ↦ κ + 1 - ζ z) (M := |κ| + 1)
    (fun z ↦ abs_le.2 ⟨by linarith [(hζ1 z).2, neg_abs_le κ], by
      linarith [(hζ1 z).1, le_abs_self κ]⟩) (hN κ)
    hζ.hasCompactSupport hζ.tsupport_subset (hf1.mono fun z hz h ↦ by
      rw [image_eq_zero_of_notMem_tsupport h, sub_zero]; exact hz)
  have hS := nullMeasurableSet_pos h1.energy.aestronglyMeasurable
  have e : {z | 0 < levelTruncation ζ f κ z} = tsupport ζ ∩ {z | κ + 1 - ζ z < f z} :=
    Set.ext fun _ ↦ levelTruncation_pos_iff
  refine h1.mono_source (fun k _ hk ↦ ?_) (ae_restrict_of_ae ?_)
  · have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hk.measure_lt_top.ne
    exact MemLp.indicator (hS.mono Measure.restrict_le_self) (memLp_const _)
  · rw [e]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hh] with z hz
    refine indicator_le_indicator' fun h ↦ ?_
    have hz2 := hζ.tsupport_subset (And.left h)
    linarith [hz hz2, hAz lam R κ K hK z (hBR hz2)]

/-- **Chebyshev's inequality** for real measures. -/
private theorem measureReal_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {u : X → ℝ} {p δ B : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hB : 0 ≤ B)
    (h : eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) (hS : ∀ x ∈ S, δ ≤ u x) :
    μ.real S ≤ δ ^ (-p) * B ^ p := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun x hx ↦ ?_).trans
    ((meas_ge_le_mul_pow_eLpNorm_eNorm μ (f := u) (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hδ).ne'
        (absurd · ENNReal.ofReal_ne_top)).trans ?_))
  · exact (ENNReal.ofReal_le_ofReal ((hS x hx).trans (le_abs_self _))).trans_eq
      (Real.eNorm_eq_ofReal_abs _).symm
  · rw [ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_mul (by positivity), Real.rpow_neg_eq_inv_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hB hp.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
        hp.le, ENNReal.ofReal_inv_of_pos hδ]
    gcongr

/-- The superlevel sets of the truncations have finite measure. -/
private theorem measure_levelTruncation_ne_top (hζ : HasCompactSupport ζ) :
    volume {z | 0 < levelTruncation ζ f κ z} ≠ ⊤ :=
  ((measure_mono fun _ hz ↦ (levelTruncation_pos_iff.1 hz).1).trans_lt
    hζ.isCompact.measure_lt_top).ne

/-- The truncations of functions that are at most `κ + 1` have values between zero and one. -/
theorem levelTruncation_mem (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) {z : Phase d} (hz : f z ≤ κ + 1) :
    0 ≤ levelTruncation ζ f κ z ∧ levelTruncation ζ f κ z ≤ 1 :=
  ⟨indicator_nonneg (fun _ _ ↦ le_max_right _ _) z, indicator_apply_le'
    (fun _ ↦ max_le (by linarith [(hζ1 z).2]) zero_le_one) fun _ ↦ zero_le_one⟩

/-- There are radii for which the curves leave the ball `B₂`. -/
private theorem exists_radius (hs : 0 < s) : ∃ ϱ : ℝ, 2 ≤ ϱ ∧ 4 ≤ ϱ ^ (2 * s) :=
  ⟨max 2 (4 ^ (2 * s)⁻¹), le_max_left _ _,
    (Real.rpow_inv_rpow (by norm_num) (by positivity)).symm.trans_le
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity))⟩

/-- **The energy of the truncations** and of their sources in terms of the superlevel sets. -/
private theorem exists_velocityNorm_levelTruncation_le (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hζ : IsTest (ball 0 N) ζ) (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) :
    ∃ A B : ℝ, 0 < B ∧
      ∀ (R κ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f h : Phase d → ℝ),
      IsJumpKernel s lam Lam R K → N ≤ R → IsJumpSub s K (ball 0 N) f h → (∀ᵐ z, f z ≤ κ + 1) →
      (∀ᵐ z ∂volume.restrict (ball 0 N), h z ≤ 1) →
      let F := {z | 0 < levelTruncation ζ f κ z}.indicator fun _ ↦ A
      IsJumpSub s K (velocityBall d R) (levelTruncation ζ f κ) F ∧
        velocityNorm s (levelTruncation ζ f κ) + eLpNorm F 2 volume ≤
          ENNReal.ofReal B * volume {z | 0 < levelTruncation ζ f κ z} ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hsub⟩ := exists_isJumpSub_levelTruncation hs hs1 hLam hζ hζ1
  obtain ⟨C, hC, hen⟩ := IsJumpSub.exists_velocityNorm_le hs hs1 hlam hLam
  refine ⟨A, C * √A + A, by positivity, fun R κ K f h hK hR hf hf1 hh ↦ ?_⟩
  have h1 := hsub lam R κ K f h hK hR hf hf1 hh
  have h2 := hen hK h1 hζ.hasCompactSupport (hζ.tsupport_subset.trans (ball_subset_velocityBall hR))
    (hf1.mono fun _ ↦ levelTruncation_mem hζ1) (fun z hz ↦ indicator_of_notMem hz _) hA
    (.of_forall fun z ↦ indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ by linarith)
  have h3 := eLpNorm_indicator_const_le A 2 (nullMeasurableSet_pos h1.energy.aestronglyMeasurable)
  rw [Real.eNorm_of_nonneg (by linarith), ENNReal.toReal_ofNat] at h3
  refine ⟨h1, (add_le_add h2 h3).trans_eq ?_⟩
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by linarith)]

/-- **The gain of integrability for the truncations**: the excess over the averages at scale `ϱ` in
terms of the superlevel sets. -/
theorem exists_eLpNorm_levelTruncation_sub_le (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) {M : ℝ} (hN : 0 < N) (hNM : N ≤ M) (hζ : IsTest (ball 0 N) ζ)
    (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) :
    ∃ p γ B : ℝ, 2 < p ∧ 0 < γ ∧ 0 < B ∧
      ∀ (R κ ϱ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f h : Phase d → ℝ),
      IsJumpKernel s lam Lam R K → 5 * M < R → IsJumpSub s K (ball 0 N) f h →
      (∀ᵐ z, f z ≤ κ + 1) → (∀ᵐ z ∂volume.restrict (ball 0 N), h z ≤ 1) → 0 < ϱ → ϱ ≤ M →
      let g := levelTruncation ζ f κ
      eLpNorm (fun z ↦ max (g z - trajectoryAverage s ϱ g z) 0) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (B * ϱ ^ γ) * volume {z | 0 < g z} ^ (1 / 2 : ℝ) := by
  obtain ⟨p, γ, hp, hγ, hgain⟩ := exists_eLpNorm_sub_trajectoryAverage_le d hs hs1
  obtain ⟨A, B, hB, hen⟩ := exists_velocityNorm_levelTruncation_le hs hs1 hlam hLam hζ hζ1
  obtain ⟨C, hC, hg⟩ := hgain M Lam (hN.trans_le hNM) hLam
  refine ⟨p, γ, C * B, hp, hγ, by positivity, fun R κ ϱ K f h hK hR hf hf1 hh hϱ hϱM ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hen R κ K f h hK (by linarith) hf hf1 hh
  have hk : tsupport ζ ⊆ closedBall 0 M :=
    hζ.tsupport_subset.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hNM))
  intro g
  rw [mul_right_comm, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact (hg lam R ϱ K _ _ hK h1 (fun z ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) z)
    (fun z hz ↦ indicator_of_notMem (fun h ↦ hz (hk h)) _)
    (fun z hz ↦ indicator_of_notMem (fun h ↦ hz (hk (levelTruncation_pos_iff.1 h).1)) _) hϱ hϱM
      (by linarith)).trans (mul_le_mul_right h2 _)

/-- The gain of integrability at a scale for which the curves leave the support. -/
private theorem exists_eLpNorm_levelTruncation_le (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hζ : IsTest (ball 0 2) ζ) (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) :
    ∃ R p B : ℝ, 2 ≤ R ∧ 2 < p ∧ 0 < B ∧
      ∀ (κ : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f h : Phase d → ℝ),
      IsJumpKernel s lam Lam R K → IsJumpSub s K (ball 0 2) f h → (∀ᵐ z, f z ≤ κ + 1) →
      (∀ᵐ z ∂volume.restrict (ball 0 2), h z ≤ 1) →
      eLpNorm (levelTruncation ζ f κ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * volume {z | 0 < levelTruncation ζ f κ z} ^ (1 / 2 : ℝ) := by
  obtain ⟨ϱ, hϱ2, hϱ⟩ := exists_radius hs
  have hϱ0 : 0 < ϱ := by linarith
  obtain ⟨p, γ, B, hp, -, hB, hg⟩ :=
    exists_eLpNorm_levelTruncation_sub_le hs hs1 hlam hLam two_pos hϱ2 hζ hζ1
  refine ⟨6 * ϱ, p, B * ϱ ^ γ, by linarith, hp, by positivity, fun κ K f h hK hf hf1 hh ↦ ?_⟩
  have h1 := hg _ κ ϱ K f h hK (by linarith) hf hf1 hh hϱ0 le_rfl
  dsimp only at h1
  rwa [funext (max_sub_trajectoryAverage_eq (g := levelTruncation ζ f κ) hϱ
    (fun z ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) z)
    fun z hz ↦ indicator_of_notMem (fun h ↦ hz (hζ.tsupport_subset h)) _)] at h1

/-- **The recurrence** for the measures of the superlevel sets. -/
private theorem measureReal_levelTruncation_le (hζ : HasCompactSupport ζ) {p B κ' : ℝ} (hp : 2 < p)
    (hB : 0 ≤ B) (hκ : κ < κ') (h : eLpNorm (levelTruncation ζ f κ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal B * volume {z | 0 < levelTruncation ζ f κ z} ^ (1 / 2 : ℝ)) :
    volume.real {z | 0 < levelTruncation ζ f κ' z} ≤
      B ^ p * (κ' - κ) ^ (-p) * volume.real {z | 0 < levelTruncation ζ f κ z} ^ (p / 2) := by
  set m := volume.real {z | 0 < levelTruncation ζ f κ z}
  have hm : 0 ≤ m := measureReal_nonneg
  rw [← ofReal_measureReal (measure_levelTruncation_ne_top hζ), ENNReal.ofReal_rpow_of_nonneg
    hm (by positivity), ← ENNReal.ofReal_mul hB] at h
  refine (measureReal_le_of_eLpNorm_le (by linarith) (sub_pos.2 hκ) (by positivity) h
    fun z hz ↦ ?_).trans_eq ?_
  · obtain ⟨h1, h2⟩ := levelTruncation_pos_iff.1 hz
    rw [levelTruncation, indicator_of_mem h1]
    exact le_max_of_le_left (by linarith)
  · rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hm, one_div_mul_eq_div]
    ring

/-- The superlevel set at the first level is small if `f₊` is small in `L²`. -/
private theorem measureReal_levelTruncation_le_of_eLpNorm_le (hζ : IsTest (ball 0 2) ζ)
    (hζ1 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (hf : eLpNorm (fun z ↦ max (f z) 0) 2
      (volume.restrict (ball 0 2)) ≤ ENNReal.ofReal (√θ / 4)) :
    volume.real {z | 0 < levelTruncation ζ f (1 / 4) z} ≤ θ := by
  have h := measureReal_le_of_eLpNorm_le (S := {z | 0 < levelTruncation ζ f (1 / 4) z})
    (u := fun z ↦ max (f z) 0) (p := 2) (δ := 1 / 4) (B := √θ / 4) (by norm_num) (by norm_num)
    (by positivity) (by simpa using hf)
    fun z hz ↦ le_max_of_le_left (by linarith [(levelTruncation_pos_iff.1 hz).2, (hζ1 z).2])
  rw [Measure.real, Measure.restrict_eq_self _ fun z hz ↦
    hζ.tsupport_subset (levelTruncation_pos_iff.1 hz).1] at h
  refine h.trans_eq ?_
  norm_num [Real.rpow_neg, div_pow, Real.sq_sqrt hθ]
  ring

/-- If a superlevel set is a null set, then `f` is bounded by the level where `ζ = 1`. -/
private theorem ae_le_of_measureReal_levelTruncation_eq_zero (hζ : HasCompactSupport ζ)
    (h : volume.real {z | 0 < levelTruncation ζ f κ z} = 0) : ∀ᵐ z, ζ z = 1 → f z ≤ κ := by
  rw [measureReal_eq_zero_iff (measure_levelTruncation_ne_top hζ)] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz hz1
  by_contra hcon
  exact hz (levelTruncation_pos_iff.2 ⟨subset_tsupport _ (by simp [hz1]), by linarith⟩)

/-- **The iteration over the levels**: if the superlevel set at the first level is small, then the
one at the level `1/2` is a null set. -/
private theorem exists_measureReal_levelTruncation_eq_zero {p B : ℝ} (hp : 2 < p) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ ζ f : Phase d → ℝ, HasCompactSupport ζ →
      (∀ κ, 0 ≤ κ → eLpNorm (levelTruncation ζ f κ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal B * volume {z | 0 < levelTruncation ζ f κ z} ^ (1 / 2 : ℝ)) →
      volume.real {z | 0 < levelTruncation ζ f (1 / 4) z} ≤ θ →
      volume.real {z | 0 < levelTruncation ζ f (1 / 2) z} = 0 := by
  obtain ⟨C, hC, hlev⟩ := exists_eq_zero_of_level_radius_of_le (C := B ^ p) (γ := 0) (β := p)
    (ε := p / 2 - 1) (by positivity) le_rfl (by linarith) (by linarith)
  have hq : 0 < (p / 2 - 1) / p := div_pos (by linarith) (by linarith)
  obtain ⟨θ, hθ, -, hθC⟩ := exists_mul_rpow_le_of_pos hq C (ε := 1 / 4) (by norm_num) one_pos
  refine ⟨θ, hθ, fun ζ f hζ hg h1 ↦ ?_⟩
  have h2 := hlev (fun κ _ ↦ volume.real {z | 0 < levelTruncation ζ f κ z}) (1 / 4) 1 (1 / 4)
    one_pos (by norm_num) (fun _ _ ↦ measureReal_nonneg) (fun _ κ κ' hκ ↦ measureReal_mono
      (fun z hz ↦ ?_) (measure_levelTruncation_ne_top hζ)) (fun _ _ _ _ ↦ le_rfl)
    (fun κ κ' _ _ hκ0 hκ _ _ _ _ ↦ by
      simpa using measureReal_levelTruncation_le hζ hp hB.le hκ (hg κ (by linarith))) ?_
  · rwa [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num] at h2
  · obtain ⟨h3, h4⟩ := levelTruncation_pos_iff.1 hz
    exact levelTruncation_pos_iff.2 ⟨h3, by linarith⟩
  · rw [neg_zero, zero_div, Real.one_rpow, mul_one]
    exact (by gcongr : _ ≤ C * θ ^ ((p / 2 - 1) / p)).trans hθC

/-- **Local boundedness**: if `f ≤ 1` everywhere, the source is at most `1`, and the `L²` norm of
`f₊` on `B₂` is small, then `f ≤ 1/2` on `B₁`. -/
theorem exists_ae_le_half (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) : ∃ R ε : ℝ, 2 ≤ R ∧ 0 < ε ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f h : Phase d → ℝ),
      IsJumpKernel s lam Lam R K → IsJumpSub s K (ball 0 2) f h → (∀ᵐ z, f z ≤ 1) →
      (∀ᵐ z ∂volume.restrict (ball 0 2), h z ≤ 1) →
      eLpNorm (fun z ↦ max (f z) 0) 2 (volume.restrict (ball 0 2)) ≤ ENNReal.ofReal ε →
      ∀ᵐ z ∂volume.restrict (ball 0 1), f z ≤ 1 / 2 := by
  obtain ⟨L, ζ, -, hL, -, hζ, hζ1, hζL⟩ := exists_isTest_eq_one
    (isCompact_closedBall (0 : Phase d) 1) isOpen_ball (closedBall_subset_ball one_lt_two)
  obtain ⟨R, p, B, hR, hp, hB, hg⟩ := exists_eLpNorm_levelTruncation_le hs hs1 hlam hLam hζ hζ1
  obtain ⟨θ, hθ, hlev⟩ := exists_measureReal_levelTruncation_eq_zero (d := d) hp hB
  refine ⟨R, √θ / 4, hR, by positivity, fun K f h hK hf hf1 hh hfε ↦ ?_⟩
  have h1 := hlev ζ f hζ.hasCompactSupport (fun κ hκ ↦ hg κ K f h hK hf
    (hf1.mono fun z hz ↦ by linarith) hh)
    (measureReal_levelTruncation_le_of_eLpNorm_le hζ hζ1 hθ.le hfε)
  refine (ae_restrict_iff' measurableSet_ball).2 ?_
  filter_upwards [ae_le_of_measureReal_levelTruncation_eq_zero hζ.hasCompactSupport h1] with z hz h2
  exact hz (hζL z (interior_subset (hL (ball_subset_closedBall h2))))

end EllipticRegularity.Kinetic.Nonlocal
