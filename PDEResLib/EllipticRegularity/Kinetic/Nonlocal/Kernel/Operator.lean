import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.VelocityEnergy

/-!
# Jump operators in the velocity variable

The operator `L f(z) = ½ ∫ (f(t, x, v + w) + f(t, x, v - w) - 2 f(t, x, v)) K(z, w) dw` for a kernel
`K(z, ·)` that is symmetric in the jump `w`. No pointwise bound of the kernel is assumed, and no
symmetry under the exchange of `v` and `v + w`.

## Main definitions

* `jumpOperator K f`: the operator.
* `IsJumpKernel s lam Lam R K`: the assumptions on the kernel for velocities in `B_R`.

## Main results

* `IsJumpKernel.lintegral_sq_mul_le`: the second moment of small jumps.
* `IsJumpKernel.exists_abs_jumpOperator_le`: `L f` is bounded if `f` and its second differences are.
* `IsJumpKernel.tendsto_jumpOperator`: pointwise convergence of `L fₙ`.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Jumps are continuous functions of a parameter. -/
@[fun_prop]
theorem _root_.Continuous.jump {X : Type*} [TopologicalSpace X] {g : X → EuclideanSpace ℝ (Fin d)}
    (hg : Continuous g) : Continuous fun x ↦ jump (g x) := by
  unfold Nonlocal.jump; fun_prop

/-- Jumps are measurable functions of a parameter. -/
@[fun_prop]
theorem _root_.Measurable.jump {X : Type*} [MeasurableSpace X] {g : X → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable g) : Measurable fun x ↦ jump (g x) := by
  unfold Nonlocal.jump; fun_prop

/-- The opposite jump. -/
theorem jump_neg (w : EuclideanSpace ℝ (Fin d)) : jump (-w) = -jump w := by simp [jump]

/-- The length of a jump. -/
theorem norm_jump (w : EuclideanSpace ℝ (Fin d)) : ‖jump w‖ = ‖w‖ := by
  simp [jump, Prod.norm_def]

/-- The second difference `f(t, x, v + w) + f(t, x, v - w) - 2 f(t, x, v)`. -/
def velocitySecondDiff (f : Phase d → ℝ) (z : Phase d) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (z + jump w) + f (z - jump w) - 2 * f z

/-- The jump operator `½ ∫ (f(t, x, v + w) + f(t, x, v - w) - 2 f(t, x, v)) K(z, w) dw`. -/
def jumpOperator (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (f : Phase d → ℝ) (z : Phase d) :
    ℝ :=
  1 / 2 * ∫ w, velocitySecondDiff f z w * K z w

/-- The points with velocity in the ball `B_R`. -/
def velocityBall (d : ℕ) (R : ℝ) : Set (Phase d) := {z | ‖z.2.2‖ < R}

/-- The velocities of the points of a ball. -/
theorem ball_subset_velocityBall {d : ℕ} {r R : ℝ} (hr : r ≤ R) :
    ball (0 : Phase d) r ⊆ velocityBall d R := fun z hz ↦
  ((norm_snd_le z.2).trans (norm_snd_le z)).trans_lt ((mem_ball_zero_iff.1 hz).trans_le hr)

/-- The set of velocities in a ball is open. -/
theorem isOpen_velocityBall : IsOpen (velocityBall d R) :=
  isOpen_lt (by fun_prop) continuous_const

/-- **Jump kernels of order `2s`** on the velocities in `B_R`. `K z w` is the density of the jump
from `z = (t, x, v)` to `(t, x, v + w)`. -/
structure IsJumpKernel (s lam Lam R : ℝ) (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The kernel is measurable. -/
  measurable : Measurable (uncurry K)
  /-- The kernel is nonnegative. -/
  nonneg : ∀ z w, 0 ≤ K z w
  /-- The kernel is symmetric in the jump. -/
  symm : ∀ z w, K z (-w) = K z w
  /-- The mass of the jumps of length at least `r` is at most `Lam r⁻²ˢ`. -/
  tail_le : ∀ z ∈ velocityBall d R, ∀ r, 0 < r →
    ∫⁻ w in {w | r ≤ ‖w‖}, ENNReal.ofReal (K z w) ≤ ENNReal.ofReal (Lam * r ^ (-2 * s))
  /-- The quadratic form controls the fractional seminorm. -/
  coercive : ∀ φ, IsTest (velocityBall d R) φ →
    lam * (eLpNorm (velocityQuotient s φ) 2 volume).toReal ^ 2 ≤
      -(∫ z, jumpOperator K φ z * φ z) + Lam * (eLpNorm φ 2 volume).toReal ^ 2
  /-- The bilinear form is bounded. -/
  bounded : ∀ φ ψ, IsTest (velocityBall d R) φ → IsTest (velocityBall d R) ψ →
    |∫ z, jumpOperator K φ z * ψ z| ≤
      Lam * ((velocityNorm s φ).toReal * (velocityNorm s ψ).toReal)
  /-- Jumps in every direction are possible. -/
  nondegenerate : ∀ z ∈ velocityBall d R, ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 →
    ∀ r, 0 < r → r ≤ R → lam * r ^ (2 - 2 * s) ≤
      ∫ w in ball 0 r, max (inner ℝ w e) 0 ^ 2 * K z w

/-- The assumptions hold on smaller balls. -/
theorem IsJumpKernel.mono (hK : IsJumpKernel s lam Lam R K) {R' : ℝ} (h : R' ≤ R) :
    IsJumpKernel s lam Lam R' K := by
  have hs : velocityBall d R' ⊆ velocityBall d R := fun _ hz ↦ lt_of_lt_of_le hz h
  exact ⟨hK.measurable, hK.nonneg, hK.symm, fun z hz ↦ hK.tail_le z (hs hz),
    fun φ hφ ↦ hK.coercive φ (hφ.mono hs),
    fun φ ψ hφ hψ ↦ hK.bounded φ ψ (hφ.mono hs) (hψ.mono hs),
    fun z hz e he r h0 hr ↦ hK.nondegenerate z (hs hz) e he r h0 (hr.trans h)⟩

/-- The jumps of length at least `r` have finite mass. -/
theorem IsJumpKernel.integrableOn_le_norm (hK : IsJumpKernel s lam Lam R K) {z : Phase d}
    (hz : z ∈ velocityBall d R) {r : ℝ} (hr : 0 < r) : IntegrableOn (K z) {w | r ≤ ‖w‖} :=
  ⟨hK.measurable.of_uncurry_left.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall (hK.nonneg z))).2 ((hK.tail_le z hz r hr).trans_lt ENNReal.ofReal_lt_top)⟩

/-- A bound of a factor gives a bound of the product with the kernel. -/
theorem IsJumpKernel.norm_mul_le (hK : IsJumpKernel s lam Lam R K) {z : Phase d}
    {w : EuclideanSpace ℝ (Fin d)} {a b c : ℝ} (h : |a| ≤ b * c) :
    ‖a * K z w‖ ≤ b * (c * K z w) := by
  rw [norm_mul, Real.norm_of_nonneg (hK.nonneg z w), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (hK.nonneg z w)

/-- The integral of a power over `(0, r]`. -/
private theorem lintegral_Ioc_rpow {a r : ℝ} (ha : -1 < a) (hr : 0 ≤ r) :
    ∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (r ^ (a + 1) / (a + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).1
      (intervalIntegral.intervalIntegrable_rpow' ha))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg ht.1.le a),
    ← intervalIntegral.integral_of_le hr, integral_rpow (.inl ha),
    Real.zero_rpow (by linarith), sub_zero]

/-- The mass of the jumps whose length is between `t` and `r`, with the weight `t`. -/
private theorem IsJumpKernel.withDensity_mul_le (hK : IsJumpKernel s lam Lam R K) {z : Phase d}
    (hz : z ∈ velocityBall d R) {r t : ℝ} (ht : 0 < t) :
    (volume.restrict (ball 0 r)).withDensity (fun w ↦ ENNReal.ofReal (K z w)) {w | t ≤ ‖w‖} *
      ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤
        (Ioc 0 r).indicator (fun t ↦ ENNReal.ofReal (Lam * t ^ (1 - 2 * s))) t := by
  have hT : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | t ≤ ‖w‖} :=
    measurableSet_le measurable_const measurable_norm
  rw [withDensity_apply _ hT, Measure.restrict_restrict hT]
  by_cases htr : t ≤ r
  · have ht' : t ^ (1 - 2 * s) = t ^ (-2 * s) * t ^ ((2 : ℝ) - 1) := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [indicator_of_mem (mem_Ioc.2 ⟨ht, htr⟩), ht', ← mul_assoc,
      ENNReal.ofReal_mul' (by positivity)]
    gcongr
    exact (lintegral_mono_set inter_subset_left).trans (hK.tail_le z hz t ht)
  · rw [show {w : EuclideanSpace ℝ (Fin d) | t ≤ ‖w‖} ∩ ball 0 r = ∅ from
      eq_empty_of_forall_notMem fun w hw ↦ htr (hw.1.out.trans (mem_ball_zero_iff.1 hw.2).le)]
    simp

/-- The second moment of the jumps of length less than `r` is at most `C Lam r²⁻²ˢ`. -/
theorem IsJumpKernel.lintegral_sq_mul_le (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ},
      0 ≤ Lam → IsJumpKernel s lam Lam R K → ∀ z ∈ velocityBall d R, ∀ r, 0 < r →
      ∫⁻ w in ball 0 r, ENNReal.ofReal (‖w‖ ^ 2 * K z w) ≤
        ENNReal.ofReal (C * Lam * r ^ (2 - 2 * s)) := by
  refine ⟨(1 - s)⁻¹, by simpa using hs1, fun {d lam Lam R K} hLam hK z hz r hr ↦ ?_⟩
  have hm : Measurable fun w ↦ ENNReal.ofReal (K z w) :=
    hK.measurable.of_uncurry_left.ennreal_ofReal
  have h := lintegral_rpow_eq_lintegral_meas_le_mul
    ((volume.restrict (ball 0 r)).withDensity fun w ↦ ENNReal.ofReal (K z w))
    (.of_forall fun w : EuclideanSpace ℝ (Fin d) ↦ norm_nonneg w) measurable_norm.aemeasurable
    two_pos
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)] at h
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hK.nonneg z _), Real.rpow_two] at h
  simp_rw [mul_comm (_ ^ 2)]
  calc _
    _ ≤ ENNReal.ofReal 2 * ∫⁻ t in Ioc 0 r, ENNReal.ofReal (Lam * t ^ (1 - 2 * s)) := by
      rw [h, ← lintegral_indicator measurableSet_Ioc]
      refine mul_le_mul_right ?_ _
      exact (setLIntegral_mono' measurableSet_Ioi fun t ht ↦
        hK.withDensity_mul_le hz ht).trans (setLIntegral_le_lintegral _ _)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hLam]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow (by linarith) hr.le,
        ← ENNReal.ofReal_mul hLam, ← ENNReal.ofReal_mul two_pos.le]
      congr 1
      have : 1 - s ≠ 0 := by linarith
      rw [show 1 - 2 * s + 1 = 2 - 2 * s by ring, show 2 - 2 * s = 2 * (1 - s) by ring]
      field_simp

/-- The function `min(1, |w|²)` is integrable with respect to the kernel, with a uniform bound. -/
theorem IsJumpKernel.exists_integral_min_mul_le (hs : 0 < s) (hs1 : s < 1) {Lam : ℝ}
    (hLam : 0 ≤ Lam) : ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} {lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsJumpKernel s lam Lam R K → ∀ z ∈ velocityBall d R,
      Integrable (fun w ↦ min 1 (‖w‖ ^ 2) * K z w) ∧ ∫ w, min 1 (‖w‖ ^ 2) * K z w ≤ C := by
  obtain ⟨C, hC, h⟩ := IsJumpKernel.lintegral_sq_mul_le hs1
  refine ⟨C * Lam + Lam + 1, by positivity, fun {d lam R K} hK z hz ↦ ?_⟩
  have hm : Measurable (K z) := hK.measurable.of_uncurry_left
  have h0 (w) : 0 ≤ min 1 (‖w‖ ^ 2) * K z w := mul_nonneg (by positivity) (hK.nonneg z w)
  have hle : ∫⁻ w, ENNReal.ofReal (min 1 (‖w‖ ^ 2) * K z w) ≤ ENNReal.ofReal (C * Lam + Lam) := by
    rw [← lintegral_add_compl _ (measurableSet_ball (x := 0) (ε := 1)),
      ENNReal.ofReal_add (by positivity) hLam]
    refine add_le_add (le_trans ?_ ((h hLam hK z hz 1 one_pos).trans_eq (by simp)))
      (le_trans ?_ ((hK.tail_le z hz 1 one_pos).trans_eq (by simp)))
    · gcongr with w
      exacts [hK.nonneg z w, min_le_right _ _]
    · rw [show (ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = {w | 1 ≤ ‖w‖} by ext; simp]
      gcongr with w
      exact mul_le_of_le_one_left (hK.nonneg z w) (min_le_left _ _)
  have hi : Integrable (fun w ↦ min 1 (‖w‖ ^ 2) * K z w) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 (hle.trans_lt (by simp))⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hi.1]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans (by linarith)

/-- The integrand of the operator is integrable if the second differences are at most
`N min(1, |w|²)`. -/
theorem IsJumpKernel.integrable_velocitySecondDiff_mul (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {z : Phase d} (hz : z ∈ velocityBall d R) {f : Phase d → ℝ}
    (hf : AEStronglyMeasurable (fun w ↦ velocitySecondDiff f z w) volume) {N : ℝ}
    (hN : ∀ᵐ w, |velocitySecondDiff f z w| ≤ N * min 1 (‖w‖ ^ 2)) :
    Integrable fun w ↦ velocitySecondDiff f z w * K z w := by
  obtain ⟨C, -, hC⟩ := IsJumpKernel.exists_integral_min_mul_le hs hs1 hLam
  exact ((hC hK z hz).1.const_mul N).mono'
    (hf.mul hK.measurable.of_uncurry_left.aestronglyMeasurable) (hN.mono fun w ↦ hK.norm_mul_le)

/-- **The pointwise bound**: `|L f(z)| ≤ C N` if the second differences at `z` are at most
`N min(1, |w|²)`. -/
theorem IsJumpKernel.exists_abs_jumpOperator_le (hs : 0 < s) (hs1 : s < 1) {Lam : ℝ}
    (hLam : 0 ≤ Lam) : ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} {lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsJumpKernel s lam Lam R K → ∀ (f : Phase d → ℝ) (z : Phase d) (N : ℝ),
      z ∈ velocityBall d R → 0 ≤ N →
      (∀ᵐ w, |velocitySecondDiff f z w| ≤ N * min 1 (‖w‖ ^ 2)) → |jumpOperator K f z| ≤ C * N := by
  obtain ⟨C, hC, h⟩ := IsJumpKernel.exists_integral_min_mul_le hs hs1 hLam
  refine ⟨C, hC, fun {d lam R K} hK f z N hz h0 hN ↦ ?_⟩
  have h1 := norm_integral_le_of_norm_le ((h hK z hz).1.const_mul N)
    (hN.mono fun w ↦ hK.norm_mul_le)
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left (h hK z hz).2 h0
  rw [jumpOperator, abs_mul, abs_of_pos one_half_pos]
  linarith [abs_nonneg (∫ w, velocitySecondDiff f z w * K z w)]

/-- If the second differences of `fₙ` at `z` converge almost everywhere and are at most
`N min(1, |w|²)`, then `L fₙ(z) → L f(z)`. -/
theorem IsJumpKernel.tendsto_jumpOperator (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {z : Phase d} (hz : z ∈ velocityBall d R)
    {f : Phase d → ℝ} {fₙ : ℕ → Phase d → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (fun w ↦ velocitySecondDiff (fₙ n) z w) volume) {N : ℝ}
    (hN : ∀ n, ∀ᵐ w, |velocitySecondDiff (fₙ n) z w| ≤ N * min 1 (‖w‖ ^ 2))
    (h : ∀ᵐ w, Tendsto (fun n ↦ velocitySecondDiff (fₙ n) z w) atTop
      (𝓝 (velocitySecondDiff f z w))) :
    Tendsto (fun n ↦ jumpOperator K (fₙ n) z) atTop (𝓝 (jumpOperator K f z)) := by
  obtain ⟨C, -, hC⟩ := IsJumpKernel.exists_integral_min_mul_le hs hs1 hLam
  exact (tendsto_integral_of_dominated_convergence (fun w ↦ N * (min 1 (‖w‖ ^ 2) * K z w))
    (fun n ↦ (hf n).mul hK.measurable.of_uncurry_left.aestronglyMeasurable)
    ((hC hK z hz).1.const_mul N) (fun n ↦ (hN n).mono fun w ↦ hK.norm_mul_le)
    (h.mono fun w hw ↦ hw.mul_const _)).const_mul _

/-- The operator maps measurable functions to measurable functions. -/
theorem measurable_jumpOperator (hK : Measurable (uncurry K)) {f : Phase d → ℝ}
    (hf : Measurable f) : Measurable (jumpOperator K f) := by
  have h : Measurable fun q : Phase d × _ ↦ velocitySecondDiff f q.1 q.2 := by
    simp only [velocitySecondDiff]; fun_prop
  exact ((h.mul hK).stronglyMeasurable.integral_prod_right (ν := volume)).measurable.const_mul _

/-- The second differences of a smooth function are at most `N |w|²` on compact sets. -/
theorem exists_abs_velocitySecondDiff_le {f : Phase d → ℝ} (hf : ContDiff ℝ 2 f)
    {k : Set (Phase d)} (hk : IsCompact k) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z ∈ k, ∀ w, ‖w‖ ≤ 1 → |velocitySecondDiff f z w| ≤ N * ‖w‖ ^ 2 := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := (hf.fderiv_right (m := 1) (by norm_num)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 (r + 1)) (isCompact_closedBall (0 : Phase d) (r + 1))
  refine ⟨C, C.2, fun z hz w hw ↦ ?_⟩
  rw [← norm_jump] at hw ⊢
  have hz' := mem_closedBall_zero_iff.1 (hr hz)
  have hs : closedBall z 1 ⊆ closedBall (0 : Phase d) (r + 1) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hd (p) := (hf.differentiable two_ne_zero p).hasFDerivAt
  have hseg (p) (hp : p ∈ segment ℝ (z - jump w) z) :
      p ∈ closedBall z 1 ∧ p + jump w ∈ closedBall z 1 := by
    refine ⟨(convex_closedBall z 1).segment_subset (by simpa) (by simp) hp,
      (convex_closedBall z 1).segment_subset (by simp) (by simpa) (x := z) (y := z + jump w) ?_⟩
    simpa [add_comm] using (mem_segment_translate ℝ (jump w)).2 hp
  have h := (convex_segment (𝕜 := ℝ) (z - jump w) z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun p ↦ f (p + jump w) - f p) (C := C * ‖jump w‖)
    (fun p _ ↦ (((hasFDerivAt_comp_add_right (jump w)).2 (hd _)).sub (hd p)).hasFDerivWithinAt)
    (fun p hp ↦ by simpa using hC.norm_sub_le (hs (hseg p hp).2) (hs (hseg p hp).1))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_add_cancel, sub_sub_cancel, Real.norm_eq_abs] at h
  rw [velocitySecondDiff]
  convert h using 1 <;> ring_nf

/-- The second differences of a bounded smooth function are at most `N min(1, |w|²)` on compact
sets. -/
theorem exists_abs_velocitySecondDiff_le_min {f : Phase d → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) {k : Set (Phase d)} (hk : IsCompact k) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z ∈ k, ∀ w, |velocitySecondDiff f z w| ≤ N * min 1 (‖w‖ ^ 2) := by
  obtain ⟨N, hN, h⟩ := exists_abs_velocitySecondDiff_le hf hk
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨max N (4 * M), by positivity, fun z hz w ↦ ?_⟩
  rcases le_total ‖w‖ 1 with hw | hw
  · rw [min_eq_right (pow_le_one₀ (norm_nonneg w) hw)]
    exact (h z hz w hw).trans (by gcongr; exact le_max_left _ _)
  · rw [min_eq_left (one_le_pow₀ hw), mul_one, velocitySecondDiff]
    refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [abs_le.1 (hM (z + jump w)), abs_le.1 (hM (z - jump w)), abs_le.1 (hM z)]

/-- If `f` vanishes near `z` in the velocity variable, then
`L f(z) = ∫ f(t, x, v + w) K(z, w) dw`. -/
theorem IsJumpKernel.jumpOperator_eq_integral (hK : IsJumpKernel s lam Lam R K) {z : Phase d}
    (hz : z ∈ velocityBall d R) {f : Phase d → ℝ} {M r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable (fun w ↦ f (z + jump w)) volume)
    (hM : ∀ᵐ w, |f (z + jump w)| ≤ M) (h0 : ∀ w, ‖w‖ < r → f (z + jump w) = 0) :
    jumpOperator K f z = ∫ w, f (z + jump w) * K z w := by
  have hm : AEStronglyMeasurable (K z) := hK.measurable.of_uncurry_left.aestronglyMeasurable
  have hi : Integrable fun w ↦ f (z + jump w) * K z w := by
    refine ((((hK.integrableOn_le_norm hz hr).integrable_indicator
      (measurableSet_le measurable_const measurable_norm)).const_mul M).mono' (hf.mul hm)) ?_
    filter_upwards [hM] with w hw
    by_cases hwr : r ≤ ‖w‖
    · simpa [hwr, abs_of_nonneg (hK.nonneg z w)] using
        mul_le_mul_of_nonneg_right hw (hK.nonneg z w)
    · simp [hwr, h0 w (not_le.1 hwr)]
  have hz0 : f z = 0 := by simpa [jump, ← Prod.zero_eq_mk] using h0 0 (by simpa)
  have hi' := hi.comp_neg
  have h1 := integral_neg_eq_self (fun w ↦ f (z + jump w) * K z w) volume
  simp only [hK.symm, jump_neg, ← sub_eq_add_neg] at hi' h1
  simp_rw [jumpOperator, velocitySecondDiff, hz0, mul_zero, sub_zero, add_mul]
  rw [integral_add hi hi', h1]
  ring

end EllipticRegularity.Kinetic.Nonlocal
