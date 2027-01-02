import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.LocalEnergy
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.Operator

/-!
# Limits of the integrals `∫ L G φ`

For smooth `G` the integral `∫ L G φ` is split by a cutoff `χ` that is `1` near the support of `φ`:
the part of `χ G` is controlled by the boundedness of the form, and for `(1 - χ) G` only the long
jumps are left.

## Main definitions

* `longJumps K r f`: the integral of `f(t, x, v + w) K(z, w)` over the jumps `|w| ≥ r`.

## Main results

* `IsJumpKernel.tendsto_integral_longJumps`: the long jumps are continuous under bounded
  convergence almost everywhere.
* `IsJumpKernel.abs_integral_jumpOperator_mul_le`: boundedness of the form for energy tests.
* `IsJumpKernel.exists_abs_integral_le`, `IsJumpKernel.exists_abs_integral_le_mul`: the bound of
  `∫ L G φ` by a local energy and long jumps, and by the energy norm of `φ`.
* `IsJumpKernel.tendsto_integral_sub_of_isSmoothApproximation`: two smooth approximations of a
  function have the same limit of `∫ L G φ`.
* `IsJumpKernel.tendsto_integral_sub_of_velocityNorm`: the integrals are continuous in `φ`,
  uniformly along a smooth approximation.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
  {U k : Set (Phase d)} {f φ ψ : Phase d → ℝ} {ι : Type*} {l : Filter ι}

/-! ### Long jumps -/

/-- The integral `∫ f(t, x, v + w) K(z, w) dw` over the jumps of length at least `r`. -/
def longJumps (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (f : Phase d → ℝ)
    (z : Phase d) : ℝ :=
  ∫ w in {w | r ≤ ‖w‖}, f (z + jump w) * K z w

/-- The set of long jumps is measurable. -/
private theorem measurableSet_le_norm (r : ℝ) :
    MeasurableSet {w : EuclideanSpace ℝ (Fin d) | r ≤ ‖w‖} :=
  measurableSet_le measurable_const measurable_norm

/-- A bound of a factor is only needed on the support of the other factor. -/
theorem norm_mul_le_of_support {a : Phase d → ℝ} {B : ℝ} (h : ∀ z ∈ support φ, |a z| ≤ B)
    (z : Phase d) : ‖a z * φ z‖ ≤ B * ‖φ z‖ := by
  by_cases hz : z ∈ support φ
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg _)
  · simp [notMem_support.1 hz]

/-- A property that holds almost everywhere holds after almost every jump from almost every
point. -/
theorem ae_ae_add_jump {p : Phase d → Prop} (h : ∀ᵐ z, p z) : ∀ᵐ z, ∀ᵐ w, p (z + jump w) := by
  have hm : QuasiMeasurePreserving (fun q : Phase d × EuclideanSpace ℝ (Fin d) ↦ q.1 + jump q.2)
      (volume.prod volume) volume :=
    .prod_of_left (by fun_prop) (.of_forall fun w ↦
      (measurePreserving_add_right volume (jump w)).quasiMeasurePreserving)
  exact Measure.ae_ae_of_ae_prod (hm.ae h)

/-- The integral over long jumps is a measurable function of the point. -/
theorem measurable_longJumps (hK : Measurable (uncurry K)) (r : ℝ) (hf : Measurable f) :
    Measurable (longJumps K r f) := by
  have h : Measurable fun q : Phase d × EuclideanSpace ℝ (Fin d) ↦ f (q.1 + jump q.2) := by
    fun_prop
  exact ((h.mul hK).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict {w | r ≤ ‖w‖})).measurable

section Kernel

variable (hK : IsJumpKernel s lam Lam R K)
include hK

/-- The integrand of the long jumps of a bounded function is integrable. -/
theorem IsJumpKernel.integrableOn_mul {z : Phase d} (hz : z ∈ velocityBall d R) {r : ℝ}
    (hr : 0 < r) (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    IntegrableOn (fun w ↦ f (z + jump w) * K z w) {w | r ≤ ‖w‖} :=
  (hK.integrableOn_le_norm hz hr).bdd_mul (c := M)
    (hf.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun w ↦ hM _)

/-- The long jumps of bounded functions are bounded. -/
theorem IsJumpKernel.abs_longJumps_le (hLam : 0 ≤ Lam) {z : Phase d} (hz : z ∈ velocityBall d R)
    {r : ℝ} (hr : 0 < r) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    |longJumps K r f z| ≤ M * (Lam * r ^ (-2 * s)) := by
  have h := norm_integral_le_of_norm_le ((hK.integrableOn_le_norm hz hr).const_mul M)
    (.of_forall fun w ↦ (norm_mul (f (z + jump w)) (K z w)).trans_le (by
      rw [Real.norm_of_nonneg (hK.nonneg z w)]
      exact mul_le_mul_of_nonneg_right (hM _) (hK.nonneg z w)))
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (.of_forall (hK.nonneg z))
    (hK.integrableOn_le_norm hz hr).1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hK.tail_le z hz r hr)) ((abs_nonneg _).trans (hM 0)))

/-- The product of the long jumps with an integrable function is integrable. -/
theorem IsJumpKernel.integrable_longJumps_mul (hLam : 0 ≤ Lam) {r : ℝ} (hr : 0 < r)
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (hφ : Integrable φ)
    (hφR : support φ ⊆ velocityBall d R) : Integrable fun z ↦ longJumps K r f z * φ z := by
  refine (hφ.norm.const_mul (M * (Lam * r ^ (-2 * s)))).mono'
    ((measurable_longJumps hK.measurable r hf).aestronglyMeasurable.mul hφ.1)
    (.of_forall (norm_mul_le_of_support fun z hz ↦ hK.abs_longJumps_le hLam (hφR hz) hr hM))

/-- The integral of the long jumps of a bounded function against an integrable function. -/
theorem IsJumpKernel.abs_integral_longJumps_mul_le (hLam : 0 ≤ Lam) {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (hφ : Integrable φ) (hφR : support φ ⊆ velocityBall d R) :
    |∫ z, longJumps K r f z * φ z| ≤ M * (Lam * r ^ (-2 * s)) * ∫ z, |φ z| := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hφ.abs.const_mul _) (.of_forall (norm_mul_le_of_support
    fun z hz ↦ hK.abs_longJumps_le hLam (hφR hz) hr hM))

/-- **The long jumps are continuous** under bounded convergence almost everywhere. -/
theorem IsJumpKernel.tendsto_integral_longJumps [l.IsCountablyGenerated] (hLam : 0 ≤ Lam) {r : ℝ}
    (hr : 0 < r) {G : ι → Phase d → ℝ} (hG : ∀ i, Measurable (G i)) {M : ℝ}
    (hM : ∀ i z, |G i z| ≤ M) (h : ∀ᵐ z, Tendsto (fun i ↦ G i z) l (𝓝 (f z)))
    (hφ : Integrable φ) (hφR : support φ ⊆ velocityBall d R) :
    Tendsto (fun i ↦ ∫ z, longJumps K r (G i) z * φ z) l (𝓝 (∫ z, longJumps K r f z * φ z)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ M * (Lam * r ^ (-2 * s)) * ‖φ z‖)
    (.of_forall fun i ↦ (hK.integrable_longJumps_mul hLam hr (hG i) (hM i) hφ hφR).1)
    (.of_forall fun i ↦ .of_forall (norm_mul_le_of_support fun z hz ↦
      hK.abs_longJumps_le hLam (hφR hz) hr (hM i))) (hφ.norm.const_mul _) ?_
  filter_upwards [ae_ae_add_jump h] with z hz
  by_cases hzφ : z ∈ support φ
  · refine Tendsto.mul_const _ (tendsto_integral_filter_of_dominated_convergence
      (fun w ↦ M * K z w) (.of_forall fun i ↦ (hK.integrableOn_mul (hφR hzφ) hr (hG i) (hM i)).1)
      (.of_forall fun i ↦ .of_forall fun w ↦ ?_)
      ((hK.integrableOn_le_norm (hφR hzφ) hr).const_mul M)
      (ae_restrict_of_ae (hz.mono fun w hw ↦ hw.mul_const _)))
    rw [norm_mul, Real.norm_of_nonneg (hK.nonneg z w)]
    exact mul_le_mul_of_nonneg_right (hM i _) (hK.nonneg z w)
  · simp [notMem_support.1 hzφ, tendsto_const_nhds]

/-- If `f` vanishes after the jumps of length less than `r`, then `L f` only has long jumps. -/
theorem IsJumpKernel.jumpOperator_eq_longJumps {z : Phase d} (hz : z ∈ velocityBall d R) {r : ℝ}
    (hr : 0 < r) (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (h0 : ∀ w, ‖w‖ < r → f (z + jump w) = 0) : jumpOperator K f z = longJumps K r f z := by
  rw [hK.jumpOperator_eq_integral hz hr (hf.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun w ↦ hM _) h0, longJumps,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun w hw ↦ by rw [h0 w (not_le.1 hw), zero_mul]

end Kernel

/-! ### The operator on bounded smooth functions -/

section Smooth

variable (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K)
include hs hs1 hLam hK

/-- The integrand of `L F` is integrable for bounded smooth functions. -/
theorem IsJumpKernel.integrable_secondDiff_of_contDiff {F : Phase d → ℝ} (hF : ContDiff ℝ 2 F)
    {M : ℝ} (hM : ∀ z, |F z| ≤ M) {z : Phase d} (hz : z ∈ velocityBall d R) :
    Integrable fun w ↦ velocitySecondDiff F z w * K z w := by
  obtain ⟨N, -, hN⟩ := exists_abs_velocitySecondDiff_le_min hF hM (isCompact_singleton (x := z))
  have := hF.continuous
  exact hK.integrable_velocitySecondDiff_mul hs hs1 hLam hz
    (by simp only [velocitySecondDiff]; fun_prop) (.of_forall (hN z rfl))

/-- The operator is additive on bounded smooth functions. -/
theorem IsJumpKernel.jumpOperator_add {F G : Phase d → ℝ} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) {M N : ℝ} (hM : ∀ z, |F z| ≤ M) (hN : ∀ z, |G z| ≤ N) {z : Phase d}
    (hz : z ∈ velocityBall d R) :
    jumpOperator K (F + G) z = jumpOperator K F z + jumpOperator K G z := by
  rw [jumpOperator, jumpOperator, jumpOperator, ← mul_add,
    ← integral_add (hK.integrable_secondDiff_of_contDiff hs hs1 hLam hF hM hz)
      (hK.integrable_secondDiff_of_contDiff hs hs1 hLam hG hN hz)]
  congr 2 with w
  simp only [velocitySecondDiff, Pi.add_apply]
  ring

/-- The operator maps bounded smooth functions to locally bounded functions. -/
theorem IsJumpKernel.exists_abs_jumpOperator_le_of_isCompact (hk : IsCompact k)
    (hkR : k ⊆ velocityBall d R) {G : Phase d → ℝ} (hG : ContDiff ℝ 2 G) {M : ℝ}
    (hM : ∀ z, |G z| ≤ M) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ k, |jumpOperator K G z| ≤ B := by
  obtain ⟨N, hN, h⟩ := exists_abs_velocitySecondDiff_le_min hG hM hk
  obtain ⟨C, hC, h'⟩ := IsJumpKernel.exists_abs_jumpOperator_le hs hs1 hLam
  exact ⟨C * N, by positivity, fun z hz ↦ h' hK G z N (hkR hz) hN (.of_forall (h z hz))⟩

/-- The integrand of `∫ L G φ` is integrable. -/
theorem IsJumpKernel.integrable_jumpOperator_mul (hk : IsCompact k) (hkR : k ⊆ velocityBall d R)
    {G : Phase d → ℝ} (hG : ContDiff ℝ 2 G) {M : ℝ} (hM : ∀ z, |G z| ≤ M) (hφ : Integrable φ)
    (hφk : support φ ⊆ k) : Integrable fun z ↦ jumpOperator K G z * φ z := by
  obtain ⟨B, -, hB⟩ := hK.exists_abs_jumpOperator_le_of_isCompact hs hs1 hLam hk hkR hG hM
  refine (hφ.norm.const_mul B).mono' ((measurable_jumpOperator hK.measurable
    hG.continuous.measurable).aestronglyMeasurable.mul hφ.1)
    (.of_forall (norm_mul_le_of_support fun z hz ↦ hB z (hφk hz)))

/-- The integral `∫ L G φ` is additive in `G`. -/
theorem IsJumpKernel.integral_jumpOperator_add_mul {F G : Phase d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) {M N : ℝ} (hM : ∀ z, |F z| ≤ M) (hN : ∀ z, |G z| ≤ N)
    (hφ : IsEnergyTest s (velocityBall d R) φ) : ∫ z, jumpOperator K (F + G) z * φ z =
      (∫ z, jumpOperator K F z * φ z) + ∫ z, jumpOperator K G z * φ z := by
  have hk := hφ.hasCompactSupport.isCompact
  rw [← integral_add (hK.integrable_jumpOperator_mul hs hs1 hLam hk hφ.tsupport_subset
      (hF.of_le (by simp)) hM hφ.integrable (subset_tsupport φ))
    (hK.integrable_jumpOperator_mul hs hs1 hLam hk hφ.tsupport_subset
      (hG.of_le (by simp)) hN hφ.integrable (subset_tsupport φ))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [hK.jumpOperator_add hs hs1 hLam (hF.of_le (by simp)) (hG.of_le (by simp)) hM hN
      (hφ.tsupport_subset hz), add_mul]
  · simp [image_eq_zero_of_notMem_tsupport hz]

end Smooth

/-- The operator is homogeneous. -/
theorem jumpOperator_const_smul (c : ℝ) (f : Phase d → ℝ) (z : Phase d) :
    jumpOperator K (c • f) z = c * jumpOperator K f z := by
  rw [jumpOperator, jumpOperator, mul_left_comm, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [velocitySecondDiff, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Boundedness for energy tests -/

/-- The integral of a function supported in a compact set is at most its energy norm. -/
theorem exists_integral_abs_le (hk : IsCompact k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Phase d → ℝ,
    velocityNorm s φ ≠ ⊤ → support φ ⊆ k → ∫ z, |φ z| ≤ C * (velocityNorm s φ).toReal := by
  refine ⟨(volume k ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal, by positivity,
    fun φ hφ h ↦ ?_⟩
  have hm := memLp_of_velocityNorm_ne_top hφ
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := φ) (μ := volume.restrict k)
    one_le_two one_pos
  rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable h,
    eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable h,
    eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable, mul_comm] at h1
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ hφ) (h1.trans (by gcongr; exact le_self_add))
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hk.measure_lt_top.ne

section Bounded

variable (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K)
include hs hs1 hLam hK

/-- For a fixed smooth function `G`, the integrals `∫ L G φ` are continuous in `φ`. -/
theorem IsJumpKernel.tendsto_integral_jumpOperator_mul (hk : IsCompact k)
    (hkR : k ⊆ velocityBall d R) {G : Phase d → ℝ} (hG : ContDiff ℝ 2 G) {M : ℝ}
    (hM : ∀ z, |G z| ≤ M) {φₙ : ι → Phase d → ℝ} (hφₙ : ∀ᶠ i in l, IsEnergyTest s k (φₙ i))
    (hφ : IsEnergyTest s k φ) (h : Tendsto (fun i ↦ velocityNorm s (φₙ i - φ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ z, jumpOperator K G z * φₙ i z) l (𝓝 (∫ z, jumpOperator K G z * φ z)) := by
  obtain ⟨B, hB, h1⟩ := hK.exists_abs_jumpOperator_le_of_isCompact hs hs1 hLam hk hkR hG hM
  obtain ⟨C, hC, h2⟩ := exists_integral_abs_le (s := s) hk
  have hi {φ : Phase d → ℝ} (hφ : IsEnergyTest s k φ) :=
    hK.integrable_jumpOperator_mul hs hs1 hLam hk hkR hG hM hφ.integrable
      ((subset_tsupport φ).trans hφ.tsupport_subset)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (hφₙ.mono fun i hi' ↦ ?_)
    (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul (B * C)))
  have hd := hi'.sub hφ
  have hs := (subset_tsupport _).trans hd.tsupport_subset
  rw [norm_norm, ← integral_sub (hi hi') (hi hφ)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_of_norm_le (hd.integrable.norm.const_mul B)
    (.of_forall (norm_mul_le_of_support fun z hz ↦ h1 z (hs hz)))).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2 _ hd.velocityNorm_ne_top hs) hB

/-- **Boundedness of the form** for a test function and an energy test. -/
theorem IsJumpKernel.abs_integral_jumpOperator_mul_le (hφ : IsTest (velocityBall d R) φ)
    (hψ : IsEnergyTest s (velocityBall d R) ψ) : |∫ z, jumpOperator K φ z * ψ z| ≤
      Lam * ((velocityNorm s φ).toReal * (velocityNorm s ψ).toReal) := by
  obtain ⟨k, hkR, hk, hψk, h⟩ := hψ.exists_isTest_smoothing isOpen_velocityBall
  obtain ⟨M, hM⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.hasCompactSupport
  have hn := tendsto_velocityNorm_smoothing_sub hψ.velocityNorm_ne_top
  have h1 := hK.tendsto_integral_jumpOperator_mul hs hs1 hLam hk hkR
    (hφ.contDiff.of_le (by simp)) hM (h.mono fun n hn ↦ hn.isEnergyTest hs hs1)
    ⟨hψ.1, hψ.2, hψk⟩ hn
  have h2 := (ENNReal.tendsto_toReal hψ.velocityNorm_ne_top).comp
    (tendsto_velocityNorm_of_sub hψ.velocityNorm_ne_top hn)
  exact le_of_tendsto_of_tendsto h1.abs ((h2.const_mul _).const_mul Lam)
    (h.mono fun n hn ↦ hK.bounded φ _ hφ (hn.mono hkR))

/-- With a cutoff `χ` that is `1` near `z`, `L G(z)` is `L (χ G)(z)` plus long jumps, which are at
most the long jumps of `|G|`. -/
theorem IsJumpKernel.abs_jumpOperator_sub_le {χ G : Phase d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hG : ContDiff ℝ ∞ G) {M : ℝ} (hM : ∀ z, |G z| ≤ M)
    {z : Phase d} (hz : z ∈ velocityBall d R) {r : ℝ} (hr : 0 < r)
    (h1 : ∀ y, ‖y‖ < r → χ (z + y) = 1) :
    |jumpOperator K G z - jumpOperator K (fun z ↦ χ z * G z) z| ≤
      longJumps K r (fun z ↦ |G z|) z := by
  have h2 : ContDiff ℝ ∞ fun z ↦ (1 - χ z) * G z := (contDiff_const.sub hχ).mul hG
  have hle {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z) : |c * G z| ≤ |G z| := by
    rw [abs_mul, abs_of_nonneg hc.1]; exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  have hc (z) : 1 - χ z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(h01 z).2], by linarith [(h01 z).1]⟩
  have hadd := hK.jumpOperator_add hs hs1 hLam ((hχ.mul hG).of_le (by simp)) (h2.of_le (by simp))
    (fun z ↦ (hle (h01 z) z).trans (hM z)) (fun z ↦ (hle (hc z) z).trans (hM z)) hz
  rw [show ((fun z ↦ χ z * G z) + fun z ↦ (1 - χ z) * G z) = G by
      funext z; simp only [Pi.add_apply]; ring,
    hK.jumpOperator_eq_longJumps hz hr h2.continuous.measurable
      (fun z ↦ (hle (hc z) z).trans (hM z)) fun w hw ↦ by
        rw [h1 _ (by rwa [norm_jump]), sub_self, zero_mul]] at hadd
  rw [hadd]
  refine (congrArg abs (add_sub_cancel_left _ _)).trans_le ?_
  rw [longJumps, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (hK.integrableOn_mul hz hr hG.continuous.abs.measurable fun z ↦ (abs_abs _).trans_le (hM z))
    (.of_forall fun w ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hK.nonneg z w)]
  exact mul_le_mul_of_nonneg_right (hle (hc _) _) (hK.nonneg z w)

/-- The integral `∫ L G φ` is at most a local energy of `G` and the long jumps of `|G|`. -/
theorem IsJumpKernel.exists_abs_integral_le (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
    (hk : IsCompact k) (hkU : k ⊆ U) : ∃ χ, IsTest U χ ∧ ∃ r > 0, ∀ G : Phase d → ℝ,
      ContDiff ℝ ∞ G → ∀ M, (∀ z, |G z| ≤ M) → ∀ φ, IsEnergyTest s k φ →
      |∫ z, jumpOperator K G z * φ z| ≤
        Lam * ((velocityNorm s fun z ↦ χ z * G z).toReal * (velocityNorm s φ).toReal) +
          ∫ z, longJumps K r (fun z ↦ |G z|) z * |φ z| := by
  obtain ⟨χ, hχ, h01, r, hr, h1⟩ := exists_isTest_eq_one_near hk hU hkU
  refine ⟨χ, hχ, r, hr, fun G hG M hM φ hφ ↦ ?_⟩
  have hF : IsTest (velocityBall d R) fun z ↦ χ z * G z := ⟨hχ.contDiff.mul hG,
    hχ.hasCompactSupport.mul_right, (tsupport_mul_subset_left.trans hχ.tsupport_subset).trans hUR⟩
  have hφk := (subset_tsupport φ).trans hφ.tsupport_subset
  obtain ⟨N, hN⟩ := hF.contDiff.continuous.bounded_above_of_compact_support hF.hasCompactSupport
  have i1 := hK.integrable_jumpOperator_mul hs hs1 hLam hk (hkU.trans hUR) (hG.of_le (by simp)) hM
    hφ.integrable hφk
  have i2 := hK.integrable_jumpOperator_mul hs hs1 hLam hk (hkU.trans hUR)
    (hF.contDiff.of_le (by simp)) hN hφ.integrable hφk
  have h3 := norm_integral_le_of_norm_le (f := fun z ↦ jumpOperator K G z * φ z -
    jumpOperator K (fun z ↦ χ z * G z) z * φ z) (hK.integrable_longJumps_mul hLam hr
      hG.continuous.abs.measurable (fun z ↦ (abs_abs _).trans_le (hM z)) hφ.integrable.abs
      (by simpa using hφk.trans (hkU.trans hUR))) (.of_forall fun z ↦ ?_)
  · rw [integral_sub i1 i2, Real.norm_eq_abs] at h3
    have h4 := hK.abs_integral_jumpOperator_mul_le hs hs1 hLam hF (hφ.mono (hkU.trans hUR))
    linarith [abs_sub_abs_le_abs_sub (∫ z, jumpOperator K G z * φ z)
      (∫ z, jumpOperator K (fun z ↦ χ z * G z) z * φ z)]
  · by_cases hz : z ∈ support φ
    · rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK.abs_jumpOperator_sub_le hs hs1 hLam hχ.contDiff h01 hG
        hM (hUR (hkU (hφk hz))) hr (h1 z (hφk hz))) (norm_nonneg _)
    · simp [notMem_support.1 hz]

section Approximation

variable (hU : IsOpen U) (hUR : U ⊆ velocityBall d R)
include hU hUR

/-- If the smooth functions `G i` converge to zero, then `∫ L (G i) φ → 0`. -/
theorem IsJumpKernel.tendsto_integral_zero [l.IsCountablyGenerated] {G : ι → Phase d → ℝ}
    (hG : IsSmoothApproximation s U l G 0) (hφ : IsEnergyTest s U φ) :
    Tendsto (fun i ↦ ∫ z, jumpOperator K (G i) z * φ z) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  obtain ⟨χ, hχ, r, hr, h⟩ := hK.exists_abs_integral_le hs hs1 hLam hU hUR
    hφ.hasCompactSupport.isCompact hφ.tsupport_subset
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hG.tendsto_velocityNorm χ hχ)
  have h2 := hK.tendsto_integral_longJumps hLam hr (G := fun i z ↦ |G i z|) (f := 0)
    (fun i ↦ (hG.contDiff i).continuous.abs.measurable) (fun i z ↦ (abs_abs _).trans_le (hM i z))
    (hG.ae_tendsto.mono fun z h ↦ by simpa using h.abs) hφ.integrable.abs
    (by simpa using (subset_tsupport φ).trans (hφ.tsupport_subset.trans hUR))
  refine squeeze_zero_norm (fun i ↦ h (G i) (hG.contDiff i) M (hM i) φ ⟨hφ.1, hφ.2, subset_rfl⟩) ?_
  simpa [longJumps, Function.comp_def] using ((h1.mul_const _).const_mul Lam).add h2

/-- **Two smooth approximations of a function have the same limit** of `∫ L G φ`. -/
theorem IsJumpKernel.tendsto_integral_sub_of_isSmoothApproximation [l.IsCountablyGenerated]
    {G G' : ι → Phase d → ℝ}
    (hG : IsSmoothApproximation s U l G f) (hG' : IsSmoothApproximation s U l G' f)
    (hφ : IsEnergyTest s U φ) : Tendsto (fun i ↦ (∫ z, jumpOperator K (G i) z * φ z) -
      ∫ z, jumpOperator K (G' i) z * φ z) l (𝓝 0) := by
  have h := hG.add (hG'.const_smul (-1))
  rw [show f + (-1 : ℝ) • f = 0 by simp] at h
  obtain ⟨M, hM⟩ := hG.exists_bound
  obtain ⟨N, hN⟩ := (hG'.const_smul (-1)).exists_bound
  refine (hK.tendsto_integral_zero hs hs1 hLam hU hUR h hφ).congr fun i ↦ ?_
  rw [hK.integral_jumpOperator_add_mul hs hs1 hLam (hG.contDiff i)
    ((hG'.const_smul (-1)).contDiff i) (hM i) (hN i) (hφ.mono hUR)]
  simp_rw [jumpOperator_const_smul, mul_assoc, integral_const_mul]
  ring

/-- The integral `∫ L G φ` is at most the energy norm of `φ`, times a local energy and a bound of
`G`. -/
theorem IsJumpKernel.exists_abs_integral_le_mul (hk : IsCompact k) (hkU : k ⊆ U) :
    ∃ χ, IsTest U χ ∧ ∃ A : ℝ, ∀ G : Phase d → ℝ, ContDiff ℝ ∞ G → ∀ M, (∀ z, |G z| ≤ M) →
      ∀ φ, IsEnergyTest s k φ → |∫ z, jumpOperator K G z * φ z| ≤
        (Lam * (velocityNorm s fun z ↦ χ z * G z).toReal + A * M) * (velocityNorm s φ).toReal := by
  obtain ⟨χ, hχ, r, hr, h⟩ := hK.exists_abs_integral_le hs hs1 hLam hU hUR hk hkU
  obtain ⟨C, hC, hk'⟩ := exists_integral_abs_le (s := s) hk
  refine ⟨χ, hχ, Lam * r ^ (-2 * s) * C, fun G hG M hM φ hφ ↦ ?_⟩
  have hφk := (subset_tsupport φ).trans hφ.tsupport_subset
  have h1 := hK.abs_integral_longJumps_mul_le hLam hr (fun z ↦ (abs_abs _).trans_le (hM z))
    hφ.integrable.abs (by simpa using hφk.trans (hkU.trans hUR))
  simp only [abs_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left (hk' φ hφ.velocityNorm_ne_top hφk) (mul_nonneg
    ((abs_nonneg _).trans (hM 0)) (by positivity : 0 ≤ Lam * r ^ (-2 * s)))
  linarith [h G hG M hM φ hφ, (le_abs_self _).trans (h1.trans h2)]

/-- **The integrals `∫ L G φ` are continuous in `φ`**, uniformly along a smooth approximation. -/
theorem IsJumpKernel.tendsto_integral_sub_of_velocityNorm {G : ι → Phase d → ℝ}
    (hf : HasLocalVelocityEnergy s U f) (hG : IsSmoothApproximation s U l G f) (hk : IsCompact k)
    (hkU : k ⊆ U) {φₙ : ι → Phase d → ℝ} (hφₙ : ∀ᶠ i in l, IsEnergyTest s k (φₙ i))
    (hφ : IsEnergyTest s k φ) (h : Tendsto (fun i ↦ velocityNorm s (φₙ i - φ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ z, jumpOperator K (G i) z * (φₙ i - φ) z) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  obtain ⟨χ, hχ, A, h'⟩ := hK.exists_abs_integral_le_mul hs hs1 hLam hU hUR hk hkU
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h2 := (ENNReal.tendsto_toReal (hf.velocityNorm_mul_ne_top χ hχ)).comp (hG.tendsto_mul hf hχ)
  refine squeeze_zero_norm' (hφₙ.mono fun i hi ↦ h' (G i) (hG.contDiff i) M (hM i) _ (hi.sub hφ)) ?_
  simpa using ((h2.const_mul Lam).add_const (A * M)).mul h1

end Approximation


end Bounded

end EllipticRegularity.Kinetic.Nonlocal
