import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform

/-!
# The distributional gradient of the Riesz kernel `|x|^{-a}`

Let `V` be a real inner product space of dimension `n` and `0 ≤ a` with `a + 1 < n`. The kernel
`K(z) = ‖z‖^{-a}` is locally integrable, its classical gradient off the origin is
`∇K(z) = -a ‖z‖^{-a-2} z`, i.e. `∂_v K(z) = -a ‖z‖^{-a-2} ⟪z, v⟫`
(`RieszKernelWeakGradient.kernelDirDeriv`), which is again locally integrable, and the classical
derivative is the **distributional derivative**: for every `η ∈ C¹_c(V)`, `y ∈ V` and direction `v`,

  `∫ ‖x − y‖^{-a} ∂_v η(x) dx = − ∫ ∂_v K(x − y) η(x) dx`

(`RieszKernelWeakGradient.integral_norm_sub_rpow_neg_mul_fderiv`). In other words
`K ∈ W^{1,1}_loc(V)` with weak gradient `∇K`. For `a = n − 2` this is the weak gradient of the
(unnormalised) fundamental solution `|x|^{2−n}` of the Laplacian: `∇|x|^{2−n} = (2 − n) x |x|^{−n}`.

## Route

The kernel is regularised to `K_ε(z) = (‖z‖² + ε²)^{-a/2}` (`regKernel`), which is `C¹` with
`∂_v K_ε(z) = -a (‖z‖² + ε²)^{-a/2-1} ⟪z, v⟫`. Integration by parts for `C¹` functions against the
compactly supported `η` (Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) gives the
identity for `K_ε`; the bounds `0 ≤ K_ε ≤ K` and `|∂_v K_ε(z)| ≤ a ‖z‖^{-a-1} ‖v‖` and the local
integrability of `‖z‖^{-a}`, `‖z‖^{-a-1}` allow passing to the limit `ε → 0` by dominated
convergence on both sides.
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RieszKernelWeakGradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The classical directional derivative of the Riesz kernel: `∂_v ‖z‖^{-a} = -a ‖z‖^{-a-2} ⟪z, v⟫`
(with the irrelevant value `0` at `z = 0`). -/
noncomputable def kernelDirDeriv (a : ℝ) (v z : V) : ℝ := -a * ‖z‖ ^ (-a - 2) * ⟪z, v⟫

/-- The regularised kernel `K_ε(z) = (‖z‖² + ε²)^{-a/2}`. -/
noncomputable def regKernel (a ε : ℝ) (z : V) : ℝ := (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A power of the squared norm is a power of the norm. -/
theorem rpow_norm_sq_eq (z : V) (p : ℝ) : (‖z‖ ^ 2) ^ p = ‖z‖ ^ (2 * p) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg z)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
omit [InnerProductSpace ℝ V] in
/-- Without regularization the kernel is `‖z‖^{-a}`. -/
theorem regKernel_zero (a : ℝ) (z : V) : regKernel a 0 z = ‖z‖ ^ (-a) := by
  unfold regKernel
  rw [zero_pow two_ne_zero, add_zero, rpow_norm_sq_eq]
  congr 1
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The regularized squared norm is positive. -/
theorem norm_sq_add_sq_pos {ε : ℝ} (hε : ε ≠ 0) (z : V) : 0 < ‖z‖ ^ 2 + ε ^ 2 := by
  positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The regularized kernel is nonnegative. -/
theorem regKernel_nonneg (a ε : ℝ) (z : V) : 0 ≤ regKernel a ε z :=
  Real.rpow_nonneg (by positivity) _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative of the regularized kernel. -/
theorem hasFDerivAt_regKernel {a ε : ℝ} (hε : ε ≠ 0) (z : V) :
    HasFDerivAt (regKernel a ε)
      ((-a / 2 * (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1)) • (2 • innerSL ℝ z)) z := by
  have h1 : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const _
  exact h1.rpow_const (Or.inl (norm_sq_add_sq_pos hε z).ne')

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The directional derivative of the regularized kernel. -/
theorem fderiv_regKernel_apply {a ε : ℝ} (hε : ε ≠ 0) (z v : V) :
    fderiv ℝ (regKernel a ε) z v = -a * (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) * ⟪z, v⟫ := by
  rw [(hasFDerivAt_regKernel hε z).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The regularized kernel is `C¹`. -/
theorem contDiff_regKernel {a ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 1 (regKernel (V := V) a ε) := by
  have h1 : ContDiff ℝ 1 fun z : V ↦ ‖z‖ ^ 2 + ε ^ 2 :=
    (contDiff_norm_sq ℝ (E := V)).add contDiff_const
  exact h1.rpow_const_of_ne fun z ↦ (norm_sq_add_sq_pos hε z).ne'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The directional derivatives of the regularized kernel are continuous. -/
theorem continuous_fderiv_regKernel_apply {a ε : ℝ} (hε : ε ≠ 0) (v : V) :
    Continuous fun z ↦ fderiv ℝ (regKernel a ε) z v :=
  ((contDiff_regKernel hε).continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
omit [InnerProductSpace ℝ V] in
/-- `0 ≤ K_ε ≤ K` off the origin. -/
theorem regKernel_le {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) {z : V} (hz : z ≠ 0) :
    regKernel a ε z ≤ ‖z‖ ^ (-a) := by
  unfold regKernel
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  calc (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2) ≤ (‖z‖ ^ 2) ^ (-a / 2) :=
        Real.rpow_le_rpow_of_nonpos hz2 (by nlinarith [sq_nonneg ε]) (by linarith)
    _ = ‖z‖ ^ (-a) := by rw [rpow_norm_sq_eq]; congr 1; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|∂_v K_ε(z)| ≤ a ‖z‖^{-a-1} ‖v‖` off the origin. -/
theorem abs_fderiv_regKernel_le {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : ε ≠ 0) {z : V} (hz : z ≠ 0)
    (v : V) : |fderiv ℝ (regKernel a ε) z v| ≤ a * ‖z‖ ^ (-a - 1) * ‖v‖ := by
  rw [fderiv_regKernel_apply hε]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have h1 : (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) ≤ ‖z‖ ^ (-a - 2) := by
    calc (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) ≤ (‖z‖ ^ 2) ^ (-a / 2 - 1) :=
          Real.rpow_le_rpow_of_nonpos hz2 (by nlinarith [sq_nonneg ε]) (by linarith)
      _ = ‖z‖ ^ (-a - 2) := by rw [rpow_norm_sq_eq]; congr 1; ring
  have h2 : |⟪z, v⟫| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
  have h3 : ‖z‖ ^ (-a - 2) * ‖z‖ = ‖z‖ ^ (-a - 1) := by
    rw [← Real.rpow_add_one hz0.ne']
    congr 1
    ring
  have h4 : 0 ≤ (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) := Real.rpow_nonneg (by positivity) _
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg h4]
  calc a * (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) * |⟪z, v⟫|
      ≤ a * ‖z‖ ^ (-a - 2) * (‖z‖ * ‖v‖) := by gcongr
    _ = a * ‖z‖ ^ (-a - 1) * ‖v‖ := by rw [← h3]; ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `K_ε(z) → ‖z‖^{-a}` as `ε → 0` (`z ≠ 0`). -/
theorem tendsto_regKernel {a : ℝ} {z : V} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ regKernel a ε z) (𝓝 0) (𝓝 (‖z‖ ^ (-a))) := by
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : ContinuousAt (fun ε : ℝ ↦ (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2)) 0 := by
    refine ContinuousAt.rpow_const ?_ (Or.inl ?_)
    · exact (continuous_const.add (continuous_pow 2)).continuousAt
    · simp only [ne_eq, zero_pow two_ne_zero, add_zero]
      positivity
  have := hc.tendsto
  have h0 : (‖z‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-a / 2) = ‖z‖ ^ (-a) := regKernel_zero a z
  rw [h0] at this
  exact this

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `∂_v K_ε(z) → ∂_v K(z)` as `ε → 0` (`z ≠ 0`). -/
theorem tendsto_fderiv_regKernel {a : ℝ} {z : V} (hz : z ≠ 0) (v : V) :
    Tendsto (fun ε : ℝ ↦ -a * (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) * ⟪z, v⟫) (𝓝 0)
      (𝓝 (kernelDirDeriv a v z)) := by
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : ContinuousAt (fun ε : ℝ ↦ -a * (‖z‖ ^ 2 + ε ^ 2) ^ (-a / 2 - 1) * ⟪z, v⟫) 0 := by
    refine (continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inl ?_))).mul continuousAt_const
    · exact (continuous_const.add (continuous_pow 2)).continuousAt
    · simp only [ne_eq, zero_pow two_ne_zero, add_zero]
      positivity
  have := hc.tendsto
  have h0 : -a * (‖z‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-a / 2 - 1) * ⟪z, v⟫ = kernelDirDeriv a v z := by
    unfold kernelDirDeriv
    rw [zero_pow two_ne_zero, add_zero, rpow_norm_sq_eq, show 2 * (-a / 2 - 1) = -a - 2 by ring]
  rw [h0] at this
  exact this

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative of the translated regularized kernel. -/
theorem hasFDerivAt_regKernel_sub {a ε : ℝ} (hε : ε ≠ 0) (y x : V) :
    HasFDerivAt (fun x ↦ regKernel a ε (x - y)) (fderiv ℝ (regKernel a ε) (x - y)) x := by
  have h' : HasFDerivAt (fun x : V ↦ x - y) (ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).sub_const y
  have h := (hasFDerivAt_regKernel (a := a) hε (x - y)).comp x h'
  rw [ContinuousLinearMap.comp_id] at h
  rw [(hasFDerivAt_regKernel (a := a) hε (x - y)).fderiv]
  exact h

/-- Integration by parts for the regularised kernel: `∫ K_ε(x − y) ∂_v η = −∫ ∂_v K_ε(x − y) η`. -/
theorem integral_regKernel_sub_mul_fderiv {a ε : ℝ} (hε : ε ≠ 0) {η : V → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (y v : V) :
    ∫ x, regKernel a ε (x - y) * fderiv ℝ η x v
      = -∫ x, fderiv ℝ (regKernel a ε) (x - y) v * η x := by
  have hK : Continuous fun x ↦ regKernel a ε (x - y) :=
    (contDiff_regKernel hε).continuous.comp (continuous_id.sub continuous_const)
  have hK' : Continuous fun x ↦ fderiv ℝ (regKernel a ε) (x - y) v :=
    (continuous_fderiv_regKernel_apply hε v).comp (continuous_id.sub continuous_const)
  have hη' : Continuous fun x ↦ fderiv ℝ η x v :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hη'c : HasCompactSupport fun x ↦ fderiv ℝ η x v :=
    (hηc.fderiv ℝ).comp_left (g := fun L : V →L[ℝ] ℝ ↦ L v) (by simp)
  have hfd : ∀ x, fderiv ℝ (fun x ↦ regKernel a ε (x - y)) x v
      = fderiv ℝ (regKernel a ε) (x - y) v :=
    fun x ↦ by rw [(hasFDerivAt_regKernel_sub hε y x).fderiv]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x ↦ regKernel a ε (x - y)) (g := η) (v := v) ?_ ?_ ?_ ?_ ?_
  · simp_rw [hfd] at h
    exact h
  · simp_rw [hfd]
    exact (hK'.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  · exact (hK.mul hη').integrable_of_hasCompactSupport hη'c.mul_left
  · exact (hK.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  · intro x _
    exact (hasFDerivAt_regKernel_sub hε y x).differentiableAt
  · intro x _
    exact (hη.differentiable one_ne_zero) x

/-- `‖· − y‖^{-a}` is integrable on `B(y, R)` for `a < n`. -/
theorem integrableOn_norm_sub_rpow_neg_ball [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    (y : V) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : V ↦ ‖x - y‖ ^ (-a)) (ball y R) := by
  have h := (measurePreserving_sub_right (volume : Measure V) y).integrableOn_comp_preimage
    (measurableEmbedding_subRight y) (f := fun z : V ↦ ‖z‖ ^ (-a)) (s := ball (0 : V) R)
  have hpre : (fun x : V ↦ x - y) ⁻¹' ball (0 : V) R = ball y R := by
    ext x
    simp [dist_eq_norm]
  rw [hpre] at h
  exact h.mpr (RieszPotentialFT.integrableOn_norm_rpow_neg_ball ha hR)

/-- `‖x − y‖^{-a} g(x)` is integrable for `g` continuous with compact support and `a < n`. -/
theorem integrable_norm_sub_rpow_neg_mul [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    (y : V) {g : V → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable fun x : V ↦ ‖x - y‖ ^ (-a) * g x := by
  obtain ⟨R, hR, hRsupp⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 y
  have hsupp : Function.support (fun x : V ↦ ‖x - y‖ ^ (-a) * g x) ⊆ ball y R := by
    intro x hx
    by_contra hxR
    refine hx ?_
    change ‖x - y‖ ^ (-a) * g x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxR (hRsupp h)), mul_zero]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  refine Integrable.mono' ((integrableOn_norm_sub_rpow_neg_ball ha y hR).norm.mul_const M) ?_ ?_
  · exact (((measurable_norm.comp (measurable_id.sub_const y)).pow_const _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).restrict
  · refine ae_restrict_of_forall_mem measurableSet_ball fun x _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

/-- Almost every point differs from a given `y`. -/
theorem ae_ne [Nontrivial V] (y : V) : ∀ᵐ x : V ∂volume, x ≠ y := by
  have h := (measurePreserving_sub_right (volume : Measure V) y).quasiMeasurePreserving.ae
    (RieszPotentialFT.ae_ne_zero (V := V))
  filter_upwards [h] with x hx
  exact sub_ne_zero.mp hx

/-- **The classical gradient of `‖x‖^{-a}` is its distributional gradient** (`0 ≤ a`,
`a + 1 < n`): for every `η ∈ C¹_c(V)`, `y, v ∈ V`,
`∫ ‖x − y‖^{-a} ∂_v η(x) dx = −∫ (−a ‖x − y‖^{-a-2} ⟪x − y, v⟫) η(x) dx`. -/
theorem integral_norm_sub_rpow_neg_mul_fderiv [Nontrivial V] {a : ℝ} (ha : 0 ≤ a)
    (ha' : a + 1 < Module.finrank ℝ V) {η : V → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (y v : V) :
    ∫ x, ‖x - y‖ ^ (-a) * fderiv ℝ η x v = -∫ x, kernelDirDeriv a v (x - y) * η x := by
  have han : a < Module.finrank ℝ V := by linarith
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hε_def
  have hεpos : ∀ k, ε k ≠ 0 := fun k ↦ by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hη' : Continuous fun x ↦ fderiv ℝ η x v :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hη'c : HasCompactSupport fun x ↦ fderiv ℝ η x v :=
    (hηc.fderiv ℝ).comp_left (g := fun L : V →L[ℝ] ℝ ↦ L v) (by simp)
  -- the left-hand sides converge
  have hL : Tendsto (fun k ↦ ∫ x, regKernel a (ε k) (x - y) * fderiv ℝ η x v) atTop
      (𝓝 (∫ x, ‖x - y‖ ^ (-a) * fderiv ℝ η x v)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖x - y‖ ^ (-a) * ‖fderiv ℝ η x v‖) ?_ ?_ ?_ ?_
    · intro k
      exact (((contDiff_regKernel (hεpos k)).continuous.comp
        (continuous_id.sub continuous_const)).mul hη').aestronglyMeasurable
    · exact integrable_norm_sub_rpow_neg_mul han y hη'.norm hη'c.norm
    · intro k
      filter_upwards [ae_ne y] with x hx
      rw [norm_mul, Real.norm_eq_abs (regKernel _ _ _), abs_of_nonneg (regKernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (regKernel_le ha _ (sub_ne_zero.mpr hx)) (norm_nonneg _)
    · filter_upwards [ae_ne y] with x hx
      exact ((tendsto_regKernel (sub_ne_zero.mpr hx)).comp hε0).mul_const _
  -- the right-hand sides converge
  have hR : Tendsto (fun k ↦ ∫ x, fderiv ℝ (regKernel a (ε k)) (x - y) v * η x) atTop
      (𝓝 (∫ x, kernelDirDeriv a v (x - y) * η x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖x - y‖ ^ (-(a + 1)) * (a * ‖v‖ * ‖η x‖)) ?_ ?_ ?_ ?_
    · intro k
      exact (((continuous_fderiv_regKernel_apply (hεpos k) v).comp
        (continuous_id.sub continuous_const)).mul hη.continuous).aestronglyMeasurable
    · exact integrable_norm_sub_rpow_neg_mul ha' y (continuous_const.mul hη.continuous.norm)
        hηc.norm.mul_left
    · intro k
      filter_upwards [ae_ne y] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      have := abs_fderiv_regKernel_le ha (hεpos k) (sub_ne_zero.mpr hx) v
      calc |fderiv ℝ (regKernel a (ε k)) (x - y) v| * ‖η x‖
          ≤ a * ‖x - y‖ ^ (-a - 1) * ‖v‖ * ‖η x‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = ‖x - y‖ ^ (-(a + 1)) * (a * ‖v‖ * ‖η x‖) := by
            rw [show -(a + 1) = -a - 1 by ring]
            ring
    · filter_upwards [ae_ne y] with x hx
      have h1 := (tendsto_fderiv_regKernel (a := a) (sub_ne_zero.mpr hx) v).comp hε0
      refine (h1.mul_const (η x)).congr fun k ↦ ?_
      simp only [Function.comp_apply]
      rw [fderiv_regKernel_apply (hεpos k)]
  have heq : ∀ k, ∫ x, regKernel a (ε k) (x - y) * fderiv ℝ η x v
      = -∫ x, fderiv ℝ (regKernel a (ε k)) (x - y) v * η x :=
    fun k ↦ integral_regKernel_sub_mul_fderiv (hεpos k) hη hηc y v
  simp_rw [heq] at hL
  exact tendsto_nhds_unique hL hR.neg

end RieszKernelWeakGradient
