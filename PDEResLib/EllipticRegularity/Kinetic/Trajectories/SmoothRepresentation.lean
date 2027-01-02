import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PDEResLib.EllipticRegularity.Kinetic.Trajectories.Basic

/-!
# The trajectory inequality for smooth functions at the origin

The derivative of a smooth function along a trajectory consists of the transport derivative and of
the velocity gradient. For a subsolution the transport derivative is bounded by a divergence in the
velocity, which is a derivative in the parameters of the trajectory with bounded coefficients, so an
integration by parts in the parameters moves it to the averaging density.

## Main results

* `hasDerivAt_comp_trajectory`: the derivative along a trajectory.
* `integral_mul_vDiv_trajectory`: integration by parts in the parameters.
* `exists_zero_le_integral_trajectory`: the trajectory inequality at the origin.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The trajectories depend continuously on the parameters. -/
theorem continuous_trajectory (σ : ℝ) : Continuous (trajectory σ : _ → Phase d) :=
  contDiff_trajectory.continuous.comp (.prodMk_right σ)

/-- The derivative of a function along a trajectory. -/
theorem hasDerivAt_comp_trajectory {F : Phase d → ℝ} (hF : Differentiable ℝ F) (σ : ℝ)
    (m : (𝔼 d) × 𝔼 d) :
    HasDerivAt (fun σ ↦ F (trajectory σ m)) (-(4 * σ ^ 3 * transport F (trajectory σ m)) +
      inner ℝ (vGrad F (trajectory σ m)) ((2 * σ) • m.1 + (3 * σ ^ 2) • m.2)) σ := by
  have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n σ).const_mul c
  have ht : HasDerivAt (fun σ ↦ trajectory σ m) ((-(4 * σ ^ 3)) • (1, (trajectory σ m).2.2, 0) +
      (0, 0, (2 * σ) • m.1 + (3 * σ ^ 2) • m.2)) σ := by
    refine ((hasDerivAt_pow 4 σ).neg.prodMk ((((h 6 (2 / 3)).smul_const m.1).add
      ((h 7 (4 / 7)).smul_const m.2)).neg.prodMk (((hasDerivAt_pow 2 σ).smul_const m.1).add
        ((hasDerivAt_pow 3 σ).smul_const m.2)))).congr_deriv ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [trajectory]
    module
  refine ((hF (trajectory σ m)).hasFDerivAt.comp_hasDerivAt σ ht).congr_deriv ?_
  rw [map_add, map_smul, inner_vGrad, transport, smul_eq_mul, neg_mul]

/-- The change of a function along a trajectory is the integral of the derivative. -/
theorem sub_comp_trajectory_eq_integral {F : Phase d → ℝ} (hF : ContDiff ℝ ∞ F) {R : ℝ} (hR : 0 ≤ R)
    (m : (𝔼 d) × 𝔼 d) :
    F 0 - F (trajectory R m) = ∫ σ in Ioc 0 R, (4 * σ ^ 3 * transport F (trajectory σ m) -
      inner ℝ (vGrad F (trajectory σ m)) ((2 * σ) • m.1 + (3 * σ ^ 2) • m.2)) := by
  have hm : Continuous fun σ ↦ trajectory σ m :=
    contDiff_trajectory.continuous.comp (.prodMk_left m)
  have hF' := (contDiff_vGrad hF).continuous
  have hT := (contDiff_transport hF).continuous
  have h0 : trajectory 0 m = 0 := by simp [trajectory]
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun σ ↦ -F (trajectory σ m)) (fun σ _ ↦ (hasDerivAt_comp_trajectory
      (hF.differentiable (by simp)) σ m).neg.congr_deriv (by ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _), h0]
  ring

/-- The derivative in the velocity of a component of a field on a trajectory is a derivative in the
parameters with bounded coefficients. -/
theorem hasLineDerivAt_comp_trajectory {S : Phase d → 𝔼 d} (hS : Differentiable ℝ S) (σ : ℝ)
    (i : Fin d) (m : (𝔼 d) × 𝔼 d) : HasLineDerivAt ℝ (fun m ↦ S (trajectory σ m) i)
      (4 * σ ^ 3 * fderiv ℝ S (trajectory σ m) (0, 0, EuclideanSpace.single i 1) i) m
      ((-24 * σ) • EuclideanSpace.single i 1, (28 : ℝ) • EuclideanSpace.single i 1) := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _
    (hS (trajectory σ m)).hasFDerivAt).hasLineDerivAt
      ((4 * σ ^ 3) • (0, 0, EuclideanSpace.single i 1))
  rw [map_smul] at h
  refine HasDerivAt.congr_of_eventuallyEq h (.of_forall fun t ↦ ?_)
  refine congrArg (fun c ↦ S c i) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [trajectory] <;> module

/-- **Integration by parts in the parameters of the trajectories**, which removes the velocity
divergence. -/
theorem integral_mul_vDiv_trajectory {ψ : (𝔼 d) × (𝔼 d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {S : Phase d → 𝔼 d} (hS : ContDiff ℝ ∞ S) (σ : ℝ) :
    ∫ m, ψ m * (4 * σ ^ 3 * vDiv S (trajectory σ m)) =
      -∫ m, ∑ i, fderiv ℝ ψ m ((-24 * σ) • EuclideanSpace.single i 1,
        (28 : ℝ) • EuclideanSpace.single i 1) * S (trajectory σ m) i := by
  have ht := continuous_trajectory (d := d) σ
  have : (volume : Measure ((𝔼 d) × 𝔼 d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hS' := hS.continuous_fderiv (by simp)
  have hψ' := hψ.continuous_fderiv (by simp)
  have h1 (i : Fin d) : Integrable fun m ↦ fderiv ℝ ψ m ((-24 * σ) • EuclideanSpace.single i 1,
      (28 : ℝ) • EuclideanSpace.single i 1) * S (trajectory σ m) i :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ _).mul_right
  have h2 {k : (𝔼 d) × (𝔼 d) → ℝ} (hk : Continuous k) : Integrable fun m ↦ ψ m * k m :=
    (hψ.continuous.mul hk).integrable_of_hasCompactSupport hψc.mul_right
  have hD (i : Fin d) : Continuous fun m ↦
      4 * σ ^ 3 * fderiv ℝ S (trajectory σ m) (0, 0, EuclideanSpace.single i 1) i := by fun_prop
  simp only [vDiv, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ h2 (hD i), integral_finsetSum _ fun i _ ↦ h1 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (h1 i) (h2 (hD i)) (h2 (by fun_prop))
      (fun m _ ↦ (hψ.differentiable (by simp) m).hasFDerivAt.hasLineDerivAt _)
      fun m _ ↦ hasLineDerivAt_comp_trajectory (hS.differentiable (by simp)) σ i m

/-- A linear combination of a vector `s`, a number `g` and a product with a vector `p` is bounded by
the sizes of the coefficients. -/
private theorem neg_sum_add_mul_sub_inner_le (k : Fin d → ℝ) (a b g : ℝ)
    (p s w : (𝔼 d)) : -∑ i, k i * s i + a * (b * g - inner ℝ p w) ≤
      ((∑ i, |k i|) + |a| * (|b| + ‖w‖)) * (‖p‖ + ‖s‖ + |g|) := by
  have hp : ‖p‖ ≤ ‖p‖ + ‖s‖ + |g| := by linarith [norm_nonneg s, abs_nonneg g]
  have hg : |g| ≤ ‖p‖ + ‖s‖ + |g| := by linarith [norm_nonneg s, norm_nonneg p]
  have hs (i : Fin d) : |s i| ≤ ‖p‖ + ‖s‖ + |g| :=
    (PiLp.norm_apply_le s i).trans (by linarith [norm_nonneg p, abs_nonneg g])
  have h : |b * g - inner ℝ p w| ≤ |b| * |g| + ‖w‖ * ‖p‖ := (abs_sub _ _).trans
    (add_le_add (abs_mul b g).le ((abs_real_inner_le_norm p w).trans_eq (mul_comm _ _)))
  rw [add_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_assoc, add_mul]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ (neg_le_abs _).trans ?_)
    ((le_abs_self _).trans ?_) <;> rw [abs_mul] <;> gcongr
  exacts [hs i, h.trans (by gcongr)]

/-- The weights that remain after the integration by parts are bounded. -/
private theorem exists_weight_le {ψ : (𝔼 d) × (𝔼 d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (M R₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Ioc 0 R₀, ∀ m ∈ closedBall 0 M,
      ∀ (p s : (𝔼 d)) (g : ℝ),
      -∑ i, fderiv ℝ ψ m ((-24 * σ) • EuclideanSpace.single i 1,
          (28 : ℝ) • EuclideanSpace.single i 1) * s i +
        ψ m * (4 * σ ^ 3 * g - inner ℝ p ((2 * σ) • m.1 + (3 * σ ^ 2) • m.2)) ≤
      C * (‖p‖ + ‖s‖ + |g|) := by
  have hψ' := hψ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 M)).exists_bound_of_continuousOn
    (s := Icc 0 R₀ ×ˢ closedBall 0 M) (f := fun q ↦
      (∑ i, |fderiv ℝ ψ q.2 ((-24 * q.1) • EuclideanSpace.single i 1,
        (28 : ℝ) • EuclideanSpace.single i 1)|) +
        |ψ q.2| * (|4 * q.1 ^ 3| + ‖(2 * q.1) • q.2.1 + (3 * q.1 ^ 2) • q.2.2‖))
    (by fun_prop : Continuous _).continuousOn
  refine ⟨|C|, abs_nonneg C, fun σ hσ m hm p s g ↦
    (neg_sum_add_mul_sub_inner_le _ _ _ g p s _).trans ?_⟩
  have h := (le_abs_self _).trans ((hC (σ, m) ⟨Ioc_subset_Icc_self hσ, hm⟩).trans (le_abs_self C))
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Continuous functions are integrable over bounded sets of parameters. -/
private theorem integrable_parameters {h : ℝ × (𝔼 d) × (𝔼 d) → ℝ} (hh : Continuous h)
    (R M : ℝ) :
    Integrable h ((volume.restrict (Ioc 0 R)).prod (volume.restrict (closedBall 0 M))) := by
  rw [Measure.prod_restrict]
  exact (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 M))).mono
    (prod_mono_left Ioc_subset_Icc_self) le_rfl

/-- Continuous functions are integrable over balls of parameters. -/
private theorem integrableOn_parameters {k : (𝔼 d) × (𝔼 d) → ℝ} (hk : Continuous k) (M : ℝ) :
    IntegrableOn k (closedBall 0 M) :=
  hk.continuousOn.integrableOn_compact (isCompact_closedBall 0 M)

/-- Integrals of functions that vanish outside the support of `ψ` are integrals over the ball. -/
private theorem setIntegral_closedBall_eq {ψ k : (𝔼 d) × (𝔼 d) → ℝ} {M : ℝ}
    (hψM : tsupport ψ ⊆ closedBall 0 M) (hk : ∀ m ∉ tsupport ψ, k m = 0) :
    ∫ m in closedBall 0 M, k m = ∫ m, k m :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun m hm ↦ hk m fun h ↦ hm (hψM h)

/-- The mean over the parameters of the derivative along the trajectories is bounded by the means
of the velocity gradient, the flux and the source. -/
theorem exists_setIntegral_deriv_trajectory_le
    {ψ : (𝔼 d) × (𝔼 d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ m, 0 ≤ ψ m) {M : ℝ} (hψM : tsupport ψ ⊆ closedBall 0 M) (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F G : Phase d → ℝ) (S : Phase d → (𝔼 d)),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ S → ContDiff ℝ ∞ G → ∀ σ ∈ Ioc 0 R₀,
      (∀ m ∈ closedBall 0 M,
        transport F (trajectory σ m) ≤ vDiv S (trajectory σ m) + G (trajectory σ m)) →
      ∫ m in closedBall 0 M, ψ m * (4 * σ ^ 3 * transport F (trajectory σ m) -
          inner ℝ (vGrad F (trajectory σ m)) ((2 * σ) • m.1 + (3 * σ ^ 2) • m.2)) ≤
        ∫ m in closedBall 0 M, C * (‖vGrad F (trajectory σ m)‖ + ‖S (trajectory σ m)‖ +
          |G (trajectory σ m)|) := by
  obtain ⟨C, hC0, hC⟩ := exists_weight_le hψ M R₀
  refine ⟨C, hC0, fun F G S hF hS hG σ hσ h ↦ ?_⟩
  have ht := continuous_trajectory (d := d) σ
  have hF' := (contDiff_vGrad hF).continuous
  have hT := (contDiff_transport hF).continuous
  have hD := (contDiff_vDiv hS).continuous
  have hψ' := hψ.continuous_fderiv (by simp)
  have hi {k : (𝔼 d) × (𝔼 d) → ℝ} (hk : Continuous k) := integrableOn_parameters hk M
  have hparts := integral_mul_vDiv_trajectory hψ
    ((isCompact_closedBall 0 M).of_isClosed_subset (isClosed_tsupport ψ) hψM) hS σ
  rw [← setIntegral_closedBall_eq hψM fun m hm ↦ by simp [image_eq_zero_of_notMem_tsupport hm],
    ← setIntegral_closedBall_eq hψM fun m hm ↦ by simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hm],
    ← integral_neg] at hparts
  calc _ ≤ ∫ m in closedBall 0 M, (ψ m * (4 * σ ^ 3 * vDiv S (trajectory σ m)) +
        ψ m * (4 * σ ^ 3 * G (trajectory σ m) -
          inner ℝ (vGrad F (trajectory σ m)) ((2 * σ) • m.1 + (3 * σ ^ 2) • m.2))) := by
        refine setIntegral_mono_on (hi (by fun_prop)) (hi (by fun_prop)) measurableSet_closedBall
          fun m hm ↦ ?_
        have hσ0 := hσ.1
        rw [← mul_add, ← add_sub_assoc, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by gcongr; exact h m hm) (hψ0 m)
    _ = _ := by
        rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), hparts,
          ← integral_add (hi (by fun_prop)) (hi (by fun_prop))]
    _ ≤ _ := setIntegral_mono_on (hi (by fun_prop)) (hi (by fun_prop)) measurableSet_closedBall
        fun m hm ↦ hC σ hσ m hm _ _ _

/-- The trajectory inequality at the origin. -/
theorem exists_zero_le_integral_trajectory
    {ψ : (𝔼 d) × (𝔼 d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ m, 0 ≤ ψ m) (hψ1 : ∫ m, ψ m = 1) {M : ℝ} (hψM : tsupport ψ ⊆ closedBall 0 M) (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F G : Phase d → ℝ) (S : Phase d → (𝔼 d)),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ S → ContDiff ℝ ∞ G → ∀ R : ℝ, 0 < R → R ≤ R₀ →
      (∀ σ ∈ Ioc 0 R, ∀ m ∈ closedBall 0 M,
        transport F (trajectory σ m) ≤ vDiv S (trajectory σ m) + G (trajectory σ m)) →
      F 0 ≤ (∫ m, ψ m * F (trajectory R m)) +
        C * ∫ c, (‖vGrad F c‖ + ‖S c‖ + |G c|) ∂trajectoryMeasure d R M := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_deriv_trajectory_le hψ hψ0 hψM R₀
  refine ⟨C, hC0, fun F G S hF hS hG R hR hR₀ h ↦ ?_⟩
  have ht := (contDiff_trajectory (d := d)).continuous
  have htR := continuous_trajectory (d := d) R
  have hF' := (contDiff_vGrad hF).continuous
  have hT := (contDiff_transport hF).continuous
  have hJ := integrable_parameters (h := fun q ↦ ψ q.2 * (4 * q.1 ^ 3 *
    transport F (trajectory q.1 q.2) - inner ℝ (vGrad F (trajectory q.1 q.2))
      ((2 * q.1) • q.2.1 + (3 * q.1 ^ 2) • q.2.2))) (by fun_prop) R M
  have hN := integrable_parameters (h := fun q ↦ C * (‖vGrad F (trajectory q.1 q.2)‖ +
    ‖S (trajectory q.1 q.2)‖ + |G (trajectory q.1 q.2)|)) (by fun_prop) R M
  have hi {k : (𝔼 d) × (𝔼 d) → ℝ} (hk : Continuous k) := integrableOn_parameters hk M
  rw [← sub_le_iff_le_add', ← setIntegral_closedBall_eq hψM fun m hm ↦ by
    simp [image_eq_zero_of_notMem_tsupport hm]]
  calc _ = ∫ m in closedBall 0 M, ψ m * (F 0 - F (trajectory R m)) := by
        simp_rw [mul_sub]
        rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_mul_const,
          setIntegral_closedBall_eq hψM fun _ ↦ image_eq_zero_of_notMem_tsupport, hψ1, one_mul]
    _ = _ := integral_congr_ae (.of_forall fun m ↦ (congrArg (ψ m * ·)
        (sub_comp_trajectory_eq_integral hF hR.le m)).trans (integral_const_mul _ _).symm)
    _ = _ := (integral_integral_swap hJ).symm
    _ ≤ _ := setIntegral_mono_on hJ.integral_prod_left hN.integral_prod_left measurableSet_Ioc
        fun σ hσ ↦ hC F G S hF hS hG σ ⟨hσ.1, hσ.2.trans hR₀⟩ (h σ hσ)
    _ = _ := by
        rw [integral_integral hN, integral_const_mul, trajectoryMeasure, integral_map
          ht.measurable.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
          Measure.prod_restrict]
        rfl

end EllipticRegularity.Kinetic
