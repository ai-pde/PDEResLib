import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.ChainRule
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.TrajectoryRepresentation
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# The dual of the averages over the trajectories

The adjoint `Ψ` of the map `g ↦ ∫ a(r, m) g(z ∘ trajectory s r m)`, with the weight of the
representation along the trajectories, applied to a test function `ζ`. It is a test function, and
its norm in `L²_{t,x} Hˢ_v` is bounded by the norm in `L²` of the integrals of `|ζ|` over the
curves with the weight `r^{s-1}`: a jump of the velocity is a shift of the parameters, which falls
on the weight.

## Main definitions

* `trajectoryDual s ϱ ζ`: the function `Ψ`.

## Main results

* `IsTest.trajectoryDual`: `Ψ` is a test function.
* `integral_trajectoryDual_mul`: the duality.
* `exists_velocityNorm_trajectoryDual_le`: the bound of the energy norm.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The function `Ψ(y) = ∫ a(r, m) ζ(y ∘ (trajectory s r m)⁻¹) dr dm`. -/
def trajectoryDual (s ϱ : ℝ) (ζ : Phase d → ℝ) (y : Phase d) : ℝ :=
  ∫ x, scaleWeight s x * ζ (kmul y (kinv (trajectory s x.1 x.2))) ∂scaleMeasure d ϱ

/-- The weight of the representation is nonnegative at positive scales. -/
theorem scaleWeight_nonneg (hs : 0 < s) {x : ℝ × (𝔼 d) × 𝔼 d} (hx : 0 < x.1) :
    0 ≤ scaleWeight s x :=
  mul_nonneg (by positivity) (trajectoryWeight_nonneg _)

/-- The dual of a nonnegative function is nonnegative. -/
theorem trajectoryDual_nonneg (hs : 0 < s) {ϱ : ℝ} {ζ : Phase d → ℝ} (hζ : ∀ z, 0 ≤ ζ z)
    (y : Phase d) : 0 ≤ trajectoryDual s ϱ ζ y :=
  integral_nonneg_of_ae ((ae_scaleMeasure d ϱ).mono fun _ hx ↦
    mul_nonneg (scaleWeight_nonneg hs hx.1) (hζ _))

/-! ### Smoothness and support -/

/-- Smooth functions that vanish off a compact subset of `U` are test functions. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.of_forall_notMem {U K : Set (Phase d)}
    {f : Phase d → ℝ} (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hKU : K ⊆ U)
    (h0 : ∀ z ∉ K, f z = 0) : IsTest U f :=
  ⟨hf, .intro hK h0, (closure_minimal (support_subset_iff'.2 h0) hK.isClosed).trans hKU⟩

/-- Test functions are in all `Lᵖ`. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.memLp {U : Set (Phase d)} {ζ : Phase d → ℝ}
    (hζ : IsTest U ζ) (p : ℝ≥0∞) : MemLp ζ p volume :=
  hζ.contDiff.continuous.memLp_of_hasCompactSupport hζ.hasCompactSupport

/-- The image of the parameters under the curves has a density. -/
theorem quasiMeasurePreserving_trajectory (d : ℕ) (hs : 0 < s) (ϱ : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ × (𝔼 d) × 𝔼 d ↦ trajectory s x.1 x.2)
      (scaleMeasure d ϱ) volume := by
  have h := (measurePreserving_trajectory d hs).quasiMeasurePreserving.mono_right
    Measure.restrict_le_self.absolutelyContinuous
  refine h.mono_left ?_
  have h1 : scaleMeasure d ϱ ≤ volume.restrict (Ioi 0 ×ˢ univ) := by
    rw [scaleMeasure, ← Measure.restrict_univ (μ := (volume : Measure ((𝔼 d) × 𝔼 d))),
      Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono_left Ioc_subset_Ioi_self) le_rfl
  refine h1.absolutelyContinuous.trans (withDensity_absolutelyContinuous'
    measurable_trajectoryJacobian_fst.aemeasurable ?_)
  exact (ae_restrict_mem (measurableSet_Ioi.prod .univ)).mono fun x hx ↦
    trajectoryJacobian_ne_zero hs hx.1

/-- The dual of a test function is smooth. -/
theorem contDiff_trajectoryDual (hs : 0 < s) (ϱ : ℝ) {U : Set (Phase d)} {ζ : Phase d → ℝ}
    (hζ : IsTest U ζ) : ContDiff ℝ ∞ (trajectoryDual s ϱ ζ) := by
  have hw := measurable_trajectory (d := d) (s := s)
  have ha := (measurable_scaleWeight (d := d) (s := s)).ennreal_ofReal
  have := isFiniteMeasure_withDensity_ofReal (integrable_scaleWeight (d := d) hs ϱ).2
  let μ : Measure (Phase d) := ((scaleMeasure d ϱ).withDensity fun x ↦
    ENNReal.ofReal (scaleWeight s x)).map fun x ↦ trajectory s x.1 x.2
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have : SigmaFinite (volume : Measure (Phase d)) := inferInstance
  have hμ : μ ≪ volume := ((withDensity_absolutelyContinuous _ _).map hw).trans
    (quasiMeasurePreserving_trajectory d hs ϱ).absolutelyContinuous
  have hk : Integrable fun c ↦ (μ.rnDeriv volume c).toReal := Measure.integrable_toReal_rnDeriv
  convert contDiff_mollify hζ.comp_kinv.contDiff hζ.comp_kinv.hasCompactSupport
    hk.locallyIntegrable using 1
  funext y
  have hy : Continuous fun c ↦ ζ (kmul y (kinv c)) := hζ.contDiff.continuous.comp (by fun_prop)
  simp only [mollify, kinv_kmul_kinv, smul_eq_mul, mul_comm (ζ _)]
  rw [integral_toReal_rnDeriv_mul hμ (f := fun w ↦ ζ (kmul y (kinv w))),
    integral_map hw.aemeasurable hy.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ha (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_scaleMeasure d ϱ).mono fun x hx ↦ ?_)
  simp [ENNReal.toReal_ofReal (scaleWeight_nonneg hs hx.1)]

/-- **The dual of a test function is a test function**, with slightly larger velocities. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.trajectoryDual (hs : 0 < s) {ϱ b R : ℝ}
    {ζ : Phase d → ℝ} (hζ : IsTest (velocityBall d b) ζ) (hR : b + 4 * ϱ ≤ R) :
    IsTest (velocityBall d R) (trajectoryDual s ϱ ζ) := by
  obtain ⟨M, -, hM⟩ := exists_norm_trajectory_le d hs ϱ
  let C : Set (Phase d) := closedBall 0 M ∩ {c | ‖c.2.2‖ ≤ 4 * ϱ}
  have hC : IsCompact C := (isCompact_closedBall 0 M).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hK : IsCompact ((fun q : Phase d × Phase d ↦ kmul q.1 q.2) '' (tsupport ζ ×ˢ C)) :=
    (hζ.hasCompactSupport.isCompact.prod hC).image (by fun_prop)
  refine .of_forall_notMem (contDiff_trajectoryDual hs ϱ hζ) hK ?_ fun y hy ↦
    integral_eq_zero_of_ae ((ae_scaleMeasure d ϱ).mono fun x hx ↦ ?_)
  · rintro _ ⟨⟨z, c⟩, ⟨hz, hc⟩, rfl⟩
    have h1 : ‖z.2.2‖ < b := hζ.tsupport_subset hz
    have h2 : ‖c.2.2‖ ≤ 4 * ϱ := hc.2
    exact (norm_add_le z.2.2 c.2.2).trans_lt (by linarith)
  by_cases hm : x.2 ∈ closedBall 0 2
  swap
  · simp [scaleWeight, trajectoryWeight_eq_zero hm]
  have hv := norm_trajectory_velocity_le (s := s) hx.1.le x.2
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h ↦ hy
    ⟨(_, trajectory s x.1 x.2), ⟨h, by simpa using hM x ⟨hx, hm⟩, hv.trans ?_⟩,
      (kmul_assoc _ _ _).trans (by rw [kinv_kmul, kmul_zero])⟩)
  nlinarith [mem_closedBall_zero_iff.1 hm, hx.1, hx.2]

/-! ### Duality -/

/-- The integrand of the duality is integrable, for the curves and their inverses. -/
private theorem integrable_mul_scaleWeight_mul (hs : 0 < s) (ϱ : ℝ) {U V : Set (Phase d)}
    {ζ g : Phase d → ℝ} (hζ : IsTest U ζ) (hg : IsTest V g) {c : ℝ × (𝔼 d) × (𝔼 d) → Phase d}
    (hc : Measurable c) : Integrable (fun q : Phase d × _ ↦ ζ q.1 * (scaleWeight s q.2 *
      g (kmul q.1 (c q.2)))) (volume.prod (scaleMeasure d ϱ)) := by
  have hm := hg.contDiff.continuous.measurable
  obtain ⟨C, h⟩ := hg.contDiff.continuous.bounded_above_of_compact_support hg.hasCompactSupport
  simpa only [mul_assoc] using ((memLp_one_iff_integrable.1 (hζ.memLp 1)).mul_prod
    (integrable_scaleWeight hs ϱ)).mul_bdd (c := C) (g := fun q ↦ g (kmul q.1 (c q.2)))
      (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun q ↦ h _)

/-- **The duality** between the integral over the curves and `trajectoryDual`. -/
theorem integral_trajectoryDual_mul (hs : 0 < s) (ϱ : ℝ) {U V : Set (Phase d)}
    {ζ g : Phase d → ℝ} (hζ : IsTest U ζ) (hg : IsTest V g) :
    Integrable (fun z ↦ ζ z * ∫ x, scaleWeight s x * g (kmul z (trajectory s x.1 x.2))
      ∂scaleMeasure d ϱ) ∧ ∫ z, ζ z * ∫ x, scaleWeight s x * g (kmul z (trajectory s x.1 x.2))
        ∂scaleMeasure d ϱ = ∫ y, g y * trajectoryDual s ϱ ζ y := by
  have hi := integrable_mul_scaleWeight_mul hs ϱ hζ hg (measurable_trajectory (s := s))
  have hi' := integrable_mul_scaleWeight_mul hs ϱ hg hζ
    (c := fun x ↦ kinv (trajectory s x.1 x.2)) (by fun_prop)
  refine ⟨by simpa only [integral_const_mul] using hi.integral_prod_left, ?_⟩
  simp_rw [trajectoryDual, ← integral_const_mul]
  refine (integral_integral_swap hi).trans (Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    (integral_integral_swap hi').symm)
  refine (integral_comp_kmul_right _ (kinv (trajectory s x.1 x.2))).symm.trans
    (integral_congr_ae (.of_forall fun y ↦ ?_))
  simp only [kmul_assoc, kinv_kmul, kmul_zero]
  ring

/-! ### The energy -/

/-- The weight is bounded and Lipschitz. -/
private theorem exists_abs_trajectoryWeight_sub_le (d : ℕ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (m : (𝔼 d) × 𝔼 d) (h : 𝔼 d), 0 < r →
      |trajectoryWeight d (m + trajectoryShift s r h) - trajectoryWeight d m| ≤
        C * min (r⁻¹ * ‖h‖) 1 := by
  obtain ⟨C, hC, h0⟩ := exists_trajectoryWeight_le d
  obtain ⟨L, hL⟩ := (contDiff_trajectoryWeight (d := d)).lipschitzWith_of_hasCompactSupport
    hasCompactSupport_trajectoryWeight (by simp)
  refine ⟨C + 4 * L, by positivity, fun r m h hr ↦ ?_⟩
  have h1 := abs_sub_le_of_nonneg_of_le (trajectoryWeight_nonneg (m + trajectoryShift s r h)) (h0 _)
    (trajectoryWeight_nonneg m) (h0 m)
  have h2 := hL.norm_sub_le (m + trajectoryShift s r h) m
  rw [add_sub_cancel_left] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (norm_trajectoryShift_le hs hs1 hr h) L.coe_nonneg)
  rw [div_eq_inv_mul] at h3
  rcases min_cases (r⁻¹ * ‖h‖) 1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact h3.trans (by nlinarith [(by positivity : 0 ≤ r⁻¹ * ‖h‖), L.coe_nonneg])
  · nlinarith [L.coe_nonneg]

/-- The integral of `|ζ|` over the curves with the weight `r^{s-1}`. -/
def trajectoryMass (s ϱ : ℝ) (ζ : Phase d → ℝ) (y : Phase d) : ℝ≥0∞ :=
  ∫⁻ x in trajectorySet d ϱ, ENNReal.ofReal (x.1 ^ (s - 1)) *
    ‖ζ (kmul y (kinv (trajectory s x.1 x.2)))‖ₑ

/-- The integrand that bounds the difference quotients of the dual: `|ζ|` along the curves with the
weight `r^{2s-1} |h|^{-(d/2+s)} min(|h|/r, 1)`. -/
private def jumpIntegrand (s : ℝ) (ζ : Phase d → ℝ) (h : 𝔼 d) (y : Phase d)
    (x : ℝ × (𝔼 d) × 𝔼 d) : ℝ≥0∞ :=
  ENNReal.ofReal (x.1 ^ (2 * s - 1)) * ‖ζ (kmul y (kinv (trajectory s x.1 x.2)))‖ₑ *
    ‖PDEResLib.fracLipKernel 2 s x.1⁻¹ 1 h‖ₑ

/-- The integrand is measurable in all variables. -/
private theorem measurable_jumpIntegrand (s : ℝ) {ζ : Phase d → ℝ} (hζ : Continuous ζ) :
    Measurable fun q : (Phase d × 𝔼 d) × ℝ × (𝔼 d) × 𝔼 d ↦ jumpIntegrand s ζ q.1.2 q.1.1 q.2 := by
  have hζ' := hζ.measurable
  unfold jumpIntegrand PDEResLib.fracLipKernel
  fun_prop

/-- The integral over the curves that bounds the difference quotients of the dual. -/
private def jumpMass (s ϱ : ℝ) (ζ : Phase d → ℝ) (q : Phase d × 𝔼 d) : ℝ≥0∞ :=
  ∫⁻ x in trajectorySet d ϱ, jumpIntegrand s ζ q.2 q.1 x

/-- The bounded parameters select the set `trajectorySet`. -/
private theorem scaleMeasure_restrict (d : ℕ) (ϱ : ℝ) :
    (scaleMeasure d ϱ).restrict (univ ×ˢ closedBall 0 2) = volume.restrict (trajectorySet d ϱ) := by
  rw [scaleMeasure, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
  rfl

/-- The shifts of the parameters preserve the measure. -/
private theorem measurePreserving_shift (s ϱ : ℝ) (h : 𝔼 d) :
    MeasurePreserving (fun x : ℝ × (𝔼 d) × 𝔼 d ↦ (x.1, x.2 + trajectoryShift s x.1 h))
      (scaleMeasure d ϱ) (scaleMeasure d ϱ) :=
  (MeasurePreserving.id _).skew_product (g := fun r m ↦ m + trajectoryShift s r h)
    (by unfold trajectoryShift uncurry; fun_prop)
    (.of_forall fun _ ↦ (measurePreserving_add_right volume _).map_eq)

/-- A jump of the velocity cancels with a shift of the parameters. -/
private theorem kmul_jump_trajectoryShift {r : ℝ} (hr : 0 < r) (y : Phase d) (m : (𝔼 d) × 𝔼 d)
    (h : 𝔼 d) : kmul (y + jump h) (kinv (trajectory s r (m + trajectoryShift s r h))) =
      kmul y (kinv (trajectory s r m)) := by
  rw [trajectory_add_trajectoryShift hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [kmul, kinv, jump, Prod.fst_add, Prod.snd_add] <;> module

/-- The increment of the dual as an integral with increments of the weight. -/
private theorem trajectoryDual_add_jump_sub (hs : 0 < s) (ϱ : ℝ) {U : Set (Phase d)}
    {ζ : Phase d → ℝ} (hζ : IsTest U ζ) (y : Phase d) (h : 𝔼 d) :
    trajectoryDual s ϱ ζ (y + jump h) - trajectoryDual s ϱ ζ y =
      ∫ x, (scaleWeight s (x.1, x.2 + trajectoryShift s x.1 h) - scaleWeight s x) *
        ζ (kmul y (kinv (trajectory s x.1 x.2))) ∂scaleMeasure d ϱ := by
  obtain ⟨M, hM⟩ := hζ.contDiff.continuous.bounded_above_of_compact_support hζ.hasCompactSupport
  have hm := hζ.contDiff.continuous.measurable
  have hτ := measurePreserving_shift (d := d) s ϱ h
  have hi (y : Phase d) : Integrable (fun x : ℝ × (𝔼 d) × 𝔼 d ↦ scaleWeight s x *
      ζ (kmul y (kinv (trajectory s x.1 x.2)))) (scaleMeasure d ϱ) :=
    (integrable_scaleWeight hs ϱ).mul_bdd (c := M) (by fun_prop : Measurable _).aestronglyMeasurable
      (.of_forall fun _ ↦ hM _)
  have e := integral_map hτ.measurable.aemeasurable (hτ.map_eq.symm ▸ (hi (y + jump h)).1)
  rw [hτ.map_eq] at e
  rw [trajectoryDual, trajectoryDual, e]
  refine (integral_sub (hτ.integrable_comp_of_integrable (hi (y + jump h))) (hi y)).symm.trans
    (integral_congr_ae ((ae_scaleMeasure d ϱ).mono fun x hx ↦ ?_))
  simp only [comp_apply, kmul_jump_trajectoryShift hx.1, sub_mul]

/-- The increments of the weight, with the weight of the difference quotients. -/
private theorem exists_enorm_scaleWeight_sub_le (d : ℕ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ × (𝔼 d) × 𝔼 d) (h : 𝔼 d), 0 < x.1 →
      ‖‖h‖ ^ (-(d / 2 + s)) * (scaleWeight s (x.1, x.2 + trajectoryShift s x.1 h) -
        scaleWeight s x)‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal (x.1 ^ (2 * s - 1)) *
          ‖PDEResLib.fracLipKernel 2 s x.1⁻¹ 1 h‖ₑ := by
  obtain ⟨C, hC, hw⟩ := exists_abs_trajectoryWeight_sub_le d hs hs1
  refine ⟨2 * s * C, by positivity, fun x h hx ↦ ?_⟩
  have h1 := hw x.1 x.2 h hx
  have e : PDEResLib.fracLipKernel 2 s x.1⁻¹ 1 h =
      ‖h‖ ^ (-(d / 2 + s)) * min (x.1⁻¹ * ‖h‖) 1 := by
    rw [PDEResLib.fracLipKernel, finrank_euclideanSpace_fin, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ← div_eq_mul_inv, add_comm]
  rw [e, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), scaleWeight, scaleWeight, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (by positivity)) (by positivity)).trans_eq (by ring))

/-- **Difference quotients of the dual**, for a point and an increment. -/
private theorem exists_enorm_velocityQuotient_trajectoryDual_le (d : ℕ) (hs : 0 < s)
    (hs1 : s < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (ϱ : ℝ) (U : Set (Phase d)) (ζ : Phase d → ℝ) (y : Phase d)
      (h : 𝔼 d), IsTest U ζ → ‖velocityQuotient s (trajectoryDual s ϱ ζ) (y, h)‖ₑ ≤
        ENNReal.ofReal C * (jumpMass s ϱ ζ (y, h) + jumpMass s ϱ ζ (y + jump h, h)) := by
  obtain ⟨C, hC, hw⟩ := exists_enorm_scaleWeight_sub_le d hs hs1
  refine ⟨C, hC, fun ϱ U ζ y h hζ ↦ ?_⟩
  have hS : MeasurableSet (univ ×ˢ closedBall 0 2 : Set (ℝ × (𝔼 d) × 𝔼 d)) :=
    .prod .univ measurableSet_closedBall
  have hm (y : Phase d) : Measurable ((univ ×ˢ closedBall 0 2).indicator (jumpIntegrand s ζ h y)) :=
    ((measurable_jumpIntegrand s hζ.contDiff.continuous).comp
      (measurable_prodMk_left (x := (y, h)))).indicator hS
  rw [velocityQuotient, jumpMass, jumpMass, trajectoryDual_add_jump_sub hs ϱ hζ,
    ← integral_const_mul, ← scaleMeasure_restrict, ← lintegral_indicator hS,
    ← lintegral_indicator hS, ← (measurePreserving_shift s ϱ h).lintegral_comp (hm (y + jump h)),
    ← lintegral_add_left (hm y), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae
    ((ae_scaleMeasure d ϱ).mono fun x hx ↦ ?_))
  have h1 : ‖‖h‖ ^ (-(d / 2 + s)) * ((scaleWeight s (x.1, x.2 + trajectoryShift s x.1 h) -
      scaleWeight s x) * ζ (kmul y (kinv (trajectory s x.1 x.2))))‖ₑ ≤
        ENNReal.ofReal C * jumpIntegrand s ζ h y x := by
    rw [← mul_assoc, eNorm_mul]
    exact (mul_le_mul_left (hw x h hx.1) _).trans_eq (by rw [jumpIntegrand]; ring)
  have h2 : jumpIntegrand s ζ h (y + jump h) (x.1, x.2 + trajectoryShift s x.1 h) =
      jumpIntegrand s ζ h y x := by
    simp only [jumpIntegrand, kmul_jump_trajectoryShift hx.1]
  by_cases h3 : x.2 ∈ closedBall 0 2
  · rw [indicator_of_mem (by simpa using h3)]
    exact h1.trans (mul_le_mul_right le_self_add _)
  by_cases h4 : x.2 + trajectoryShift s x.1 h ∈ closedBall 0 2
  · rw [indicator_of_mem (show (x.1, x.2 + trajectoryShift s x.1 h) ∈ univ ×ˢ closedBall 0 2 from
      ⟨mem_univ _, h4⟩), h2]
    exact h1.trans (mul_le_mul_right le_add_self _)
  simp [scaleWeight, trajectoryWeight_eq_zero h3, trajectoryWeight_eq_zero h4]

/-- The norm of the bound of the difference quotients in the increment. -/
private theorem exists_eLpNorm_jumpIntegrand_le (d : ℕ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ϱ : ℝ) (ζ : Phase d → ℝ) (y : Phase d), Continuous ζ →
      eLpNorm (fun h ↦ jumpMass s ϱ ζ (y, h)) 2 volume ≤
        ENNReal.ofReal C * trajectoryMass s ϱ ζ y := by
  have hκ := PDEResLib.eLpNorm_fracLipKernel_lt_top (volume : Measure (𝔼 d)) two_ne_zero
    ENNReal.ofNat_ne_top hs hs1 zero_le_one zero_le_one
  set κ := eLpNorm (PDEResLib.fracLipKernel (E := 𝔼 d) 2 s 1 1) 2 volume
  refine ⟨κ.toReal + 1, by positivity, fun ϱ ζ y hζ ↦ ?_⟩
  have hm := (measurable_jumpIntegrand s hζ).comp (by fun_prop :
    Measurable fun q : (𝔼 d) × ℝ × (𝔼 d) × 𝔼 d ↦ ((y, q.1), q.2))
  refine (MinkowskiIntegral.eLpNorm_lintegral_le hm one_le_two).trans ?_
  rw [trajectoryMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_closedBall) fun x hx ↦ ?_
  have hr := hx.1.1
  have h1 : eLpNorm (fun h ↦ jumpIntegrand s ζ h y x) 2 volume ≤ _ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := PDEResLib.fracLipKernel 2 s x.1⁻¹ 1) 2
      (hm.comp (measurable_prodMk_right (y := x))).aestronglyMeasurable (.of_forall fun h ↦ le_rfl)
  refine h1.trans ?_
  have e : x.1 ^ (2 * s - 1) * (x.1⁻¹ ^ s * 1 ^ (1 - s)) = x.1 ^ (s - 1) := by
    rw [Real.one_rpow, mul_one, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    ring_nf
  rw [PDEResLib.eLpNorm_fracLipKernel_eq_mul volume two_ne_zero ENNReal.ofNat_ne_top hs.le
    (inv_pos.2 hr) one_pos, mul_right_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e,
    mul_right_comm, mul_comm _ (eLpNorm _ _ _)]
  gcongr
  exact (ENNReal.le_ofReal_iff_toReal_le hκ.ne (by positivity)).2 (by linarith)

/-- The dual is bounded by the masses. -/
private theorem exists_enorm_trajectoryDual_le (d : ℕ) (hs : 0 < s) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ϱ : ℝ) (ζ : Phase d → ℝ) (y : Phase d), ϱ ≤ N →
      ‖trajectoryDual s ϱ ζ y‖ₑ ≤ ENNReal.ofReal C * trajectoryMass s ϱ ζ y := by
  obtain ⟨C, hC, h0⟩ := exists_trajectoryWeight_le d
  refine ⟨2 * s * C * N ^ (2 * s - s), by positivity, fun ϱ ζ y hϱ ↦ ?_⟩
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (lintegral_trajectorySet_rpow_le (by linarith) hϱ _) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← scaleMeasure_restrict, trajectoryDual,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ ×ˢ closedBall 0 2) fun x hx ↦ by
      rw [scaleWeight, trajectoryWeight_eq_zero fun h ↦ hx ⟨mem_univ _, h⟩, mul_zero, zero_mul]]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae
    ((ae_restrict_of_ae (ae_scaleMeasure d ϱ)).mono fun x hx ↦ ?_))
  have hr := hx.1
  rw [eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
    Real.norm_of_nonneg (scaleWeight_nonneg hs hr), scaleWeight, mul_right_comm _ C]
  gcongr
  exact h0 x.2

/-- **The energy of the dual** is at most a multiple of the norm of the masses in `L²`. -/
theorem exists_velocityNorm_trajectoryDual_le (d : ℕ) (hs : 0 < s) (hs1 : s < 1) {N : ℝ}
    (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ (ϱ : ℝ) (U : Set (Phase d)) (ζ : Phase d → ℝ), ϱ ≤ N →
      IsTest U ζ → velocityNorm s (trajectoryDual s ϱ ζ) ≤
        ENNReal.ofReal C * eLpNorm (trajectoryMass s ϱ ζ) 2 volume := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_enorm_trajectoryDual_le d hs hN
  obtain ⟨C₂, hC₂, h2⟩ := exists_enorm_velocityQuotient_trajectoryDual_le d hs hs1
  obtain ⟨C₃, hC₃, h3⟩ := exists_eLpNorm_jumpIntegrand_le d hs hs1
  refine ⟨C₁ + C₂ * (2 * C₃), by positivity, fun ϱ U ζ hϱ hζ ↦ ?_⟩
  have hc := hζ.contDiff.continuous
  have hΨ := (contDiff_trajectoryDual hs ϱ hζ).continuous
  have hT : Measurable (jumpMass s ϱ ζ) := (measurable_jumpIntegrand s hc).lintegral_prod_right'
  have h4 : eLpNorm (jumpMass s ϱ ζ) 2 volume ≤
        ENNReal.ofReal C₃ * eLpNorm (trajectoryMass s ϱ ζ) 2 volume :=
    (eLpNorm_eLpNorm_prodMk hT.stronglyMeasurable).symm.trans_le
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (measurable_eLpNorm_prodMk
        hT.stronglyMeasurable).aestronglyMeasurable (.of_forall fun y ↦ h3 ϱ ζ y hc))
  rw [velocityNorm, ENNReal.ofReal_add hC₁.le (by positivity), add_mul]
  refine add_le_add (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hΨ.aestronglyMeasurable
    (.of_forall fun y ↦ h1 ϱ ζ y hϱ)) ?_
  have h5 := (eLpNorm_add_le (f := jumpMass s ϱ ζ) (g := jumpMass s ϱ ζ ∘ fun q : Phase d × 𝔼 d ↦
    (q.1 + jump q.2, q.2)) (μ := volume) one_le_two).trans_eq (congrArg _
      (eLpNorm_comp_measurePreserving hT.aestronglyMeasurable measurePreserving_add_jump))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (measurable_velocityQuotient
    hΨ).aestronglyMeasurable (.of_forall fun q ↦ h2 ϱ U ζ q.1 q.2 hζ)).trans
      ((mul_le_mul_right h5 _).trans ?_)
  grw [h4, ← two_mul, ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul hC₂.le,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc]

end EllipticRegularity.Kinetic.Nonlocal
